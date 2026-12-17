//! Live Blaze Terminal API server, persistent inode-keyed entity & custom-symbol store,
//! Unix-domain socket side-band protocol (`$BLAZE_TERM_SOCK`), in-band `OSC 7770` dispatcher,
//! and built-in `term` / `blaze-shell api` CLI commands.
//!
//! Architecture:
//! - All protocol parsing, PUA codepoint allocation (`U+E100..=U+EFFF`), validation, and canonical
//!   snapshot encoding live in the pure `#![no_std]` sans-IO crate [`blaze_term_api`].
//! - This module is the thin OS driver: owns the `0600` owner-only Unix socket server, atomic
//!   temp-file + fsync + rename persistence (`~/.blaze/shell/term-store/registry.json`), POSIX
//!   `(dev, ino)` stat lookups, and structured `blaze-sh` command handlers.

use std::collections::HashMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock, Weak};
use std::thread;
use std::time::{Duration, Instant};

use crate::prompt::{read_limited, read_text_limited};
use blaze_own::cap::String as CapString;
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};
use blaze_sh::{Record, Table, Value};
use blaze_term_api::{
    EntityId, EntityKind, EntityMeta, MAX_MESSAGE_BYTES, PUA_END, PUA_START, ServerMeta,
    SymbolRecord, SymbolSource, TermRegistry, format_hex_color, parse_hex_color,
};

const MESSAGE_READ_LIMIT: u64 = crate::usize_to_u64(MAX_MESSAGE_BYTES);

/// Environment variable exported to every spawned PTY & child process pointing to the live socket.
pub const ENV_TERM_SOCK: &str = "BLAZE_TERM_SOCK";
/// Environment variable advertising Blaze Terminal Protocol support (`1`).
pub const ENV_TERM_API: &str = "BLAZE_TERM_API";

/// Owned, lock-free snapshot of a registered custom symbol for rendering in `layout.rs` / `IconAtlas`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolSnapshot {
    pub name: String,
    pub codepoint: u32,
    pub width_cells: u8,
    pub revision: u64,
    pub monochrome: bool,
    pub source: SymbolSourceSnapshot,
}

/// Owned payload of a registered custom symbol's source data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SymbolSourceSnapshot {
    Svg {
        markup: String,
        monochrome: bool,
    },
    FontGlyph {
        font_name: Option<String>,
        font_data: Option<Vec<u8>>,
        codepoint: u32,
        tint: Option<[u8; 4]>,
    },
    Png {
        data: Vec<u8>,
    },
    Text {
        text: String,
    },
}

impl SymbolSnapshot {
    fn from_record(rec: &SymbolRecord) -> Self {
        let (monochrome, source) = match &rec.source {
            SymbolSource::Svg { markup, monochrome } => (
                *monochrome,
                SymbolSourceSnapshot::Svg {
                    markup: markup.as_str().to_owned(),
                    monochrome: *monochrome,
                },
            ),
            SymbolSource::FontGlyph { font_name, font_data_b64, codepoint, tint } => {
                let font_data = font_data_b64.as_ref().and_then(|b64| decode_b64(b64.as_str()));
                (
                    tint.is_none(),
                    SymbolSourceSnapshot::FontGlyph {
                        font_name: font_name.as_ref().map(|s| s.as_str().to_owned()),
                        font_data,
                        codepoint: *codepoint,
                        tint: *tint,
                    },
                )
            }
            SymbolSource::Png { data_b64 } => (
                false,
                SymbolSourceSnapshot::Png {
                    data: decode_b64(data_b64.as_str()).unwrap_or_default(),
                },
            ),
            SymbolSource::Text { text } => {
                (false, SymbolSourceSnapshot::Text { text: text.as_str().to_owned() })
            }
        };
        Self {
            name: rec.name.as_str().to_owned(),
            codepoint: rec.codepoint,
            width_cells: rec.width_cells,
            revision: rec.revision,
            monochrome,
            source,
        }
    }
}

/// Owned, lock-free snapshot of an entity's bound metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntitySnapshot {
    pub kind: EntityKind,
    pub id: String,
    pub symbol: Option<String>,
    pub display_name: Option<String>,
    pub color: Option<[u8; 4]>,
    pub badge: Option<String>,
    pub hint_path: Option<String>,
    pub revision: u64,
}

impl EntitySnapshot {
    fn from_meta(meta: &EntityMeta) -> Self {
        Self {
            kind: meta.id.kind,
            id: meta.id.id.as_str().to_owned(),
            symbol: meta.symbol.as_ref().map(|s| s.as_str().to_owned()),
            display_name: meta.display_name.as_ref().map(|s| s.as_str().to_owned()),
            color: meta.color,
            badge: meta.badge.as_ref().map(|s| s.as_str().to_owned()),
            hint_path: meta.hint_path.as_ref().map(|s| s.as_str().to_owned()),
            revision: meta.revision,
        }
    }
}

fn decode_b64(s: &str) -> Option<Vec<u8>> {
    if s.len() > MAX_MESSAGE_BYTES {
        return None;
    }
    let most = blaze_base64::STANDARD.decoded_len_most(s.len());
    let mut out = vec![0u8; most];
    let n = blaze_base64::STANDARD.decode_into(s.as_bytes(), &mut out).ok()?;
    out.truncate(n);
    Some(out)
}

fn encode_b64(bytes: &[u8]) -> Result<String, String> {
    let len = blaze_base64::STANDARD.encoded_len(bytes.len())
        .filter(|&len| len <= MAX_MESSAGE_BYTES)
        .ok_or("base64 symbol exceeds terminal message limit")?;
    let mut buf = vec![0u8; len];
    let n = blaze_base64::STANDARD.encode_into(bytes, &mut buf)
        .map_err(|error| format!("failed encoding terminal symbol: {error}"))?;
    buf.truncate(n);
    String::from_utf8(buf).map_err(|e| format!("invalid base64 output: {e}"))
}

/// Stat `path` and return POSIX `(st_dev, st_ino)` — the stable filesystem identity that survives
/// `mv` / renames on the same volume.
pub fn stat_file_dev_ino(path: &Path) -> Option<(u64, u64)> {
    let md = fs::metadata(path).ok()?;
    Some((md.dev(), md.ino()))
}

struct CachedPathStat {
    dev_ino: Option<(u64, u64)>,
    checked_at: Instant,
}

/// Wrapper making a `TermRegistry<'static>` backed exclusively by `Alloc::global()` `Send` so it
/// can be safely shared across threads under a `Mutex`.
struct GlobalRegistry(TermRegistry<'static>);

// SAFETY: Snapshot decoding, protocol updates and copies of caller-owned records all use
// the thread-safe global allocator. The enclosing Mutex serializes access to the registry.
unsafe impl Send for GlobalRegistry {}

enum UpdateFailure<T> {
    Rejected(String),
    Unsaved(T, String),
}

impl<T> UpdateFailure<T> {
    fn message(self) -> String {
        match self {
            Self::Rejected(reason) | Self::Unsaved(_, reason) => reason,
        }
    }
}

const UNSAVED_JSON: &str =
    r#"{"ok":false,"code":"persistence","error":"change applied in memory but not saved"}"#;

/// Live terminal API server owning the registry, persistent file store, and Unix-domain socket.
pub struct TermServer {
    registry: Mutex<GlobalRegistry>,
    revision: AtomicU64,
    save_seq: Mutex<u64>,
    pid: u32,
    store_path: PathBuf,
    socket_path: PathBuf,
    socket_path_str: String,
    stop: Arc<AtomicBool>,
    stat_cache: Mutex<HashMap<PathBuf, CachedPathStat>>,
}

static GLOBAL_SERVER: OnceLock<Arc<TermServer>> = OnceLock::new();

/// Start (or return) the process-wide server without mutating the process environment.
pub fn start_global(home: &str) -> Arc<TermServer> {
    start_global_with_env(home, |_| {})
}

/// On first initialization, publish the socket path before spawning the listener.
/// If setup or spawning fails, publish `None` to clear any inherited or provisional path.
/// Only the executable's single-threaded startup can safely export this to the environment.
pub fn start_global_with_env(home: &str, mut export: impl FnMut(Option<&Path>)) -> Arc<TermServer> {
    Arc::clone(GLOBAL_SERVER.get_or_init(|| {
        let store_path = std::env::var("BLAZE_TERM_STORE")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                PathBuf::from(home)
                    .join(".blaze")
                    .join("shell")
                    .join("term-store")
                    .join("registry.json")
            });
        let pid = std::process::id();
        // Avoid PID reuse after a crash and keep the full name below Darwin's sun_path limit.
        let stamp = std::time::UNIX_EPOCH.elapsed().unwrap_or_else(|e| e.duration()).as_nanos();
        let socket_path = Path::new("/tmp").join(format!("blaze-{pid}-{stamp:x}.sock"));
        let server = TermServer::start_with(store_path, socket_path, |path| export(Some(path)));
        // The server is still private to this initializer. Only a failed start sets stop.
        if server.stop.load(Ordering::Acquire) {
            export(None);
        }
        server
    }))
}

/// Access the running process-wide `TermServer`, if initialized.
pub fn global() -> Option<Arc<TermServer>> {
    GLOBAL_SERVER.get().cloned()
}

/// Fast lock-free revision number of the global server (0 when not started).
#[inline]
pub fn global_revision() -> u64 {
    GLOBAL_SERVER.get().map_or(0, |s| s.revision())
}

/// Look up a registered custom symbol by name in the global server.
pub fn lookup_global_symbol(name: &str) -> Option<SymbolSnapshot> {
    GLOBAL_SERVER.get()?.symbol_by_name(name)
}

/// Look up a registered custom symbol by PUA codepoint (`U+E100..=U+EFFF`) in the global server.
pub fn lookup_global_codepoint(cp: u32) -> Option<SymbolSnapshot> {
    if !(PUA_START..=PUA_END).contains(&cp) {
        return None;
    }
    GLOBAL_SERVER.get()?.symbol_by_codepoint(cp)
}

/// Look up an exact file/folder entity binding by POSIX `(dev, ino)` via cached `stat(path)`.
pub fn lookup_global_path_entity(path: &Path) -> Option<EntitySnapshot> {
    GLOBAL_SERVER.get()?.lookup_path_entity(path)
}

/// Look up a directory's entity binding by `(dev, ino)`, walking ancestors up to root so
/// subdirectories inherit their enclosing project folder's custom symbol & label even after `mv`.
pub fn lookup_global_dir_entity_with_ancestors(cwd: &Path) -> Option<EntitySnapshot> {
    GLOBAL_SERVER.get()?.lookup_dir_entity_with_ancestors(cwd)
}

/// Look up a host entity binding by hostname (case-insensitive exact match).
pub fn lookup_global_host_entity(host: &str) -> Option<EntitySnapshot> {
    GLOBAL_SERVER.get()?.lookup_host_entity(host)
}

impl TermServer {
    /// Start a live `TermServer` backed by `store_path` and serving requests on `socket_path`.
    pub fn start(store_path: PathBuf, socket_path: PathBuf) -> Arc<Self> {
        Self::start_with(store_path, socket_path, |_| {})
    }

    fn start_with(store_path: PathBuf, socket_path: PathBuf, before_spawn: impl FnOnce(&Path)) -> Arc<Self> {
        let alloc = Alloc::global();
        let registry = match read_limited(&store_path, MESSAGE_READ_LIMIT) {
            Ok(bytes) if !bytes.is_empty() => match TermRegistry::decode_snapshot(&bytes, alloc) {
                Ok(reg) => reg,
                Err(e) => {
                    let error = LinearGuard::new(e, |e| e.drop_with(alloc));
                    eprintln!(
                        "blaze-shell: term-store {} failed to load ({}); starting empty",
                        store_path.display(), &*error
                    );
                    TermRegistry::new_in(alloc)
                }
            },
            Ok(_) => TermRegistry::new_in(alloc),
            Err(e) => {
                if e.kind() != std::io::ErrorKind::NotFound {
                    eprintln!("blaze-shell: failed reading {}: {e}", store_path.display());
                }
                TermRegistry::new_in(alloc)
            }
        };
        let init_rev = registry.revision();
        let socket_path_str = socket_path.to_string_lossy().into_owned();
        let stop = Arc::new(AtomicBool::new(false));
        let server = Arc::new(Self {
            registry: Mutex::new(GlobalRegistry(registry)),
            revision: AtomicU64::new(init_rev),
            save_seq: Mutex::new(0),
            pid: std::process::id(),
            store_path,
            socket_path: socket_path.clone(),
            socket_path_str,
            stop: Arc::clone(&stop),
            stat_cache: Mutex::new(HashMap::new()),
        });

        // Only a successful bind grants ownership of the path for shutdown.
        let bound = socket_path.parent().map_or(Ok(()), |parent| fs::create_dir_all(parent))
            .and_then(|()| UnixListener::bind(&socket_path));
        match bound {
            Ok(listener) => {
                // Trust rule: restrict socket strictly to the owning user (`0600`).
                let srv = Arc::downgrade(&server);
                let started = fs::set_permissions(&socket_path, fs::Permissions::from_mode(0o600))
                    .and_then(|()| listener.set_nonblocking(true))
                    .and_then(|()| {
                        before_spawn(&socket_path);
                        thread::Builder::new()
                            .name("blaze-term-api-server".to_owned())
                            .spawn(move || accept_loop(listener, srv, stop))
                    });
                if let Err(e) = started {
                    eprintln!("blaze-shell: failed to start listener {}: {e}", socket_path.display());
                    server.shutdown();
                }
            }
            Err(e) => {
                server.stop.store(true, Ordering::Release);
                eprintln!(
                    "blaze-shell: failed to bind terminal API socket {}: {e}",
                    socket_path.display()
                );
            }
        }
        server
    }

    pub fn pid(&self) -> u32 {
        self.pid
    }

    pub fn socket_path(&self) -> &Path {
        &self.socket_path
    }

    pub fn store_path(&self) -> &Path {
        &self.store_path
    }

    #[inline]
    pub fn revision(&self) -> u64 {
        self.revision.load(Ordering::Relaxed)
    }

    fn server_meta(&self) -> ServerMeta<'_> {
        ServerMeta { pid: self.pid, socket_path: &self.socket_path_str }
    }

    // Serialize writers from mutation through rename. Readers only need the inner registry
    // lock and can observe the new revision while its snapshot is being written.
    fn update_registry<T>(
        &self,
        apply: impl FnOnce(&mut TermRegistry<'static>) -> Result<(T, bool), String>,
    ) -> Result<T, UpdateFailure<T>> {
        let mut seq = self.save_seq.lock()
            .map_err(|error| UpdateFailure::Rejected(format!("store lock: {error}")))?;
        let (value, bytes) = {
            let mut guard = self.registry.lock()
                .map_err(|error| UpdateFailure::Rejected(format!("registry lock: {error}")))?;
            let reg = &mut guard.0;
            let (value, mutated) = apply(reg).map_err(UpdateFailure::Rejected)?;
            let bytes = mutated.then(|| {
                self.revision.store(reg.revision(), Ordering::Release);
                let alloc = reg.allocator();
                LinearGuard::new(reg.encode_snapshot(alloc), move |s| s.drop_with(alloc))
            });
            (value, bytes)
        };
        if let Some(bytes) = bytes {
            *seq = (*seq).wrapping_add(1);
            if let Err(e) = self.persist_atomic(bytes.as_str().as_bytes(), *seq) {
                let reason = format!(
                    "change applied in memory but not saved to {}: {e}", self.store_path.display()
                );
                return Err(UpdateFailure::Unsaved(value, reason));
            }
        }
        Ok(value)
    }

    /// Execute one JSON-RPC request against the live registry, persisting atomically on mutation.
    pub fn handle_json(&self, raw: &[u8]) -> String {
        self.update_registry(|reg| {
            let alloc = reg.allocator();
            let (resp, mutated) = reg.apply_json(raw, self.server_meta(), alloc);
            let reply = resp.as_str().to_owned();
            resp.drop_with(alloc);
            Ok((reply, mutated))
        })
        .unwrap_or_else(|failure| match failure {
            UpdateFailure::Rejected(reason) => {
                eprintln!("blaze-shell: {reason}");
                r#"{"ok":false,"code":"internal","error":"registry unavailable"}"#.to_owned()
            }
            UpdateFailure::Unsaved(_, reason) => {
                eprintln!("blaze-shell: {reason}");
                UNSAVED_JSON.to_owned()
            }
        })
    }

    /// Handle an in-band `OSC 7770;<payload>` sequence emitted by a running PTY program.
    /// Returns `(mutated, optional_osc_reply_bytes)`.
    pub fn handle_osc_7770(&self, payload: &[u8]) -> (bool, Option<String>) {
        self.update_registry(|reg| {
            let alloc = reg.allocator();
            let outcome = reg.apply_osc_7770(payload, self.server_meta(), alloc);
            let mutated = outcome.mutated;
            let reply = outcome.reply_osc.as_ref().map(|s| s.as_str().to_owned());
            outcome.drop_with(alloc);
            Ok(((mutated, reply), mutated))
        })
        .unwrap_or_else(|failure| match failure {
            UpdateFailure::Rejected(reason) => {
                eprintln!("blaze-shell: {reason}");
                (false, None)
            }
            UpdateFailure::Unsaved((mutated, reply), reason) => {
                eprintln!("blaze-shell: {reason}");
                (mutated, reply.map(|_| format!("\x1b]7770;{UNSAVED_JSON}\x1b\\")))
            }
        })
    }

    fn persist_atomic(&self, bytes: &[u8], seq: u64) -> std::io::Result<()> {
        if let Some(parent) = self.store_path.parent() {
            fs::create_dir_all(parent)?;
        }
        let tmp = self.store_path.with_extension(format!("json.tmp.{}.{seq}", self.pid));
        let mut file = fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(&tmp)?;
        let result = file.set_permissions(fs::Permissions::from_mode(0o600))
            .and_then(|()| file.write_all(bytes))
            .and_then(|()| file.sync_all())
            .and_then(|()| fs::rename(&tmp, &self.store_path));
        if result.is_err() {
            if let Err(e) = fs::remove_file(&tmp) {
                eprintln!("blaze-shell: failed removing {}: {e}", tmp.display());
            }
        }
        result
    }

    pub fn symbol_by_name(&self, name: &str) -> Option<SymbolSnapshot> {
        let guard = self.registry.lock().ok()?;
        guard.0.symbol_by_name(name).map(SymbolSnapshot::from_record)
    }

    pub fn symbol_by_codepoint(&self, cp: u32) -> Option<SymbolSnapshot> {
        let guard = self.registry.lock().ok()?;
        guard.0.symbol_by_codepoint(cp).map(SymbolSnapshot::from_record)
    }

    pub fn list_symbols(&self) -> Vec<SymbolSnapshot> {
        let Ok(guard) = self.registry.lock() else { return Vec::new() };
        guard.0.symbols().iter().map(SymbolSnapshot::from_record).collect()
    }

    pub fn list_entities(&self, kind_filter: Option<EntityKind>) -> Vec<EntitySnapshot> {
        let Ok(guard) = self.registry.lock() else { return Vec::new() };
        guard
            .0
            .entities()
            .iter()
            .filter(|e| kind_filter.map_or(true, |k| e.id.kind == k))
            .map(EntitySnapshot::from_meta)
            .collect()
    }

    pub fn lookup_entity(&self, kind: EntityKind, id: &str) -> Option<EntitySnapshot> {
        let guard = self.registry.lock().ok()?;
        guard.0.entity(kind, id).map(EntitySnapshot::from_meta)
    }

    pub fn lookup_file_entity(&self, dev: u64, ino: u64) -> Option<EntitySnapshot> {
        let guard = self.registry.lock().ok()?;
        guard.0.entity_file(dev, ino).map(EntitySnapshot::from_meta)
    }

    pub fn lookup_host_entity(&self, host: &str) -> Option<EntitySnapshot> {
        let guard = self.registry.lock().ok()?;
        let reg = &guard.0;
        if let Some(hit) = reg.entity(EntityKind::Host, host) {
            return Some(EntitySnapshot::from_meta(hit));
        }
        reg.entities()
            .iter()
            .find(|e| e.id.kind == EntityKind::Host && e.id.id.as_str().eq_ignore_ascii_case(host))
            .map(EntitySnapshot::from_meta)
    }

    fn cached_stat(&self, path: &Path) -> Option<(u64, u64)> {
        let now = Instant::now();
        if let Ok(cache) = self.stat_cache.lock() {
            if let Some(entry) = cache.get(path) {
                if now.duration_since(entry.checked_at) < Duration::from_millis(1200) {
                    return entry.dev_ino;
                }
            }
        }
        let dev_ino = stat_file_dev_ino(path);
        if let Ok(mut cache) = self.stat_cache.lock() {
            if cache.len() >= 1024 {
                cache.clear();
            }
            cache.insert(path.to_path_buf(), CachedPathStat { dev_ino, checked_at: now });
        }
        dev_ino
    }

    /// Look up an exact file/folder entity binding by POSIX `(dev, ino)`.
    pub fn lookup_path_entity(&self, path: &Path) -> Option<EntitySnapshot> {
        // Fast path: if there are zero entities registered, skip stat completely.
        {
            let guard = self.registry.lock().ok()?;
            if guard.0.entities().is_empty() {
                return None;
            }
        }
        let (dev, ino) = self.cached_stat(path)?;
        self.lookup_file_entity(dev, ino)
    }

    /// Look up a directory entity binding by `(dev, ino)`, walking up ancestors (closest wins).
    pub fn lookup_dir_entity_with_ancestors(&self, cwd: &Path) -> Option<EntitySnapshot> {
        {
            let guard = self.registry.lock().ok()?;
            if guard.0.entities().is_empty() {
                return None;
            }
        }
        let mut cur: Option<&Path> = Some(cwd);
        let mut depth = 0usize;
        while let Some(dir) = cur {
            if depth >= 32 {
                break;
            }
            depth += 1;
            if let Some(hit) = self.cached_stat(dir)
                .and_then(|(dev, ino)| self.lookup_file_entity(dev, ino))
            {
                return Some(hit);
            }
            cur = dir.parent();
        }
        None
    }

    /// Register a symbol directly from Rust (used by built-in `term` command & tests).
    pub fn register_symbol(
        &self,
        name: &str,
        requested_cp: Option<u32>,
        width_cells: u8,
        #[blaze::consumes] source: SymbolSource,
    ) -> Result<SymbolSnapshot, String> using alloc: Alloc<'_> {
        // The lock can fail before update_registry invokes its callback.
        let source = LinearGuard::new(source, |s| s.drop_with(alloc));
        self.update_registry(|reg| {
            match reg.register_symbol(name, requested_cp, width_cells, LinearGuard::dismiss(source)) {
                Ok(rec) => Ok((SymbolSnapshot::from_record(rec), true)),
                Err(e) => {
                    let reason = e.to_string();
                    e.drop_with(alloc);
                    Err(reason)
                }
            }
        })
        .map_err(UpdateFailure::message)
    }

    pub fn unregister_symbol(&self, name: &str) -> Result<bool, String> {
        self.update_registry(|reg| {
            let removed = reg.unregister_symbol(name);
            Ok((removed, removed))
        })
        .map_err(UpdateFailure::message)
    }

    pub fn bind_entity(
        &self,
        #[blaze::consumes] meta: EntityMeta,
    ) -> Result<EntitySnapshot, String> using alloc: Alloc<'_> {
        let meta = LinearGuard::new(meta, |m| m.drop_with(alloc));
        self.update_registry(|reg| {
            match reg.bind_entity(LinearGuard::dismiss(meta)) {
                Ok(bound) => Ok((EntitySnapshot::from_meta(bound), true)),
                Err(e) => {
                    let reason = e.to_string();
                    e.drop_with(alloc);
                    Err(reason)
                }
            }
        })
        .map_err(UpdateFailure::message)
    }

    pub fn unbind_entity(&self, kind: EntityKind, id: &str) -> Result<bool, String> {
        self.update_registry(|reg| {
            let removed = reg.unbind_entity(kind, id);
            Ok((removed, removed))
        })
        .map_err(UpdateFailure::message)
    }

    /// Stop the Unix socket accept loop and remove the socket file.
    pub fn shutdown(&self) {
        if !self.stop.swap(true, Ordering::SeqCst) {
            if let Err(e) = fs::remove_file(&self.socket_path) {
                if e.kind() != std::io::ErrorKind::NotFound {
                    eprintln!("blaze-shell: failed removing {}: {e}", self.socket_path.display());
                }
            }
        }
    }
}

impl Drop for TermServer {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn accept_loop(listener: UnixListener, server: Weak<TermServer>, stop: Arc<AtomicBool>) {
    // Only this loop creates leases. Each live reader can buffer a full message.
    const MAX_CLIENTS: usize = 16;
    let leases = Arc::new(());
    while !stop.load(Ordering::Relaxed) {
        if Arc::strong_count(&leases) > MAX_CLIENTS {
            thread::sleep(Duration::from_millis(12));
            continue;
        }
        match listener.accept() {
            Ok((stream, _addr)) => {
                let srv = Weak::clone(&server);
                let lease = Arc::clone(&leases);
                if let Err(e) = thread::Builder::new()
                    .name("blaze-term-api-conn".to_owned())
                    .spawn(move || {
                        let _lease = lease;
                        if let Err(error) = handle_client(stream, &srv) {
                            let _ = writeln!(std::io::stderr(), "blaze-shell: terminal client I/O: {error}");
                        }
                    })
                {
                    eprintln!("blaze-shell: failed to start terminal client: {e}");
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(12));
            }
            Err(_) => {
                if stop.load(Ordering::Relaxed) {
                    break;
                }
                thread::sleep(Duration::from_millis(25));
            }
        }
    }
}

fn handle_client(stream: UnixStream, server: &Weak<TermServer>) -> std::io::Result<()> {
    stream.set_nonblocking(false)?;
    stream.set_read_timeout(Some(Duration::from_secs(2)))?;
    stream.set_write_timeout(Some(Duration::from_secs(2)))?;
    let mut writer = &stream;
    let mut reader = BufReader::new(&stream);
    let mut line = Vec::new();
    // Cap requests per connection so a runaway client cannot hold a thread forever.
    for _ in 0..256 {
        line.clear();
        // Reserve both CRLF bytes. EOF without LF never commits a partial request.
        let mut frame = reader.by_ref().take(MESSAGE_READ_LIMIT + 2);
        frame.read_until(b'\n', &mut line)?;
        let body = line.strip_suffix(b"\r\n").or_else(|| line.strip_suffix(b"\n"));
        if body.unwrap_or(&line).len() > MAX_MESSAGE_BYTES {
            // Close instead of interpreting a suffix of this frame as another request.
            return writer.write_all(
                b"{\"ok\":false,\"code\":\"too_large\",\"error\":\"request exceeds 4 MiB limit\"}\n",
            );
        }
        let Some(body) = body else { break };
        if body.contains(&b'\r') {
            return writer.write_all(
                b"{\"ok\":false,\"code\":\"invalid_frame\",\"error\":\"embedded CR in request\"}\n",
            );
        }
        if body.is_empty() {
            continue;
        }
        let Some(live) = server.upgrade() else { break };
        if live.stop.load(Ordering::Acquire) {
            break;
        }
        let reply = live.handle_json(body);
        drop(live);
        writer.write_all(reply.as_bytes())?;
        writer.write_all(b"\n")?;
        writer.flush()?;
    }
    Ok(())
}

/// Client helper: send one JSON-RPC request over a `blaze-shell` Unix-domain socket and return
/// the JSON response line.
pub fn send_socket_request(sock_path: &Path, request_json: &str) -> Result<String, String> {
    if request_json.len() > MAX_MESSAGE_BYTES {
        return Err(format!("terminal request exceeds {MAX_MESSAGE_BYTES} bytes"));
    }
    let request_json = request_json.trim_matches([' ', '\t', '\r', '\n']);
    if request_json.is_empty() || request_json.contains(['\r', '\n', '\0']) {
        return Err("expected a single nonempty line of terminal request JSON".to_owned());
    }
    let mut stream = UnixStream::connect(sock_path)
        .map_err(|e| format!("failed to connect to {}: {e}", sock_path.display()))?;
    stream.set_read_timeout(Some(Duration::from_secs(3)))
        .and_then(|()| stream.set_write_timeout(Some(Duration::from_secs(3))))
        .map_err(|e| format!("failed configuring timeouts for {}: {e}", sock_path.display()))?;
    stream
        .write_all(request_json.as_bytes())
        .and_then(|()| stream.write_all(b"\n"))
        .and_then(|()| stream.flush())
        .map_err(|e| format!("failed writing request to {}: {e}", sock_path.display()))?;
    // Allow CRLF and one extra byte to distinguish overflow from EOF.
    let mut reader = BufReader::new(stream).take(MESSAGE_READ_LIMIT + 3);
    let mut resp = String::new();
    let n = reader
        .read_line(&mut resp)
        .map_err(|e| format!("failed reading response from {}: {e}", sock_path.display()))?;
    if n == 0 {
        return Err(format!("empty response from {}", sock_path.display()));
    }
    let Some(line) = resp.strip_suffix('\n') else {
        return Err(format!("unterminated or oversized response from {}", sock_path.display()));
    };
    let body = line.strip_suffix('\r').unwrap_or(line);
    if body.len() > MAX_MESSAGE_BYTES {
        return Err(format!("response from {} exceeds terminal message limit", sock_path.display()));
    }
    if body.is_empty() || body.chars().any(|ch| ch.is_control() && ch != '\t') {
        return Err(format!("invalid terminal response from {}", sock_path.display()));
    }
    Ok(body.to_owned())
}

// Validate the whole reply without building a second copy of a large symbol list.
fn response_status(body: &str) -> Result<bool, String> {
    use blaze_json::{Event, Limits, Reader};
    let limits = Limits { most_bytes: MAX_MESSAGE_BYTES, ..Limits::SHIPPED };
    let invalid = |error: blaze_json::Error| format!("invalid terminal reply: {error}");
    let alloc = Alloc::global();
    let mut reader = Reader::new_in(body.as_bytes(), limits, alloc).map_err(invalid)?;
    let mut status = None;
    while let Some(item) = reader.next().map_err(invalid)? {
        let Event::Key(key) = item.event else { continue };
        if reader.depth() == 1 && key.to_string_in(alloc).as_str() == "ok" {
            if status.is_some() {
                return Err("duplicate terminal reply status".to_owned());
            }
            let Some(Event::Bool(ok)) = reader.next().map_err(invalid)?.map(|item| item.event) else {
                return Err("expected boolean terminal reply status".to_owned());
            };
            status = Some(ok);
        }
    }
    status.ok_or_else(|| "missing terminal reply status".to_owned())
}

// ---------------------------------------------------------------------------
// Built-in `term` shell command & external `blaze-shell api` CLI
// ---------------------------------------------------------------------------

fn parse_codepoint_arg(s: &str) -> Result<u32, String> {
    let t = s.trim();
    if let Some(hex) = t.strip_prefix("U+").or_else(|| t.strip_prefix("u+")).or_else(|| t.strip_prefix("0x")).or_else(|| t.strip_prefix("0X")) {
        u32::from_str_radix(hex, 16).map_err(|error| format!("invalid hex codepoint `{s}`: {error}"))
    } else if let Ok(v) = t.parse::<u32>() {
        Ok(v)
    } else {
        let mut chars = t.chars();
        if let (Some(ch), None) = (chars.next(), chars.next()) {
            return Ok(u32::from(ch));
        }
        Err(format!("invalid codepoint `{s}` (use 0xE100, U+E100, decimal, or single char)"))
    }
}

fn resolve_cli_path(cwd: impl AsRef<Path>, raw: &str) -> PathBuf {
    let mut expanded = cwd.as_ref().join(raw);
    if let Ok(rest) = Path::new(raw).strip_prefix("~") {
        if let Ok(home) = std::env::var("HOME") {
            expanded = PathBuf::from(home).join(rest);
        }
    }
    fs::canonicalize(&expanded).unwrap_or(expanded)
}

fn str_val(s: &str) -> Value<'static> {
    Value::string(s, Alloc::global())
}

fn color_val(color: Option<[u8; 4]>) -> Value<'static> {
    let Some(rgba) = color else { return str_val("") };
    let alloc = Alloc::global();
    let hex = with alloc = alloc { format_hex_color(rgba) };
    let hex = LinearGuard::new(hex, |s| s.drop_with(alloc));
    str_val(hex.as_str())
}

fn make_record(fields: &[(&str, Value<'static>)]) -> Value<'static> {
    let alloc = Alloc::global();
    let mut rec = Record::new(alloc);
    for (k, v) in fields {
        rec.insert_str(k, v.clone());
    }
    Value::Record(rec)
}

/// Tokenize one native command. Only complete, literal words may reach the registry.
pub fn split_shell_tokens(input: &str) -> Result<Vec<String>, String> {
    tokenize_words(input, false)
}

/// Layout may inspect the first stage, but execution must consume the entire command.
pub(crate) fn split_first_stage(input: &str) -> Result<Vec<String>, String> {
    tokenize_words(input, true)
}

fn tokenize_words(input: &str, first_stage_only: bool) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    let mut started = false;
    for ch in input.chars() {
        if ch == '\0' {
            return Err("NUL in native command".to_owned());
        }
        if escaped {
            if in_double {
                cur.push(match ch {
                    '"' | '\\' | '(' | '\'' | '/' => ch,
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    _ => return Err("invalid double-quoted escape in native command".to_owned()),
                });
            } else if ch == '\n' {
                escaped = false;
                continue;
            } else {
                cur.push(ch);
            }
            escaped = false;
            started = true;
            continue;
        }
        if in_single {
            if ch == '\'' {
                in_single = false;
            } else {
                cur.push(ch);
            }
            continue;
        }
        if in_double {
            if ch == '"' {
                in_double = false;
            } else if ch == '\\' {
                escaped = true;
            } else {
                cur.push(ch);
            }
            continue;
        }
        match ch {
            '|' | ';' | '\r' | '\n' if first_stage_only => break,
            '|' | ';' | '&' | '<' | '>' | '\r' | '\n' => {
                return Err("quote literal operators or newlines in native command arguments".to_owned());
            }
            '\\' => escaped = true,
            '\'' => {
                in_single = true;
                started = true;
            }
            '"' => {
                in_double = true;
                started = true;
            }
            ' ' | '\t' => {
                if started {
                    out.push(core::mem::take(&mut cur));
                    started = false;
                }
            }
            c => {
                cur.push(c);
                started = true;
            }
        }
    }
    if escaped || in_double || in_single {
        return Err("unterminated quote or escape in native command".to_owned());
    }
    if started {
        out.push(cur);
    }
    Ok(out)
}

/// Execute the built-in `term ...` command directly against the live `TermServer`, returning a
/// structured `blaze-sh` [`Value`] (`Table` / `Record` / `String`).
pub fn exec_term_command(
    server: &TermServer,
    cwd: &str,
    args: &[String],
) -> Result<Value<'static>, String> {
    let (sub, tail) = match args.split_first() {
        Some((command, tail)) => (command.as_str(), tail),
        None => ("info", args),
    };
    match sub {
        "info" | "status" => {
            let syms = server.list_symbols();
            let ents = server.list_entities(None);
            Ok(make_record(&[
                ("protocol", Value::Int(i64::from(blaze_term_api::PROTOCOL_VERSION))),
                ("pid", Value::Int(i64::from(server.pid()))),
                ("socket", str_val(&server.socket_path_str)),
                ("store", str_val(&server.store_path.to_string_lossy())),
                ("revision", Value::Int(i64::try_from(server.revision()).unwrap_or(i64::MAX))),
                ("symbols", Value::Int(i64::try_from(syms.len()).unwrap_or(i64::MAX))),
                ("entities", Value::Int(i64::try_from(ents.len()).unwrap_or(i64::MAX))),
                ("pua_range", str_val("U+E100..=U+EFFF")),
                ("osc", str_val("OSC 7770")),
            ]))
        }
        "help" | "-h" | "--help" => Ok(str_val(
            "Blaze Terminal API (`$BLAZE_TERM_SOCK` + `OSC 7770`)\n\
             \n\
             term info\n\
             term symbol add <name> (--svg '<svg...>' | --svg-file <path> | --font <ttf/otf> --glyph <cp> | --font-name <name> --glyph <cp> | --png <path> | --text <str>) [--codepoint 0xE100] [--width 1|2] [--mono] [--color #rrggbb]\n\
             term symbol list\n\
             term symbol rm <name>\n\
             term bind <path> [--symbol <name>] [--name <label>] [--badge <tag>] [--color #rrggbb]\n\
             term bind --kind <file|host|repo|branch|process|custom> --id <id> [--symbol <name>] [--name <label>] [--badge <tag>] [--color #rrggbb]\n\
             term unbind <path> | term unbind --kind <kind> --id <id>\n\
             term list [file|host|repo|branch|process|custom]\n\
             term emit <symbol_name>",
        )),
        "symbol" | "sym" => with alloc = Alloc::global() {
            exec_symbol_subcommand(server, cwd, tail)
        },
        "bind" | "tag" => with alloc = Alloc::global() {
            exec_bind_subcommand(server, cwd, tail, true)
        },
        "unbind" | "untag" => with alloc = Alloc::global() {
            exec_bind_subcommand(server, cwd, tail, false)
        },
        "list" | "entities" => {
            let filter = match args.get(1).map(String::as_str) {
                Some(k) => Some(
                    EntityKind::from_str(k)
                        .ok_or_else(|| format!("unknown entity kind `{k}` (expected file|host|repo|branch|process|custom)"))?,
                ),
                None => None,
            };
            let ents = server.list_entities(filter);
            let alloc = Alloc::global();
            let mut tbl = Table::from_col_names(
                &["kind", "id", "symbol", "display_name", "badge", "color", "hint_path"],
                alloc,
            );
            for e in ents {
                tbl.push_row_values(&[
                    str_val(e.kind.as_str()),
                    str_val(&e.id),
                    str_val(e.symbol.as_deref().unwrap_or("")),
                    str_val(e.display_name.as_deref().unwrap_or("")),
                    str_val(e.badge.as_deref().unwrap_or("")),
                    color_val(e.color),
                    str_val(e.hint_path.as_deref().unwrap_or("")),
                ]);
            }
            Ok(Value::Table(tbl))
        }
        "emit" => {
            let name = args.get(1).ok_or_else(|| "usage: term emit <symbol_name>".to_owned())?;
            let sym = server
                .symbol_by_name(name)
                .ok_or_else(|| format!("unknown symbol `{name}`"))?;
            let ch = char::from_u32(sym.codepoint).unwrap_or('?');
            Ok(str_val(&format!("{ch}  ({} · U+{:04X})", sym.name, sym.codepoint)))
        }
        "raw" => {
            let json = args
                .get(1..)
                .filter(|s| !s.is_empty())
                .map(|s| s.join(" "))
                .ok_or_else(|| "usage: term raw '{\"op\":\"info\"}'".to_owned())?;
            let resp = server.handle_json(json.as_bytes());
            Ok(str_val(&resp))
        }
        other => Err(format!("unknown `term` subcommand `{other}` (run `term help`)")),
    }
}

fn exec_symbol_subcommand(
    server: &TermServer,
    cwd: &str,
    args: &[String],
) -> Result<Value<'static>, String> using alloc: Alloc<'_> {
    let sub = args.first().map(String::as_str).unwrap_or("list");
    match sub {
        "list" | "ls" => {
            let syms = server.list_symbols();
            let mut tbl = Table::from_col_names(
                &["preview", "name", "codepoint", "kind", "width", "rev"],
                Alloc::global(),
            );
            for s in syms {
                let ch = char::from_u32(s.codepoint).unwrap_or('?');
                let kind = match &s.source {
                    SymbolSourceSnapshot::Svg { monochrome: true, .. } => "svg (mono)",
                    SymbolSourceSnapshot::Svg { monochrome: false, .. } => "svg",
                    SymbolSourceSnapshot::FontGlyph { font_data: Some(_), .. } => "font_bytes",
                    SymbolSourceSnapshot::FontGlyph { .. } => "font_name",
                    SymbolSourceSnapshot::Png { .. } => "png",
                    SymbolSourceSnapshot::Text { .. } => "text",
                };
                tbl.push_row_values(&[
                    str_val(ch.encode_utf8(&mut [0; 4])),
                    str_val(&s.name),
                    str_val(&format!("U+{:04X}", s.codepoint)),
                    str_val(kind),
                    Value::Int(i64::from(s.width_cells)),
                    Value::Int(i64::try_from(s.revision).unwrap_or(i64::MAX)),
                ]);
            }
            Ok(Value::Table(tbl))
        }
        "rm" | "remove" | "delete" => {
            let [_, name] = args else {
                return Err("usage: term symbol rm <name>".to_owned());
            };
            let removed = server.unregister_symbol(name)?;
            Ok(make_record(&[("name", str_val(name)), ("removed", Value::Bool(removed))]))
        }
        "add" | "register" | "set" => {
            let name = args
                .get(1)
                .ok_or_else(|| "usage: term symbol add <name> (--svg ... | --svg-file ... | --font ... --glyph ... | --font-name ... --glyph ... | --png ... | --text ...)".to_owned())?;
            let mut svg_markup: Option<String> = None;
            let mut font_file: Option<String> = None;
            let mut font_name: Option<String> = None;
            let mut glyph_cp: Option<u32> = None;
            let mut png_file: Option<String> = None;
            let mut text: Option<String> = None;
            let mut requested_cp: Option<u32> = None;
            let mut width_cells: u8 = 1;
            let mut monochrome = false;
            let mut tint: Option<[u8; 4]> = None;

            let mut i = 2usize;
            while let Some(flag) = args.get(i) {
                match flag.as_str() {
                    "--svg" => {
                        i += 1;
                        svg_markup = Some(args.get(i).ok_or("--svg requires SVG markup")?.clone());
                    }
                    "--svg-file" => {
                        i += 1;
                        let raw = args.get(i).ok_or("--svg-file requires a path")?;
                        let p = resolve_cli_path(cwd, raw);
                        svg_markup = Some(
                            read_text_limited(&p, MESSAGE_READ_LIMIT)
                                .map_err(|e| format!("failed reading {}: {e}", p.display()))?,
                        );
                    }
                    "--font" | "--font-file" => {
                        i += 1;
                        font_file = Some(args.get(i).ok_or("--font requires a font path")?.clone());
                    }
                    "--font-name" => {
                        i += 1;
                        font_name = Some(args.get(i).ok_or("--font-name requires a name")?.clone());
                    }
                    "--glyph" | "--glyph-codepoint" => {
                        i += 1;
                        let raw = args.get(i).ok_or("--glyph requires a codepoint or char")?;
                        glyph_cp = Some(parse_codepoint_arg(raw)?);
                    }
                    "--png" | "--png-file" => {
                        i += 1;
                        png_file = Some(args.get(i).ok_or("--png requires a path")?.clone());
                    }
                    "--text" | "--emoji" => {
                        i += 1;
                        text = Some(args.get(i).ok_or("--text requires a string")?.clone());
                    }
                    "--codepoint" | "--cp" => {
                        i += 1;
                        let raw = args.get(i).ok_or("--codepoint requires U+E100..U+EFFF")?;
                        requested_cp = Some(parse_codepoint_arg(raw)?);
                    }
                    "--width" => {
                        i += 1;
                        let raw = args.get(i).ok_or("--width requires 1 or 2")?;
                        width_cells = raw.parse::<u8>().map_err(|error| format!("invalid --width `{raw}`: {error}"))?;
                    }
                    "--mono" | "--monochrome" => {
                        monochrome = true;
                    }
                    "--color" | "--tint" => {
                        i += 1;
                        let raw = args.get(i).ok_or("--color requires #rrggbb")?;
                        tint = Some(
                            parse_hex_color(raw)
                                .ok_or_else(|| format!("invalid hex color `{raw}`"))?,
                        );
                    }
                    other => return Err(format!("unknown flag `{other}` for `term symbol add`")),
                }
                i += 1;
            }

            let source = if let Some(markup) = svg_markup {
                SymbolSource::Svg {
                    markup: CapString::from_str(&markup),
                    monochrome,
                }
            } else if font_file.is_some() || font_name.is_some() {
                let cp = glyph_cp
                    .ok_or("`--font` / `--font-name` requires `--glyph <codepoint|char>`")?;
                let font_data_b64 = if let Some(ff) = font_file {
                    let p = resolve_cli_path(cwd, &ff);
                    let bytes = read_limited(&p, MESSAGE_READ_LIMIT)
                        .map_err(|e| format!("failed reading {}: {e}", p.display()))?;
                    Some(CapString::from_str(&encode_b64(&bytes)?))
                } else {
                    None
                };
                SymbolSource::FontGlyph {
                    font_name: font_name.map(|n| CapString::from_str(&n)),
                    font_data_b64,
                    codepoint: cp,
                    tint,
                }
            } else if let Some(pf) = png_file {
                let p = resolve_cli_path(cwd, &pf);
                let bytes = read_limited(&p, MESSAGE_READ_LIMIT)
                    .map_err(|e| format!("failed reading {}: {e}", p.display()))?;
                SymbolSource::Png {
                    data_b64: CapString::from_str(&encode_b64(&bytes)?),
                }
            } else if let Some(t) = text {
                SymbolSource::Text { text: CapString::from_str(&t) }
            } else {
                return Err(
                    "specify one of --svg, --svg-file, --font, --font-name, --png, or --text"
                        .to_owned(),
                );
            };

            let snap = server.register_symbol(name, requested_cp, width_cells, source)?;
            let ch = char::from_u32(snap.codepoint).unwrap_or('?');
            Ok(make_record(&[
                ("name", str_val(&snap.name)),
                ("codepoint", str_val(&format!("U+{:04X}", snap.codepoint))),
                ("preview", str_val(ch.encode_utf8(&mut [0; 4]))),
                ("width", Value::Int(i64::from(snap.width_cells))),
                ("revision", Value::Int(i64::try_from(snap.revision).unwrap_or(i64::MAX))),
            ]))
        }
        other => Err(format!("unknown `term symbol` subcommand `{other}` (use add|list|rm)")),
    }
}

fn exec_bind_subcommand(
    server: &TermServer,
    cwd: &str,
    args: &[String],
    bind: bool,
) -> Result<Value<'static>, String> using alloc: Alloc<'_> {
    if args.is_empty() {
        if !bind {
            return Err("usage: term unbind <path> | term unbind --kind <kind> --id <id>".to_owned());
        }
        return Err(
            "usage: term bind <path> [--symbol <name>] [--name <label>] [--badge <tag>] [--color #rrggbb]"
                .to_owned(),
        );
    }
    let mut kind: Option<EntityKind> = None;
    let mut explicit_id: Option<String> = None;
    let mut path_arg: Option<String> = None;
    let mut symbol: Option<String> = None;
    let mut display_name: Option<String> = None;
    let mut badge: Option<String> = None;
    let mut color: Option<[u8; 4]> = None;
    let mut hint_path: Option<String> = None;

    let mut i = 0usize;
    while let Some(flag) = args.get(i) {
        match flag.as_str() {
            "--kind" => {
                if kind.is_some() {
                    return Err("provide --kind only once".to_owned());
                }
                i += 1;
                let raw = args.get(i).ok_or("--kind requires a kind")?;
                kind = Some(
                    EntityKind::from_str(raw)
                        .ok_or_else(|| format!("unknown entity kind `{raw}`"))?,
                );
            }
            "--id" => {
                if explicit_id.is_some() {
                    return Err("provide --id only once".to_owned());
                }
                i += 1;
                let id = args.get(i).filter(|s| !s.is_empty()).ok_or("--id requires a value")?;
                explicit_id = Some(id.clone());
            }
            "--symbol" | "--sym" | "-s" if bind => {
                i += 1;
                symbol = Some(args.get(i).ok_or("--symbol requires a symbol name or emoji")?.clone());
            }
            "--name" | "--label" | "-n" if bind => {
                i += 1;
                display_name = Some(args.get(i).ok_or("--name requires a display label")?.clone());
            }
            "--badge" | "-b" if bind => {
                i += 1;
                badge = Some(args.get(i).ok_or("--badge requires text")?.clone());
            }
            "--color" | "-c" if bind => {
                i += 1;
                let raw = args.get(i).ok_or("--color requires #rrggbb")?;
                color = Some(
                    parse_hex_color(raw).ok_or_else(|| format!("invalid hex color `{raw}`"))?,
                );
            }
            "--hint" if bind => {
                i += 1;
                hint_path = Some(args.get(i).ok_or("--hint requires a path")?.clone());
            }
            arg if !arg.starts_with("--") && path_arg.is_none() => {
                path_arg = Some(arg.to_owned());
            }
            other => {
                let command = if bind { "bind" } else { "unbind" };
                return Err(format!("unknown argument `{other}` for `term {command}`"));
            }
        }
        i += 1;
    }

    if path_arg.is_some() && (kind.is_some() || explicit_id.is_some()) {
        return Err("provide a path or --kind and --id, not both".to_owned());
    }
    let entity_id = if let (Some(k), Some(id)) = (kind, explicit_id) {
        EntityId::new(k, &id)
    } else if let Some(raw_p) = path_arg.filter(|p| !p.is_empty()) {
        let p = resolve_cli_path(cwd, &raw_p);
        let (dev, ino) = stat_file_dev_ino(&p)
            .ok_or_else(|| format!("cannot stat `{}` to read (dev, ino)", p.display()))?;
        if bind && hint_path.is_none() {
            hint_path = Some(p.to_string_lossy().into_owned());
        }
        EntityId::file(dev, ino)
    } else {
        return Err("provide a filesystem <path> or both --kind and --id".to_owned());
    };

    if !bind {
        let entity_id = LinearGuard::new(entity_id, |id| id.drop_with(alloc));
        let id = entity_id.id.as_str();
        let removed = server.unbind_entity(entity_id.kind, id)?;
        return Ok(make_record(&[
            ("kind", str_val(entity_id.kind.as_str())),
            ("id", str_val(id)),
            ("removed", Value::Bool(removed)),
        ]));
    }

    let mut meta = LinearGuard::new(EntityMeta::new(entity_id), |m| m.drop_with(alloc));
    replace_linear(&mut meta.symbol, symbol.as_deref().map(|s| CapString::from_str(s))).drop_with(alloc);
    replace_linear(&mut meta.display_name, display_name.as_deref().map(|s| CapString::from_str(s))).drop_with(alloc);
    replace_linear(&mut meta.badge, badge.as_deref().map(|s| CapString::from_str(s))).drop_with(alloc);
    meta.color = color;
    replace_linear(&mut meta.hint_path, hint_path.as_deref().map(|s| CapString::from_str(s))).drop_with(alloc);

    let bound = server.bind_entity(LinearGuard::dismiss(meta))?;
    Ok(make_record(&[
        ("kind", str_val(bound.kind.as_str())),
        ("id", str_val(&bound.id)),
        ("symbol", str_val(bound.symbol.as_deref().unwrap_or(""))),
        ("display_name", str_val(bound.display_name.as_deref().unwrap_or(""))),
        ("badge", str_val(bound.badge.as_deref().unwrap_or(""))),
        ("color", color_val(bound.color)),
        ("hint_path", str_val(bound.hint_path.as_deref().unwrap_or(""))),
        ("revision", Value::Int(i64::try_from(bound.revision).unwrap_or(i64::MAX))),
    ]))
}

/// External CLI client entry point: `blaze-shell api [--sock <path>] <json | ping | info | ...>`.
/// Connects to the running `blaze-shell` Unix-domain socket server (`$BLAZE_TERM_SOCK`) and prints
/// the JSON response to stdout.
pub fn run_cli_api(args: &[String]) -> i32 {
    // A path or label after the subcommand may itself be named "--sock".
    let (sock_path, rest) = match args {
        [flag, path, rest @ ..] if flag == "--sock" => (Some(PathBuf::from(path)), rest),
        [flag] if flag == "--sock" => {
            eprintln!("blaze-shell api: --sock requires a socket path");
            return 2;
        }
        rest => (None, rest),
    };
    let sock = sock_path.or_else(|| {
        std::env::var(ENV_TERM_SOCK).ok().filter(|s| !s.is_empty()).map(PathBuf::from)
    });
    let Some(sock) = sock else {
        eprintln!(
            "blaze-shell api: {ENV_TERM_SOCK} is not set (pass --sock <path> or run inside blaze-shell)"
        );
        return 1;
    };

    let payload = match rest.first().map(String::as_str) {
        None | Some("info") => "{\"op\":\"info\"}".to_owned(),
        Some("ping") => "{\"op\":\"ping\"}".to_owned(),
        Some("symbols") => "{\"op\":\"symbol.list\"}".to_owned(),
        Some("entities") => "{\"op\":\"entity.list\"}".to_owned(),
        Some(s) if s.trim_start().starts_with('{') => rest.join(" "),
        Some("bind") => {
            let Some(path) = rest.get(1).filter(|path| !path.is_empty() && rest.len() <= 4) else {
                eprintln!("usage: blaze-shell api bind <path> [symbol] [display_name]");
                return 2;
            };
            // Ergonomic external client shorthand: `blaze-shell api bind <path> <symbol> [display_name]`
            let cwd = match std::env::current_dir() {
                Ok(path) => path,
                Err(e) => {
                    eprintln!("blaze-shell api: cannot resolve current directory: {e}");
                    return 1;
                }
            };
            let p = resolve_cli_path(cwd, path);
            let Some((dev, ino)) = stat_file_dev_ino(&p) else {
                eprintln!("blaze-shell api: cannot stat {}", p.display());
                return 1;
            };
            let sym = rest.get(2).map(String::as_str).unwrap_or("");
            let name = rest.get(3).map(String::as_str);
            let mut obj = format!(
                "{{\"op\":\"entity.bind\",\"kind\":\"file\",\"dev\":{dev},\"ino\":{ino},\"hint_path\":{}",
                json_quote(&p.to_string_lossy())
            );
            if !sym.is_empty() {
                obj.push_str(&format!(",\"symbol\":{}", json_quote(sym)));
            }
            if let Some(n) = name {
                obj.push_str(&format!(",\"display_name\":{}", json_quote(n)));
            }
            obj.push('}');
            obj
        }
        Some(other) => {
            eprintln!(
                "blaze-shell api: unknown command `{other}` (pass JSON `{{\"op\":...}}`, `info`, `ping`, `symbols`, `entities`, or `bind <path> <symbol> [name]`)"
            );
            return 2;
        }
    };

    match send_socket_request(&sock, &payload).and_then(|resp| {
        let ok = response_status(&resp)?;
        Ok((resp, ok))
    }) {
        Ok((resp, ok)) => {
            println!("{resp}");
            if ok { 0 } else { 1 }
        }
        Err(e) => {
            eprintln!("blaze-shell api: {e}");
            1
        }
    }
}

pub(crate) fn json_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len().min(MAX_MESSAGE_BYTES) + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if u32::from(c) < 0x20 => out.push_str(&format!("\\u{:04x}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::{
        Arc, Path, PathBuf, PermissionsExt, TermServer, UNSAVED_JSON, exec_term_command, fs,
        response_status, send_socket_request, split_first_stage, split_shell_tokens, thread,
    };
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn terminal_reply_requires_one_top_level_boolean_status() {
        assert_eq!(response_status(UNSAVED_JSON), Ok(false));
        assert_eq!(response_status(r#"{"nested":{"ok":false},"ok":true}"#), Ok(true));
        for bad in [
            r#"{"nested":{"ok":true}}"#,
            r#"{"ok":true,"\u006fk":false}"#,
            r#"{"ok":"true"}"#,
            r#"{"ok":true"#,
            r#"{"ok":true}{}"#,
        ] {
            assert!(response_status(bad).is_err());
        }
    }

    #[test]
    fn native_words_require_complete_quoting() {
        let Ok(words) = split_shell_tokens(r#"term '' 'x | y' "a\"b\\c" a\ b"#) else {
            panic!("parse shell tokens");
        };
        assert_eq!(words, ["term", "", "x | y", "a\"b\\c", "a b"]);
        let Ok(stage) = split_first_stage("ls 'x|y' | head") else { panic!("parse first stage") };
        assert_eq!(stage, ["ls", "x|y"]);
        let Ok(words) = split_shell_tokens("term\tbind a\u{a0}b\u{3000}雪") else {
            panic!("parse shell tokens");
        };
        assert_eq!(words, ["term", "bind", "a\u{a0}b\u{3000}雪"]);
        for bad in ["term 'x", "term \"x", "term x\\", "term x\0", "term x > f", "term x\ny"] {
            assert!(split_shell_tokens(bad).is_err());
        }
    }

    fn temp_root(tag: &str) -> PathBuf {
        let Ok(elapsed) = SystemTime::now().duration_since(UNIX_EPOCH) else {
            panic!("clock before Unix epoch");
        };
        let nanos = elapsed.as_nanos();
        // Keep Unix socket names below Darwin's sun_path limit even with a long TMPDIR.
        let dir = Path::new("/tmp").join(format!("blaze-term-srv-{tag}-{}-{nanos}", std::process::id()));
        if let Err(error) = fs::create_dir_all(&dir) {
            panic!("create test directory: {error}");
        }
        dir
    }

    #[test]
    fn dropping_a_server_releases_its_socket_exactly_once() {
        let dir = temp_root("drop");
        let socket = dir.join("term.sock");
        let old = TermServer::start(dir.join("old.json"), socket.clone());
        assert!(socket.exists());
        let duplicate = TermServer::start(dir.join("duplicate.json"), socket.clone());
        drop(duplicate);
        assert!(socket.exists());
        old.shutdown();
        let current = TermServer::start(dir.join("new.json"), socket.clone());
        drop(old);
        assert!(socket.exists());
        drop(current);
        assert!(!socket.exists());
        if let Err(error) = fs::remove_dir_all(dir) {
            panic!("remove test directory: {error}");
        }
    }

    #[test]
    fn failed_publication_reports_the_live_mutation() {
        let dir = temp_root("save");
        let store = dir.join("store");
        // Renaming a file onto a directory must fail.
        if let Err(error) = fs::create_dir(&store) {
            panic!("create blocking directory: {error}");
        }
        let srv = TermServer::start(store, dir.join("term.sock"));
        let response = srv.handle_json(
            br#"{"op":"symbol.register","name":"one","kind":"text","text":"1"}"#,
        );
        assert_eq!(response, UNSAVED_JSON);
        assert!(srv.symbol_by_name("one").is_some());
        let (changed, reply) = srv.handle_osc_7770(
            br#"{"op":"symbol.register","name":"two","kind":"text","text":"2","reply":true}"#,
        );
        assert!(changed);
        assert_eq!(reply, Some(format!("\x1b]7770;{UNSAVED_JSON}\x1b\\")));
        let Err(error) = srv.unregister_symbol("one") else {
            panic!("unregister unexpectedly persisted");
        };
        assert!(error.contains("not saved"));
        drop(srv);
        if let Err(error) = fs::remove_dir_all(dir) {
            panic!("remove test directory: {error}");
        }
    }

    #[test]
    fn concurrent_writers_publish_the_complete_registry() {
        let dir = temp_root("writers");
        let store = dir.join("registry.json");
        let srv = TermServer::start(store.clone(), dir.join("term.sock"));
        let gate = Arc::new(std::sync::Barrier::new(2));
        let mut writers = Vec::new();
        for name in ["one", "two"] {
            let server = Arc::clone(&srv);
            let start = Arc::clone(&gate);
            writers.push(thread::spawn(move || {
                let request = format!(
                    r#"{{"op":"symbol.register","name":"{name}","kind":"text","text":"X"}}"#
                );
                start.wait();
                assert!(server.handle_json(request.as_bytes()).contains("\"ok\":true"));
            }));
        }
        for writer in writers {
            if let Err(payload) = writer.join() {
                std::panic::resume_unwind(payload);
            }
        }
        drop(srv);
        let restored = TermServer::start(store, dir.join("term.sock"));
        assert!(restored.symbol_by_name("one").is_some());
        assert!(restored.symbol_by_name("two").is_some());
        drop(restored);
        if let Err(error) = fs::remove_dir_all(dir) {
            panic!("remove test directory: {error}");
        }
    }

    #[test]
    fn unix_socket_server_persists_symbols_and_inode_survives_rename() {
        let dir = temp_root("e2e");
        let store_path = dir.join("store").join("registry.json");
        let sock_path = dir.join("term.sock");
        let folder_a = dir.join("project-alpha");
        let folder_b = dir.join("project-beta-renamed");
        if let Err(error) = fs::create_dir_all(&folder_a) {
            panic!("create project directory: {error}");
        }

        let srv = TermServer::start(store_path.clone(), sock_path.clone());

        // 1. Socket permissions must be strictly owner-only (0600).
        let Ok(metadata) = fs::metadata(&sock_path) else { panic!("read socket metadata") };
        let mode = metadata.permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "socket must be owner-only 0600");

        // 2. Register a custom SVG symbol over the live Unix domain socket.
        let reg_req = r#"{"op":"symbol.register","name":"rocket","kind":"svg","svg":"<svg viewBox='0 0 16 16'><circle cx='8' cy='8' r='6' fill='#ff6b35'/></svg>"}"#;
        let Ok(reg_resp) = send_socket_request(&sock_path, reg_req) else {
            panic!("register symbol over socket");
        };
        assert!(reg_resp.contains("\"ok\":true"), "register response: {reg_resp}");
        assert!(reg_resp.contains("\"name\":\"rocket\""), "register response: {reg_resp}");

        // 3. Bind the folder by its POSIX (dev, ino) via built-in `term bind`.
        let bind_args: Vec<String> = vec![
            "bind".into(),
            folder_a.to_string_lossy().into_owned(),
            "--symbol".into(),
            "rocket".into(),
            "--name".into(),
            "Alpha Launchpad".into(),
            "--color".into(),
            "#ff6b35".into(),
        ];
        if let Err(error) = exec_term_command(&srv, &dir.to_string_lossy(), &bind_args) {
            panic!("bind project symbol: {error}");
        }

        // 4. Rename the folder on disk! Its (dev, ino) stays identical so lookup MUST follow it!
        if let Err(error) = fs::rename(&folder_a, &folder_b) {
            panic!("rename project: {error}");
        }
        let nested = folder_b.join("sub").join("deep");
        if let Err(error) = fs::create_dir_all(&nested) {
            panic!("create nested directory: {error}");
        }

        let Some(direct) = srv.lookup_path_entity(&folder_b) else {
            panic!("entity must survive mv/rename");
        };
        assert_eq!(direct.symbol.as_deref(), Some("rocket"));
        assert_eq!(direct.display_name.as_deref(), Some("Alpha Launchpad"));

        let Some(inherited) = srv
            .lookup_dir_entity_with_ancestors(&nested) else {
            panic!("nested subdir must inherit renamed ancestor's inode binding");
        };
        assert_eq!(inherited.symbol.as_deref(), Some("rocket"));

        // 5. Register a second symbol via in-band OSC 7770 with reply=true.
        let (mutated, reply) = srv.handle_osc_7770(
            r#"{"op":"symbol.register","name":"spark","kind":"text","text":"⚡","reply":true}"#
                .as_bytes(),
        );
        assert!(mutated);
        let Some(reply) = reply else {
            panic!("reply=true must emit OSC 7770 reply");
        };
        assert!(reply.starts_with("\x1b]7770;"));
        assert!(reply.ends_with("\x1b\\"));

        // 6. Restart a fresh TermServer from the persisted store file and verify everything survived!
        srv.shutdown();
        drop(srv);
        let sock_path2 = dir.join("term2.sock");
        let srv2 = TermServer::start(store_path, sock_path2);
        assert!(srv2.symbol_by_name("rocket").is_some());
        assert!(srv2.symbol_by_name("spark").is_some());
        let Some(after_restart) = srv2
            .lookup_path_entity(&folder_b) else {
            panic!("inode binding must survive restart");
        };
        assert_eq!(after_restart.symbol.as_deref(), Some("rocket"));
        assert_eq!(after_restart.display_name.as_deref(), Some("Alpha Launchpad"));

        srv2.shutdown();
        if let Err(error) = fs::remove_dir_all(&dir) {
            panic!("remove terminal test directory: {error}");
        }
    }
}
