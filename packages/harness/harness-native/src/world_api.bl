//! The app's world, served to agents: a Unix socket (`$HARNESS_HOME/app.sock`, the person's own) where a kernel's
//! `world.*` (mcp/src/world.ts) queries and edits the flecs world the app is drawn from: entities and their components
//! as flecs serializes them, the scene's tokens (`export mut` variables: the theme), and flecs script. One schema
//! ([`SCHEMA`]), deterministic CBOR in harness's frames: a request is `{schema, call}`, its answer `{ok: value}` or
//! `{error}`, naming what was refused and why.
//!
//! The socket's threads own no world: each request goes to the main thread ([`Pending`], drained each frame by
//! `App::step_world`), which answers it between frames; a request it does not answer within [`ANSWER_WAIT`] is told so.
//!
//! An edit asked with `save` is kept in the journal (`$HARNESS_HOME/world.json`: the edits in order, each as it was
//! asked but with the whole value it left, so a later launch reaches the same world) and replayed after the scene loads.
//! A later edit of the same thing replaces the earlier one. `saved` lists it; `forget` drops one or all.
//!
//! A [`Call`]'s shape is the one serde's derive gave it (`#[serde(tag = "op", rename_all = "snake_case")]`): a map, its
//! `op` naming the variant in snake case first, then every field in declaration order, written always (`None` as null);
//! read with keys it does not know skipped, a `#[serde(default)]` field missing (or null) read as its default, any other
//! missing field refused naming its path. The journal is that list, written with a two-space indent (serde_json's
//! `to_vec_pretty`); a value's own maps (what flecs wrote) with their keys sorted, as serde_json's map held them.
//! Each edit of the journal is read on its own ([`blaze_data::decode_list_isolated`]): one this app cannot read (a newer
//! app's `op`) is said by its place and kept as it is on every write, never dropped and never taking the rest with it.
use std::io::Read as _;
use std::os::fd::AsRawFd as _;
use std::os::unix::fs::{FileTypeExt as _, MetadataExt as _, OpenOptionsExt as _, PermissionsExt as _};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, RecvTimeoutError, SyncSender, sync_channel};
use core::time::Duration;

use blaze_data::{Cursor, FromValue, ShapeError, ToValue};
use harness_proto::frame::{MAX_FRAME, T_CBOR};

use crate::frame_io;
use crate::proto::{self, H, Map, Value};

/// The schema of the socket's messages: a kernel on another one is refused, naming both.
pub const SCHEMA: u32 = 1;
/// How long a request waits for the main thread's answer.
const ANSWER_WAIT: Duration = Duration::from_secs(10);
/// How long a connection may sit between requests.
const IDLE: Duration = Duration::from_secs(30);
/// How long the acceptor waits to write a busy-rejection reply before dropping an excess peer.
const REJECT_WAIT: Duration = Duration::from_secs(1);
/// Connections served at once; one more is refused.
const CONNS: usize = 16;
/// The largest journal file read from disk: matches one wire frame so `saved` can always carry it.
const MAX_JOURNAL_BYTES: usize = MAX_FRAME;

/// One thing asked of the world.
#[derive(Clone, Debug, PartialEq)]
pub enum Call {
    /// A live agent's work mood. Never saved or replayed; only explicit live calls can cue audio.
    Emotion { device: String, session: u64, emotion: crate::app::emotion::Emotion, reason: String },
    /// The entities flecs query `expr` matches, with the values of its terms.
    Query { expr: String },
    /// Entity `path` whole: its tags, pairs and components with their values.
    Get { path: String },
    /// Write `value` (the members it names) into `component` of entity `path`.
    Set { path: String, component: String, value: Value, save: bool },
    /// A scene variable (a token): read it, or with `value` write it (an `export mut` only; the members it names).
    Token { name: String, value: Option<Value>, save: bool },
    /// Run flecs script `code`.
    Script { code: String, save: bool },
    /// Every component's type, or `component`'s.
    Schema { component: Option<String> },
    /// The journal: the edits kept, in order.
    Saved,
    /// Drop edit `index` of the journal, or all of it. What it did stays until the app is launched again.
    Forget { index: Option<usize> },
}

impl Call {
    /// Every `op`, in declaration order.
    const OPS: [&'static str; 9] = ["emotion", "query", "get", "set", "token", "script", "schema", "saved", "forget"];

    fn op(&self) -> &'static str {
        let [emotion, query, get, set, token, script, schema, saved, forget] = Self::OPS;
        match self {
            Self::Emotion { .. } => emotion,
            Self::Query { .. } => query,
            Self::Get { .. } => get,
            Self::Set { .. } => set,
            Self::Token { .. } => token,
            Self::Script { .. } => script,
            Self::Schema { .. } => schema,
            Self::Saved => saved,
            Self::Forget { .. } => forget,
        }
    }
}

/// `v` with every map's keys in sorted order (serde_json's map was sorted, so what it wrote was).
fn sorted(v: &Value, a: H) -> Value {
    use blaze_data::{Build, Order, Visit, Walk};
    let mut build = Build::new_in(a, a);
    for visit in Walk::new_in(v, Order::Sorted, a) {
        match visit {
            Visit::Leaf(leaf) => build.value(leaf.copy_in(a)),
            Visit::StartList(list) => build.start_list(list.len()),
            Visit::StartMap(map) => build.start_map(map.len()),
            Visit::Item(_) => {}
            // The source's keys are unique, so none replaces.
            Visit::Key(_, key) => build.key_last_wins(proto::text(key, a)),
            Visit::EndList(_) | Visit::EndMap(_) => build.end(),
        }
    }
    match build.finish() {
        Some(v) => v,
        None => {
            eprintln!("harness-native: could not sort journal value, preserving its original key order");
            v.copy_in(a)
        }
    }
}

impl ToValue<H> for Call {
    fn to_value(&self, a: H) -> Value {
        let mut m = Map::new_in(a);
        let mut put = |k: &str, v: Value| drop(m.insert(proto::text(k, a), v));
        put("op", Value::Text(proto::text(self.op(), a)));
        match self {
            Self::Emotion { device, session, emotion, reason } => {
                put("device", device.to_value(a));
                put("session", session.to_value(a));
                put("emotion", emotion.to_value(a));
                put("reason", reason.to_value(a));
            }
            Self::Query { expr } => put("expr", expr.to_value(a)),
            Self::Get { path } => put("path", path.to_value(a)),
            Self::Set { path, component, value, save } => {
                put("path", path.to_value(a));
                put("component", component.to_value(a));
                put("value", sorted(value, a));
                put("save", Value::Bool(*save));
            }
            Self::Token { name, value, save } => {
                put("name", name.to_value(a));
                put("value", value.as_ref().map_or(Value::Null, |v| sorted(v, a)));
                put("save", Value::Bool(*save));
            }
            Self::Script { code, save } => {
                put("code", code.to_value(a));
                put("save", Value::Bool(*save));
            }
            Self::Schema { component } => put("component", component.to_value(a)),
            Self::Saved => {}
            Self::Forget { index } => put("index", index.to_value(a)),
        }
        Value::Map(m)
    }
}

impl FromValue<H> for Call {
    fn from_value(c: &Cursor<'_, '_, H>) -> Result<Call, ShapeError<H>> {
        let op = c.field("op")?.one_of(&Self::OPS)?;
        // A `#[serde(default)]` field: missing or null is its default.
        let save = |f: &blaze_data::Fields<'_, '_, '_, H>| f.take_opt::<bool>("save").map(Option::unwrap_or_default);
        // The keys not taken (the tag, a newer kernel's field) are skipped, as serde's derive skipped them.
        let (call, _skipped) = c.fields_allowing_extra(|f| {
            Ok::<_, ShapeError<H>>(match op {
                0 => Self::Emotion {
                    device: f.take("device")?,
                    session: f.take("session")?,
                    emotion: f.take("emotion")?,
                    reason: f.take_opt("reason")?.unwrap_or_default(),
                },
                1 => Self::Query { expr: f.take("expr")? },
                2 => Self::Get { path: f.take("path")? },
                3 => Self::Set { path: f.take("path")?, component: f.take("component")?, value: f.take("value")?, save: save(f)? },
                4 => Self::Token { name: f.take("name")?, value: f.take_opt("value")?, save: save(f)? },
                5 => Self::Script { code: f.take("code")?, save: save(f)? },
                6 => Self::Schema { component: f.take_opt("component")? },
                7 => Self::Saved,
                8 => Self::Forget { index: f.take_opt("index")? },
                _ => return Err(c.invalid("world operation", &op)),
            })
        })?;
        Ok(call)
    }
}

/// A call on its way to the main thread, and where its answer goes.
pub struct Pending {
    pub call: Call,
    pub answer: SyncSender<Result<Value, String>>,
}

/// The socket's path.
pub fn sock() -> PathBuf {
    crate::link::home().join("app.sock")
}

fn socket_id(path: &Path) -> std::io::Result<(u64, u64)> {
    let entry = std::fs::symlink_metadata(path)?;
    if !entry.file_type().is_socket() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{} is not a Unix socket", path.display()),
        ));
    }
    Ok((entry.dev(), entry.ino()))
}

fn prepare_socket(path: &Path) -> Result<(), String> {
    if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
        std::fs::create_dir_all(dir).map_err(|e| format!("creating {}: {e}", dir.display()))?;
    }
    // Inspect with symlink_metadata before connecting so a symlink is never followed or removed.
    match std::fs::symlink_metadata(path) {
        Ok(entry) if !entry.file_type().is_socket() => {
            return Err(format!("refusing to use non-socket {}", path.display()));
        }
        Ok(entry) => {
            let stale_id = (entry.dev(), entry.ino());
            match UnixStream::connect(path) {
                Ok(_) => return Err(format!("another harness app already serves {}", path.display())),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) if e.kind() == std::io::ErrorKind::ConnectionRefused => {
                    let current = socket_id(path).map_err(|e| format!("inspecting {}: {e}", path.display()))?;
                    if current != stale_id {
                        return Err(format!("refusing to remove replaced socket {}", path.display()));
                    }
                    std::fs::remove_file(path).map_err(|e| format!("removing stale socket {}: {e}", path.display()))?;
                }
                Err(e) => return Err(format!("checking {}: {e}", path.display())),
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(format!("inspecting {}: {e}", path.display())),
    }
    Ok(())
}

fn remove_bound_socket(path: &Path, bound_id: Option<(u64, u64)>) {
    if let Some(id) = bound_id {
        if socket_id(path).ok() == Some(id) {
            drop(std::fs::remove_file(path));
        }
    }
}

/// Whether the peer on `s` runs under this process's effective user id (`getpeereid`),
/// closing the window between `bind` and `chmod 0600`.
fn same_user(s: &UnixStream) -> bool {
    let mut euid: libc::uid_t = 0;
    let mut egid: libc::gid_t = 0;
    loop {
        // SAFETY: `s` holds a valid open Unix socket descriptor, and `euid` and `egid` are
        // distinct aligned writable slots for the duration of the call.
        let rc = unsafe { libc::getpeereid(s.as_raw_fd(), &raw mut euid, &raw mut egid) };
        if rc == 0 {
            // SAFETY: `geteuid` has no preconditions and cannot fail.
            let own = unsafe { libc::geteuid() };
            return euid == own;
        }
        if std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
            return false;
        }
    }
}

/// Serve the socket on threads of its own: each call comes out of the receiver, `wake` called so the main thread
/// draws a frame and answers it. The threads' frames and messages are held in `a`.
///
/// # Errors
/// Another app already serves the socket, or it cannot be bound (named with its path).
pub fn serve(wake: crate::app::Wake, a: H) -> Result<Receiver<Pending>, String> {
    let path = sock();
    prepare_socket(&path)?;
    let listener = UnixListener::bind(&path).map_err(|e| format!("binding {}: {e}", path.display()))?;
    let bound_id = socket_id(&path).ok();
    // The person's own: no other user may ask.
    if let Err(e) = std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600)) {
        remove_bound_socket(&path, bound_id);
        return Err(format!("{}: {e}", path.display()));
    }
    // A timed-out caller can retry before the main thread takes its previous call.
    let (tx, rx) = sync_channel::<Pending>(CONNS);
    // Only the acceptor takes new slots. Its own reference plus one per worker
    // bounds concurrency even if spawning fails or a worker unwinds.
    let live = Arc::new(());
    std::thread::Builder::new()
        .name("world-api".into())
        .spawn(move || {
            for conn in listener.incoming() {
                let mut s = match conn {
                    Ok(s) => s,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => {
                        eprintln!("harness-native: world api: accepting a connection: {e}");
                        std::thread::sleep(Duration::from_millis(100));
                        continue;
                    }
                };
                if !same_user(&s) {
                    eprintln!("harness-native: world api: rejecting peer from another user");
                    continue;
                }
                if Arc::strong_count(&live) > CONNS {
                    drop(s.set_write_timeout(Some(REJECT_WAIT)));
                    let busy = Err(format!("the app already serves {CONNS} world connections: close one"));
                    if let Err(e) = answer(&mut s, &busy, a) {
                        eprintln!("harness-native: world api: rejecting a connection: {e}");
                    }
                    continue;
                }
                if let Err(e) = s.set_write_timeout(Some(IDLE)) {
                    eprintln!("harness-native: world api: setting the write timeout: {e}");
                    continue;
                }
                let (tx, wake, slot) = (tx.clone(), wake.clone(), live.clone());
                let spawned = std::thread::Builder::new().name("world-conn".into()).spawn(move || {
                    connection(s, &tx, &wake, a);
                    drop(slot);
                });
                if let Err(e) = spawned {
                    eprintln!("harness-native: world api: a connection's thread: {e}");
                }
            }
        })
        .map_err(|e| {
            remove_bound_socket(&path, bound_id);
            format!("the world api's thread: {e}")
        })?;
    Ok(rx)
}

/// Write one answer.
fn answer(s: &mut UnixStream, r: &Result<Value, String>, a: H) -> std::io::Result<()> {
    let m = match r {
        Ok(v) => blaze_data::value!(in a; {"ok": v}),
        Err(e) => blaze_data::value!(in a; {"error": e}),
    };
    let mut payload = proto::encode(&m, a);
    if payload.len() > MAX_FRAME {
        let error = format!("world answer of {} bytes exceeds the {MAX_FRAME}-byte frame limit", payload.len());
        let fallback = blaze_data::value!(in a; {"error": error});
        payload = proto::encode(&fallback, a);
    }
    frame_io::write(s, T_CBOR, payload.as_slice(), a)
}

/// One connection: each request answered in turn, until it closes, idles past [`IDLE`] or sends what is not a request.
fn connection(mut s: UnixStream, tx: &SyncSender<Pending>, wake: &crate::app::Wake, a: H) {
    if s.set_read_timeout(Some(IDLE)).is_err() {
        return;
    }
    while let Ok(Some((t, body))) = frame_io::read(&mut s, a) {
        let r = if t == T_CBOR { ask(&body, tx, wake, a) } else { Err(format!("a frame of type {t} where a request belongs")) };
        if answer(&mut s, &r, a).is_err() {
            return;
        }
    }
}

/// One request's answer: read, checked, handed to the main thread and waited for. A request is the map
/// `{schema, call}`.
fn ask(body: &[u8], tx: &SyncSender<Pending>, wake: &crate::app::Wake, a: H) -> Result<Value, String> {
    let env: Value = proto::decode(body, a).map_err(|e| format!("a request is {{schema, call}} in CBOR: {e}"))?;
    let schema = env.get("schema").and_then(Value::as_u64);
    if schema != Some(u64::from(SCHEMA)) {
        let said = schema.map_or_else(|| "none".to_owned(), |s| s.to_string());
        return Err(format!("this app speaks world schema {SCHEMA}, the request {said}: restart the older of the two"));
    }
    let call = env.get("call").ok_or_else(|| "not a world call: the request has no `call`".to_owned())?;
    let call: Call = Cursor::root(call, a).get().map_err(|e| format!("not a world call: {e}"))?;
    let (answer, got) = sync_channel(1);
    tx.try_send(Pending { call, answer }).map_err(|e| format!("the app cannot accept a world call: {e}"))?;
    wake();
    got.recv_timeout(ANSWER_WAIT).map_err(|e| match e {
        RecvTimeoutError::Timeout => format!("the app did not answer within {}s (its main thread is busy)", ANSWER_WAIT.as_secs()),
        RecvTimeoutError::Disconnected => format!("the app did not answer the world call: {e}"),
    })?
}

/// The journal's path.
fn journal_path() -> PathBuf {
    crate::link::home().join("world.json")
}

/// One edit of the journal.
#[derive(Clone, Debug, PartialEq)]
pub enum Kept {
    /// An edit this app reads.
    Edit(Call),
    /// An edit it cannot (a newer app's): why, and its value, written back as it was.
    Unread { why: String, raw: Value },
}

impl Kept {
    /// Its value in the journal.
    fn value(&self, a: H) -> Value {
        match self {
            Self::Edit(c) => c.to_value(a),
            Self::Unread { raw, .. } => raw.copy_in(a),
        }
    }
}

/// How the journal is read: bounded by [`MAX_JOURNAL_BYTES`], a duplicate key last-wins (serde_json's reading of one).
const LIMITS: blaze_json::Limits = blaze_json::Limits {
    most_bytes: MAX_JOURNAL_BYTES,
    duplicates: blaze_json::Duplicates::LastWins,
    ..blaze_json::Limits::SHIPPED
};

fn read_bounded_file(path: &Path, max_bytes: usize) -> Result<Option<Vec<u8>>, String> {
    let file = match std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW)
        .open(path)
    {
        Ok(file) => file,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let meta = file.metadata().map_err(|e| format!("{}: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("{}: not a regular file", path.display()));
    }
    let max_u64 = u64::try_from(max_bytes).unwrap_or(u64::MAX);
    if meta.len() > max_u64 {
        return Err(format!("{}: exceeds the {max_bytes}-byte limit", path.display()));
    }
    let initial = usize::try_from(meta.len()).unwrap_or(0).min(64 * 1024);
    let mut bytes = Vec::with_capacity(initial);
    file.take(max_u64.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if bytes.len() > max_bytes {
        return Err(format!("{}: exceeds the {max_bytes}-byte limit", path.display()));
    }
    Ok(Some(bytes))
}

fn read_journal_at(path: &Path, a: H) -> Result<Vec<Kept>, String> {
    let Some(bytes) = read_bounded_file(path, MAX_JOURNAL_BYTES)? else {
        return Ok(Vec::new());
    };
    let v = blaze_json::read_in(&bytes, LIMITS, a).map_err(|e| format!("{}: not JSON: {e}", path.display()))?;
    let list = blaze_data::decode_list_isolated(&Cursor::root(&v, a), |c| c.get::<Call>())
        .map_err(|e| format!("{}: not a list of world edits: {e}", path.display()))?;
    Ok(list
        .items
        .into_iter()
        .map(|item| match item {
            blaze_data::ItemOutcome::Ok(call) => Kept::Edit(call),
            blaze_data::ItemOutcome::Degraded { error, raw, .. } => Kept::Unread { why: error.to_string(), raw },
        })
        .collect())
}

/// The journal: the edits kept, in order, each read on its own. None there is an empty one.
///
/// # Errors
/// A journal that cannot be read or is not a list, named with its path: it is never silently taken for empty.
pub fn journal(a: H) -> Result<Vec<Kept>, String> {
    read_journal_at(&journal_path(), a)
}

/// The journal as the list `saved` answers and the file holds.
///
/// # Errors
/// Returns the allocation failure if the journal list cannot grow.
pub fn journal_value(edits: &[Kept], a: H) -> Result<Value, blaze_own::AllocFailure> {
    let mut list = blaze_own::Vec::try_with_capacity_in(edits.len().min(4096), a)?;
    for e in edits {
        list.try_push(e.value(a)).map_err(|refused| refused.why)?;
    }
    Ok(Value::List(list))
}

fn write_journal_at_bounded(path: &Path, edits: &[Kept], max_bytes: usize, a: H) -> Result<(), String> {
    // The calls' keys as serde wrote a struct (declaration order), their values' as built here (sorted).
    let options = blaze_json::WriteOptions { keys: blaze_json::KeyOrder::Insertion, ..blaze_json::WriteOptions::PRETTY };
    let value = journal_value(edits, a).map_err(|e| format!("building the journal: {e}"))?;
    let text = blaze_json::to_string_in(&value, options, a).map_err(|e| format!("the journal: {e}"))?;
    let bytes = text.as_bytes();
    if bytes.len() > max_bytes {
        return Err(format!(
            "{}: serialized journal of {} bytes exceeds the {max_bytes}-byte limit",
            path.display(),
            bytes.len()
        ));
    }
    crate::prefs::replace_json(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
}

/// Write the journal whole: beside it, then renamed over it, so a crash leaves the old one or the new.
fn write_journal(edits: &[Kept], a: H) -> Result<(), String> {
    write_journal_at_bounded(&journal_path(), edits, MAX_JOURNAL_BYTES, a)
}

/// Whether `a` and `b` edit the same thing (one component of one entity, one token), so the later replaces the earlier.
fn same_target(a: &Call, b: &Call) -> bool {
    match a {
        Call::Set { path, component, .. } => {
            matches!(b, Call::Set { path: q, component: d, .. } if path == q && component == d)
        }
        Call::Token { name, .. } => matches!(b, Call::Token { name: other, .. } if name == other),
        Call::Emotion { .. } | Call::Query { .. } | Call::Get { .. } | Call::Script { .. }
        | Call::Schema { .. } | Call::Saved | Call::Forget { .. } => false,
    }
}

/// `edits` with `edit` kept: in place of an earlier edit of the same thing, at the end. An unread edit stays.
#[must_use]
pub fn kept(mut edits: Vec<Kept>, edit: Call) -> Vec<Kept> {
    edits.retain(|e| !matches!(e, Kept::Edit(e) if same_target(e, &edit)));
    edits.push(Kept::Edit(edit));
    edits
}

/// Keep `edit` in the journal.
///
/// # Errors
/// The journal cannot be read or written (named).
pub fn keep(edit: Call, a: H) -> Result<(), String> {
    write_journal(&kept(journal(a)?, edit), a)
}

/// Drop edit `index` of the journal, or all of it; how many are left.
///
/// # Errors
/// No such edit, or the journal cannot be read or written (named).
pub fn forget(index: Option<usize>, a: H) -> Result<usize, String> {
    let mut edits = journal(a)?;
    match index {
        Some(i) if i < edits.len() => _ = edits.remove(i),
        Some(i) => return Err(format!("the journal has {} edits: none at {i}", edits.len())),
        None => edits.clear(),
    }
    write_journal(&edits, a)?;
    Ok(edits.len())
}

/// `into` with `from` laid over it: a map's members one by one, anything else whole. How a value that names only
/// some members becomes the whole value to write. Walked iteratively so deep maps cannot overflow the call stack
/// and nested maps are not re-copied at every level.
pub fn merge(into: &mut Value, from: Value, a: H) {
    if !matches!((&*into, &from), (Value::Map(_), Value::Map(_))) {
        *into = from;
        return;
    }
    let Some(root_from) = from.as_map() else {
        *into = from;
        return;
    };
    let Some(root_into) = core::mem::replace(into, Value::Null).into_map() else {
        *into = from;
        return;
    };
    struct MergeFrame<'f> {
        into: Map,
        from: &'f Map,
        next: usize,
        key: Option<&'f str>,
    }
    enum Step<'f> {
        Done,
        Descend { child_into: Map, child_from: &'f Map, key: &'f str },
        Continue,
    }
    let mut stack = vec![MergeFrame { into: root_into, from: root_from, next: 0, key: None }];
    loop {
        let step = {
            let Some(frame) = stack.last_mut() else { break };
            match frame.from.entry_at(frame.next) {
                None => Step::Done,
                Some((k, v)) => {
                    frame.next += 1;
                    let child = match (v.as_map(), frame.into.get_mut(k)) {
                        (Some(v_map), Some(slot)) if matches!(slot, Value::Map(_)) => {
                            core::mem::replace(slot, Value::Null).into_map().map(|child_into| (child_into, v_map))
                        }
                        (Some(_), Some(_)) | (Some(_), None) | (None, Some(_)) | (None, None) => None,
                    };
                    match child {
                        Some((child_into, child_from)) => Step::Descend { child_into, child_from, key: k },
                        None => {
                            drop(frame.into.insert(proto::text(k, a), v.copy_in(a)));
                            Step::Continue
                        }
                    }
                }
            }
        };
        match step {
            Step::Done => {
                let Some(done) = stack.pop() else { break };
                let merged = Value::Map(done.into);
                match (done.key, stack.last_mut()) {
                    (Some(key), Some(parent)) => drop(parent.into.insert(proto::text(key, a), merged)),
                    (Some(_), None) | (None, Some(_)) | (None, None) => *into = merged,
                }
            }
            Step::Descend { child_into, child_from, key } => {
                stack.push(MergeFrame { into: child_into, from: child_from, next: 0, key: Some(key) });
            }
            Step::Continue => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h() -> H {
        blaze_own::testing::heap().shared()
    }

    fn json(text: &str) -> Result<Value, String> {
        blaze_json::read_in(text.as_bytes(), LIMITS, h()).map_err(|e| e.to_string())
    }

    fn call(text: &str) -> Result<Call, String> {
        Cursor::root(&json(text)?, h()).get::<Call>().map_err(|e| e.to_string())
    }

    #[test]
    fn a_later_edit_of_the_same_thing_replaces_the_earlier() -> Result<(), String> {
        let set = |c: &str, v: i64| Call::Set { path: "hn.Theme.card".into(), component: c.into(), value: blaze_data::value!(in h(); v), save: true };
        let token = |v: i64| Call::Token { name: "tone_accent".into(), value: Some(blaze_data::value!(in h(); v)), save: true };
        let script = Call::Script { code: "a {}".into(), save: true };
        let unread = Kept::Unread { why: "newer".into(), raw: json(r#"{"op": "later"}"#)? };
        let mut j = vec![unread.clone()];
        for e in [set("Fill", 1), token(1), script.clone(), set("Shape", 1), set("Fill", 2), token(2), script.clone()] {
            j = kept(j, e);
        }
        let edit = Kept::Edit;
        assert_eq!(j, [unread, edit(script.clone()), edit(set("Shape", 1)), edit(set("Fill", 2)), edit(token(2)), edit(script)]);
        Ok(())
    }

    #[test]
    fn a_partial_value_lays_over_the_whole() -> Result<(), String> {
        let mut v = json(r#"{"dark": {"r": 0.1, "g": 0.2}, "light": {"r": 1.0}}"#)?;
        merge(&mut v, json(r#"{"dark": {"g": 0.9}}"#)?, h());
        assert_eq!(v, json(r#"{"dark": {"r": 0.1, "g": 0.9}, "light": {"r": 1.0}}"#)?);
        Ok(())
    }

    #[test]
    fn a_call_reads_as_the_kernel_writes_it() -> Result<(), String> {
        let c = call(r#"{"op": "set", "path": "a.b", "component": "Fill", "value": {"x": 1}}"#)?;
        assert_eq!(c, Call::Set { path: "a.b".into(), component: "Fill".into(), value: json(r#"{"x": 1}"#)?, save: false });
        let mood = call(r#"{"op": "emotion", "device": "/tmp/harnessd.sock", "session": 41, "emotion": "blocked"}"#)?;
        assert_eq!(mood, Call::Emotion { device: "/tmp/harnessd.sock".into(), session: 41, emotion: crate::app::emotion::Emotion::Blocked, reason: String::new() });
        assert!(call(r#"{"op": "emotion", "device": "/tmp/harnessd.sock", "session": 41, "emotion": "invented"}"#).is_err());
        assert!(call(r#"{"op": "nope"}"#).is_err());
        assert!(call(r#"{"op": "get"}"#).is_err(), "a field without a default must be there");
        assert_eq!(call(r#"{"op": "get", "path": "x", "newer": 1}"#)?, Call::Get { path: "x".into() }, "an unknown key is skipped");
        Ok(())
    }

    /// The journal's bytes are the ones serde_json's `to_vec_pretty` of the derive wrote: the tag first, every field in
    /// declaration order (a `None` as null), a value's maps sorted, a two-space indent; and they read back the same.
    #[test]
    fn the_journal_is_written_as_serde_wrote_it() -> Result<(), String> {
        let edits = [
            Kept::Edit(Call::Set { path: "p".into(), component: "Fill".into(), value: json(r#"{"z": 1, "a": 2}"#)?, save: true }),
            Kept::Edit(Call::Token { name: "t".into(), value: None, save: true }),
        ];
        let options = blaze_json::WriteOptions { keys: blaze_json::KeyOrder::Insertion, ..blaze_json::WriteOptions::PRETTY };
        let value = bstd::test::expect_ok(journal_value(&edits, h()));
        let text = blaze_json::to_string_in(&value, options, h()).map_err(|e| format!("{e:?}"))?;
        let serde = "[\n  {\n    \"op\": \"set\",\n    \"path\": \"p\",\n    \"component\": \"Fill\",\n    \"value\": {\n      \"a\": 2,\n      \"z\": 1\n    },\n    \"save\": true\n  },\n  {\n    \"op\": \"token\",\n    \"name\": \"t\",\n    \"value\": null,\n    \"save\": true\n  }\n]";
        assert_eq!(text.as_str(), serde);
        let back = blaze_data::decode_list_isolated(&Cursor::root(&json(serde)?, h()), |c| c.get::<Call>()).map_err(|e| format!("{e:?}"))?;
        assert!(back.is_all_ok());
        Ok(())
    }

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Result<Self, String> {
            use core::sync::atomic::{AtomicU64, Ordering};
            static SEQ: AtomicU64 = AtomicU64::new(0);
            let n = SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!("harness-world-api-{label}-{}-{n}", std::process::id()));
            std::fs::create_dir_all(&dir).map_err(|e| format!("creating {}: {e}", dir.display()))?;
            Ok(Self(dir))
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(std::fs::remove_dir_all(&self.0));
        }
    }

    #[test]
    fn merge_handles_deep_nesting_without_stack_overflow() {
        let a = h();
        let build_chain = |depth: usize, leaf_key: &str, leaf_val: i64| -> Value {
            let mut cur = Value::Map({
                let mut m = Map::new_in(a);
                drop(m.insert(proto::text(leaf_key, a), blaze_data::value!(in a; leaf_val)));
                m
            });
            for _ in 0..depth {
                let mut parent = Map::new_in(a);
                drop(parent.insert(proto::text("n", a), cur));
                cur = Value::Map(parent);
            }
            cur
        };

        let mut base = build_chain(400, "keep", 1);
        let patch = build_chain(400, "added", 2);
        merge(&mut base, patch, a);

        let mut cursor = &base;
        for _ in 0..400 {
            assert!(cursor.get("n").is_some());
            if let Some(next) = cursor.get("n") {
                cursor = next;
            }
        }
        assert_eq!(cursor.get("keep").and_then(Value::as_i64), Some(1));
        assert_eq!(cursor.get("added").and_then(Value::as_i64), Some(2));
    }

    #[test]
    fn prepare_socket_refuses_symlinks_and_regular_files() -> Result<(), String> {
        let dir = TempDir::new("sock")?;
        let regular = dir.0.join("regular");
        std::fs::write(&regular, b"not a socket").map_err(|e| format!("{e}"))?;
        assert!(prepare_socket(&regular).is_err());
        assert!(regular.exists(), "regular file must not be removed");

        let link = dir.0.join("link.sock");
        std::os::unix::fs::symlink(&regular, &link).map_err(|e| format!("{e}"))?;
        assert!(prepare_socket(&link).is_err());
        assert!(std::fs::symlink_metadata(&link).is_ok(), "symlink must not be removed");

        let dangling = dir.0.join("dangling.sock");
        std::os::unix::fs::symlink(dir.0.join("missing"), &dangling).map_err(|e| format!("{e}"))?;
        assert!(prepare_socket(&dangling).is_err());
        assert!(std::fs::symlink_metadata(&dangling).is_ok(), "dangling symlink must not be removed");
        Ok(())
    }

    #[test]
    fn read_bounded_file_refuses_non_regular_and_oversized_files() -> Result<(), String> {
        let dir = TempDir::new("journal")?;
        assert!(read_bounded_file(&dir.0, 64).is_err());

        let missing = dir.0.join("absent.json");
        assert_eq!(read_bounded_file(&missing, 64)?, None);

        let small = dir.0.join("small.json");
        std::fs::write(&small, b"[]").map_err(|e| format!("{e}"))?;
        assert_eq!(read_bounded_file(&small, 64)?, Some(b"[]".to_vec()));

        let link = dir.0.join("link.json");
        std::os::unix::fs::symlink(&small, &link).map_err(|e| format!("{e}"))?;
        assert!(read_bounded_file(&link, 64).is_err());

        let dangling = dir.0.join("dangling.json");
        std::os::unix::fs::symlink(&missing, &dangling).map_err(|e| format!("{e}"))?;
        assert!(read_bounded_file(&dangling, 64).is_err());

        let big = dir.0.join("big.json");
        std::fs::write(&big, vec![b' '; 65]).map_err(|e| format!("{e}"))?;
        assert!(read_bounded_file(&big, 64).is_err());
        Ok(())
    }

    #[test]
    fn write_journal_refuses_oversized_payload_without_replacing_file() -> Result<(), String> {
        let dir = TempDir::new("journal-write")?;
        let path = dir.0.join("world.json");
        std::fs::write(&path, b"[]").map_err(|e| format!("{e}"))?;
        let edits = [Kept::Edit(Call::Script { code: "a {}".into(), save: true })];
        assert!(write_journal_at_bounded(&path, &edits, 16, h()).is_err());
        assert_eq!(std::fs::read(&path).map_err(|e| format!("{e}"))?, b"[]");
        write_journal_at_bounded(&path, &edits, 1024, h())?;
        assert_eq!(read_journal_at(&path, h())?, edits);
        Ok(())
    }

    #[test]
    fn same_user_accepts_local_unix_pair() -> Result<(), String> {
        let (a, _b) = UnixStream::pair().map_err(|e| format!("{e}"))?;
        assert!(same_user(&a));
        Ok(())
    }
}
