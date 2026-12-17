//! Native macOS lazy VFS driver over `blaze-git`'s sans-IO [`LazyVfs`] and [`Nfs3Conn`].
//!
//! Mounts any `.bgit` (or `.git` via `open_or_infect`) repository onto a local directory using
//! macOS's built-in loopback NFSv3 client (`/sbin/mount_nfs`) — zero kexts, zero macFUSE, zero
//! root privileges, zero third-party deps, `#![forbid(unsafe_code)]`.
//!
//! - **O(1) mount**: 0 working-tree files written to disk.
//! - **Lazy hydration**: trees parsed on first directory visit, blob sizes served from mmap `BGIX`
//!   in O(log N) with zero Zstd decompression, blob bytes read only when opened.
//! - **Read-write CoW overlay**: edits/creates/deletes/renames stay in the overlay and publish a
//!   CRC-32-verified `BGOV` v1 manifest so `bgit status <mountpoint>` runs in **O(dirty)** (< 1 ms).

use std::{
    env, fs,
    io::{self, Read as _, Write},
    net::{TcpListener, TcpStream},
    os::unix::fs::MetadataExt as _,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicBool, Ordering},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

use blaze_git::{
    Head, PromptStatus, RepoState, ShortOid, StatusOpts, Truncated, UntrackedMode, WorktreeKind,
    guarded::Scratch,
    nfs3::Nfs3Conn,
    storage::{ObjectStore, RefStore, RefTarget},
    vfs::{LazyVfs, VfsOpts, decode_overlay_status, encode_overlay_status},
};
use blaze_git_fetch::{Kind as ObjectKind, Oid, store::Commit};
use blaze_own::Alloc;
use bstd::cli::Matches;
use bstd::int::Int;
use bstd::safety::ScopeGuard;

use crate::{
    IoStreams, check_dir, read_bounded, read_bounded_text,
    disk::{BgitDiskStore, ensure_directory, open_or_infect, write_file_atomic},
    error::{BgitError, FsOp, fs_err, remove_file_if_present, with_cause},
    required_positional, resolve_bgit_binary, resolve_path,
};

// BGOV entries have at least eight bytes each. Limit decoded counts through
// the same byte budget on both sides of the registry.
const MAX_OVERLAY_BYTES: u64 = 16 << 20;

/// Parsed mount registry record stored in `~/.bgit/vfs/<id>/mount.info`.
#[derive(Clone, Debug)]
pub(crate) struct MountInfo {
    pub(crate) state_dir: PathBuf,
    pub(crate) mountpoint: PathBuf,
    pub(crate) repo_dir: PathBuf,
    pub(crate) pid: u32,
    pub(crate) port: u16,
}

fn vfs_registry_root() -> PathBuf {
    if let Ok(home) = env::var("HOME") {
        if !home.is_empty() {
            return PathBuf::from(home).join(".bgit/vfs");
        }
    }
    env::temp_dir().join("bgit-vfs")
}

fn mount_id_for(canonical_mountpoint: &Path) -> String {
    let bytes = canonical_mountpoint.as_os_str().as_encoded_bytes();
    let c1 = blaze_deflate::crc32(bytes);
    // Mix with FNV-1a 64-bit so distinct paths never collide in the registry dir.
    let h = blaze_hash::fnv1a_64(bytes);
    format!("{c1:08x}-{h:016x}")
}

fn is_actively_mounted(mountpoint: &Path) -> bool {
    let Ok(m_meta) = fs::symlink_metadata(mountpoint) else {
        return false;
    };
    let Some(parent) = mountpoint.parent() else {
        return false;
    };
    let Ok(p_meta) = fs::symlink_metadata(parent) else {
        return false;
    };
    m_meta.dev() != p_meta.dev()
}

/// Reads `<state_dir>/mount.info`. `Ok(None)` when the registry entry has no `mount.info` (the
/// mount was stopped); a file that exists but cannot be read or parsed is an error naming it.
fn read_mount_info(state_dir: &Path) -> io::Result<Option<MountInfo>> {
    let path = state_dir.join("mount.info");
    let text = match read_bounded_text(&path, 64 << 10) {
        Ok(text) => text,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(fs_err(FsOp::ReadStateFile, &path)(e)),
    };
    let malformed = || {
        io::Error::from(BgitError::Fs {
            op: FsOp::ReadStateFile,
            path: path.clone(),
            source: io::Error::new(
                io::ErrorKind::InvalidData,
                "expected four lines: mountpoint, repo, pid, port",
            ),
        })
    };
    let mut lines = text.lines();
    let mountpoint = PathBuf::from(lines.next().ok_or_else(malformed)?);
    let repo_dir = PathBuf::from(lines.next().ok_or_else(malformed)?);
    let invalid_number = |source| with_cause(malformed(), source);
    let pid: u32 = lines.next().ok_or_else(malformed)?.parse().map_err(invalid_number)?;
    let port: u16 = lines.next().ok_or_else(malformed)?.parse().map_err(invalid_number)?;
    if lines.next().is_some() || !mountpoint.is_absolute() || !repo_dir.is_absolute()
        || state_dir != vfs_registry_root().join(mount_id_for(&mountpoint)).as_path()
    {
        return Err(malformed());
    }
    Ok(Some(MountInfo { state_dir: state_dir.to_path_buf(), mountpoint, repo_dir, pid, port }))
}

fn write_mount_info(info: &MountInfo) -> io::Result<()> {
    if [info.mountpoint.as_path(), info.repo_dir.as_path()].iter().any(|p| {
        p.to_str().map_or(true, |s| s.contains(['\r', '\n']))
    }) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid mount registry path"));
    }
    let body = format!(
        "{}\n{}\n{}\n{}\n",
        info.mountpoint.display(),
        info.repo_dir.display(),
        info.pid,
        info.port
    );
    write_file_atomic(&info.state_dir.join("mount.info"), body.as_bytes())
}

fn list_active_mounts(alloc: Alloc<'_>) -> io::Result<Scratch<'_, MountInfo>> {
    let root = vfs_registry_root();
    check_dir(&root).map_err(io::Error::other)?;
    let rd = match fs::read_dir(&root) {
        Ok(rd) => rd,
        // No registry directory: nothing was ever mounted.
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Scratch::new_in(alloc)),
        Err(e) => return Err(fs_err(FsOp::ReadStateFile, &root)(e)),
    };
    let mut active = Scratch::new_in(alloc);
    for entry in rd {
        let p = entry.map_err(fs_err(FsOp::ReadStateFile, &root))?.path();
        if let Some(info) = read_mount_info(&p)?.filter(|info| is_actively_mounted(&info.mountpoint)) {
            active.push_in(info);
        }
    }
    active.sort_unstable_by(|a, b| a.mountpoint.cmp(&b.mountpoint));
    Ok(active)
}

/// Fast-path for `bgit status`: if `start` lies inside an active lazy VFS mount, read its
/// `BGOV` v1 overlay manifest directly in **O(dirty)** time (< 1 ms, 0 directory walks!).
pub(crate) fn try_vfs_mount_status<'a>(
    start: &Path,
    opts: StatusOpts,
    alloc: Alloc<'a>,
) -> io::Result<Option<PromptStatus<'a>>> {
    let canon = match fs::canonicalize(start) {
        Ok(canon) => canon,
        // A start path that does not exist lies inside no mount.
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(fs_err(FsOp::Canonicalize, start)(e)),
    };
    for info in &list_active_mounts(alloc)? {
        if canon == info.mountpoint || canon.starts_with(&info.mountpoint) {
            let overlay_path = info.state_dir.join("overlay.bgov");
            let bytes = read_bounded(&overlay_path, MAX_OVERLAY_BYTES)?;
            let manifest = decode_overlay_status(&bytes, alloc).map_err(|e| {
                io::Error::new(io::ErrorKind::InvalidData, format!("bad BGOV overlay: {e}"))
            })?;
            let head = match manifest.branch {
                Some(name) => Head::Branch {
                    name,
                    oid: manifest.head_oid,
                    short: manifest.head_oid.map(|o| ShortOid::from_oid(o, opts.short_oid_len)),
                },
                None => {
                    let oid = manifest.head_oid.unwrap_or(Oid([0u8; 20]));
                    Head::Detached { oid, short: ShortOid::from_oid(oid, opts.short_oid_len) }
                }
            };
            let mut counts = manifest.counts;
            let include_untracked = opts.untracked != UntrackedMode::Off;
            if !include_untracked {
                counts.untracked = 0;
            }
            // PromptStatus is shared with blaze-shell. Move each path once, preserving sort order.
            let mut pending = manifest.entries;
            let mut entries = Scratch::with_capacity_in(pending.len(), alloc);
            pending.reverse();
            while let Some(entry) = pending.pop() {
                if include_untracked || !entry.is_untracked() {
                    entries.push_in(entry);
                }
            }
            return Ok(Some(PromptStatus {
                head,
                tag: None,
                state: RepoState::Clean,
                upstream: None,
                counts,
                worktree: WorktreeKind::Normal,
                truncated: Truncated::default(),
                changed_samples: Scratch::new_in(alloc),
                entries,
            }));
        }
    }
    Ok(None)
}

/// Public entry point for `bgit mount` (supports background mount, `--foreground`, `--ro`, `--list`).
pub(crate) fn cmd_mount<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    if matches.flag("list") {
        let active = list_active_mounts(alloc)?;
        if active.is_empty() {
            writeln!(io.out, "No active bgit VFS mounts.")?;
            return Ok(());
        }
        for info in &active {
            // An active mount always has a published overlay (the daemon writes gen 0 first).
            let overlay_path = info.state_dir.join("overlay.bgov");
            let bytes = read_bounded(&overlay_path, MAX_OVERLAY_BYTES).map_err(fs_err(FsOp::ReadStateFile, &overlay_path))?;
            let dirty = decode_overlay_status(&bytes, alloc)
                .map_err(|e| {
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("bad BGOV overlay {}: {e}", overlay_path.display()),
                    )
                })?
                .entries
                .len();
            writeln!(
                io.out,
                "{}\t<- {}\t(port={}, pid={}, dirty={})",
                info.mountpoint.display(),
                info.repo_dir.display(),
                info.port,
                info.pid,
                dirty
            )?;
        }
        return Ok(());
    }

    let [repo, mount, rest @ ..] = matches.positionals() else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "usage: bgit mount <repo> <mountpoint> [rev] [--ro] [--foreground]",
        ));
    };
    let repo_dir = resolve_path(cwd, repo);
    let mountpoint = resolve_path(cwd, mount);
    let rev = rest.first().copied().unwrap_or("HEAD");
    let read_only = matches.flag("ro") || matches.flag("read-only");
    let foreground = matches.flag("foreground");

    if foreground {
        serve_vfs_mount(&repo_dir, &mountpoint, rev, read_only, None, alloc)
    } else {
        spawn_background_mount(&repo_dir, &mountpoint, rev, read_only, io.out)
    }
}

/// Spawn a detached background VFS daemon and wait (bounded 10 s) until `mount_nfs` completes.
pub(crate) fn spawn_background_mount(
    repo_dir: &Path,
    mountpoint: &Path,
    rev: &str,
    read_only: bool,
    out: &mut dyn Write,
) -> io::Result<()> {
    check_dir(repo_dir).map_err(io::Error::other)?;
    ensure_directory(mountpoint)?;
    let canon_repo = fs::canonicalize(repo_dir)?;
    let canon_mnt = fs::canonicalize(mountpoint)?;
    if is_actively_mounted(&canon_mnt) {
        return Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            format!("{} is already mounted", canon_mnt.display()),
        ));
    }

    let state_dir = vfs_registry_root().join(mount_id_for(&canon_mnt));
    ensure_directory(&state_dir)?;
    let ready_file = state_dir.join("ready");
    remove_file_if_present(&ready_file, FsOp::RemoveFile)?;
    let ready_cleanup = ScopeGuard::new(ready_file.as_path(), cleanup_mount_file);
    remove_file_if_present(&state_dir.join("stop"), FsOp::RemoveFile)?;

    let exe = resolve_bgit_binary();
    let mut cmd = Command::new(exe);
    cmd.arg("__vfs-serve")
        .arg(&canon_repo)
        .arg(&canon_mnt)
        .arg(rev)
        .arg("--ready-file")
        .arg(&ready_file);
    if read_only {
        cmd.arg("--ro");
    }
    let log_path = state_dir.join("vfs.log");
    remove_file_if_present(&log_path, FsOp::RemoveFile)?;
    let log_file = fs::File::create_new(&log_path)?;
    let log_err = log_file.try_clone()?;
    cmd.stdin(Stdio::null()).stdout(Stdio::from(log_file)).stderr(Stdio::from(log_err));

    let mut child = cmd.spawn()?;
    let deadline = Instant::now() + Duration::from_secs(10);
    loop {
        // The daemon renames the ready file into place once: absent means "not yet".
        let ready = match read_bounded_text(&ready_file, 64 << 10) {
            Ok(text) => Some(text),
            Err(e) if e.kind() == io::ErrorKind::NotFound => None,
            Err(e) => return Err(fs_err(FsOp::ReadStateFile, &ready_file)(e)),
        };
        if let Some(text) = ready.filter(|text| !text.is_empty()) {
            remove_file_if_present(&ready_file, FsOp::RemoveFile)?;
            ready_cleanup.defuse();
            if let Some(rest) = text.strip_prefix("ok\t") {
                let mut parts = rest.trim_end().splitn(3, '\t');
                let malformed = || io::Error::new(io::ErrorKind::InvalidData, "invalid VFS ready file");
                let invalid_number = |source| with_cause(malformed(), source);
                let port: u16 = parts.next().ok_or_else(malformed)?.parse().map_err(invalid_number)?;
                let pid: u32 = parts.next().ok_or_else(malformed)?.parse().map_err(invalid_number)?;
                let head_desc = parts.next().ok_or_else(malformed)?;
                writeln!(
                    out,
                    "Mounted {} ({}) lazily at {} via NFSv3 (127.0.0.1:{}, pid {}, 0 files written to disk)\n  \
                     status:  bgit status {}   (O(dirty), <1ms)\n  \
                     unmount: bgit unmount {}",
                    canon_repo.display(),
                    head_desc,
                    canon_mnt.display(),
                    port,
                    pid,
                    canon_mnt.display(),
                    canon_mnt.display(),
                )?;
                return Ok(());
            }
            let msg = text.strip_prefix("err\t").unwrap_or(&text).trim();
            return Err(io::Error::other(format!("vfs mount failed: {msg}")));
        }
        if let Some(status) = child.try_wait()? {
            let log = read_bounded_text(&log_path, 1 << 20).map_err(fs_err(FsOp::ReadStateFile, &log_path))?;
            return Err(io::Error::other(format!(
                "vfs daemon exited early ({status}): {}",
                log.trim()
            )));
        }
        if Instant::now() >= deadline {
            // The timeout is the error; a failed kill (the daemon may linger) is named in it.
            let killed = child.kill();
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                format!(
                    "timed out waiting 10s for NFSv3 mount_nfs to complete (kill daemon pid {}: {killed:?})",
                    child.id()
                ),
            ));
        }
        thread::sleep(Duration::from_millis(20));
    }
}

/// Internal entry point (`bgit __vfs-serve`) used by background mounts.
pub(crate) fn cmd_internal_vfs_serve<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let repo_dir = resolve_path(cwd, required_positional(matches, 0, "REPO")?);
    let mountpoint = resolve_path(cwd, required_positional(matches, 1, "MOUNTPOINT")?);
    let rev = required_positional(matches, 2, "REV")?;
    let read_only = matches.flag("ro");
    let ready_file = matches.opt("ready-file").map(|p| resolve_path(cwd, p));
    serve_vfs_mount(&repo_dir, &mountpoint, rev, read_only, ready_file.as_deref(), alloc)
}

/// Public entry point for `bgit unmount <mountpoint> [--force]`.
pub(crate) fn cmd_unmount<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let mnt = resolve_path(cwd, required_positional(matches, 0, "MOUNTPOINT")?);
    cmd_unmount_path(&mnt, matches.flag("force"), io.out)
}

pub(crate) fn cmd_unmount_path(mnt: &Path, force: bool, writer: &mut dyn Write) -> io::Result<()> {
    // `--force` exists to unmount a dead (stale) NFS mount, whose path cannot be canonicalized:
    // with it the path is used as given; without it a path that cannot be resolved is an error.
    let canon_mnt = match fs::canonicalize(mnt) {
        Ok(p) => p,
        Err(_) if force => mnt.to_path_buf(),
        Err(e) => return Err(fs_err(FsOp::Canonicalize, mnt)(e)),
    };
    let state_dir = vfs_registry_root().join(mount_id_for(&canon_mnt));

    let mut cmd = Command::new("/sbin/umount");
    if force {
        cmd.arg("-f");
    }
    cmd.arg(&canon_mnt);
    let out = cmd.output()?;
    if !out.status.success() {
        return Err(io::Error::other(format!(
            "umount {} failed: {}",
            canon_mnt.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }

    // Signal background daemon to exit cleanly and clean up registry metadata.
    check_dir(&state_dir).map_err(io::Error::other)?;
    if state_dir.try_exists()? {
        let stop = state_dir.join("stop");
        write_file_atomic(&stop, b"1").map_err(fs_err(FsOp::WriteStateFile, &stop))?;
        remove_file_if_present(&state_dir.join("mount.info"), FsOp::RemoveFile)?;
        remove_file_if_present(&state_dir.join("overlay.bgov"), FsOp::RemoveFile)?;
    }
    writeln!(writer, "Unmounted {}", canon_mnt.display())?;
    Ok(())
}

fn now_unix_sec() -> u32 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(1_700_000_000, |d| u32::try_from(d.as_secs()).unwrap_or(u32::MAX))
}

struct SharedVfsState<'a> {
    vfs: LazyVfs<'a>,
    store: BgitDiskStore<'a>,
    branch_name: Option<String>,
    head_oid: Option<Oid>,
    state_dir: PathBuf,
    last_published_gen: u64,
}

impl<'a> SharedVfsState<'a> {
    /// Publishes the overlay's dirty set as `overlay.bgov` (what `bgit status` on the mount
    /// reads). A failure is an error: a stale manifest would make status report old answers.
    #[must_use = "a manifest that failed to publish leaves `bgit status` on the mount stale"]
    fn publish_overlay_if_changed(&mut self, alloc: Alloc<'a>) -> io::Result<()> {
        let generation = self.vfs.overlay_generation();
        if generation == self.last_published_gen {
            return Ok(());
        }
        let (counts, entries) = self
            .vfs
            .dirty_status(UntrackedMode::Normal, &self.store, alloc)
            .map_err(|source| io::Error::from(BgitError::VfsDirtyStatus { generation, source }))?;
        let mut buf = Scratch::new_in(alloc);
        with alloc = alloc {
            encode_overlay_status(
                generation,
                self.branch_name.as_deref(),
                self.head_oid,
                counts,
                &entries,
                &mut buf,
            );
        }
        if buf.is_empty() || buf.len().widen_to::<u64>() > MAX_OVERLAY_BYTES {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid overlay size"));
        }
        let dst = self.state_dir.join("overlay.bgov");
        write_file_atomic(&dst, buf.as_slice()).map_err(fs_err(FsOp::WriteStateFile, &dst))?;
        self.last_published_gen = generation;
        Ok(())
    }
}

fn resolve_rev_for_vfs<'a>(
    store: &BgitDiskStore<'a>,
    rev: &str,
    alloc: Alloc<'a>,
) -> io::Result<(Option<String>, Option<Oid>, Option<Oid>)> {
    let mut branch_name = None;
    let oid = if rev == "HEAD" {
        if let Some(RefTarget::Symbolic(sym)) = store
            .read_head(alloc)
            .map_err(|e| io::Error::other(format!("{e}")))?
        {
            let b = sym.as_str().strip_prefix("refs/heads/").unwrap_or(sym.as_str());
            branch_name = Some(b.to_string());
        }
        store.resolve_ref("HEAD").map_err(|e| io::Error::other(format!("{e}")))?
    } else if let Some(o) = (rev.len() == 40).then(|| Oid::parse_hex(rev.as_bytes())).flatten() {
        Some(o)
    } else {
        let mut found = None;
        for cand in [rev.to_string(), format!("refs/heads/{rev}"), format!("refs/tags/{rev}")] {
            if let Some(o) = store
                .resolve_ref(&cand)
                .map_err(|e| io::Error::other(format!("resolve `{cand}`: {e}")))?
            {
                if cand.starts_with("refs/heads/") {
                    branch_name = Some(rev.to_string());
                }
                found = Some(o);
                break;
            }
        }
        if found.is_none() {
            return Err(io::Error::new(
                io::ErrorKind::NotFound,
                format!("unknown revision: {rev}"),
            ));
        }
        found
    };

    let tree_oid = if let Some(commit_oid) = oid {
        let mut raw = Scratch::new_in(alloc);
        let kind = with alloc = alloc { store.read_object_into(&commit_oid, &mut raw) }
            .map_err(|e| io::Error::other(format!("{e}")))?;
        match kind {
            Some(ObjectKind::Commit) => {
                let c = Commit::parse(&raw)
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e:?}")))?;
                Some(c.tree)
            }
            Some(ObjectKind::Tree) => Some(commit_oid),
            Some(ObjectKind::Blob | ObjectKind::Tag) | None => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("revision {rev} is {kind:?}, expected commit or tree"),
                ));
            }
        }
    } else {
        None
    };

    Ok((branch_name, oid, tree_oid))
}

fn serve_vfs_mount<'a>(
    repo_dir: &Path,
    mountpoint: &Path,
    rev: &str,
    read_only: bool,
    ready_file: Option<&Path>,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    check_dir(repo_dir).map_err(io::Error::other)?;
    ensure_directory(mountpoint)?;
    let canon_repo = fs::canonicalize(repo_dir)?;
    let canon_mnt = fs::canonicalize(mountpoint)?;
    let mnt_meta = fs::metadata(&canon_mnt)?;
    let uid = mnt_meta.uid();
    let gid = mnt_meta.gid();

    let store = open_or_infect(&canon_repo, alloc)?;
    let (branch_name, head_oid, root_tree) = resolve_rev_for_vfs(&store, rev, alloc)?;

    let vfs_opts =
        VfsOpts { read_only, uid, gid, base_mtime_sec: now_unix_sec(), ..VfsOpts::DEFAULT };
    let vfs = LazyVfs::new(root_tree, vfs_opts, alloc);

    let listener = TcpListener::bind("127.0.0.1:0")?;
    let port = listener.local_addr()?.port();
    listener.set_nonblocking(true)?;

    let state_dir = vfs_registry_root().join(mount_id_for(&canon_mnt));
    ensure_directory(&state_dir)?;
    remove_file_if_present(&state_dir.join("stop"), FsOp::RemoveFile)?;

    let info = MountInfo {
        state_dir: state_dir.clone(),
        mountpoint: canon_mnt.clone(),
        repo_dir: canon_repo.clone(),
        pid: std::process::id(),
        port,
    };
    write_mount_info(&info)?;
    let registry_cleanup = ScopeGuard::new(state_dir.as_path(), |dir| {
        for name in ["mount.info", "overlay.bgov", "stop"] {
            cleanup_mount_file(&dir.join(name));
        }
    });

    // Write initial clean `overlay.bgov` (gen = 0).
    let mut init_buf = Scratch::new_in(alloc);
    with alloc = alloc {
        encode_overlay_status(
            0,
            branch_name.as_deref(),
            head_oid,
            blaze_git::StatusCounts::default(),
            &[],
            &mut init_buf,
        );
    }
    if init_buf.is_empty() || init_buf.len().widen_to::<u64>() > MAX_OVERLAY_BYTES {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid initial overlay size"));
    }
    write_file_atomic(&state_dir.join("overlay.bgov"), init_buf.as_slice())?;

    let head_desc = match (&branch_name, head_oid) {
        (Some(b), Some(o)) => format!("{b}@{}", ShortOid::from_oid(o, 7)),
        (Some(b), None) => format!("{b} (unborn)"),
        (None, Some(o)) => format!("{}", ShortOid::from_oid(o, 7)),
        (None, None) => "empty".to_string(),
    };

    let mut state = SharedVfsState {
        vfs,
        store,
        branch_name,
        head_oid,
        state_dir: state_dir.clone(),
        last_published_gen: 0,
    };
    let shutdown = AtomicBool::new(false);
    let mounted = AtomicBool::new(false);
    let pid = std::process::id();

    let served: io::Result<()> = thread::scope(|scope| {
        // Trigger OS `/sbin/mount_nfs` concurrently while this thread serves MOUNTv3 + NFSv3.
        let mnt_ref = &canon_mnt;
        let head_desc_ref = &head_desc;
        let shutdown_ref = &shutdown;
        let mounted_ref = &mounted;
        let mount_thread = thread::Builder::new().spawn_scoped(scope, move || -> io::Result<()> {
            let mut opts = format!(
                "nolocks,nobrowse,vers=3,tcp,rsize=131072,wsize=131072,port={port},mountport={port},actimeo=1"
            );
            if read_only {
                opts.push_str(",rdonly");
            }
            let res = Command::new("/sbin/mount_nfs")
                .arg("-o")
                .arg(&opts)
                .arg("127.0.0.1:/")
                .arg(mnt_ref)
                .output();
            // The parent `bgit mount` waits on the ready file: a ready file that cannot be written
            // stops this daemon with that error instead of leaving the parent to time out.
            let reported = match res {
                Ok(out) if out.status.success() => {
                    mounted_ref.store(true, Ordering::Release);
                    if let Some(rf) = ready_file {
                        let reply = format!("ok\t{port}\t{pid}\t{head_desc_ref}\n");
                        write_file_atomic(rf, reply.as_bytes()).map_err(fs_err(FsOp::WriteStateFile, rf))
                    } else {
                        // A foreground diagnostic failure must not strand a live mount.
                        return writeln!(
                            io::stderr(),
                            "bgit VFS mounted at {} ({head_desc_ref}, 127.0.0.1:{port}, 0 files materialized). Run `bgit unmount {}` to stop.",
                            mnt_ref.display(),
                            mnt_ref.display()
                        );
                    }
                }
                Ok(out) => {
                    let err_msg = String::from_utf8_lossy(&out.stderr).trim().to_string();
                    shutdown_ref.store(true, Ordering::Release);
                    if let Some(rf) = ready_file {
                        write_file_atomic(rf, format!("err\t{err_msg}\n").as_bytes()).map_err(fs_err(FsOp::WriteStateFile, rf))
                    } else {
                        Err(io::Error::other(format!("bgit mount_nfs failed: {err_msg}")))
                    }
                }
                Err(e) => {
                    shutdown_ref.store(true, Ordering::Release);
                    if let Some(rf) = ready_file {
                        write_file_atomic(rf, format!("err\t{e}\n").as_bytes()).map_err(fs_err(FsOp::WriteStateFile, rf))
                    } else {
                        Err(io::Error::new(e.kind(), format!("bgit failed to spawn /sbin/mount_nfs: {e}")))
                    }
                }
            };
            if reported.is_err() {
                shutdown_ref.store(true, Ordering::Release);
            }
            reported
        })?;

        // Lock-free single-threaded non-blocking event loop over all active NFSv3 TCP clients.
        // One client's socket or protocol failure drops that client only (it is one NFS
        // connection, and the kernel client reconnects); each drop is logged to `vfs.log`.
        let mut conns: Scratch<'_, (TcpStream, Nfs3Conn<'a>)> = Scratch::new_in(alloc);
        let mut rx_chunk = Scratch::with_capacity_in(65_536, alloc);
        with alloc = alloc { rx_chunk.resize(65_536, 0u8); }
        let mut tx_out = Scratch::with_capacity_in(65_536, alloc);
        let mut last_check = Instant::now();
        let mut idle_spins = 0u32;
        let mut dropped_conns = 0u64;
        let mut accept_loop: io::Result<()> = Ok(());
        // A failed diagnostic must not interrupt service or skip joining the mount thread.
        let mut diagnostics = Ok(());
        let mut log = |message: std::fmt::Arguments<'_>| {
            if let Err(e) = writeln!(io::stderr(), "{message}") {
                if diagnostics.is_ok() {
                    diagnostics = Err(e);
                }
            }
        };

        while !shutdown.load(Ordering::Acquire) {
            let mut did_work = false;

            // Accept any pending TCP connections (MOUNTv3 + NFSv3).
            while conns.len() < 64 {
                match listener.accept() {
                    Ok((stream, peer)) => {
                        did_work = true;
                        // A blocking client socket would stall every other client: refuse it.
                        if let Err(e) = stream.set_nonblocking(true).and_then(|()| stream.set_nodelay(true)) {
                            dropped_conns = dropped_conns.saturating_add(1);
                            log(format_args!("bgit vfs: refused client {peer} ({dropped_conns} dropped): socket options: {e}"));
                            continue;
                        }
                        conns.push_in((stream, Nfs3Conn::new(alloc)));
                    }
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                    Err(e) => {
                        log(format_args!("bgit vfs: accept on 127.0.0.1:{port} failed: {e}"));
                        break;
                    }
                }
            }

            // Poll all active connections.
            let now = now_unix_sec();
            let mut i = 0;
            while let Some((stream, conn)) = conns.get_mut(i) {
                let mut drop_conn = false;
                loop {
                    match bstd::safety::eintr_retry(
                        64,
                        || stream.read(rx_chunk.as_mut_slice()),
                        |e| e.kind() == io::ErrorKind::Interrupted,
                    ) {
                        Ok(0) => {
                            drop_conn = true;
                            break;
                        }
                        Ok(n) => {
                            did_work = true;
                            let Some(bytes) = rx_chunk.get(..n) else {
                                log(format_args!("bgit vfs: invalid TCP read length {n}"));
                                drop_conn = true;
                                break;
                            };
                            conn.feed_bytes(bytes);
                            loop {
                                tx_out.clear();
                                let result = with alloc = alloc {
                                    conn.poll(&mut state.vfs, &state.store, now, &mut tx_out)
                                };
                                match result {
                                    Ok(handled) => {
                                        if !tx_out.is_empty() {
                                            if let Err(e) = write_all_nonblocking(
                                                stream,
                                                tx_out.as_slice(),
                                            ) {
                                                log(format_args!("bgit vfs: NFS reply failed: {e}"));
                                                drop_conn = true;
                                                break;
                                            }
                                        }
                                        if handled == 0 {
                                            break;
                                        }
                                    }
                                    Err(e) => {
                                        log(format_args!("bgit vfs: NFS request failed: {e:?}"));
                                        drop_conn = true;
                                        break;
                                    }
                                }
                            }
                            if drop_conn {
                                break;
                            }
                        }
                        Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                        Err(e) => {
                            log(format_args!("bgit vfs: client read failed: {e}"));
                            drop_conn = true;
                            break;
                        }
                    }
                }
                if drop_conn {
                    dropped_conns = dropped_conns.saturating_add(1);
                    if let Ok(peer) = stream.peer_addr() {
                        log(format_args!("bgit vfs: dropped client {peer} ({dropped_conns} dropped)"));
                    } else {
                        log(format_args!("bgit vfs: dropped a closed client ({dropped_conns} dropped)"));
                    }
                    drop(conns.remove_swap(i));
                } else {
                    i += 1;
                }
            }

            if did_work {
                if let Err(e) = state.publish_overlay_if_changed(alloc) {
                    accept_loop = Err(e);
                    shutdown.store(true, Ordering::Release);
                }
                idle_spins = 0;
            } else {
                idle_spins = idle_spins.saturating_add(1);
                if idle_spins < 20 {
                    thread::sleep(Duration::from_micros(100));
                } else {
                    thread::sleep(Duration::from_millis(2));
                }
            }

            if last_check.elapsed() >= Duration::from_millis(250) {
                last_check = Instant::now();
                if state_dir.join("stop").exists() {
                    shutdown.store(true, Ordering::Release);
                } else if mounted.load(Ordering::Acquire) && !is_actively_mounted(&canon_mnt) {
                    shutdown.store(true, Ordering::Release);
                }
            }
        }
        let mounted_result = match mount_thread.join() {
            Ok(r) => r,
            Err(_) => Err(io::Error::other(format!(
                "bgit vfs: the mount_nfs thread for {} panicked",
                canon_mnt.display()
            ))),
        };
        accept_loop.and(mounted_result).and(diagnostics)
    });

    // Registry cleanup runs whether serving failed or not, then the first error is returned.
    registry_cleanup.defuse();
    let cleaned = remove_file_if_present(&state_dir.join("mount.info"), FsOp::RemoveFile)
        .and_then(|()| remove_file_if_present(&state_dir.join("overlay.bgov"), FsOp::RemoveFile))
        .and_then(|()| remove_file_if_present(&state_dir.join("stop"), FsOp::RemoveFile));
    served.and(cleaned)
}

// During early return or unwinding the original error takes priority. Report
// cleanup failures without panicking if the daemon's log is itself unavailable.
fn cleanup_mount_file(path: &Path) {
    if let Err(error) = remove_file_if_present(path, FsOp::RemoveFile) {
        if writeln!(io::stderr(), "bgit vfs: cleanup failed: {error}").is_err() {
            return;
        }
    }
}

fn write_all_nonblocking(stream: &mut TcpStream, mut data: &[u8]) -> io::Result<()> {
    let deadline = Instant::now() + Duration::from_secs(5);
    while !data.is_empty() {
        match stream.write(data) {
            Ok(0) => return Err(io::Error::new(io::ErrorKind::WriteZero, "tcp write zero")),
            Ok(n) => {
                data = data.get(n..).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, format!("invalid TCP write length {n}"))
                })?;
            }
            Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted) => {
                if Instant::now() >= deadline {
                    return Err(io::Error::new(io::ErrorKind::TimedOut, "tcp write timeout"));
                }
                thread::sleep(Duration::from_micros(50));
            }
            Err(e) => return Err(e),
        }
    }
    Ok(())
}
