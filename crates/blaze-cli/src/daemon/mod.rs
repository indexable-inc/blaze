//! A disposable command host. No answer, lease or dirty bit here authorizes a
//! cache hit. Every request still goes through the ordinary command's verifier.

mod client;
mod protocol;
mod server;
#[cfg(test)]
mod tests;
mod watch;
pub(crate) use watch::Shipped;

use std::fs::{self, DirBuilder, Metadata};
use std::io::{self, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, FileTypeExt, MetadataExt, PermissionsExt};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use bstd::boot::{DAEMONIZED_MARKER_VALUE, DEFAULT_DAEMONIZED_MARKER_ENV as RESIDENT};
use bstd::entry::{Error, Status};
use bstd::out::Out;
use bstd::{Cx, Io};
use protocol::{Frame, Decoder, ProtocolError, encode_frame};

const REFUSED: &str = "blazed: incompatible request context, execute locally";

#[derive(Clone)]
struct Endpoint {
    socket: PathBuf,
    store: PathBuf,
    build_id: String,
    store_id: String,
}

fn hex(digest: &[u8; 32]) -> String {
    blaze_hex::encode_array_str(digest, &mut [0; 64]).to_owned()
}

/// Include the mapped image identity as well as the file generation. A
/// replacement at the same pathname must never redirect an old process.
fn current_exe_build_id(version: &str) -> io::Result<String> {
    let file = fs::metadata(std::env::current_exe()?)?;
    let mut hash = blaze_blake3::Hasher::new_derive_key("blazed executable v1");
    hash.update(version.as_bytes());
    let id = bstd::host::build_id_self().ok_or_else(|| io::Error::other("missing mapped executable build ID"))?;
    hash.update(id.as_bytes());
    hash.update(&protocol::PROTOCOL_VERSION.to_le_bytes());
    hash.update(&file.dev().to_le_bytes()).update(&file.ino().to_le_bytes())
        .update(&file.len().to_le_bytes()).update(&file.ctime().to_le_bytes())
        .update(&file.ctime_nsec().to_le_bytes());
    Ok(hex(&hash.finalize()))
}

fn owned(meta: &Metadata) -> io::Result<()> {
    if meta.uid() != blaze_sys::posix::thread::geteuid() {
        return Err(io::Error::new(io::ErrorKind::PermissionDenied, "foreign blazed endpoint"));
    }
    Ok(())
}

fn private_dir(dir: &Path) -> io::Result<Metadata> {
    let meta = dir.symlink_metadata()?;
    if !meta.is_dir() || blaze_core::fs::check_dir_private(dir)? != blaze_core::Access::Alone {
        return Err(io::Error::new(io::ErrorKind::PermissionDenied, format!("untrusted blazed directory {}", dir.display())));
    }
    Ok(meta)
}

fn verify_dir(dir: &Path) -> io::Result<()> {
    if private_dir(dir)?.mode() & 0o7777 != 0o700 {
        return Err(io::Error::new(io::ErrorKind::PermissionDenied, format!("expected private 0700 directory {}", dir.display())));
    }
    Ok(())
}

impl Endpoint {
    fn resolve(version: &str, create: bool) -> io::Result<Self> {
        let var = |key: &str| std::env::var_os(key).map(|s| s.into_string()
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, format!("non-UTF8 {key}")))).transpose();
        let override_home = var(blaze_paths::env_vars::BLAZE_HOME)?;
        let user_home = var(blaze_paths::env_vars::HOME)?;
        let root = crate::store::HomeRoot::resolve(override_home.as_deref(), user_home.as_deref())
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "no BLAZE_HOME or HOME"))?;
        root.split_for_fs().map_err(io::Error::other)?;
        let home = root.store_dir();
        if !home.is_absolute() || home.as_os_str().as_encoded_bytes().split(|&b| b == b'/')
            .any(|part| part == b"." || part == b"..")
        {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected absolute, undotted blaze home"));
        }
        let run = home.join(blaze_paths::home::names::RUN);
        // Reserve the trailing NUL on Darwin before creating anything.
        const ID_LEN: usize = 24;
        if run.as_os_str().len() + "/.sock".len() + ID_LEN >= 104 {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "BLAZE_HOME too long for blazed Unix socket"));
        }
        if create {
            DirBuilder::new().recursive(true).mode(0o700).create(&home)?;
        }
        private_dir(&home)?;
        if create {
            DirBuilder::new().recursive(true).mode(0o700).create(&run)?;
            if private_dir(&run)?.mode() & 0o7777 != 0o700 {
                fs::set_permissions(&run, fs::Permissions::from_mode(0o700))?;
            }
        }
        verify_dir(&run)?;
        let store = home.join(blaze_paths::home::names::STORE);
        if create {
            DirBuilder::new().mode(0o700).recursive(true).create(&store)?;
        }
        private_dir(&store)?;
        let store = store.canonicalize()?;
        let store_id = hex(&blaze_blake3::hash(store.as_os_str().as_encoded_bytes()));
        let build_id = current_exe_build_id(version)?;
        let mut hash = blaze_blake3::Hasher::new_derive_key("blazed socket v1");
        let id = hex(&hash.update(store_id.as_bytes()).update(build_id.as_bytes()).finalize());
        let socket = run.join(format!("{}.sock", &id[..ID_LEN]));
        Ok(Self { socket, store, build_id, store_id })
    }
}

// A crash between bind and chmod leaves a socket in the private run
// directory. Startup may tighten its mode but only the lock holder can
// reclaim the name after a refused connection.
fn secure_socket(path: &Path) -> io::Result<()> {
    let meta = match path.symlink_metadata() {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        result => result?,
    };
    owned(&meta)?;
    if !meta.file_type().is_socket() {
        return Err(io::Error::other("refusing to modify a non-socket"));
    }
    if meta.mode() & 0o7777 != 0o600 {
        fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
    }
    Ok(())
}

fn verify_socket(path: &Path) -> io::Result<()> {
    verify_dir(path.parent().ok_or_else(|| io::Error::other("missing socket directory"))?)?;
    let meta = path.symlink_metadata()?;
    owned(&meta)?;
    if !meta.file_type().is_socket() || meta.mode() & 0o7777 != 0o600 {
        return Err(io::Error::new(io::ErrorKind::PermissionDenied, "expected private 0600 blazed socket"));
    }
    Ok(())
}

fn verify_peer(stream: &UnixStream) -> io::Result<()> {
    let fd = blaze_sys::Fd::new(stream.as_raw_fd());
    if !blaze_sys::posix::net::peer_is_self_uid(fd).map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))? {
        return Err(io::Error::new(io::ErrorKind::PermissionDenied, "foreign blazed peer"));
    }
    Ok(())
}

fn invalid(error: ProtocolError) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, error)
}

fn send(stream: &mut UnixStream, frame: &Frame) -> io::Result<()> {
    let bytes = encode_frame(frame).map_err(invalid)?;
    let mut left = bytes.as_slice();
    let start = Instant::now();
    while !left.is_empty() {
        let budget = Duration::from_millis(500).saturating_sub(start.elapsed());
        if budget.is_zero() {
            return Err(io::ErrorKind::TimedOut.into());
        }
        stream.set_write_timeout(Some(budget))?;
        let n = stream.write(left)?;
        if n == 0 {
            return Err(io::ErrorKind::WriteZero.into());
        }
        left = &left[n..];
    }
    Ok(())
}

fn receive(stream: &mut UnixStream, timeout: Duration) -> io::Result<Frame> {
    use blaze_sys::posix::io::{PollEvents, PollFd, poll};
    use blaze_sys::posix::net::{MsgFlags, recv};
    use blaze_sys::{Errno, Fd, Timespec};

    // Darwin rejects SO_RCVTIMEO after peer close even when a complete
    // reply is queued. Drain readable bytes, including on hangup, and
    // wait only for missing bytes under the original frame deadline.
    let socket = Fd::new(stream.as_raw_fd());
    let mut ready = [PollFd::new(socket, PollEvents::IN)];
    let start = Instant::now();
    let mut decoder = Decoder::default();
    let mut buffer = [0; 8192];
    loop {
        let budget = timeout.saturating_sub(start.elapsed());
        if budget.is_zero() {
            return Err(io::ErrorKind::TimedOut.into());
        }
        let limit = decoder.remaining().min(buffer.len());
        let n = match recv(socket, &mut buffer[..limit], MsgFlags::DONT_WAIT) {
            Ok(n) => n,
            Err(Errno::Intr) => continue,
            Err(Errno::Again) => match poll(&mut ready, Some(Timespec::from_duration(budget))) {
                Ok(0) => return Err(io::ErrorKind::TimedOut.into()),
                Ok(_) | Err(Errno::Intr) => continue,
                Err(error) => return Err(io::Error::other(error)),
            },
            Err(error) => return Err(io::Error::other(error)),
        };
        if n == 0 {
            return Err(invalid(ProtocolError::UnexpectedEof));
        }
        if let (_, Some(frame)) = decoder.feed(&buffer[..n]).map_err(invalid)? {
            return Ok(frame);
        }
    }
}

// The command parser owns everything after the guest separator.
fn eligible(argv: &[String]) -> bool {
    matches!(argv.first().map(String::as_str), Some("check" | "build" | "run" | "test"))
        && !argv.iter().take_while(|word| word.as_str() != "--").any(|s| {
            let flag = s.split_once('=').map_or(s.as_str(), |(name, _)| name);
            s.trim_start().starts_with('{') || flag.starts_with("--internal") || flag.starts_with("--__")
                || matches!(flag,
                    "--no-daemon" | "--help" | "-h" | "--version" | "-V" | "--open" |
                    "-" | "@-" | "--live" | "--hot" | "--watch" | "--interactive" | "--stats" |
                    "--fix" | "--grant" | "--grants" | "--jit" | "--api")
        })
}

// Keep secrets off the wire. Only overlay shell-local presentation,
// directory and transport variables. Other inputs must agree with the resident process
// (including values a proc macro or native library may read directly).
const OVERLAY: &[&str] = &[
    "PWD", "OLDPWD", "_", "COLUMNS", "LINES", "TERM", "NO_COLOR", "CLICOLOR_FORCE",
    "BLAZE_DAEMON", "BLAZE_NO_DAEMON",
];
const ENV_ID: &str = "BLZD_ENV_DIGEST";

// Hash and materialize the fixed entries from the same snapshot. A second
// walk could expose a different environment than the one we authenticated.
struct Environment {
    wire: Vec<(String, String)>,
    fixed: std::collections::BTreeMap<String, String>,
}

fn environment(entries: impl IntoIterator<Item = (std::ffi::OsString, std::ffi::OsString)>) -> io::Result<Environment> {
    let mut pairs = Vec::new();
    let mut fixed = std::collections::BTreeMap::new();
    let mut left = protocol::MAX_FRAME_BYTES;
    for (key, value) in entries {
        if key == RESIDENT {
            continue;
        }
        left = left.checked_sub(key.len()).and_then(|n| n.checked_sub(value.len()))
            .ok_or_else(|| invalid(ProtocolError::OversizedFrame))?;
        let key = key.into_string().map_err(|_| io::Error::other("non-UTF8 environment key"))?;
        // Vars::given holds text only. Refuse before submission if it cannot
        // reproduce the native world's byte-valued get_os lookups.
        let value = value.into_string().map_err(|_| io::Error::other("non-UTF8 environment value"))?;
        if OVERLAY.contains(&key.as_str()) {
            pairs.push((key, value));
        } else if fixed.insert(key, value).is_some() {
            return Err(io::Error::other("duplicate environment key"));
        }
        if fixed.len() + pairs.len() >= protocol::MAX_ENV_ENTRIES {
            return Err(invalid(ProtocolError::TooManyItems));
        }
    }
    let mut hash = blaze_blake3::Hasher::new_derive_key("blazed native environment v1");
    for (key, value) in &fixed {
        hash.update(key.as_bytes()).update(&[0]).update(value.as_bytes()).update(&[0]);
    }
    pairs.push((ENV_ID.into(), hex(&hash.finalize())));
    Ok(Environment { wire: pairs, fixed })
}

fn request_env(local: Environment, subset: &[(String, String)]) -> io::Result<bstd::env::Vars> {
    let Some((digest, overlay)) = subset.split_last() else {
        return Err(io::Error::other(REFUSED));
    };
    if Some(digest) != local.wire.last() || overlay.len() > OVERLAY.len() {
        return Err(io::Error::other(REFUSED));
    }
    let mut vars: Vec<_> = local.fixed.into_iter().collect();
    let mut seen = std::collections::BTreeSet::new();
    for (key, value) in overlay {
        if !OVERLAY.contains(&key.as_str()) || !seen.insert(key) || value.contains('\0') {
            return Err(io::Error::other(REFUSED));
        }
        vars.push((key.clone(), value.clone()));
    }
    vars.push((RESIDENT.into(), DAEMONIZED_MARKER_VALUE.into()));
    Ok(bstd::env::Vars::given(vars))
}

struct Request {
    cwd: PathBuf,
    argv: Vec<String>,
    env_subset: Vec<(String, String)>,
    tty_cols: Option<u16>,
    color: bool,
    coverage: std::sync::Arc<std::sync::Mutex<watch::Coverage>>,
}

enum ClientDispatch {
    Direct,
    Exit(i32),
}

/// Invoked after bstd has decoded the actual loader argv and installed the
/// command interrupt guard. The callback bypasses this hook on reentry.
pub(super) fn dispatch(
    os: &'static bstd::entry::Os,
    io: &Io,
    args: &bstd::args::Args,
    heap: bstd::mem::Heap,
    version: &str,
    run: impl Fn(&Cx, Io, bstd::args::Args, bstd::mem::Heap, (&Out, &Out)) -> Result<Status, Error>,
) -> Result<Option<Status>, Error> {
    if args.get(1) != Some("daemon") {
        return match client::try_run_via_daemon(args, version)? {
            ClientDispatch::Direct => Ok(None),
            ClientDispatch::Exit(code) => Ok(Some(Status(u8::try_from(code)?))),
        };
    }
    client::control(args, version, |endpoint, idle| {
        let host = io.need_host().map_err(io::Error::other)?;
        server::serve(os, endpoint, idle, |request, output, descriptors| protocol::with_stdio(descriptors, || {
            let argv = core::iter::once("blaze".to_owned()).chain(request.argv.iter().cloned()).collect();
            let world = bstd::io::NativeWorld {
                root: &request.cwd,
                threads: host.cores().get().clamp(1, 8),
                env: environment(std::env::vars_os())
                    .and_then(|local| request_env(local, &request.env_subset))
                    .map_err(|_| io::Error::other(server::Refused))?,
                args: bstd::args::ArgList::given(argv),
                host_name: host.name(),
                seed: None,
                above: u8::MAX,
                limits: io.limits(),
            };
            let child = Io::native_in_heap(os, world, heap)
                .map_err(|_| io::Error::other(server::Refused))?;
            let (out, err) = output.sinks(&request, heap);
            let args = child.need_args().map_err(|_| io::Error::other(server::Refused))?;
            // The sandbox resolves relative checkout names with realpath.
            // Only the serialized command may own the process cwd. On unwind
            // serve discards the entire daemon before accepting another client.
            std::env::set_current_dir(&request.cwd).map_err(|_| io::Error::other(server::Refused))?;
            let code = watch::in_request(request, || {
                run_request(child, &out, &err, |cx, child| run(cx, child, args, heap, (&out, &err)))
            });
            std::env::set_current_dir("/").expect("blazed cannot release request cwd");
            Ok(i32::from(code))
        }))
    })?;
    Ok(Some(Status::OK))
}

// Each command owns a threaded root and drains it before releasing its
// cwd and descriptors. Io::cx alone always runs scopes inline.
fn run_request(child: Io, out: &Out, err: &Out, command: impl FnOnce(&Cx, Io) -> Result<Status, Error>) -> u8 {
    let bstd::entry::Exit(Status(code)) = bstd::entry::run_io(Ok(child), |cx, child| -> io::Result<Status> {
        let result = command(cx, child);
        out.flush(cx).map_err(io::Error::other)?;
        if let Err(error) = &result {
            err.write_all(cx, format!("error: {error}\n").as_bytes()).map_err(io::Error::other)?;
        }
        err.flush(cx).map_err(io::Error::other)?;
        Ok(result.unwrap_or(Status::FAILED))
    });
    code
}
