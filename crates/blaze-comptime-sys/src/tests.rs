//! THE SIMULATION: drawn sequences of C-level calls (open, read, lseek, dup, close, chdir,
//! getenv, setenv) drive the [`Sys`] machine over the real wire against a model host (a few
//! files under `/pkg`, a few variables), and an oracle written apart from the layer checks:
//!
//! - a read gives exactly the model file's bytes from the description's offset, which `dup`
//!   shares;
//! - a relative path is the working directory joined (`chdir` included), resolved lexically;
//! - each variable crosses as `Env` at most once, and a variable the run set is answered from
//!   the run's own value without crossing.
//!
//! Controls plant the four bugs of plant.rs. The table's order and the `mmap` rule are checked
//! apart.

use core::fmt;
use std::{format, string::String, vec, vec::Vec as StdVec};

use blaze_comptime::wire::{read_call, split_frame, write_answer};
use blaze_comptime::{Answer, Call, FileKind, GuestEffect, GuestEvent, Nanos, SysError, Want, WireLimits, Words};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_own::planted::Planted;
use blaze_sim::{Broken, Config, Tape, check, controls};

use crate::{Errno, Fd, Limits, Os, Ret, Sys, SysOpts, SysPlant, SysState};

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

#[cfg(feature = "child")]
pub(crate) fn open_for_child_read() -> (Sys<'static>, Fd) {
    let mut host = Host::default();
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: Limits { page: 16384, .. }, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    sys.open(crate::consts(Os::Mac).at_fdcwd, b"a.txt", 0).unwrap();
    let fd = Fd(drive_int(&mut sys, &mut host));
    (sys, fd)
}

// The model emits listings in this order, which must be bytewise sorted.
const FILES: [(&str, &[u8]); 3] = [("/pkg/a.txt", b"alpha bytes"), ("/pkg/src/b.rs", b""), ("/pkg/src/lib.rs", b"fn f() {}\n")];
const DIRS: [&str; 2] = ["/pkg", "/pkg/src"];
const SPELLED: [&str; 8] = ["a.txt", "src/lib.rs", "lib.rs", "./b.rs", "src/../a.txt", "/pkg/src/lib.rs", "missing", "../a.txt"];
const VARS: [(&str, Option<&str>); 3] = [("HOME", Some("/home")), ("OUT_DIR", None), ("TARGET", Some("aarch64"))];

#[derive(Clone, Debug)]
enum Op {
    Open(usize),
    Read { fd: usize, len: usize },
    Seek { fd: usize, to: i64 },
    Dup(usize),
    Close(usize),
    Chdir(usize),
    Getenv(usize),
    Setenv(usize),
}

#[derive(Clone, Debug)]
enum SysBroken {
    Open { path: String, expected: bool, got: String },
    Read { fd: i32, expected: StdVec<u8>, got: StdVec<u8> },
    Env { name: &'static str, expected: Option<String>, got: Option<String> },
    EnvAsked { name: String, times: usize },
}

impl fmt::Display for SysBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

blaze_sim::plants! {
    impl SysPlant breaks SysBroken {
        None,
        CwdIgnored => SysBroken::Open { .. },
        ReadPastEnd => SysBroken::Read { .. },
        DupCopies => SysBroken::Read { .. },
        EnvAskedTwice => SysBroken::EnvAsked { .. } | SysBroken::Env { .. },
    }
}

fn harness(what: impl fmt::Debug) -> Broken<SysBroken> {
    Broken::Harness(format!("{what:?}"))
}

/// The model host: answers from FILES, DIRS and VARS, counting `Env` asks.
#[derive(Default)]
struct Host {
    env_asks: StdVec<String>,
    no_cwd: bool,
    reject_forward: bool,
    env_all_calls: usize,
    listing: Option<StdVec<u8>>,
    truncation_calls: Option<StdVec<String>>,
}

type Reply = LinearGuard<Vec<u8>, fn(Vec<u8>)>;

impl Host {
    fn answer(&mut self, body: &[u8]) -> Result<Reply, Broken<SysBroken>> {
        let call = read_call(body, WireLimits::SHIPPED).map_err(harness)?;
        let listing: StdVec<u8>;
        let answer = match call {
            Call::Hello { protocol } => {
                if protocol != blaze_comptime::PROTOCOL {
                    return Err(harness(call));
                }
                Answer::Hello { protocol }
            }
            Call::Cwd => Answer::Value { value: (!self.no_cwd).then_some(&b"/pkg"[..]) },
            Call::Args => Answer::Words { words: Words::new(b"prog\0").ok_or_else(|| harness("words"))? },
            Call::EnvAll => {
                self.env_all_calls += 1;
                Answer::Words { words: Words::new(b"HOME=/home\0KEEP=1\0").unwrap() }
            }
            Call::Look { path, want } => {
                if let Some(seen) = &mut self.truncation_calls {
                    seen.push(format!("Look({:?}, {want:?})", core::str::from_utf8(path).unwrap()));
                }
                let file = FILES.iter().find(|(p, _)| p.as_bytes() == path);
                let dir = DIRS.iter().any(|d| d.as_bytes() == path);
                match (want, file, dir) {
                    (Want::Stat, None, false) if self.truncation_calls.is_some() && path == b"/out/b" => {
                        Answer::Stat { kind: FileKind::File, len: 1024 }
                    }
                    (Want::Read, Some((_, bytes)), _) => Answer::File { bytes },
                    (Want::Stat, Some((_, bytes)), _) => Answer::Stat {
                        kind: FileKind::File,
                        len: u64::try_from(bytes.len()).map_err(harness)?,
                    },
                    (Want::Read, None, true) => Answer::Error(SysError::IsADir),
                    (Want::Stat, None, true) => Answer::Stat { kind: FileKind::Dir, len: 0 },
                    (Want::List, None, true) => {
                        let mut names = StdVec::new();
                        let prefix = format!("{}/", core::str::from_utf8(path).map_err(harness)?);
                        for (p, _) in FILES {
                            if let Some(rest) = p.strip_prefix(prefix.as_str()) {
                                if !rest.contains('/') {
                                    names.extend_from_slice(rest.as_bytes());
                                    names.push(0);
                                }
                            }
                        }
                        listing = self.listing.take().unwrap_or(names);
                        Answer::Listing { names: Words::new(&listing).ok_or_else(|| harness("listing"))? }
                    }
                    (Want::List, Some(_), _) => Answer::Error(SysError::NotADir),
                    (Want::Read | Want::Stat | Want::List, None, false) => Answer::Error(SysError::NotFound),
                }
            }
            Call::Spawn { cwd, .. } => {
                assert_eq!(cwd, b"/pkg/src");
                Answer::Spawned { status: -9, stdout: b"123", stderr: b"45" }
            }
            Call::Write { .. } if self.reject_forward => Answer::Error(SysError::NoSpace),
            Call::Env { name } => {
                let name = String::from_utf8_lossy(name).into_owned();
                let value = VARS.iter().find(|(n, _)| *n == name).and_then(|(_, v)| *v);
                self.env_asks.push(name);
                Answer::Value { value: value.map(str::as_bytes) }
            }
            Call::SetLen { path, len } => {
                if let Some(seen) = &mut self.truncation_calls {
                    seen.push(format!("SetLen({:?}, {len})", core::str::from_utf8(path).unwrap()));
                }
                Answer::Done
            }
            Call::WriteFile { path, .. } => {
                if let Some(seen) = &mut self.truncation_calls {
                    seen.push(format!("WriteFile({:?})", core::str::from_utf8(path).unwrap()));
                }
                Answer::Done
            }
            Call::Write { .. } => Answer::Done,
            Call::Clock { .. } | Call::Random { .. } | Call::CreateDir { .. } | Call::Remove { .. }
            | Call::Rename { .. } | Call::Sleep { .. } | Call::Thread | Call::Socket | Call::Bridge { .. }
            | Call::TrackEnv { .. } | Call::TrackPath { .. } | Call::Return { .. } | Call::Exit { .. }
            | Call::Denied { .. } => return Err(harness(call)),
        };
        let mut out: Reply = LinearGuard::new(Vec::new(), |bytes| bytes.drop_with(heap()));
        with alloc = heap() { write_answer(&answer, &mut out, WireLimits::SHIPPED).map_err(harness)?; }
        let (body, end) = split_frame(&out, WireLimits::SHIPPED).map_err(harness)?.ok_or_else(|| harness("no frame"))?;
        let len = body.len();
        out.copy_within(end - len..end, 0);
        out.truncate(len);
        Ok(out)
    }
}

/// Drives the call in flight (or the start) to its end.
fn drive<P: Planted<SysPlant>>(sys: &mut Sys<'_, P>, host: &mut Host) -> Result<Option<Result<Ret, Errno>>, Broken<SysBroken>> {
    loop {
        match sys.state() {
            SysState::Done => return Ok(Some(sys.result().map_err(harness)?)),
            SysState::Ready => return Ok(None),
            SysState::Starting | SysState::Asking => {
                let frame = match sys.next_effect() {
                    Some(GuestEffect::Send { frame }) => frame.to_vec(),
                    None => return Err(harness("asking, with nothing to send")),
                };
                let (body, _) = split_frame(&frame, WireLimits::SHIPPED).map_err(harness)?.ok_or_else(|| harness("no frame"))?;
                let reply = host.answer(body)?;
                sys.step(Nanos(0), GuestEvent::Frame(&reply)).map_err(harness)?;
            }
            state @ (SysState::Ended { .. } | SysState::Broken) => return Err(harness(state)),
        }
    }
}

fn int(ret: Option<Result<Ret, Errno>>) -> Result<i64, Errno> {
    match ret {
        Some(Ok(Ret::Int(n))) => Ok(n),
        Some(Ok(Ret::Stat(_) | Ret::Nanos(_) | Ret::Env(_) | Ret::Scratch | Ret::State)) => Err(Errno::Io),
        Some(Err(errno)) => Err(errno),
        None => Err(Errno::Io),
    }
}

fn drive_int(sys: &mut Sys<'_>, host: &mut Host) -> i32 {
    i32::try_from(int(drive(sys, host).unwrap()).unwrap()).expect("descriptor or PID must fit a C int")
}

/// The model's lexical join, written apart from sys.rs.
fn join(cwd: &str, spelled: &str) -> String {
    let full = if spelled.starts_with('/') { String::from(spelled) } else { format!("{cwd}/{spelled}") };
    let mut parts: StdVec<&str> = StdVec::new();
    for part in full.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    format!("/{}", parts.join("/"))
}

/// One open description in the model.
struct Desc {
    bytes: &'static [u8],
    at: usize,
}

fn case(tape: &Tape, plant: impl Planted<SysPlant>) -> Result<(), Broken<SysBroken>> {
    let ops = tape.vec(0..=20, "ops", |t| match t.index(8, "op") {
        0 => Op::Open(t.index(SPELLED.len(), "path")),
        1 => Op::Read { fd: t.index(6, "fd"), len: t.int_in(0usize..=8, "len") },
        2 => Op::Seek { fd: t.index(6, "fd"), to: t.int_in(0i64..=12, "to") },
        3 => Op::Dup(t.index(6, "fd")),
        4 => Op::Close(t.index(6, "fd")),
        5 => Op::Chdir(t.index(DIRS.len(), "dir")),
        6 => Op::Getenv(t.index(VARS.len(), "var")),
        _ => Op::Setenv(t.index(VARS.len(), "var")),
    });
    let mut host = Host::default();
    let mut sys = Sys::new_planted(SysOpts { os: Os::Mac, limits: Limits { page: 16384, .. }, alloc: heap(), .. }, plant);
    drive(&mut sys, &mut host)?;
    // The model: descriptor numbers to descriptions (shared by dup), the cwd, the overlay.
    let mut fds: StdVec<Option<usize>> = vec![None, None, None];
    let mut descs: StdVec<Desc> = StdVec::new();
    let mut cwd = String::from("/pkg");
    let mut overlay: StdVec<(&'static str, &'static str)> = StdVec::new();
    for op in ops {
        match op {
            Op::Open(at) => {
                let path = join(&cwd, SPELLED[at]);
                let file = FILES.iter().find(|(p, _)| *p == path);
                sys.open(-2, SPELLED[at].as_bytes(), 0).map_err(harness)?;
                let got = int(drive(&mut sys, &mut host)?);
                match (file, got) {
                    (Some((_, bytes)), Ok(fd)) => {
                        let fd = usize::try_from(fd).map_err(harness)?;
                        while fds.len() <= fd {
                            fds.push(None);
                        }
                        descs.push(Desc { bytes, at: 0 });
                        fds[fd] = Some(descs.len() - 1);
                    }
                    // A directory opens too (a stub): the model tracks no bytes for it.
                    (None, Ok(fd)) if DIRS.contains(&path.as_str()) => {
                        sys.close(Fd(i32::try_from(fd).map_err(harness)?)).map_err(harness)?;
                    }
                    (None, Err(Errno::NoEnt)) => {}
                    (file, got) => {
                        return Err(Broken::Oracle(SysBroken::Open { path, expected: file.is_some(), got: format!("{got:?}") }));
                    }
                }
            }
            Op::Read { fd, len } => {
                let mut buf = vec![0u8; len];
                let raw_fd = i32::try_from(fd).map_err(harness)?;
                let got = sys.read(Fd(raw_fd), &mut buf, None);
                match fds.get(fd).copied().flatten() {
                    Some(at) => {
                        let desc = &mut descs[at];
                        let start = desc.at.min(desc.bytes.len());
                        let end = (start + len).min(desc.bytes.len());
                        let expected = desc.bytes[start..end].to_vec();
                        desc.at += expected.len();
                        let got = buf[..got.map_err(harness)?].to_vec();
                        if got != expected {
                            return Err(Broken::Oracle(SysBroken::Read { fd: raw_fd, expected, got }));
                        }
                    }
                    None if fd < 3 => {}
                    None => {
                        if got != Err(Errno::BadF) {
                            return Err(harness(format!("read of closed {fd}: {got:?}")));
                        }
                    }
                }
            }
            Op::Seek { fd, to } => {
                let got = sys.lseek(Fd(i32::try_from(fd).map_err(harness)?), to, 0);
                if let Some(at) = fds.get(fd).copied().flatten() {
                    descs[at].at = usize::try_from(to).map_err(harness)?;
                    if got != Ok(u64::try_from(to).map_err(harness)?) {
                        return Err(harness(format!("lseek {fd} {to}: {got:?}")));
                    }
                }
            }
            Op::Dup(fd) => {
                if let Some(at) = fds.get(fd).copied().flatten() {
                    let new = sys.dup(Fd(i32::try_from(fd).map_err(harness)?), 0).map_err(harness)?;
                    let new = usize::try_from(new.0).map_err(harness)?;
                    while fds.len() <= new {
                        fds.push(None);
                    }
                    fds[new] = Some(at);
                }
            }
            Op::Close(fd) => {
                if fd >= 3 && fds.get(fd).copied().flatten().is_some() {
                    sys.close(Fd(i32::try_from(fd).map_err(harness)?)).map_err(harness)?;
                    fds[fd] = None;
                }
            }
            Op::Chdir(at) => {
                sys.chdir(DIRS[at].as_bytes()).map_err(harness)?;
                int(drive(&mut sys, &mut host)?).map_err(harness)?;
                cwd = String::from(DIRS[at]);
            }
            Op::Getenv(at) => {
                let name = VARS[at].0;
                sys.getenv(name.as_bytes()).map_err(harness)?;
                let got = match drive(&mut sys, &mut host)? {
                    Some(Ok(Ret::Env(Some(value)))) => {
                        let value = sys.env_value(value).ok_or_else(|| harness("env value"))?;
                        Some(String::from_utf8_lossy(&value[..value.len() - 1]).into_owned())
                    }
                    Some(Ok(Ret::Env(None))) => None,
                    other => return Err(harness(other)),
                };
                let expected = match overlay.iter().rev().find(|(n, _)| *n == name) {
                    Some((_, value)) => Some(String::from(*value)),
                    None => VARS[at].1.map(String::from),
                };
                if got != expected {
                    return Err(Broken::Oracle(SysBroken::Env { name, expected, got }));
                }
            }
            Op::Setenv(at) => {
                let name = VARS[at].0;
                sys.setenv(name.as_bytes(), Some(b"set-by-run"), true).map_err(harness)?;
                overlay.push((name, "set-by-run"));
            }
        }
    }
    for (name, _) in VARS {
        let times = host.env_asks.iter().filter(|asked| asked.as_str() == name).count();
        if times > 1 {
            return Err(Broken::Oracle(SysBroken::EnvAsked { name: String::from(name), times }));
        }
    }
    Ok(())
}

#[test]
fn the_layer_answers_reads_paths_and_variables_as_the_model_does() {
    check(Config::cases(3000), |tape| case(tape, blaze_own::planted::NoPlant));
}

#[test]
fn every_layer_plant_is_caught_by_its_invariant() {
    controls(Config::cases(3000), |tape, plant: SysPlant| case(tape, plant));
}

#[test]
fn the_table_is_sorted_and_found_by_name() {
    for pair in crate::NAMES.windows(2) {
        assert!(pair[0].c.as_bytes() < pair[1].c.as_bytes(), "{} before {}", pair[0].c, pair[1].c);
    }
    assert!(crate::find("open", Os::Mac).is_ok());
    assert!(matches!(crate::find("ptrace", Os::Linux), Err(crate::BindRefused { why: crate::Unbound::NotInTable, .. })));
    assert!(matches!(crate::find("statx", Os::Mac), Err(crate::BindRefused { why: crate::Unbound::OtherSystem { .. }, .. })));
}

#[test]
fn only_anonymous_private_memory_without_execution_is_mapped() {
    let (mac, linux) = (crate::MAC, crate::LINUX);
    let anon = |c: crate::Consts| c.map_private | c.map_anon;
    assert_eq!(crate::mmap_allowed(Os::Mac, 3, anon(mac), -1), Ok(()));
    assert_eq!(crate::mmap_allowed(Os::Linux, 0, anon(linux) | 0x20000, -1), Ok(()));
    assert_eq!(crate::mmap_allowed(Os::Mac, 7, anon(mac), -1), Err(Errno::Perm));
    assert_eq!(crate::mmap_allowed(Os::Mac, 3, anon(mac) | mac.map_fixed, -1), Err(Errno::Perm));
    assert_eq!(crate::mmap_allowed(Os::Mac, 3, anon(mac) | 0x800, -1), Err(Errno::Perm));
    assert_eq!(crate::mmap_allowed(Os::Linux, 1, linux.map_private, 3), Err(Errno::Perm));
    assert_eq!(crate::mmap_allowed(Os::Linux, 3, linux.map_shared | linux.map_anon, -1), Err(Errno::Perm));
    assert_eq!(crate::mprotect_allowed(4), Err(Errno::Perm));
}

#[test]
fn emfile_does_not_leak_held_bytes() {
    let mut host = Host::default();
    // `most_held = 22` allows the cap check (`11 + 11 <= 22`) to pass so `install` hits EMFILE.
    let limits = Limits { most_fds: 4, most_file: 64, most_held: 22, page: 16384, .. };
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();

    // fd 3 takes 11 bytes (`/pkg/a.txt`).
    sys.open(-2, b"a.txt", 0).unwrap();
    let fd3 = int(drive(&mut sys, &mut host).unwrap()).unwrap();
    assert_eq!(fd3, 3);

    // Repeated opens hit EMFILE (fds 0..4 are full); if `held` leaked on the first EMFILE,
    // the second open would fail with EFBIG instead of EMFILE.
    for _ in 0..3 {
        sys.open(-2, b"a.txt", 0).unwrap();
        assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Err(Errno::MFile));
    }

    // Close fd 3: held bytes must be 0, so reopening fits cleanly.
    sys.close(Fd(i32::try_from(fd3).unwrap())).unwrap();
    sys.open(-2, b"a.txt", 0).unwrap();
    let reopened = int(drive(&mut sys, &mut host).unwrap()).unwrap();
    assert_eq!(reopened, 3);
}

#[test]
fn out_write_ftruncate_and_pipe_enforce_caps_and_compact() {
    let mut host = Host::default();
    let limits = Limits { most_file: 16, most_held: 20, page: 16384, .. };
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();

    // Open an output file via O_CREAT | O_TRUNC | O_RDWR.
    let c = crate::MAC;
    sys.open(c.at_fdcwd, b"/out/f", c.o_rdwr | c.o_creat | c.o_trunc).unwrap();
    let fd = Fd(drive_int(&mut sys, &mut host));

    // Checked overflow on write offset returns EFBIG.
    sys.write(fd, b"abc", Some(u64::MAX - 1)).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Err(Errno::FBig));

    // Exceeding `most_file` on write and ftruncate returns EFBIG.
    sys.write(fd, &[1u8; 17], None).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Err(Errno::FBig));
    sys.ftruncate(fd, 17).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Err(Errno::FBig));

    // Write 12 bytes to file (held = 12).
    sys.write(fd, &[7u8; 12], None).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(12));

    // Pipe write respects `most_held` (12 + 9 > 20 -> EFBIG; 12 + 8 <= 20 -> Ok).
    let (pr, pw) = sys.pipe().unwrap();
    sys.write(pw, &[2u8; 9], None).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Err(Errno::FBig));

    // Repeated write + read of 8 bytes compacts consumed prefix and releases `held` back to 12.
    let mut buf = [0u8; 8];
    for i in 0u8..10 {
        sys.write(pw, &[i; 8], None).unwrap();
        assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(8));
        assert_eq!(sys.read(pr, &mut buf, None), Ok(8));
        assert_eq!(buf, [i; 8]);
    }

    // The pipe's bytes count toward the cap until the last reader closes.
    let duplicate = sys.dup(pr, 0).unwrap();
    sys.write(pw, &[9u8; 8], None).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(8));
    sys.close(pr).unwrap();
    sys.ftruncate(fd, 16).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Err(Errno::FBig));
    sys.close(duplicate).unwrap();
    // Now ftruncate(fd, 16) fits within most_held (16 <= 20)!
    sys.ftruncate(fd, 16).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(0));
    sys.close(pw).unwrap();
    sys.close(fd).unwrap();
}

#[test]
fn setenv_updates_in_place_respects_overwrite_false_and_invalidates_environ() {
    let mut host = Host::default();
    let limits = Limits { most_env: 2, page: 16384, .. };
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();

    // Fetch environ first so `env_all` is populated.
    sys.environ().unwrap();
    drive(&mut sys, &mut host).unwrap().unwrap().unwrap();
    assert_eq!(host.env_all_calls, 1);
    assert!(sys.environ_words().is_some());

    // `overwrite = false` respects a variable already present in `env_all`.
    sys.setenv(b"HOME", Some(b"/other"), false).unwrap();
    assert!(sys.environ_words().is_some(), "no-op setenv must not invalidate env_all");

    // Repeated `setenv` on the same key updates in place and never exhausts `most_env = 2`.
    for i in 0..20 {
        let val = format!("v{i}");
        sys.setenv(b"K", Some(val.as_bytes()), true).unwrap();
    }
    assert!(sys.environ_words().is_none(), "mutating setenv must invalidate env_all");

    // `overwrite = false` does not overwrite an existing overlay variable.
    sys.setenv(b"K", Some(b"ignored"), false).unwrap();
    sys.getenv(b"K").unwrap();
    let Ret::Env(Some(at)) = drive(&mut sys, &mut host).unwrap().unwrap().unwrap() else { panic!() };
    assert_eq!(sys.env_value(at), Some(&b"v19\0"[..]));

    // Unset `HOME`, re-fetch `environ()`, and verify merged words contain `KEEP=1`, `K=v19`, not `HOME`.
    sys.setenv(b"HOME", None, true).unwrap();
    sys.environ().unwrap();
    drive(&mut sys, &mut host).unwrap().unwrap().unwrap();
    assert_eq!(host.env_all_calls, 2);
    let words: StdVec<&[u8]> = sys.environ_words().unwrap().split_inclusive(|b| *b == 0).collect();
    assert!(words.contains(&&b"KEEP=1\0"[..]));
    assert!(words.contains(&&b"K=v19\0"[..]));
    assert!(!words.iter().any(|w| w.starts_with(b"HOME=")));
}

#[test]
fn readdir_is_o1_and_rewinddir_resets_cursor() {
    let mut listing = StdVec::new();
    for i in 0..500u32 {
        listing.extend_from_slice(format!("entry_{i:04}").as_bytes());
        listing.push(0);
    }

    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: Limits { page: 16384, .. }, alloc: heap(), .. });
    let mut host = Host { listing: Some(listing), ..Host::default() };
    drive(&mut sys, &mut host).unwrap();

    sys.opendir(b"/pkg").unwrap();
    let fd = Fd(drive_int(&mut sys, &mut host));

    let read_all = |sys: &mut Sys<'_>| -> StdVec<(StdVec<u8>, u64, u64)> {
        let mut out = StdVec::new();
        while let Some(ent) = sys.readdir(fd).unwrap() {
            assert_ne!(ent.ino, 0);
            out.push((ent.name.to_vec(), ent.ino, ent.at));
        }
        out
    };
    let first = read_all(&mut sys);
    assert_eq!(first.len(), 502);
    assert_eq!(first[0].0, b".\0");
    assert_eq!(first[1].0, b"..\0");
    assert_eq!(first[2].0, b"entry_0000\0");
    assert_eq!(first[501].0, b"entry_0499\0");
    assert_eq!(first[501].2, 501);
    assert!(first.windows(2).all(|pair| pair[0].1 != pair[1].1));

    sys.rewinddir(fd).unwrap();
    let second = read_all(&mut sys);
    assert_eq!(first, second);
    sys.close(fd).unwrap();
}

#[test]
fn open_trunc_uses_stat_and_single_rtt_setlen() {
    let mut host = Host { truncation_calls: Some(StdVec::new()), ..Host::default() };
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: Limits { page: 16384, .. }, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();

    let c = crate::MAC;
    // O_WRONLY | O_CREAT | O_TRUNC collapses to a single SetLen(0) round trip.
    host.truncation_calls.as_mut().unwrap().clear();
    sys.open(c.at_fdcwd, b"/out/a", c.o_wronly | c.o_creat | c.o_trunc).unwrap();
    let fd1 = Fd(drive_int(&mut sys, &mut host));
    assert_eq!(host.truncation_calls.as_ref().unwrap().as_slice(), &["SetLen(\"/out/a\", 0)"]);

    // O_WRONLY | O_TRUNC (without O_CREAT) uses Want::Stat, never Want::Read, then SetLen(0).
    host.truncation_calls.as_mut().unwrap().clear();
    sys.open(c.at_fdcwd, b"/out/b", c.o_wronly | c.o_trunc).unwrap();
    let fd2 = Fd(drive_int(&mut sys, &mut host));
    assert_eq!(host.truncation_calls.as_ref().unwrap().as_slice(), &["Look(\"/out/b\", Stat)", "SetLen(\"/out/b\", 0)"]);

    sys.close(fd1).unwrap();
    sys.close(fd2).unwrap();
}

#[test]
fn actions_destroy_reclaims_slot() {
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: Limits { page: 16384, .. }, alloc: heap(), .. });
    let a = sys.actions_new();
    sys.actions_dup2(a, 1, 2).unwrap();
    sys.actions_chdir(a, b"/pkg").unwrap();
    sys.actions_chdir(a, b"/another/path").unwrap();
    sys.actions_destroy(a).unwrap();
    assert_eq!(sys.actions_destroy(a), Err(Errno::Inval));
    assert_eq!(sys.actions_dup2(a, 1, 2), Err(Errno::Inval));
    assert_eq!(sys.actions_chdir(a, b"/gone"), Err(Errno::Inval));
    assert_eq!(sys.actions_new(), a, "freed actions slot must be reused");
}

#[test]
fn exported_c_names_cover_every_non_own_table_row_for_host_os() {
    fn check_os(os: Os, exported: &[&str], unexported: &[(&str, &str)]) {
        for pair in exported.windows(2) {
            assert!(
                pair[0].as_bytes() < pair[1].as_bytes(),
                "{os:?}: EXPORTED_C_NAMES not strictly sorted: {} before {}",
                pair[0],
                pair[1]
            );
        }

        for &name in exported {
            let row = crate::find(name, os).unwrap_or_else(|e| panic!("{os:?}: exported `{name}` missing from table: {e}"));
            assert!(
                !matches!(row.how, crate::How::Own | crate::How::Data),
                "{os:?}: exported `{name}` must not be Own or Data (got {:?})",
                row.how
            );
            assert!(crate::is_exported_c_name(name, os));
            #[cfg(feature = "child")]
            assert!(
                crate::child::function(name).is_some(),
                "{os:?}: exported `{name}` has no child::function implementation"
            );
        }

        for row in crate::NAMES {
            if !row.on.has(os) {
                continue;
            }
            if row.how == crate::How::Own {
                assert!(
                    !crate::is_exported_c_name(row.c, os),
                    "{os:?}: How::Own symbol `{}` must never be statically overridden",
                    row.c
                );
                continue;
            }
            if crate::is_exported_c_name(row.c, os) {
                continue;
            }
            let doc = unexported.iter().find(|(name, _)| *name == row.c);
            assert!(
                doc.is_some_and(|(_, why)| !why.is_empty()),
                "{os:?}: non-Own table symbol `{}` ({:?}) missing from EXPORTED_C_NAMES and UNEXPORTED_NON_OWN_NAMES",
                row.c,
                row.how
            );
        }

        for &(name, why) in unexported {
            assert!(!why.is_empty(), "{os:?}: empty exclusion reason for `{name}`");
            let row = crate::find(name, os).unwrap_or_else(|e| panic!("{os:?}: unexported `{name}` not in table: {e}"));
            assert_ne!(row.how, crate::How::Own, "{os:?}: `{name}` is How::Own, not non-Own");
            assert!(!crate::is_exported_c_name(name, os), "{os:?}: `{name}` listed as both exported and unexported");
        }
    }

    check_os(Os::Mac, crate::EXPORTED_C_NAMES_MAC, crate::UNEXPORTED_NON_OWN_NAMES_MAC);
    check_os(Os::Linux, crate::EXPORTED_C_NAMES_LINUX, crate::UNEXPORTED_NON_OWN_NAMES_LINUX);

    let host_os = if cfg!(target_os = "macos") { Os::Mac } else { Os::Linux };
    assert_eq!(crate::EXPORTED_C_NAMES, crate::exported_c_names(host_os));
    assert!(crate::is_exported_c_name("open", host_os));
    assert!(crate::is_exported_c_name("getenv", host_os));
    assert!(!crate::is_exported_c_name("malloc", host_os));
    assert!(!crate::is_exported_c_name("ptrace", host_os));
}

#[test]
fn in_memory_round_trip_open_read_stat_getenv_through_sys_and_host() {
    let os = if cfg!(target_os = "macos") { Os::Mac } else { Os::Linux };
    let at_fdcwd = crate::consts(os).at_fdcwd;
    let mut host = Host::default();
    let mut sys = Sys::new(SysOpts { os, limits: Limits { page: 16384, .. }, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();

    // `stat`: file, directory, and missing path.
    sys.stat(at_fdcwd, b"a.txt").unwrap();
    let Ret::Stat(file_stat) = drive(&mut sys, &mut host).unwrap().unwrap().unwrap() else {
        panic!("expected Ret::Stat for a.txt");
    };
    assert_eq!(file_stat.kind, crate::Kind::File);
    assert_eq!(file_stat.len, 11);
    assert_ne!(file_stat.ino, 0);

    sys.stat(at_fdcwd, b"src").unwrap();
    let Ret::Stat(dir_stat) = drive(&mut sys, &mut host).unwrap().unwrap().unwrap() else {
        panic!("expected Ret::Stat for src");
    };
    assert_eq!(dir_stat.kind, crate::Kind::Dir);
    assert_eq!(dir_stat.len, 0);

    sys.stat(at_fdcwd, b"missing").unwrap();
    assert_eq!(drive(&mut sys, &mut host).unwrap().unwrap(), Err(Errno::NoEnt));

    // `open` + `read` + `fstat` + `close`.
    sys.open(at_fdcwd, b"a.txt", 0).unwrap();
    let fd = Fd(drive_int(&mut sys, &mut host));
    assert!(fd.0 >= 3);

    let mut buf = [0u8; 32];
    let n = sys.read(fd, &mut buf, None).unwrap();
    assert_eq!(&buf[..n], b"alpha bytes");
    assert_eq!(sys.fstat(fd), Ok(file_stat));
    sys.close(fd).unwrap();

    // `getenv`: present (cached on repeat) and absent.
    sys.getenv(b"HOME").unwrap();
    let Ret::Env(Some(home_idx)) = drive(&mut sys, &mut host).unwrap().unwrap().unwrap() else {
        panic!("expected HOME to be present");
    };
    assert_eq!(sys.env_value(home_idx), Some(&b"/home\0"[..]));

    // Second `getenv("HOME")` is answered from the layer's cache without re-asking Host.
    sys.getenv(b"HOME").unwrap();
    let Ret::Env(Some(home_idx2)) = drive(&mut sys, &mut host).unwrap().unwrap().unwrap() else {
        panic!("expected cached HOME to be present");
    };
    assert_eq!(sys.env_value(home_idx2), Some(&b"/home\0"[..]));

    sys.getenv(b"OUT_DIR").unwrap();
    let Ret::Env(None) = drive(&mut sys, &mut host).unwrap().unwrap().unwrap() else {
        panic!("expected OUT_DIR to be absent");
    };
    assert_eq!(host.env_asks, vec![String::from("HOME"), String::from("OUT_DIR")]);
}

#[cfg(feature = "child")]
#[expect(
    unsafe_code,
    reason = "invoking child::function_ptr C-ABI shims against an in-memory mock Transport in round-trip test"
)]
pub(crate) mod child_transport_tests {
    use core::cell::Cell;
    use core::ffi::{CStr, c_char, c_int, c_void};

    use blaze_comptime::wire::split_frame;
    use blaze_comptime::{Nanos, WireLimits};
    use blaze_own::{Alloc, LinearGuard, cap::Vec};

    use super::{Host, Reply, heap};
    use crate::child::{self, ChildFault, Real, Transport, TransportError, TransportSlot};
    use crate::{Errno, Limits, Os};

    std::thread_local! {
        static MOCK_ERRNO: Cell<c_int> = const { Cell::new(0) };
    }

    /// # Safety
    /// Use the returned Cell pointer only on this thread while its TLS is live.
    unsafe extern "C" fn mock_errno_ptr() -> *mut c_int {
        MOCK_ERRNO.with(Cell::as_ptr)
    }

    fn mock_errno() -> c_int {
        MOCK_ERRNO.with(Cell::get)
    }

    /// # Safety
    /// No inputs are accessed. The mock returns MAP_FAILED without mapping.
    unsafe extern "C" fn dummy_mmap(_: *mut c_void, _: usize, _: c_int, _: c_int, _: c_int, _: i64) -> *mut c_void {
        core::ptr::without_provenance_mut(usize::MAX)
    }

    /// # Safety
    /// No inputs are accessed. The mock fails without changing permissions.
    unsafe extern "C" fn dummy_mprotect(_: *mut c_void, _: usize, _: c_int) -> c_int {
        -1
    }

    /// # Safety
    /// Neither pointer is dereferenced. The mock returns null.
    unsafe extern "C" fn dummy_dlsym(_: *mut c_void, _: *const c_char) -> *mut c_void {
        core::ptr::null_mut()
    }

    pub(crate) struct MockTransport {
        host: Host,
        pending: Option<Reply>,
    }

    impl Transport for MockTransport {
        fn send(&mut self, frame: &[u8]) -> Result<(), TransportError> {
            assert!(matches!(child::argv(), Err(ChildFault::Reentered)));
            let (body, _) = split_frame(frame, WireLimits::SHIPPED)
                .map_err(|error| {
                    std::eprintln!("mock transport received a malformed frame: {error:?}");
                    TransportError::Frame
                })?
                .ok_or(TransportError::Frame)?;
            let reply = self.host.answer(body).map_err(|error| {
                std::eprintln!("mock host could not answer the request: {error:?}");
                TransportError::Frame
            })?;
            self.pending = Some(reply);
            Ok(())
        }

        fn receive(&mut self, into: &mut Vec<u8>) -> Result<(), TransportError> using alloc: Alloc<'_> {
            into.clear();
            if let Some(reply) = self.pending.take() {
                into.extend_from_slice(&reply);
            }
            Ok(())
        }

        fn now(&mut self) -> Nanos {
            Nanos(0)
        }

        fn end(&mut self, code: i32) -> ! {
            panic!("unexpected MockTransport::end({code})");
        }

        fn fault(&mut self, fault: ChildFault) -> ! {
            panic!("unexpected MockTransport::fault({fault:?})");
        }
    }

    #[test]
    fn child_mock_transport_round_trip_open_read_stat_getenv() {
        let os = if cfg!(target_os = "macos") { Os::Mac } else { Os::Linux };
        let alloc = heap();
        let transport = TransportSlot::Mock(MockTransport { host: Host::default(), pending: None });
        let real = Real {
            errno: mock_errno_ptr,
            mmap: dummy_mmap,
            mprotect: dummy_mprotect,
            dlsym: dummy_dlsym,
            default_handle: core::ptr::null_mut(),
        };
        let native_host = cfg!(all(
            target_pointer_width = "64",
            any(target_arch = "aarch64", target_arch = "x86_64"),
            any(target_os = "macos", all(target_os = "linux", any(target_env = "gnu", target_env = "musl")))
        ));
        let install_res = child::install_layer(os, Limits { page: 16384, .. }, alloc, transport, real);
        if !native_host {
            assert!(matches!(
                install_res,
                Err(child::InstallError::Fault(ChildFault::Unanswerable { .. }))
            ));
            return;
        }
        install_res.unwrap();
        let cleanup = LinearGuard::new((), |()| child::clear_inproc().unwrap());
        std::thread::spawn(|| assert!(matches!(child::argv(), Err(ChildFault::NotInstalled)))).join().unwrap();
        assert!(child::argv().is_ok());

        let stat_addr = child::function_ptr("stat").unwrap();
        let open_addr = child::function_ptr("open").unwrap();
        let read_addr = child::function_ptr("read").unwrap();
        let close_addr = child::function_ptr("close").unwrap();
        let getenv_addr = child::function_ptr("getenv").unwrap();

        // SAFETY: `child::c_stat` has this exact C-ABI signature.
        let c_stat: unsafe extern "C" fn(*const c_char, *mut c_void) -> c_int = unsafe { core::mem::transmute(stat_addr) };
        // SAFETY: `child::c_open` has this exact C-ABI signature.
        let c_open: unsafe extern "C" fn(*const c_char, c_int, ...) -> c_int = unsafe { core::mem::transmute(open_addr) };
        // SAFETY: `child::c_read` has this exact C-ABI signature.
        let c_read: unsafe extern "C" fn(c_int, *mut c_void, usize) -> isize = unsafe { core::mem::transmute(read_addr) };
        // SAFETY: `child::c_close` has this exact C-ABI signature.
        let c_close: unsafe extern "C" fn(c_int) -> c_int = unsafe { core::mem::transmute(close_addr) };
        // SAFETY: `child::c_getenv` has this exact C-ABI signature.
        let c_getenv: unsafe extern "C" fn(*const c_char) -> *const c_char = unsafe { core::mem::transmute(getenv_addr) };

        // `stat("a.txt")` writes OS-appropriate `struct stat` with size 11 and regular-file mode.
        #[repr(align(8))]
        struct StatBuffer([u8; 144]);
        let mut storage = StatBuffer([0; 144]);
        let st = &mut storage.0;
        // SAFETY: `st` fits macOS and Linux x86_64 (144 B) and Linux aarch64 (128 B).
        let stat_rc = unsafe { c_stat(c"a.txt".as_ptr(), st.as_mut_ptr().cast()) };
        assert_eq!(stat_rc, 0);
        match os {
            Os::Mac => {
                let mode = u16::from_ne_bytes(st[4..6].try_into().unwrap());
                let size = i64::from_ne_bytes(st[96..104].try_into().unwrap());
                assert_eq!(mode, 0o100_444u16);
                assert_eq!(size, 11);
            }
            Os::Linux => {
                let offset = if cfg!(target_arch = "x86_64") { 24 } else { 16 };
                let mode = u32::from_ne_bytes(st[offset..offset + 4].try_into().unwrap());
                let size = i64::from_ne_bytes(st[48..56].try_into().unwrap());
                assert_eq!(mode, 0o100_444u32);
                assert_eq!(size, 11);
            }
        }

        // `open("a.txt", 0)` -> `read` -> `close`.
        // SAFETY: `c"a.txt"` is a valid NUL-terminated C string.
        let fd = unsafe { c_open(c"a.txt".as_ptr(), 0) };
        assert!(fd >= 3, "expected valid fd >= 3, got {fd}");
        let mut buf = [0u8; 32];
        // SAFETY: `buf` has 32 writable bytes.
        let read_n = unsafe { c_read(fd, buf.as_mut_ptr().cast(), buf.len()) };
        assert_eq!(read_n, 11);
        assert_eq!(&buf[..11], b"alpha bytes");
        // SAFETY: `fd` was returned by `c_open`.
        assert_eq!(unsafe { c_close(fd) }, 0);

        // `open("missing", 0)` fails with `-1` and sets `ENOENT`.
        // SAFETY: `c"missing"` is a valid NUL-terminated C string.
        let missing_fd = unsafe { c_open(c"missing".as_ptr(), 0) };
        assert_eq!(missing_fd, -1);
        assert_eq!(mock_errno(), Errno::NoEnt.code(os));

        // `getenv("HOME")` returns `"/home"`, `getenv("OUT_DIR")` returns NULL.
        // SAFETY: `c"HOME"` is a valid NUL-terminated C string.
        let home_ptr = unsafe { c_getenv(c"HOME".as_ptr()) };
        assert!(!home_ptr.is_null());
        // SAFETY: `c_getenv` returns a NUL-terminated string owned by the layer.
        let home = unsafe { CStr::from_ptr(home_ptr) };
        assert_eq!(home.to_bytes(), b"/home");

        // SAFETY: `c"OUT_DIR"` is a valid NUL-terminated C string.
        let out_dir_ptr = unsafe { c_getenv(c"OUT_DIR".as_ptr()) };
        assert!(out_dir_ptr.is_null());

        // SAFETY: the table entries match the declared C prototypes. The environment
        // word is stable and points to a null-ended array of NUL-terminated strings
        // after each update. setenv copies its input before replacing the variable.
        // Both fcntl updates supply promoted ints. The null value and unaligned
        // protection request are rejected before access or a real host call.
        unsafe {
            let set: unsafe extern "C" fn(*const c_char, *const c_char, c_int) -> c_int =
                core::mem::transmute(child::function_ptr("setenv").unwrap());
            let env: unsafe extern "C" fn() -> *mut *const *const c_char =
                core::mem::transmute(child::function_ptr("_NSGetEnviron").unwrap());
            let word = env();
            assert!(!word.is_null());
            let old = c_getenv(c"HOME".as_ptr());
            assert!(!old.is_null());
            assert_eq!(CStr::from_ptr(old).to_bytes(), b"/home");
            assert_eq!(set(c"HOME".as_ptr(), old.add(1), 1), 0);
            let updated = c_getenv(c"HOME".as_ptr());
            assert!(!updated.is_null());
            assert_eq!(CStr::from_ptr(updated).to_bytes(), b"home");
            let mut entry = *word;
            assert!(!entry.is_null());
            while !(*entry).is_null() && CStr::from_ptr(*entry).to_bytes() != b"HOME=home" {
                entry = entry.add(1);
            }
            assert!(!(*entry).is_null());
            assert_eq!(set(c"HOME".as_ptr(), core::ptr::null(), 1), -1);
            let tty: unsafe extern "C" fn(c_int) -> c_int = core::mem::transmute(child::function_ptr("isatty").unwrap());
            assert_eq!(tty(1), 0);
            assert_eq!(mock_errno(), Errno::NotTy.code(os));
            let flags: unsafe extern "C" fn(c_int, c_int, ...) -> c_int =
                core::mem::transmute(child::function_ptr("fcntl").unwrap());
            let k = crate::consts(os);
            let fd = c_open(c"a.txt".as_ptr(), k.o_rdwr);
            let alias = flags(fd, 0, 0i32);
            assert!(alias >= 0);
            assert_eq!(flags(fd, 4, k.o_append), 0);
            assert_eq!(flags(alias, 3), k.o_rdwr | k.o_append);
            assert_eq!(c_close(alias), 0);
            assert_eq!(c_close(fd), 0);
            let protect: unsafe extern "C" fn(*mut c_void, usize, c_int) -> c_int =
                core::mem::transmute(child::function_ptr("mprotect").unwrap());
            assert_eq!(protect(core::ptr::without_provenance_mut(1), 4096, 1), -1);
            assert_eq!(mock_errno(), Errno::Inval.code(os));
        }
        drop(cleanup);
        assert!(matches!(child::argv(), Err(ChildFault::NotInstalled)));
    }
}

#[test]
fn readonly_creation_and_append_do_not_grant_write_access() {
    for os in [Os::Linux, Os::Mac] {
        let c = crate::consts(os);
        let mut host = Host::default();
        let mut sys = Sys::new(SysOpts { os, limits: Limits { page: 4096, .. }, alloc: heap(), .. });
        drive(&mut sys, &mut host).unwrap();
        for path in [&b"a.txt"[..], &b"/dev/null"[..]] {
            sys.open(c.at_fdcwd, path, c.o_creat | c.o_append).unwrap();
            let fd = Fd(drive_int(&mut sys, &mut host));
            assert_eq!(sys.read(fd, &mut [], None), Ok(0));
            sys.write(fd, b"x", None).unwrap();
            assert_eq!(sys.result(), Ok(Err(Errno::BadF)));
            sys.ftruncate(fd, 0).unwrap();
            assert_eq!(sys.result(), Ok(Err(Errno::Inval)));
            sys.close(fd).unwrap();
        }
        sys.open(c.at_fdcwd, b"/dev/null", c.o_wronly).unwrap();
        let null = Fd(drive_int(&mut sys, &mut host));
        assert_eq!(sys.read(null, &mut [0], None), Err(Errno::BadF));
        sys.opendir(b"/dev/null").unwrap();
        assert_eq!(sys.result(), Ok(Err(Errno::NotDir)));
        sys.open(c.at_fdcwd, b"a.txt/", 0).unwrap();
        assert_eq!(drive(&mut sys, &mut host).unwrap(), Some(Err(Errno::NotDir)));
        sys.open(c.at_fdcwd, b"a.txt", c.o_accmode).unwrap();
        assert_eq!(sys.result(), Ok(Err(Errno::Inval)));
    }
}

#[test]
fn pending_create_and_write_keep_their_descriptor_slot() {
    let c = crate::MAC;
    let limits = Limits { most_fds: 4, page: 16384, most_file: u64::MAX, most_held: u64::MAX, .. };
    let mut host = Host::default();
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    let flags = c.o_creat | c.o_trunc | c.o_rdwr;
    sys.open(c.at_fdcwd, b"/out/f", flags).unwrap();
    assert_eq!(sys.dup(Fd(1), 0), Err(Errno::Again));
    let fd = Fd(drive_int(&mut sys, &mut host));
    sys.open(c.at_fdcwd, b"/out/g", flags).unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::MFile))); // no SetLen sent
    assert_eq!(sys.dup(fd, 4), Err(Errno::Inval));
    sys.write(fd, b"x", None).unwrap();
    assert_eq!(sys.close(fd), Err(Errno::Again));
    assert_eq!(sys.dup2(Fd(0), fd), Err(Errno::Again));
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(1));
    assert_eq!(sys.lseek(fd, i64::MAX, 0), Ok(i64::MAX.cast_unsigned()));
    assert_eq!(sys.read(fd, &mut [0], None), Ok(0));
    assert_eq!(sys.lseek(fd, 1, 1), Err(Errno::Inval));
    sys.write(fd, &[], None).unwrap();
    assert_eq!(sys.result(), Ok(Ok(Ret::Int(0))));
    assert_eq!(sys.fstat(fd).unwrap().len, 1);
    sys.write(fd, b"x", None).unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::FBig)));
    sys.ftruncate(fd, u64::MAX).unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::FBig)));
}

#[test]
fn positional_append_follows_the_target_and_pipes_cannot_seek() {
    for os in [Os::Linux, Os::Mac] {
        let c = crate::consts(os);
        let mut host = Host::default();
        let mut sys = Sys::new(SysOpts { os, limits: Limits { page: 4096, .. }, alloc: heap(), .. });
        drive(&mut sys, &mut host).unwrap();
        sys.open(c.at_fdcwd, b"a.txt", c.o_rdwr | c.o_append).unwrap();
        let fd = Fd(drive_int(&mut sys, &mut host));
        sys.write(fd, b"X", Some(0)).unwrap();
        assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(1));
        assert_eq!(sys.lseek(fd, 0, 1), Ok(0));
        assert_eq!(sys.fstat(fd).unwrap().len, if os == Os::Linux { 12 } else { 11 });
        let (r, w) = sys.pipe().unwrap();
        sys.write(w, b"x", Some(0)).unwrap();
        assert_eq!(sys.result(), Ok(Err(Errno::SPipe)));
        assert_eq!(sys.read(r, &mut [0], None), Err(Errno::Again));
        let other = sys.dup(Fd(1), 0).unwrap();
        assert_eq!(sys.fstat(other), sys.fstat(Fd(1)));
    }
}

#[test]
fn directory_listings_count_until_the_last_duplicate_closes() {
    let mut host = Host::default();
    let limits = Limits { most_held: 6, page: 16384, .. };
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    sys.opendir(b"/pkg").unwrap();
    let fd = Fd(drive_int(&mut sys, &mut host));
    let alias = sys.dup(fd, 0).unwrap();
    sys.close(fd).unwrap();
    sys.opendir(b"/pkg").unwrap();
    assert_eq!(drive(&mut sys, &mut host).unwrap(), Some(Err(Errno::FBig)));
    sys.close(alias).unwrap();
    sys.opendir(b"/pkg").unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(i64::from(fd.0)));
    sys.opendir(b"/pkg/src").unwrap();
    assert_eq!(drive(&mut sys, &mut host).unwrap(), Some(Err(Errno::FBig)));
}

#[test]
fn missing_cwd_allows_startup_and_absolute_chdir() {
    let mut host = Host { no_cwd: true, ..Host::default() };
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: Limits { page: 16384, .. }, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    assert_eq!(sys.state(), SysState::Ready);
    assert!(sys.cwd().is_empty());
    sys.stat(crate::MAC.at_fdcwd, b"a.txt").unwrap();
    assert!(sys.next_effect().is_none());
    assert_eq!(sys.result(), Ok(Err(Errno::NoEnt)));
    sys.spawn(b"command", b"", b"", None).unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::NoEnt)));
    let actions = sys.actions_new();
    sys.actions_chdir(actions, b"/pkg/src").unwrap();
    sys.spawn(b"command", b"", b"", Some(actions)).unwrap();
    let pid = drive_int(&mut sys, &mut host);
    assert_eq!(sys.waitpid(pid), Ok((pid, 9)));
    assert!(sys.cwd().is_empty());
    sys.chdir(b"/pkg").unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(0));
    assert_eq!(sys.cwd(), b"/pkg");
}

#[test]
fn oversized_random_completes_locally_and_keeps_the_guest_ready() {
    let mut host = Host::default();
    let wire = WireLimits { most_random: 3, ..WireLimits::SHIPPED };
    let mut sys = Sys::new(SysOpts { os: Os::Linux, limits: Limits { page: 4096, .. }, wire, alloc: heap() });
    drive(&mut sys, &mut host).unwrap();
    sys.random(4).unwrap();
    assert!(sys.next_effect().is_none());
    assert_eq!(sys.result(), Ok(Err(Errno::FBig)));
    sys.random(3).unwrap();
    let GuestEffect::Send { frame } = sys.next_effect().unwrap();
    let (body, _) = split_frame(frame, wire).unwrap().unwrap();
    assert_eq!(read_call(body, wire).unwrap(), Call::Random { len: 3 });
}

#[test]
fn request_caps_return_local_errors_without_breaking_the_session() {
    let mut host = Host::default();
    let wire = WireLimits { most_frame: 10, most_name: 4, most_words: 4, most_random: u32::MAX };
    let mut sys = Sys::new(SysOpts { os: Os::Linux, limits: Limits { page: 4096, .. }, wire, alloc: heap() });
    drive(&mut sys, &mut host).unwrap();
    sys.getenv(b"ABCDE").unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::NameTooLong)));
    sys.stat(crate::consts(Os::Linux).at_fdcwd, b"x").unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::NameTooLong)));
    sys.spawn(b"12345", b"", b"", None).unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::NameTooLong)));
    for (args, env) in [(&b"abcd\0"[..], &b""[..]), (b"", b"X=ab\0"), (b"a\0", b"")] {
        sys.spawn(b"x", args, env, None).unwrap();
        assert_eq!(sys.result(), Ok(Err(Errno::FBig)));
    }
    assert_eq!(sys.most_random(), 7);
    sys.random(8).unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::FBig)));
    sys.write(Fd(1), b"1234567", None).unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::FBig)));
    assert!(sys.next_effect().is_none());
    sys.write(Fd(1), b"123456", None).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(6));
}

#[test]
fn path_and_regular_write_respect_the_whole_request_frame() {
    let mut host = Host::default();
    let wire = WireLimits { most_frame: 16, ..WireLimits::SHIPPED };
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: Limits { page: 16384, .. }, wire, alloc: heap() });
    drive(&mut sys, &mut host).unwrap();
    let c = crate::MAC;
    // Look has four bytes of overhead for this path.
    sys.stat(c.at_fdcwd, b"/123456789012").unwrap();
    assert!(sys.next_effect().is_none());
    assert_eq!(sys.result(), Ok(Err(Errno::NameTooLong)));
    sys.open(c.at_fdcwd, b"/out/f", c.o_rdwr | c.o_creat | c.o_trunc).unwrap();
    let fd = Fd(drive_int(&mut sys, &mut host));
    // WriteFile with this path and offset zero leaves five bytes of payload.
    sys.write(fd, b"123456", None).unwrap();
    assert!(sys.next_effect().is_none());
    assert_eq!(sys.result(), Ok(Err(Errno::FBig)));
    sys.write(fd, b"12345", None).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(5));
    let mut bytes = [0; 6];
    assert_eq!(sys.read(fd, &mut bytes, Some(0)), Ok(5));
    assert_eq!(&bytes, b"12345\0");
}

#[test]
fn oversized_hello_preserves_the_wire_fault_without_sending() {
    let mut sys = Sys::new(SysOpts {
        os: Os::Mac,
        limits: Limits { page: 16384, .. },
        wire: WireLimits { most_frame: 1, ..WireLimits::SHIPPED },
        alloc: heap(),
    });
    assert_eq!(sys.state(), SysState::Broken);
    assert!(sys.next_effect().is_none());
    assert!(matches!(sys.result(), Err(crate::Fault::Guest(blaze_comptime::GuestError::Wire(_)))));
}

#[test]
fn mismatched_replies_break_the_call_before_publishing_state() {
    fn reject(sys: &mut Sys<'_>, answer: Answer<'_>) {
        assert!(sys.next_effect().is_some());
        let mut out = LinearGuard::new(Vec::new(), |bytes| bytes.drop_with(heap()));
        with alloc = heap() { write_answer(&answer, &mut out, WireLimits::SHIPPED).unwrap(); }
        let (body, _) = split_frame(&out, WireLimits::SHIPPED).unwrap().unwrap();
        assert!(sys.step(Nanos(0), GuestEvent::Frame(body)).is_err());
        assert_eq!(sys.state(), SysState::Broken);
    }
    let opts = || SysOpts { os: Os::Mac, limits: Limits { page: 16384, .. }, alloc: heap(), .. };
    let mut host = Host::default();
    let mut sys = Sys::new(opts());
    drive(&mut sys, &mut host).unwrap();
    sys.opendir(b"/pkg").unwrap();
    reject(&mut sys, Answer::File { bytes: b"not a listing" });

    let mut sys = Sys::new(opts());
    drive(&mut sys, &mut host).unwrap();
    sys.open(-2, b"a.txt", crate::MAC.o_rdwr).unwrap();
    reject(&mut sys, Answer::Stat { kind: FileKind::File, len: 11 });

    let mut sys = Sys::new(opts());
    drive(&mut sys, &mut host).unwrap();
    sys.random(8).unwrap();
    reject(&mut sys, Answer::Random { bytes: &[0; 7] });

    let mut sys = Sys::new(opts());
    let GuestEffect::Send { frame } = sys.next_effect().unwrap();
    let (body, _) = split_frame(frame, WireLimits::SHIPPED).unwrap().unwrap();
    let reply = host.answer(body).unwrap();
    sys.step(Nanos(0), GuestEvent::Frame(&reply)).unwrap();
    reject(&mut sys, Answer::Value { value: Some(b"relative") });
}

#[test]
fn spawn_snapshots_ordered_actions_and_reserves_both_streams() {
    for (most_file, most_held) in [(4, 5), (5, 4), (5, 5)] {
        let mut host = Host::default();
        let limits = Limits { most_file, most_held, page: 4096, .. };
        let mut sys = Sys::new(SysOpts { os: Os::Linux, limits, alloc: heap(), .. });
        drive(&mut sys, &mut host).unwrap();
        let (read, write) = sys.pipe().unwrap();
        let actions = sys.actions_new();
        assert_eq!(sys.actions_dup2(actions, -1, 2), Err(Errno::BadF));
        sys.actions_chdir(actions, b"/pkg").unwrap();
        sys.actions_chdir(actions, b"src").unwrap();
        sys.actions_dup2(actions, write.0, 1).unwrap();
        sys.actions_dup2(actions, 1, 2).unwrap();
        sys.spawn(b"command", b"", b"", Some(actions)).unwrap();
        sys.actions_destroy(actions).unwrap();
        let result = int(drive(&mut sys, &mut host).unwrap());
        assert_eq!(sys.poll_one(write, 1), 0);
        let mut buf = [0; 5];
        if most_file == 5 && most_held == 5 {
            let pid = i32::try_from(result.unwrap()).unwrap();
            assert_eq!(sys.waitpid(pid), Ok((pid, 9)));
            assert_eq!(sys.read(read, &mut buf, None), Ok(5));
            assert_eq!(&buf, b"12345");
        } else {
            assert_eq!(result, Err(Errno::FBig));
            assert_eq!(sys.read(read, &mut buf, None), Err(Errno::Again));
        }
        assert_eq!(sys.waitpid(-1), Err(Errno::Child));
        sys.close(read).unwrap();
        assert_eq!(sys.poll_one(write, 0), 8);
    }
}

#[test]
fn rejected_spawn_forward_never_publishes_a_child() {
    let mut host = Host { reject_forward: true, ..Host::default() };
    let limits = Limits { page: 4096, .. };
    let mut sys = Sys::new(SysOpts { os: Os::Linux, limits, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    let actions = sys.actions_new();
    let (read, write) = sys.pipe().unwrap();
    sys.actions_dup2(actions, write.0, 1).unwrap();
    sys.actions_chdir(actions, b"src").unwrap();
    sys.spawn(b"command", b"", b"", Some(actions)).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Err(Errno::NoSpc));
    assert_eq!(sys.read(read, &mut [0; 1], None), Err(Errno::Again));
    assert_eq!(sys.waitpid(-1), Err(Errno::Child));
}

#[test]
fn environment_rejects_embedded_nuls_and_racing_updates() {
    let mut host = Host::default();
    let limits = Limits { page: 4096, .. };
    let mut sys = Sys::new(SysOpts { os: Os::Linux, limits, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    assert_eq!(sys.setenv(b"A", Some(b"value\0B=injected"), true), Err(Errno::Inval));
    sys.getenv(b"A\0B").unwrap();
    assert_eq!(sys.result().unwrap(), Ok(Ret::Env(None)));
    sys.getenv(b"HOME").unwrap();
    assert_eq!(sys.setenv(b"HOME", None, true), Err(Errno::Again));
    assert_eq!(drive(&mut sys, &mut host).unwrap(), Some(Ok(Ret::Env(Some(0)))));
}

#[test]
fn wait_any_skips_targeted_children_and_finds_later_spawns() {
    let mut host = Host::default();
    let limits = Limits { page: 4096, .. };
    let mut sys = Sys::new(SysOpts { os: Os::Linux, limits, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    let actions = sys.actions_new();
    sys.actions_chdir(actions, b"src").unwrap();
    let mut pids = [0; 3];
    for pid in &mut pids {
        sys.spawn(b"command", b"", b"", Some(actions)).unwrap();
        *pid = drive_int(&mut sys, &mut host);
    }
    assert_eq!(sys.waitpid(pids[1]), Ok((pids[1], 9)));
    assert_eq!(sys.waitpid(pids[1]), Err(Errno::Child));
    assert_eq!(sys.waitpid(-1), Ok((pids[0], 9)));
    assert_eq!(sys.waitpid(-1), Ok((pids[2], 9)));
    assert_eq!(sys.waitpid(-1), Err(Errno::Child));
    sys.spawn(b"command", b"", b"", Some(actions)).unwrap();
    let pid = drive_int(&mut sys, &mut host);
    assert_eq!(sys.waitpid(-1), Ok((pid, 9)));
}

#[test]
fn independent_opens_share_bytes_and_caps_but_keep_offsets() {
    let mut host = Host::default();
    let c = crate::MAC;
    let limits = Limits { most_held: 12, page: 16384, .. };
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    sys.open(c.at_fdcwd, b"a.txt", 0).unwrap();
    let reader = Fd(drive_int(&mut sys, &mut host));
    sys.open(c.at_fdcwd, b"./a.txt", c.o_wronly | c.o_append).unwrap();
    let writer = Fd(drive_int(&mut sys, &mut host));
    let alias = sys.dup(writer, 0).unwrap();
    sys.close(writer).unwrap();
    sys.write(alias, b"!", None).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(1));
    let mut buf = [0; 12];
    assert_eq!(sys.read(reader, &mut buf, None), Ok(12));
    assert_eq!(&buf, b"alpha bytes!");
    sys.write(alias, b"!", None).unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::FBig)));
    sys.ftruncate(alias, 1).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(0));
    assert_eq!(sys.fstat(reader).unwrap().len, 1);
    assert_eq!(sys.lseek(reader, 0, 1), Ok(12));
    sys.close(alias).unwrap();

    let flags = c.o_trunc | c.o_creat | c.o_wronly;
    sys.open(c.at_fdcwd, b"a.txt", flags).unwrap();
    answer_file_operation(&mut sys, Answer::Error(SysError::ReadOnly));
    assert_eq!(sys.result(), Ok(Err(Errno::RoFs)));
    assert_eq!(sys.fstat(reader).unwrap().len, 1);
    sys.open(c.at_fdcwd, b"a.txt", flags).unwrap();
    let trunc = Fd(drive_int(&mut sys, &mut host));
    assert_eq!(sys.fstat(reader).unwrap().len, 0);
    sys.write(trunc, &[7; 12], None).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(12));
    sys.close(trunc).unwrap();
    sys.close(reader).unwrap();
    sys.open(c.at_fdcwd, b"a.txt", 0).unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(3));
}

fn answer_file_operation(sys: &mut Sys<'_>, answer: Answer<'_>) {
    assert!(sys.next_effect().is_some());
    let mut out = LinearGuard::new(Vec::new(), |bytes| bytes.drop_with(heap()));
    with alloc = heap() { write_answer(&answer, &mut out, WireLimits::SHIPPED).unwrap(); }
    let (body, _) = split_frame(&out, WireLimits::SHIPPED).unwrap().unwrap();
    sys.step(Nanos(0), GuestEvent::Frame(body)).unwrap();
}

#[test]
fn rename_and_unlink_never_retarget_a_live_file_to_its_replacement() {
    let mut host = Host::default();
    let c = crate::MAC;
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: Limits { page: 16384, .. }, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    sys.open(c.at_fdcwd, b"a.txt", c.o_rdwr).unwrap();
    let source = Fd(drive_int(&mut sys, &mut host));
    sys.open(c.at_fdcwd, b"src/b.rs", c.o_rdwr).unwrap();
    let old = Fd(drive_int(&mut sys, &mut host));
    sys.rename(c.at_fdcwd, b"a.txt", c.at_fdcwd, b"src/b.rs").unwrap();
    answer_file_operation(&mut sys, Answer::Done);
    assert_eq!(sys.result(), Ok(Ok(Ret::Int(0))));
    assert_eq!(sys.path_of(source), Ok(&b"/pkg/src/b.rs"[..]));
    assert_eq!(sys.path_of(old), Err(Errno::NoEnt));
    sys.write(old, b"x", None).unwrap();
    assert_eq!(sys.result(), Ok(Ok(Ret::Int(1))));
    assert_eq!(sys.fstat(source).unwrap().len, 11);
    sys.remove(c.at_fdcwd, b"src/b.rs").unwrap();
    answer_file_operation(&mut sys, Answer::Done);
    assert_eq!(sys.result(), Ok(Ok(Ret::Int(0))));
    sys.ftruncate(source, 3).unwrap();
    assert_eq!(sys.result(), Ok(Ok(Ret::Int(0))));
    assert_eq!(sys.fstat(source).unwrap().len, 3);
    sys.open(c.at_fdcwd, b"src/b.rs", c.o_rdwr).unwrap();
    let fresh = Fd(drive_int(&mut sys, &mut host));
    assert_eq!(sys.fstat(fresh).unwrap().len, 0);
}

#[test]
fn rename_moves_cwd_and_directory_bases_only_after_commit() {
    let mut host = Host::default();
    let mut sys = Sys::new(SysOpts { os: Os::Mac, limits: Limits { page: 16384, .. }, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    sys.opendir(b"src").unwrap();
    let dir = Fd(drive_int(&mut sys, &mut host));
    sys.chdir(b"src").unwrap();
    assert_eq!(int(drive(&mut sys, &mut host).unwrap()), Ok(0));
    let at = crate::MAC.at_fdcwd;
    sys.rename(at, b"/pkg/src", at, b"/pkg/new").unwrap();
    assert_eq!(sys.cwd(), b"/pkg/src");
    answer_file_operation(&mut sys, Answer::Done);
    assert_eq!(sys.result(), Ok(Ok(Ret::Int(0))));
    assert_eq!(sys.cwd(), b"/pkg/new");
    assert_eq!(sys.path_of(dir), Ok(&b"/pkg/new"[..]));
    sys.remove(at, b"/pkg/new").unwrap();
    answer_file_operation(&mut sys, Answer::Done);
    assert_eq!(sys.result(), Ok(Ok(Ret::Int(0))));
    assert_eq!(sys.path_of(dir), Err(Errno::NoEnt));
    for base in [dir.0, at] {
        sys.open(base, b"relative", 0).unwrap();
        assert_eq!(sys.result(), Ok(Err(Errno::NoEnt)));
    }
}

#[test]
fn sparse_descriptor_reuse_and_path_only_open_cannot_truncate() {
    let mut host = Host::default();
    let mut sys = Sys::new(SysOpts { os: Os::Linux, limits: Limits { page: 4096, .. }, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    assert_eq!(sys.dup2(Fd(1), Fd(20)), Ok(Fd(20)));
    assert_eq!(sys.dup(Fd(20), 10), Ok(Fd(10)));
    assert_eq!(sys.dup(Fd(1), 0), Ok(Fd(3)));
    sys.close(Fd(0)).unwrap();
    assert_eq!(sys.pipe(), Ok((Fd(0), Fd(4))));
    let c = crate::LINUX;
    assert_eq!(c.o_directory, if cfg!(target_arch = "x86_64") { 0x10000 } else { 0x4000 });
    sys.open(c.at_fdcwd, b"a.txt", 0x200000 | c.o_trunc | c.o_creat).unwrap();
    assert_eq!(sys.result(), Ok(Err(Errno::NotSup)));
    assert!(sys.next_effect().is_none());
    sys.call(&Call::Exit { code: 7 }).unwrap();
    assert_eq!(sys.state(), SysState::Ended { code: 7 });
    let GuestEffect::Send { frame } = sys.next_effect().unwrap();
    let (body, used) = split_frame(frame, WireLimits::SHIPPED).unwrap().unwrap();
    assert_eq!(used, frame.len());
    assert_eq!(read_call(body, WireLimits::SHIPPED).unwrap(), Call::Exit { code: 7 });
    assert!(sys.next_effect().is_none());
}

#[test]
fn variable_indices_survive_growth_and_reassignment() {
    let mut host = Host::default();
    let mut sys = Sys::new(SysOpts { os: Os::Linux, limits: Limits { page: 4096, most_env: 128, .. }, alloc: heap(), .. });
    drive(&mut sys, &mut host).unwrap();
    for i in 0..128 {
        sys.setenv(format!("K{i}").as_bytes(), Some(b"v"), true).unwrap();
    }
    for i in (0..128u32).rev() {
        let key = format!("K{i}");
        sys.setenv(key.as_bytes(), Some(b"next"), true).unwrap();
        sys.getenv(key.as_bytes()).unwrap();
        assert_eq!(sys.result(), Ok(Ok(Ret::Env(Some(i)))));
        assert_eq!(sys.env_value(i), Some(&b"next\0"[..]));
    }
}
