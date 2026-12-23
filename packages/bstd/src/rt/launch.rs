//! The process's side of the launcher `#[bstd::main]` makes (crate::grant): the run spec read
//! from file descriptor 3, the native world made from it, and `main` run on it. Rust std is
//! named here as in the rest of `rt`: to open the descriptor, to read it with a deadline, and to
//! hand a path to the driver.
//!
//! **File descriptor 3**, read only when
//! [`SPEC_MARK`] says the parent put the spec there; without it the start is ordinary, and only
//! what fills itself (and `Io`) is filled. Marked, it must hold `bstd spec\n` and a spec, or
//! `bstd manifest\n`, written by the parent and closed: anything else, or nothing within
//! [`SPEC_WAIT`], is a refusal naming it, never a start without it. It is opened as `/dev/fd/3`
//! (on Linux a link to `/proc/self/fd/3`), so no `unsafe` adopts a descriptor.

use alloc::string::{String, ToString as _};
use alloc::vec::Vec;
use core::time::Duration;

use blaze_own::SharedAlloc;
use blaze_text::{Writes as _, text_in};

use super::std::{self, io::Read as _};
use crate::{
    entry::Status,
    grant::{Given, LaunchAlloc, Manifest, Prepared, Refused, main_of, prepare},
    out::Stream,
    spec::{RunSpec, SPEC_HEADER, SPEC_LIMITS},
};

use super::{Exit, error_line, open_native_heap, process_start, run_io, start_dir, write_out};
use crate::{args::ArgList, env::Vars, grant::Started};

/// How long the launcher waits for the parent to finish writing the spec and close its end.
pub(crate) const SPEC_WAIT: Duration = Duration::from_secs(5);

/// Where file descriptor 3 is opened from.
const SPEC_FD: &str = "/dev/fd/3";

/// The process's `main` of a `#[bstd::main]` program: what file descriptor 3 asks, then
/// `main` with every parameter made, or the refusal and [`Status::REFUSED`].
///
/// It reaches the OS's root itself: [`launch_with`], to which the program's entry hands it, is
/// the form to call; this one goes in batch B1 (port27/bstd-capabilities.md).
pub fn launch<R: crate::entry::Outcome>(
    manifest: &'static Manifest,
    body: impl FnOnce(&mut Given<'_>) -> Result<R, Refused>,
) -> Exit {
    launch_with(blaze_core::Os::process(), manifest, body)
}

/// [`launch`] with the OS's root handed down by the program's entry, its `fn main`, where
/// `blaze_core::Os::process()` is taken (D102, plan port27/bstd-capabilities.md P3): `os`
/// makes the native world. The process's heap is taken here, by bstd's entry
/// (`entry::process_heap`, D120): every allocation the launcher makes is in it, and a
/// `heap: Heap` parameter of `main` is handed it.
pub fn launch_with<R: crate::entry::Outcome>(
    os: &'static blaze_core::Os,
    manifest: &'static Manifest,
    body: impl FnOnce(&mut Given<'_>) -> Result<R, Refused>,
) -> Exit {
    let delivered = match read_fd3() {
        Ok(delivered) => delivered,
        Err(why) => {
            error_line(&why);
            return Exit(Status::REFUSED);
        }
    };
    launch_process(os, manifest, delivered.as_deref(), None, body)
}

/// Launch a package function. The caller supplies its grants separately so a
/// data argument (even one spelled `--grant`) can never confer authority.
pub fn launch_call<R: crate::entry::Outcome>(
    manifest: &'static Manifest,
    grants: &[String],
    body: impl FnOnce(&mut Given<'_>) -> Result<R, Refused>,
) -> Exit {
    let alloc = crate::entry::process_heap().shared();
    let mut fills = blaze_own::Vec::new_in(alloc);
    let mut words = blaze_own::Vec::new_in(alloc);
    words.push("call");
    for word in grants {
        if offered(word).is_none() && word != "net" && !word.starts_with('?') {
            words.push("--grant");
            words.push(word.as_str());
        }
    }
    // A session can select an offered value, never supply a new grant.
    for selection in grants.iter().filter_map(|word| word.strip_prefix('?')) {
        let Some((name, value)) = selection.split_once('=') else {
            error_line("choose a grant with --grant name=value");
            return Exit(Status(2));
        };
        let Some(param) = manifest.param(name) else {
            error_line("no such capability parameter");
            return Exit(Status(2));
        };
        if !candidates(param, grants, alloc).as_slice().iter().any(|choice| choice.as_str() == value) {
            error_line("the selected grant is not among the session's offers");
            return Exit(Status(2));
        }
        words.push("--grant");
        words.push(selection);
    }
    for param in manifest.params {
        if words.as_slice().iter().any(|word| word.split_once('=').is_some_and(|(name, _)| name == param.name)) {
            continue;
        }
        let choices = candidates(param, grants, alloc);
        match choices.as_slice() {
            [] => continue, // Checking diagnoses missing grants and handles optional ones.
            [one] => fills.push(text_in(alloc, |out| out.str(param.name).str("=").str(one.as_str()))),
            many => {
                let message = text_in(alloc, |out| {
                    out.str("several grants fit ").str(param.name).str(". Choose one");
                    for choice in many {
                        out.str("\n  --grant ").str(param.name).str("=").escaped(choice.as_str());
                    }
                    out
                });
                error_line(message.as_str());
                return Exit(Status(2));
            }
        }
    }
    for grant in fills.as_slice() {
        words.push("--grant");
        words.push(grant.as_str());
    }
    let run = |given: &mut Given<'_>| -> Result<Result<R, String>, Refused> {
        for grant in fills.as_slice() {
            let message = text_in(alloc, |out| out.str("filled ").escaped(grant.as_str()).str("\n"));
            if let Err(why) = write_out(Stream::Out, &[message.as_bytes()]) {
                return Ok(Err(why));
            }
        }
        body(given).map(Ok)
    };
    let exit = launch_process(blaze_core::Os::process(), manifest, None, Some((words.as_slice(), grants.len())), run);
    if exit.0 == Status::REFUSED { Exit(Status(2)) } else { exit }
}

fn offered(word: &str) -> Option<(crate::grant::Kind, &str)> {
    use crate::grant::Kind;
    if let Some(path) = word.strip_prefix("fs=ro:") {
        return Some((Kind::Dir { write: false }, path));
    }
    if let Some(path) = word.strip_prefix("fs=rw:") {
        return Some((Kind::Dir { write: true }, path));
    }
    word.strip_prefix("env=").map(|name| (Kind::Env, name))
}

fn candidates(
    param: &crate::grant::Param,
    grants: &[String],
    alloc: LaunchAlloc,
) -> blaze_own::Vec<blaze_own::String<LaunchAlloc>, LaunchAlloc> {
    use crate::grant::{Form, Kind};
    let mut choices = blaze_own::Vec::new_in(alloc);
    let kinds = match param.form {
        Form::Many => return choices,
        Form::One | Form::Optional => core::slice::from_ref(&param.kind),
        Form::OneOf(kinds) => kinds,
    };
    for word in grants {
        let Some((held, value)) = offered(word) else { continue };
        for &kind in kinds {
            if held != kind && !matches!((held, kind), (Kind::Dir { write: true }, Kind::Dir { write: false })) {
                continue;
            }
            if crate::grant::compose_scope(kind, param.narrow, value, alloc).is_err() {
                continue;
            }
            let choice = text_in(alloc, |out| {
                if matches!(param.form, Form::OneOf(_)) {
                    out.str(crate::grant::prefix(kind)).str(":");
                }
                out.str(value)
            });
            if !choices.as_slice().contains(&choice) {
                choices.push(choice);
            }
        }
    }
    choices
}

fn launch_process<R: crate::entry::Outcome>(
    os: &'static blaze_core::Os,
    manifest: &'static Manifest,
    delivered: Option<&[u8]>,
    separate_args: Option<(&[&str], usize)>,
    body: impl FnOnce(&mut Given<'_>) -> Result<R, Refused>,
) -> Exit {
    let block = match process_start() {
        Ok(block) => block,
        Err(why) => {
            error_line(&why);
            return Exit(Status::FAILED);
        }
    };
    // The process's heap, taken by bstd's entry, once, and handed down (D120).
    let heap = crate::entry::process_heap();
    let alloc: SharedAlloc<'static> = heap.shared();
    // An ordinary start's spec holds no command line, environment or directory: the world reads
    // the process's own, where the kernel left them (std.md, "What a program pays for at
    // start"), so nothing is copied into it, sorted, or copied back out.
    let defaults = || -> RunSpec<LaunchAlloc> {
        RunSpec::defaults(blaze_own::Vec::new_in(alloc), blaze_own::Vec::new_in(alloc), blaze_own::String::from_str_in(".", alloc), alloc)
    };
    match prepare(manifest, delivered, defaults, separate_args.map_or(&block.args[..], |(words, _)| words), alloc) {
        Prepared::Manifest(text) => match write_out(Stream::Out, &[text.as_bytes(), b"\n"]) {
            Ok(()) => Exit(Status::OK),
            Err(why) => {
                error_line(&why);
                Exit(Status::FAILED)
            }
        },
        Prepared::Refuse(said) => {
            error_line(said.as_str());
            Exit(Status::REFUSED)
        }
        Prepared::Run { spec, started, fake, taken } => {
            let world = match started {
                // A command reads every folder above the one it was started in; its command line
                // is the process's, less the `--grant`s the launcher took.
                Started::Ordinary => {
                    let taken = separate_args.map_or(taken, |(_, skip)| skip);
                    open_native_heap(os, ArgList::process_after(block, taken), Vars::process(block), start_dir(), u8::MAX, heap)
                }
                // A spec-made world is the spec's alone: its command line, environment and
                // directory (`RunSpec::read` refuses a directory that is not absolute).
                Started::WithSpec => {
                    let given = spec.get();
                    let args: Vec<String> = given.args.iter().map(|arg| arg.as_str().to_string()).collect();
                    let env: Vec<(String, String)> =
                        given.env.iter().map(|(name, value)| (name.as_str().to_string(), value.as_str().to_string())).collect();
                    // No folder above the spec's directory until a grant names levels.
                    open_native_heap(os, ArgList::given(args), Vars::given(env), std::path::Path::new(given.dir.as_str()), 0, heap)
                }
            };
            run_io(world, main_of(manifest, &spec, started, fake.as_ref(), heap, body))
        }
    }
}

/// The variable a parent sets to say file descriptor 3 holds the run spec: [`SPEC_MARK_VALUE`].
pub const SPEC_MARK: &str = "BSTD_RUN_SPEC";
/// Its one value: the descriptor.
pub const SPEC_MARK_VALUE: &str = "fd3";

/// What file descriptor 3 held, all of it; `None` when the parent did not say it holds a spec.
/// Only [`SPEC_MARK`] says so: a descriptor 3 inherited by accident (a build tool's jobserver
/// pipe, a shell's redirect) is never read, so it is neither stolen from nor waited on.
fn read_fd3() -> Result<Option<Vec<u8>>, String> {
    match std::env::var_os(SPEC_MARK) {
        None => return Ok(None),
        Some(mark) if mark == SPEC_MARK_VALUE => {}
        Some(mark) => {
            let mut why = String::new();
            let _ = core::fmt::Write::write_fmt(
                &mut why,
                format_args!("bstd: {SPEC_MARK} is `{}`, and its one value is `{SPEC_MARK_VALUE}`", mark.to_string_lossy()),
            );
            return Err(why);
        }
    }
    let file = match std::fs::File::open(SPEC_FD) {
        Ok(file) => file,
        Err(error) => {
            let mut why = String::new();
            let _ = core::fmt::Write::write_fmt(
                &mut why,
                format_args!("bstd: {SPEC_MARK} says file descriptor 3 holds the run spec, and it cannot be opened ({error})"),
            );
            return Err(why);
        }
    };
    let most = crate::int::Cast::<usize, u64>::widen(SPEC_HEADER.len() + SPEC_LIMITS.most_bytes + 1);
    let (told, heard) = std::sync::mpsc::channel();
    // The read is on a thread of its own so its wait has a deadline (rule bounded-progress): a
    // parent that never closes its end leaves that thread blocked, and the process refuses.
    let reader = std::thread::Builder::new().name("bstd-spec".into()).spawn(move || {
        let mut bytes = Vec::new();
        let read = file.take(most).read_to_end(&mut bytes).map(|_| bytes);
        let _ = told.send(read);
    });
    if let Err(error) = reader {
        let mut why = String::new();
        let _ = core::fmt::Write::write_fmt(&mut why, format_args!("bstd: the thread that reads the run spec did not start: {error}"));
        return Err(why);
    }
    match heard.recv_timeout(SPEC_WAIT) {
        Ok(Ok(bytes)) => Ok(Some(bytes)),
        Ok(Err(error)) => {
            let mut why = String::new();
            let _ = core::fmt::Write::write_fmt(&mut why, format_args!("bstd: file descriptor 3 could not be read: {error}"));
            Err(why)
        }
        Err(_) => {
            let mut why = String::new();
            let _ = core::fmt::Write::write_fmt(
                &mut why,
                format_args!(
                    "bstd: file descriptor 3 is open and its writer did not close it within {}s: a run spec is written whole and the pipe closed",
                    SPEC_WAIT.as_secs()
                ),
            );
            Err(why)
        }
    }
}

#[cfg(test)]
#[test]
fn call_candidates_distinguish_missing_unique_and_ambiguous_scopes() {
    use crate::grant::{Kind, Param};
    let alloc = blaze_own::testing::heap().shared();
    let read = Param::new("source", Kind::Dir { write: false });
    let write = Param::new("dest", Kind::Dir { write: true });
    let mut held = [String::from("fs=ro:a"), String::from("fs=rw:b")];
    assert!(candidates(&write, &held[..1], alloc).as_slice().is_empty());
    assert_eq!(candidates(&write, &held, alloc).as_slice()[0].as_str(), "b");
    assert_eq!(candidates(&read, &held, alloc).as_slice().len(), 2);
    held[1] = String::from("fs=rw:a");
    assert_eq!(candidates(&read, &held, alloc).as_slice().len(), 1);
}
