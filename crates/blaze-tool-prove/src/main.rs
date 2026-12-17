//! `blaze-prove`: standalone sibling binary for `blaze prove` and `blaze check --verify`,
//! transparently dispatched by lean core `blaze` via `tool_dispatch.rs`.

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

pub mod prove_command;
pub mod verification_body;

use core::fmt;

use blaze_own::Alloc;
use blaze_own::fixed::FixedString;
use blaze_report::frame::Choice;
use blaze_report::frame::plain::View;
pub(crate) use blaze_tool_rt::checkout;
use blaze_tool_rt::cli_util::format_usage_text;
pub(crate) use blaze_tool_rt::guarded;
use blaze_tool_rt::guarded::{Guarded, Scratch, guard};
use blaze_tool_rt::sibling::normalize_tool_argv;
use bstd::args::{ArgList, Args};
use bstd::entry::{Error, Exit, Os, Status};
use bstd::fs::FsError;
use bstd::io::Missing;
use bstd::out::{Out, OutError};
use bstd::path::PathError;
use bstd::{Cx, Io};

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

#[derive(Debug)]
pub(crate) enum CliError {
    Usage(&'static str),
    UsageText(FixedString<160>),
    Missing(Missing),
    Path(PathError),
    Fs(FsError),
    Out(OutError),
    Manifest(blaze_toml::Error),
    Layout(Guarded<'static, blaze_own::cap::String>),
    LayoutAllocation { reason: blaze_own::TextHead<160>, source: blaze_own::AllocFailure },
    Text { what: &'static str },
    Number { what: &'static str, source: core::num::ParseIntError },
    Utf8 { what: &'static str, source: core::str::Utf8Error },
    Home { what: &'static str, source: bstd::fs::HomeError },
    Index { what: &'static str, source: core::num::TryFromIntError },
    Signals(bstd::procs::SignalError),
}

impl CliError {
    // Layout errors borrow the per-command frame. Keep the diagnostic across teardown.
    fn layout(
        error: blaze_manifest::layout::LayoutError<'_>,
        frame: &bstd::mem::Frame,
        diagnostics: blaze_own::SharedAlloc<'static>,
    ) -> Self {
        let reason = blaze_own::text::format(frame, format_args!("{error}"));
        let storage = Alloc::from(diagnostics);
        let saved = with alloc = storage { blaze_own::cap::String::try_from_str(reason.as_str()) };
        match saved {
            Ok(text) => Self::Layout(guard(text, storage)),
            Err(source) => Self::LayoutAllocation { reason: blaze_own::TextHead::of(reason.as_str()), source },
        }
    }
}

impl fmt::Display for CliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CliError::Usage(what) => f.write_str(what),
            CliError::UsageText(what) => f.write_str(what.as_str()),
            CliError::Missing(err) => write!(f, "{err}"),
            CliError::Path(err) => write!(f, "{err}"),
            CliError::Fs(err) => write!(f, "{err}"),
            CliError::Out(err) => write!(f, "{err}"),
            CliError::Manifest(err) => write!(f, "the program: the package's manifest: {err}"),
            CliError::Layout(err) => write!(f, "the program: the package's manifest: {err}"),
            CliError::LayoutAllocation { reason, source } => {
                write!(f, "the program: the package's manifest: {reason} (saving the diagnostic failed: {source})")
            }
            CliError::Text { what }
            | CliError::Number { what, .. }
            | CliError::Utf8 { what, .. }
            | CliError::Home { what, .. }
            | CliError::Index { what, .. } => f.write_str(what),
            CliError::Signals(err) => write!(f, "command signal handler: {err}"),
        }
    }
}

impl core::error::Error for CliError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Number { source, .. } => Some(source),
            Self::Utf8 { source, .. } => Some(source),
            Self::Home { source, .. } => Some(source),
            Self::Index { source, .. } => Some(source),
            Self::Missing(err) => Some(err),
            Self::Path(err) => Some(err),
            Self::Fs(err) => Some(err),
            Self::Out(err) => Some(err),
            Self::Manifest(err) => Some(err),
            Self::LayoutAllocation { source, .. } => Some(source),
            Self::Usage(_) | Self::UsageText(_) | Self::Text { .. } | Self::Layout(_) | Self::Signals(_) => None,
        }
    }
}

blaze_own::enum_from!(CliError {
    Missing(Missing),
    Path(PathError),
    Fs(FsError),
    Out(OutError),
});

pub(crate) fn parse_error_to_cli(error: bstd::cli::CliError<'_>) -> CliError {
    CliError::UsageText(format_usage_text(&error))
}

pub(crate) fn choice(word: &str) -> Result<Choice, CliError> {
    blaze_tool_rt::cli_util::choice(word).map_err(CliError::Usage)
}

pub(crate) mod clean {
    #[derive(Clone, Copy)]
    pub(crate) enum CheckoutEntry {
        Answer,
    }

    impl CheckoutEntry {
        pub(crate) const fn path(self) -> &'static str {
            match self {
                CheckoutEntry::Answer => blaze_paths::checkout::ANSWER,
            }
        }
    }
}

pub(crate) mod print {
    use bstd::Cx;
    use bstd::fs::{Content, Dir, Durable, ReadWrite};
    use bstd::path::Path;

    use crate::CliError;

    #[cfg(test)]
    pub(crate) const PROFILE: &str = blaze_paths::checkout::PROFILE;

    pub(crate) fn ensure_checkout_ignore(cx: &Cx, root: &Dir<ReadWrite>) -> Result<(), CliError> {
        let path = Path::new(".blaze/.gitignore")?;
        if root.stat(cx, &path)?.is_none() {
            root.publish(cx, &path, Content::bytes(b"*\n"), Durable::No)?;
        }
        Ok(())
    }
}

pub(crate) mod single_file {
    pub(crate) fn is_script_arg(raw: &str) -> bool {
        raw.ends_with(".rs") && raw.len() > 3
    }
}

pub(crate) mod units {
    use blaze_own::{Alloc, cap::String};
    use bstd::mem::Frame;

    use crate::CliError;
    use crate::guarded::guard;

    pub(crate) fn manifest_start_dir<'f>(manifest_path: &str, frame: &'f Frame) -> Result<&'f str, CliError> {
        if manifest_path.is_empty() {
            return Err(CliError::Usage("--manifest-path requires a path to a `Cargo.toml` file"));
        }
        if manifest_path.starts_with('/') {
            return Err(CliError::Usage(
                "--manifest-path must be relative to the checkout root (no leading `/`)",
            ));
        }
        let mut parts = manifest_path.split('/').filter(|part| !part.is_empty() && *part != ".");
        if parts.clone().any(|part| part == "..") {
            return Err(CliError::Usage(
                "--manifest-path cannot contain `..` (must stay beneath the checkout root)",
            ));
        }
        if parts.next_back() != Some("Cargo.toml") {
            return Err(CliError::Usage("--manifest-path must name a `Cargo.toml` file"));
        }
        let Some(first) = parts.next() else { return Ok("") };
        with alloc = Alloc::of(frame) {
            let mut joined = guard(String::with_capacity(manifest_path.len().min(4096)), alloc);
            joined.0.push_str(first);
            for part in parts {
                joined.0.push('/');
                joined.0.push_str(part);
            }
            Ok(&*frame.alloc_str(joined.as_str()))
        }
    }
}

pub(crate) mod sweep {
    use blaze_manifest::layout::Entry;
    use blaze_own::Alloc;
    use bstd::Cx;
    use bstd::fs::{Dir, EntryKind, ReadWrite};
    use bstd::mem::Frame;
    use bstd::path::Path;

    use crate::CliError;
    use crate::guarded::Scratch;

    pub(crate) fn list_dir<'f>(
        cx: &Cx,
        root: &Dir<ReadWrite>,
        dir: &str,
        frame: &'f Frame,
    ) -> Result<Option<Scratch<'f, Entry<'f>>>, CliError> {
        let listed = if dir.is_empty() {
            root.own_entries(cx)?
        } else {
            match root.entries(cx, &Path::new(dir)?)? {
                Some(entries) => entries,
                None => return Ok(None),
            }
        };
        let mut entries = with alloc = Alloc::of(frame) { Scratch::with_capacity(listed.len()) };
        for idx in 0..listed.len() {
            let name = listed.name(idx);
            if matches!(name, ".git" | "target" | ".blaze") {
                continue;
            }
            let is_dir = matches!(listed.kind(idx), EntryKind::Dir);
            with alloc = Alloc::of(frame) { entries.push(Entry { name: &*frame.alloc_str(name), is_dir }) };
        }
        Ok(Some(entries))
    }
}

pub(crate) mod run_package {
    use bstd::Cx;
    use bstd::fs::{Dir, Fs, FsKind, ReadWrite};
    use bstd::mem::{Bytes, Frame};
    use bstd::path::Path;

    use crate::CliError;
    use crate::checkout::Checkout;

    pub(crate) struct Located<'f> {
        pub(crate) root: Dir<ReadWrite>,
        pub(crate) member: &'f str,
        pub(crate) manifest: Option<&'f str>,
    }

    fn has_workspace_table(
        cx: &Cx, dir: &Dir<ReadWrite>, manifest: &str, frame: &Frame,
    ) -> Result<bool, CliError> {
        let path = Path::new(manifest)?;
        let mut buf = Bytes::new_in(frame, "prove locate workspace");
        if let Err(error) = dir.read_all(cx, &path, &mut buf) {
            if error.kind == FsKind::NotFound {
                return Ok(false);
            }
            return Err(CliError::Fs(error));
        }
        let text = core::str::from_utf8(buf.as_slice()).map_err(|source| CliError::Utf8 {
            source,
            what: "workspace manifest is not valid UTF-8",
        })?;
        blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, frame, |doc| {
            doc.root().get("workspace").is_some()
        }).map_err(CliError::Manifest)
    }

    pub(crate) fn locate_with_manifest<'f>(
        cx: &Cx,
        fs: &Fs,
        checkout: &Checkout,
        manifest_path: Option<&str>,
        frame: &'f Frame,
    ) -> Result<Located<'f>, CliError> {
        let held_manifest = manifest_path.map(|mp| &*frame.alloc_str(mp));
        match checkout {
            Checkout::Here => Ok(Located {
                root: fs.root(),
                member: "",
                manifest: held_manifest,
            }),
            Checkout::Under(rel) => {
                if held_manifest.is_none() {
                    let root = fs.root();
                    let sub_manifest = blaze_own::text::format(frame, format_args!("{}/Cargo.toml", rel.as_str()));
                    if has_workspace_table(cx, &root, "Cargo.toml", frame)?
                        && !has_workspace_table(cx, &root, sub_manifest.as_str(), frame)?
                    {
                        match root.stat(cx, rel) {
                            Ok(Some(meta)) if meta.dir => {
                                return Ok(Located {
                                    root,
                                    member: &*frame.alloc_str(rel.as_str()),
                                    manifest: None,
                                });
                            }
                            Ok(_) => {}
                            Err(e) if e.kind == FsKind::NotFound => {}
                            Err(e) => return Err(CliError::Fs(e)),
                        }
                    }
                }
                let dir = fs.open_dir(cx, rel)?;
                Ok(Located {
                    root: dir,
                    member: "",
                    manifest: held_manifest,
                })
            }
        }
    }
}

pub(crate) mod pkg_selector {
    use blaze_own::Alloc;
    use bstd::Cx;
    use bstd::fs::{Dir, ReadWrite};
    use bstd::mem::Frame;

    use crate::CliError;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) enum ExpandedPackages<'f> {
        Plain,
        #[expect(dead_code, reason = "query variant preserved to match prove_command match arms")]
        Query {
            packages: &'f [&'f str],
        },
    }

    pub(crate) fn expand_package_specs<'f>(
        _cx: &Cx,
        _root: &Dir<ReadWrite>,
        _packages: &[&str],
        _frame: &'f Frame,
        _alloc: Alloc<'static>,
    ) -> Result<ExpandedPackages<'f>, CliError> {
        // Core `blaze check` pre-expands any `-p` glob/query selectors before invoking
        // `blaze-prove --check-hook`, so package names received here are plain literal names.
        Ok(ExpandedPackages::Plain)
    }
}

fn telemetry_level(args: &Args) -> bstd::telemetry::Level {
    match args.each().skip(1).take_while(|arg| *arg != "--").any(|arg| arg == "--stats") {
        true => bstd::telemetry::Level::Spans,
        false => bstd::telemetry::Level::Totals,
    }
}

/// Internal post-check verification hook invoked by lean core `blaze check` / `blaze check --verify`:
/// `blaze-prove --check-hook [--dir <d>] [--manifest-path <m>] [-p <pkg>]... [--explicit]
/// [--view person|agent|json] [--color auto|always|never] [--stats]`
fn run_check_hook(
    cx: &Cx,
    args: &Args,
    fs: &bstd::fs::Fs,
    out: &Out,
    err: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let mut dir: Option<&str> = None;
    let mut manifest_path: Option<&str> = None;
    let mut packages = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut explicit = false;
    let mut view: Option<View> = None;
    let mut color = Choice::Auto;
    let mut stats = false;

    let mut iter = args.each().skip(2);
    while let Some(arg) = iter.next() {
        match arg {
            "--dir" => {
                if dir.is_some() {
                    return Err(CliError::Usage("--check-hook: duplicate --dir"));
                }
                dir = Some(iter.next().ok_or(CliError::Usage("--check-hook: --dir requires a value"))?);
            }
            "--manifest-path" => {
                if manifest_path.is_some() {
                    return Err(CliError::Usage("--check-hook: duplicate --manifest-path"));
                }
                manifest_path = Some(
                    iter.next()
                        .ok_or(CliError::Usage("--check-hook: --manifest-path requires a value"))?,
                );
            }
            "-p" | "--package" => {
                let pkg = iter
                    .next()
                    .ok_or(CliError::Usage("--check-hook: -p requires a package name"))?;
                with alloc = Alloc::of(frame) { packages.push(pkg) };
            }
            "--explicit" => explicit = true,
            "--view" => {
                let raw = iter.next().ok_or(CliError::Usage("--check-hook: --view requires a value"))?;
                view = Some(View::parse(raw).ok_or(CliError::Usage("--view is person, agent or json"))?);
            }
            "--color" => {
                let raw = iter.next().ok_or(CliError::Usage("--check-hook: --color requires a value"))?;
                color = choice(raw)?;
            }
            "--stats" => stats = true,
            _ => return Err(CliError::Usage("--check-hook: unknown internal flag")),
        }
    }

    prove_command::run_verify_after_check(
        cx,
        fs,
        dir,
        manifest_path,
        packages.as_slice(),
        explicit,
        view,
        color,
        stats,
        out,
        err,
        heap,
    )
}

fn run(cx: &Cx, io: Io, heap: bstd::mem::Heap) -> Result<Status, Error> {
    let _command_interrupt = bstd::procs::CommandInterrupt::install().map_err(CliError::Signals)?;
    let heap = heap.root();
    let out = io.need_out()?;
    let err = io.need_err()?;
    let args = io.need_args()?;
    let fs = io.need_fs()?;
    drop(io);

    if args.get(1) == Some("--check-hook") {
        return run_check_hook(cx, &args, &fs, &out, &err, heap).map_err(Error::from);
    }

    let frame_alloc = Alloc::of(cx.frame());
    let mut raw = with alloc = frame_alloc { Scratch::with_capacity(args.len()) };
    with alloc = frame_alloc { raw.extend_from_iter(args.each()) };
    let norm = normalize_tool_argv("prove", &["prove"], raw.as_slice(), frame_alloc);
    let arg_list = ArgList::from_slices_in(norm.as_slice(), heap.shared());
    let norm_args = Args::from_list(arg_list);

    prove_command::run(cx, &norm_args, &fs, &out, &err, heap).map_err(Error::from)
}

fn main() -> Exit {
    bstd::entry::run_with_heap_at(Os::process(), telemetry_level, run)
}
