//! Command routing and workspace selection before command-specific flag parsing.

use blaze_tool_rt::guarded;
use bstd::args::Args;
use bstd::mem::Frame;

/// Returns whether a sibling tool can own this command name.
pub fn external_candidate(name: &str) -> bool {
    use blaze_cli_spec::blaze_app::{BLAZE_APP, find_subcommand};
    blaze_tool_rt::sibling::valid_subcommand(name)
        && !matches!(name, "help" | "daemon" | "status")
        && find_subcommand(name).is_none()
        && !BLAZE_APP.renamed.iter().any(|renamed| renamed.old == name)
}

/// Transport options never reach the command parser or consume guest arguments.
pub fn transport_args(args: Args, alloc: blaze_own::SharedAlloc<'static>) -> (Args, bool) {
    // An external tool owns all words after its name, including `--no-daemon`.
    if args.get(1).map_or(false, external_candidate) {
        return (args, true);
    }
    if args.get(1) == Some("status") {
        let words = with alloc = alloc.local() {
            let mut words = guarded::Scratch::new();
            words.push("blaze");
            words.push("daemon");
            words.extend_from_iter(args.each().skip(1));
            words
        };
        return (Args::from_list(bstd::args::ArgList::from_slices_in(words.as_slice(), alloc)), true);
    }
    if !args.each().skip(1).take_while(|word| *word != "--").any(|word| word == "--no-daemon") {
        return (args, false);
    }
    let words = with alloc = alloc.local() {
        let mut words = guarded::Scratch::with_capacity(args.len());
        let mut guest = false;
        for (index, word) in args.each().enumerate() {
            if index != 0 && !guest && word == "--no-daemon" {
                continue;
            }
            guest |= index != 0 && word == "--";
            words.push(word);
        }
        words
    };
    (Args::from_list(bstd::args::ArgList::from_slices_in(words.as_slice(), alloc)), true)
}

/// Extracts `--manifest-path <PATH>` or `--manifest-path=<PATH>` from `args` before any `--`
/// passthrough separator so child program arguments are never misinterpreted.
pub fn extract_manifest_path(args: &Args) -> Result<Option<&str>, &'static str> {
    let mut iter = args.each().skip(2).take_while(|a| *a != "--");
    let mut found = None;
    while let Some(arg) = iter.next() {
        if arg == "--manifest-path" {
            let val = iter.next().ok_or("--manifest-path requires a path to a `Cargo.toml` file")?;
            found = Some(val);
        } else if let Some(val) = arg.strip_prefix("--manifest-path=") {
            found = Some(val);
        }
    }
    Ok(found)
}

/// Extracts explicit `-p` / `--package` values from `args` before any `--` passthrough
/// separator so `units::lay` and `Graph::new` prune unreachable workspace proc-macros and
/// external crate fetches. Returns empty when `--workspace` / `--all` is present.
pub fn extract_packages<'a, 'f>(args: &'a Args, frame: &'f Frame) -> guarded::Scratch<'f, &'a str> {
    with alloc = frame.arena().alloc() {
        let mut out = guarded::Scratch::new();
        let mut iter = args.each().skip(2).take_while(|a| *a != "--");
        while let Some(arg) = iter.next() {
            if arg == blaze_cli_spec::FLAG_WORKSPACE || arg == "--all" {
                out.clear();
                return out;
            }
            if matches!(arg, "-p" | "--package") {
                if let Some(val) = iter.next().filter(|val| !val.is_empty()).filter(|val| !val.starts_with('-')) {
                    out.push(val);
                }
            } else if let Some(val) = arg.strip_prefix("--package=").or_else(|| arg.strip_prefix("-p=")) {
                if !val.is_empty() {
                    out.push(val);
                }
            }
        }
        out
    }
}
