//! The pinned toolchain's facts as constants (D162, docs/plan/design/end-state.md): the one
//! Rust reader of the repository's `tools/pins/` folder (`tools/pins/README.md` says what each file is).
//!
//! Every fact is made at compile time: the files are `include_str!`ed here, the only include of
//! a file outside its own crate's folder, and parsed by the `const fn`s below, so a malformed or
//! missing pin stops the build with an error naming the file and the line. Facts that two files
//! both state are checked to agree here too, at compile time (the nightly in `tools/pins/toolchain`
//! and `tools/pins/rust.txt`; rustc's version line and commit in `tools/pins/rust.txt` and in the recorded
//! answers): nothing is copied, so no test holds copies equal.
//!
//! - [`RUST`]: `tools/pins/rust.txt`, written by `harness/toolchain_pins.py` from the nightly's channel
//!   manifest: the toolchain's name ([`TOOLCHAIN`]), `rustc -V` ([`RUSTC_V`]) and its parts
//!   ([`RUSTC_VERSION`], [`RELEASE`], [`COMMIT_HASH`], [`COMMIT_DATE`]), `cargo -V` ([`CARGO_V`],
//!   [`CARGO_VERSION`]), and [`ARCHIVES`]: each file blaze downloads with its SHA-256 and size.
//! - [`RUSTC_LLVM`]: the `LLVM version:` of the pinned rustc's `-vV`, from the recorded answers
//!   (`tools/pins/answers/rustc.json`, written by `harness/answers.py`); only those bytes are kept, not
//!   the 400 KB file.
//! - [`LLVM_JSON`], [`CLANG_JSON`]: the LLVM blaze links and the C toolchain native build scripts
//!   run with, whose readers (vendor/llvm-sys, blaze-build-script `toolchain`) parse them; their
//!   top-level [`LLVM_VERSION`], [`LLVM_COMMIT`] and [`CLANG_VERSION`] are read here.
//! - The `*_PATH` constants: each file's path from the repository's root, for messages and for
//!   the tools that read a checkout's files by path (scripts/src/bin/toolchain_cut.rs).
//!
//! No dependency, so that every crate can take the facts from here: blaze-manifest is below
//! blaze-toolchain (blaze-toolchain -> blaze-fetch -> blaze-manifest), so the facts cannot live
//! in blaze-toolchain itself.
//!
//! Only embedded pins assert validity at compile time. Public parsers return
//! the first diagnostic for malformed input.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

/// `tools/pins/toolchain`: the nightly's name and a line feed, what rustup and the shell read.
pub const TOOLCHAIN_PATH: &str = "tools/pins/toolchain";
/// `tools/pins/rust.txt`: the nightly's version lines, commit and archives.
pub const RUST_PATH: &str = "tools/pins/rust.txt";
/// `tools/pins/llvm.json`: the LLVM blaze links.
pub const LLVM_PATH: &str = "tools/pins/llvm.json";
/// `tools/pins/clang.json`: the C toolchain, shelf programs and host tools native build scripts run with.
pub const CLANG_PATH: &str = "tools/pins/clang.json";
/// `tools/pins/answers/rustc.json`: what the pinned rustc answers, per target.
pub const ANSWERS_PATH: &str = "tools/pins/answers/rustc.json";
/// `tools/pins/answers/own_targets.json`: the same answers for blaze's own targets, which no rustc has.
pub const OWN_TARGETS_PATH: &str = "tools/pins/answers/own_targets.json";
/// `tools/pins/answers/clang.json`: what the pinned clang answers to a build script's compiler probes.
pub const CLANG_ANSWERS_PATH: &str = "tools/pins/answers/clang.json";

const TOOLCHAIN_TEXT: &str = include_str!("../../../tools/pins/toolchain");
/// `tools/pins/rust.txt` as checked in.
pub const RUST_TXT: &str = include_str!("../../../tools/pins/rust.txt");
/// `tools/pins/llvm.json` as checked in.
pub const LLVM_JSON: &str = include_str!("../../../tools/pins/llvm.json");
/// `tools/pins/clang.json` as checked in.
pub const CLANG_JSON: &str = include_str!("../../../tools/pins/clang.json");
/// `tools/pins/answers/clang.json` as checked in: read by blaze-build-script `c_tasks_probe`, whose
/// digest is in every wasm build script's base key.
pub const CLANG_ANSWERS_JSON: &str = include_str!("../../../tools/pins/answers/clang.json");
/// `tools/pins/base-tools.json`: the pinned base tool set a sandboxed build step runs (D192).
pub const BASE_TOOLS_PATH: &str = "tools/pins/base-tools.json";
/// `tools/pins/base-tools.json` as checked in: read by blaze-base-tools `pins`, whose set's digest is
/// in the key of every step that ran one of its programs.
pub const BASE_TOOLS_JSON: &str = include_str!("../../../tools/pins/base-tools.json");
/// Read at compile time only; never in a value a program keeps (the facts below copy out the
/// few bytes they need).
const ANSWERS_JSON: &str = include_str!("../../../tools/pins/answers/rustc.json");

/// A downloaded file's pin: its SHA-256, 64 lower-case hex digits, and its size in bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FilePin {
    pub sha256: &'static str,
    pub bytes: u64,
}

/// One file of the nightly blaze downloads for a host: `<host> <package> <target> <sha256> <bytes>`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Archive {
    pub host: &'static str,
    pub package: &'static str,
    pub target: &'static str,
    pub file: FilePin,
}

/// `tools/pins/rust.txt`, read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rust {
    /// `nightly-2026-10-27`: the `release` line's first field.
    pub toolchain: &'static str,
    /// `2026-10-27`.
    pub date: &'static str,
    /// `nightly`.
    pub channel: &'static str,
    /// The `rustc` line whole: what `rustc -V` prints.
    pub rustc_v: &'static str,
    /// `rustc_v` after `rustc `.
    pub rustc_version: &'static str,
    /// The first word of `rustc_version`: `1.101.0-nightly`.
    pub release: &'static str,
    /// The date in `rustc_version`'s parentheses: the commit's date.
    pub commit_date: &'static str,
    /// The `cargo` line whole: what `cargo -V` prints.
    pub cargo_v: &'static str,
    /// `cargo_v` after `cargo `.
    pub cargo_version: &'static str,
    /// The rust-lang/rust commit, 40 hex digits.
    pub commit: &'static str,
    /// The channel manifest's own pin.
    pub manifest: FilePin,
}

// Called only from const initializers. Copy keeps the result free of
// destructors during Stage-0 constant evaluation.
const fn embedded<T: Copy>(result: Result<T, PinError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{}", error.as_str()),
    }
}

const EMPTY_FILE: FilePin = FilePin { sha256: "", bytes: 0 };
const EMPTY_ARCHIVE: Archive = Archive { host: "", package: "", target: "", file: EMPTY_FILE };

/// `tools/pins/rust.txt`, read at compile time.
pub const RUST: Rust = embedded(try_parse_rust(RUST_PATH, RUST_TXT));
/// The pinned nightly's name, `nightly-YYYY-MM-DD`.
pub const TOOLCHAIN: &str = RUST.toolchain;
/// The nightly's date.
pub const DATE: &str = RUST.date;
/// The nightly's channel, `nightly`.
pub const CHANNEL: &str = RUST.channel;
/// What `rustc -V` of the pinned nightly prints (without the line feed).
pub const RUSTC_V: &str = RUST.rustc_v;
/// [`RUSTC_V`] after `rustc `.
pub const RUSTC_VERSION: &str = RUST.rustc_version;
/// `release:` of `rustc -vV`.
pub const RELEASE: &str = RUST.release;
/// The pinned rustc's `(major, minor, patch)` release triple, parsed from [`RELEASE`] at compile time.
pub const RUSTC_RELEASE_TRIPLE: (u16, u16, u16) = embedded(parse_release_triple(RUST_PATH, RUST.release));
/// `commit-hash:` of `rustc -vV`.
pub const COMMIT_HASH: &str = RUST.commit;
/// `commit-date:` of `rustc -vV`.
pub const COMMIT_DATE: &str = RUST.commit_date;
/// What `cargo -V` of the pinned nightly prints (without the line feed).
pub const CARGO_V: &str = RUST.cargo_v;
/// [`CARGO_V`] after `cargo `: the form cargo names itself by in its messages.
pub const CARGO_VERSION: &str = RUST.cargo_version;

/// How many archive rows `tools/pins/rust.txt` has.
pub const ARCHIVE_COUNT: usize = count_archives(RUST_TXT);
const TABLE: ([Archive; ARCHIVE_COUNT], [Archive; ARCHIVE_COUNT]) =
    embedded(archive_table::<ARCHIVE_COUNT>(RUST_PATH, RUST_TXT));
/// Every archive row of `tools/pins/rust.txt`, in the file's order.
pub const ARCHIVES: [Archive; ARCHIVE_COUNT] = TABLE.0;

/// The archive of `package` for `target` that `host` downloads, if `tools/pins/rust.txt` pins one.
pub const fn archive(host: &str, package: &str, target: &str) -> Option<Archive> {
    let mut rest: &[Archive] = &TABLE.1;
    while !rest.is_empty() {
        let (left, right) = rest.split_at(rest.len() / 2);
        let Some((row, tail)) = right.split_first() else { return None };
        let order = key_order(row, host, package, target);
        if order == 0 {
            return Some(*row);
        }
        rest = if order < 0 { tail } else { left };
    }
    None
}

/// `version` of `tools/pins/llvm.json`.
pub const LLVM_VERSION: &str = embedded(try_json_str(LLVM_PATH, LLVM_JSON, 2, "version", false));
/// `commit` of `tools/pins/llvm.json`: the fork's commit.
pub const LLVM_COMMIT: &str = embedded(try_json_str(LLVM_PATH, LLVM_JSON, 2, "commit", false));
/// `version` of `tools/pins/clang.json`.
pub const CLANG_VERSION: &str = embedded(try_json_str(CLANG_PATH, CLANG_JSON, 2, "version", false));

/// The answers' top-level `version` and `verbose` (raw JSON string bodies, escapes kept): they
/// are the two last keys. The remainder is scanned for shadowing keys.
const ANSWERED_VERSION: &str = embedded(try_json_str(ANSWERS_PATH, ANSWERS_JSON, 1, "version", true));
const ANSWERED_VERBOSE: &str = embedded(try_json_str(ANSWERS_PATH, ANSWERS_JSON, 1, "verbose", true));
const RUSTC_LLVM_BYTES: Small = embedded(llvm_bytes());

const fn llvm_bytes() -> Result<Small, PinError> {
    let version = match try_verbose_field(ANSWERED_VERBOSE, "LLVM version: ") {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    Small::of(ANSWERS_PATH, version)
}

/// `LLVM version:` of `rustc -vV` of the pinned nightly, as the recorded answers hold it.
pub const RUSTC_LLVM: &str = embedded(Small::as_str(&RUSTC_LLVM_BYTES));

// The facts two files state agree, or the build stops naming both.
const _: () = embedded(check_facts());

const fn check_facts() -> Result<(), PinError> {
    if !is_hex(LLVM_COMMIT, 40) {
        return Err(PinError::new().s(LLVM_PATH).s(": expected a 40-digit lower-case commit hash"));
    }
    let text = TOOLCHAIN_TEXT.as_bytes();
    let name = RUST.toolchain.as_bytes();
    if !(matches!(text.len().checked_sub(name.len()), Some(1)) && at(text, name.len()) == b'\n' && starts(text, 0, name)) {
        return Err(PinError::new()
            .s(TOOLCHAIN_PATH)
            .s(":1: is not `")
            .s(RUST.toolchain)
            .s("` and a line feed, the nightly ")
            .s(RUST_PATH)
            .s("'s `release` line names: harness/toolchain_pins.py '{\"write\": true}' writes ")
            .s(RUST_PATH)
            .s(" from ")
            .s(TOOLCHAIN_PATH));
    }
    if !eq(ANSWERED_VERSION, RUST.rustc_version) {
        return Err(PinError::new()
            .s(ANSWERS_PATH)
            .s(": `version` is `")
            .s(ANSWERED_VERSION)
            .s("`, and ")
            .s(RUST_PATH)
            .s(" pins rustc `")
            .s(RUST.rustc_version)
            .s("`: the answers are of another nightly; run harness/answers.py --write on each host"));
    }
    let commit = match try_verbose_field(ANSWERED_VERBOSE, "commit-hash: ") {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let fields = [
        ("rustc ", RUST.rustc_version),
        ("commit-date: ", RUST.commit_date),
        ("release: ", RUST.release),
    ];
    let mut rest = fields.as_slice();
    while let Some(((name, expected), tail)) = rest.split_first() {
        match try_verbose_field(ANSWERED_VERBOSE, name) {
            Ok(value) if eq(value, expected) => rest = tail,
            Ok(_) => return Err(PinError::new().s(ANSWERS_PATH).s(": verbose version, date or release disagrees with ").s(RUST_PATH)),
            Err(error) => return Err(error),
        }
    }
    if !eq(commit, RUST.commit) {
        return Err(PinError::new()
            .s(ANSWERS_PATH)
            .s(": `verbose` says commit-hash ")
            .s(commit)
            .s(", and ")
            .s(RUST_PATH)
            .s(" pins commit ")
            .s(RUST.commit)
            .s(": run harness/answers.py --write on each host"));
    }
    Ok(())
}

/// `tools/pins/rust.txt`'s form: `#` lines and empty lines are comments; `release <toolchain> <date>
/// <channel>`, `rustc <rustc -V>`, `cargo <cargo -V>`, `commit <40 hex>` and `manifest <sha256>
/// <bytes>` each once; every other line an archive row `<host> <package> <target> <sha256>
/// <bytes>`. Retains the first diagnostic, including archive row syntax errors.
pub const fn try_parse_rust(path: &str, text: &'static str) -> Result<Rust, PinError> {
    let bytes = text.as_bytes();
    let mut toolchain: Option<&'static str> = None;
    let mut date = "";
    let mut channel = "";
    let mut rustc_v: Option<&'static str> = None;
    let mut cargo_v: Option<&'static str> = None;
    let mut commit: Option<&'static str> = None;
    let mut manifest: Option<FilePin> = None;
    let mut start = 0;
    let mut line = 1usize;
    while start < bytes.len() {
        let end = line_end(bytes, start);
        if end > start && at(bytes, start) != b'#' {
            let Some((key_start, key_end)) = word(bytes, start, end) else { return Err(bad(path, line, "a line of spaces")) };
            let key = match slice(path, text, key_start, key_end) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            if eq(key, "release") {
                if toolchain.is_some() {
                    return Err(bad(path, line, "a second `release` line"));
                }
                if words(bytes, start, end) != 4 {
                    return Err(bad(path, line, "`release` takes <toolchain> <date> <channel>"));
                }
                let Some((a, b)) = word(bytes, key_end, end) else { return Err(bad(path, line, "no toolchain")) };
                let Some((c, d)) = word(bytes, b, end) else { return Err(bad(path, line, "no date")) };
                let Some((e, f)) = word(bytes, d, end) else { return Err(bad(path, line, "no channel")) };
                let name = match slice(path, text, a, b) {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                };
                date = match slice(path, text, c, d) {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                };
                channel = match slice(path, text, e, f) {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                };
                if !pin_component(channel) {
                    return Err(bad(path, line, "invalid channel name"));
                }
                if !is_date(date) {
                    return Err(bad(path, line, "the date is not YYYY-MM-DD"));
                }
                // The toolchain is `<channel>-<date>`.
                let named = name.as_bytes();
                let Some(date_start) = named.len().checked_sub(date.len()) else {
                    return Err(bad(path, line, "the toolchain is not `<channel>-<date>`"));
                };
                if !(matches!(date_start.checked_sub(channel.len()), Some(1))
                    && starts(named, 0, channel.as_bytes())
                    && at(named, channel.len()) == b'-'
                    && starts(named, date_start, date.as_bytes()))
                {
                    return Err(bad(path, line, "the toolchain is not `<channel>-<date>`"));
                }
                toolchain = Some(name);
            } else if eq(key, "rustc") {
                if rustc_v.is_some() {
                    return Err(bad(path, line, "a second `rustc` line"));
                }
                rustc_v = Some(match slice(path, text, start, end) {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                });
            } else if eq(key, "cargo") {
                if cargo_v.is_some() {
                    return Err(bad(path, line, "a second `cargo` line"));
                }
                cargo_v = Some(match slice(path, text, start, end) {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                });
            } else if eq(key, "commit") {
                if commit.is_some() {
                    return Err(bad(path, line, "a second `commit` line"));
                }
                let Some((a, b)) = word(bytes, key_end, end) else { return Err(bad(path, line, "no commit")) };
                let hash = match slice(path, text, a, b) {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                };
                if words(bytes, start, end) != 2 || !is_hex(hash, 40) {
                    return Err(bad(path, line, "`commit` takes 40 lower-case hex digits"));
                }
                commit = Some(hash);
            } else if eq(key, "manifest") {
                if manifest.is_some() {
                    return Err(bad(path, line, "a second `manifest` line"));
                }
                if words(bytes, start, end) != 3 {
                    return Err(bad(path, line, "`manifest` takes <sha256> <bytes>"));
                }
                manifest = Some(match file_pin(path, line, text, key_end, end) {
                    Ok(value) => value,
                    Err(error) => return Err(error),
                });
            } else {
                // An archive row, read whole by `try_archives`; here its form is checked.
                if let Err(error) = archive_row(path, line, text, start, end) {
                    return Err(error);
                }
            }
        }
        if end >= bytes.len() { break }
        start = end + 1;
        line = line.saturating_add(1);
    }
    let Some(toolchain) = toolchain else { return Err(missing(path, "release")) };
    let Some(rustc_v) = rustc_v else { return Err(missing(path, "rustc")) };
    let Some(cargo_v) = cargo_v else { return Err(missing(path, "cargo")) };
    let Some(commit) = commit else { return Err(missing(path, "commit")) };
    let Some(manifest) = manifest else { return Err(missing(path, "manifest")) };
    let rustc_version = match version_after(path, rustc_v, "rustc ") {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let cargo_version = match version_after(path, cargo_v, "cargo ") {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let (release, short, commit_date) = match version_parts(path, rustc_version) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let (cargo_release, _, _) = match version_parts(path, cargo_version) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    if let Err(error) = parse_release_triple(path, release) {
        return Err(error);
    }
    let Some(suffix) = find(release.as_bytes(), 0, b"-") else {
        return Err(PinError::new().s(path).s(": no release channel in ").s(release));
    };
    let Some(channel_start) = suffix.checked_add(1) else { return Err(missing(path, "release channel")) };
    let release_channel = match slice(path, release, channel_start, release.len()) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    if !eq(release_channel, channel) || !eq(cargo_release, release) {
        return Err(PinError::new().s(path).s(": inconsistent channel or release across release, rustc and cargo lines"));
    }
    if !starts(commit.as_bytes(), 0, short.as_bytes()) {
        return Err(PinError::new().s(path).s(": rustc commit ").s(short).s(" is not a prefix of ").s(commit));
    }
    Ok(Rust { toolchain, date, channel, rustc_v, rustc_version, release, commit_date, cargo_v, cargo_version, commit, manifest })
}

/// Both version lines carry a release, an abbreviated commit and a date.
const fn version_parts(path: &str, version: &'static str) -> Result<(&'static str, &'static str, &'static str), PinError> {
    let rb = version.as_bytes();
    let Some((r0, r1)) = word(rb, 0, rb.len()) else { return Err(PinError::new().s(path).s(": empty version")) };
    let release = match slice(path, version, r0, r1) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let Some((s0, s1)) = word(rb, r1, rb.len()) else { return Err(PinError::new().s(path).s(": missing commit in ").s(version)) };
    let Some((d0, d1)) = word(rb, s1, rb.len()) else { return Err(PinError::new().s(path).s(": missing date in ").s(version)) };
    let Some(close) = d1.checked_sub(1) else { return Err(missing(path, "commit date")) };
    if !(r0 == 0 && matches!(s0.checked_sub(r1), Some(1)) && matches!(d0.checked_sub(s1), Some(1)) && at(rb, s0) == b'(' && at(rb, close) == b')' && d1 == rb.len()) {
        return Err(PinError::new().s(path).s(": expected <release> (<commit> <date>), got ").s(version));
    }
    if s0 >= s1 { return Err(missing(path, "commit")) }
    let short = match slice(path, version, s0 + 1, s1) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let commit_date = match slice(path, version, d0, close) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    if short.is_empty() || short.len() > 40 || !is_hex(short, short.len()) || !is_date(commit_date) {
        return Err(PinError::new().s(path).s(": invalid commit or date in ").s(version));
    }
    Ok((release, short, commit_date))
}

/// How many archive rows `text` (`tools/pins/rust.txt`'s form) has.
pub const fn count_archives(text: &str) -> usize {
    let bytes = text.as_bytes();
    let (mut start, mut count) = (0, 0usize);
    while start < bytes.len() {
        let end = line_end(bytes, start);
        if end > start && at(bytes, start) != b'#' && is_archive_line(bytes, start, end) {
            // At most one row per byte.
            count = count.saturating_add(1);
        }
        if end >= bytes.len() { break }
        start = end + 1;
    }
    count
}

/// The `N` archive rows in file order. Check syntax, count and uniqueness,
/// retaining the first diagnostic.
pub const fn try_archives<const N: usize>(path: &str, text: &'static str) -> Result<[Archive; N], PinError> {
    match archive_table::<N>(path, text) {
        Ok((rows, _)) => Ok(rows),
        Err(error) => Err(error),
    }
}

// Keep the heap walk's error representation to a single index.
const fn heap_error(index: usize) -> PinError {
    PinError::new().s("invalid archive heap index ").n(index)
}

/// Build the lookup order separately so iteration retains the writer's order.
const fn archive_table<const N: usize>(path: &str, text: &'static str) -> Result<([Archive; N], [Archive; N]), PinError> {
    let bytes = text.as_bytes();
    let mut out = [EMPTY_ARCHIVE; N];
    let (mut start, mut line, mut filled) = (0, 1usize, 0);
    while start < bytes.len() {
        let end = line_end(bytes, start);
        if end > start && at(bytes, start) != b'#' && is_archive_line(bytes, start, end) {
            let row = match archive_row(path, line, text, start, end) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            if filled >= out.len() { return Err(bad(path, line, "more archive rows than counted")) }
            out[filled] = row;
            filled += 1;
        }
        if end >= bytes.len() { break }
        start = end + 1;
        line = line.saturating_add(1);
    }
    if filled != N {
        return Err(PinError::new().s(path).s(": fewer archive rows than counted"));
    }
    let mut sorted = out;
    let mut root = N / 2;
    while root > 0 {
        root -= 1;
        if let Err(index) = sift(&mut sorted, root, N) {
            return Err(heap_error(index));
        }
    }
    let mut end = N;
    while end > 1 {
        end -= 1;
        sorted.swap(0, end);
        if let Err(index) = sift(&mut sorted, 0, end) {
            return Err(heap_error(index));
        }
        let row = match archive_at(&sorted, end) {
            Ok(value) => value,
            Err(index) => return Err(heap_error(index)),
        };
        let maximum = match archive_at(&sorted, 0) {
            Ok(value) => value,
            Err(index) => return Err(heap_error(index)),
        };
        if key_order(maximum, row.host, row.package, row.target) == 0 {
            return Err(PinError::new().s(path).s(": duplicate archive ").s(row.host).s(" ").s(row.package).s(" ").s(row.target));
        }
    }
    Ok((out, sorted))
}

const fn archive_at(rows: &[Archive], index: usize) -> Result<&Archive, usize> {
    if index < rows.len() {
        if let Some(row) = rows.split_at(index).1.first() {
            return Ok(row);
        }
    }
    Err(index)
}

/// Restore the max heap after removing the largest key. Its new maximum
/// is the next key in descending order, so equality proves a duplicate.
const fn sift(rows: &mut [Archive], mut root: usize, end: usize) -> Result<(), usize> {
    while root < end / 2 {
        let mut child = root * 2 + 1;
        if child + 1 < end {
            let right = match archive_at(rows, child + 1) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            let left = match archive_at(rows, child) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            if key_order(left, right.host, right.package, right.target) < 0 {
                child += 1;
            }
        }
        let larger = match archive_at(rows, child) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        let parent = match archive_at(rows, root) {
            Ok(value) => value,
            Err(error) => return Err(error),
        };
        if key_order(parent, larger.host, larger.package, larger.target) >= 0 {
            break;
        }
        rows.swap(root, child);
        root = child;
    }
    Ok(())
}

const fn key_order(row: &Archive, host: &str, package: &str, target: &str) -> i8 {
    let pairs = [(row.host, host), (row.package, package), (row.target, target)];
    let mut fields = pairs.as_slice();
    while let Some(((a, b), tail)) = fields.split_first() {
        let mut k = 0;
        while k < a.len() && k < b.len() {
            let x = at(a.as_bytes(), k);
            let y = at(b.as_bytes(), k);
            if x != y {
                return if x < y { -1 } else { 1 };
            }
            k += 1;
        }
        if a.len() != b.len() {
            return if a.len() < b.len() { -1 } else { 1 };
        }
        fields = tail;
    }
    0
}

/// Whether the line `[start, end)` is an archive row: its first word is none of the keys.
const fn is_archive_line(bytes: &[u8], start: usize, end: usize) -> bool {
    let Some((a, b)) = word(bytes, start, end) else { return false };
    let key = part(bytes, a, b);
    !(eq_bytes(key, b"release") || eq_bytes(key, b"rustc") || eq_bytes(key, b"cargo") || eq_bytes(key, b"commit") || eq_bytes(key, b"manifest"))
}

const fn archive_row(path: &str, line: usize, text: &'static str, start: usize, end: usize) -> Result<Archive, PinError> {
    let bytes = text.as_bytes();
    if words(bytes, start, end) != 5 {
        return Err(bad(path, line, "an archive row is `<host> <package> <target> <sha256> <bytes>`"));
    }
    let Some((a, b)) = word(bytes, start, end) else { return Err(bad(path, line, "no host")) };
    let Some((c, d)) = word(bytes, b, end) else { return Err(bad(path, line, "no package")) };
    let Some((e, f)) = word(bytes, d, end) else { return Err(bad(path, line, "no target")) };
    let host = match slice(path, text, a, b) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let package = match slice(path, text, c, d) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let target = match slice(path, text, e, f) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    if !pin_component(host) || !pin_component(package) || !pin_component(target) {
        return Err(bad(path, line, "invalid archive host, package or target"));
    }
    Ok(Archive {
        host,
        package,
        target,
        file: match file_pin(path, line, text, f, end) {
            Ok(value) => value,
            Err(error) => return Err(error),
        },
    })
}

/// A single toolchain or archive name component, including dotted targets.
const fn pin_component(name: &str) -> bool {
    let bytes = name.as_bytes();
    if !at(bytes, 0).is_ascii_alphanumeric() {
        return false;
    }
    let mut k = 1;
    while k < bytes.len() {
        let byte = at(bytes, k);
        if !byte.is_ascii_alphanumeric() && !matches!(byte, b'-' | b'_' | b'.') {
            return false;
        }
        k += 1;
    }
    true
}

/// `<sha256> <bytes>` from `from` to `end`.
const fn file_pin(path: &str, line: usize, text: &'static str, from: usize, end: usize) -> Result<FilePin, PinError> {
    let bytes = text.as_bytes();
    let Some((a, b)) = word(bytes, from, end) else { return Err(bad(path, line, "no sha256")) };
    let Some((c, d)) = word(bytes, b, end) else { return Err(bad(path, line, "no size")) };
    let sha256 = match slice(path, text, a, b) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    if !is_hex(sha256, 64) {
        return Err(bad(path, line, "the sha256 is not 64 lower-case hex digits"));
    }
    let size_text = match slice(path, text, c, d) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let Some(size) = decimal(size_text) else { return Err(bad(path, line, "the size is not a decimal number of bytes")) };
    Ok(FilePin { sha256, bytes: size })
}

/// `line` after `prefix`, which it must start with.
const fn version_after(path: &str, line: &'static str, prefix: &str) -> Result<&'static str, PinError> {
    if !starts(line.as_bytes(), 0, prefix.as_bytes()) || line.len() == prefix.len() {
        return Err(PinError::new().s(path).s(": the line `").s(line).s("` is not `").s(prefix).s("<version>`"));
    }
    slice(path, line, prefix.len(), line.len())
}

/// Widen a byte in const evaluation, where From is unavailable.
const fn byte_index(byte: u8) -> usize {
    let mut index = 0usize.to_le_bytes();
    let [low, ..] = &mut index;
    *low = byte;
    usize::from_le_bytes(index)
}

/// The string value of the top-level `key` of the JSON `text`, written as its writers write it
/// (one key a line, `indent` spaces before a top-level key: `\n<indent>"key": "`), as its raw
/// body (escapes kept). Search starts at the end when `from_end`. Reject repeated
/// keys even when one occurrence has a non-string value.
/// Retains the first diagnostic.
pub const fn try_json_str(
    path: &str, text: &'static str, indent: usize, key: &str, from_end: bool,
) -> Result<&'static str, PinError> {
    let mut needle = Small::EMPTY;
    if !needle.push(b'\n') {
        return Err(too_long(path));
    }
    let mut spaces = 0;
    while spaces < indent {
        if !needle.push(b' ') {
            return Err(too_long(path));
        }
        spaces += 1;
    }
    let quote = needle.len;
    if !needle.push(b'"') || !needle.append(key) || !needle.append("\":") {
        return Err(too_long(path));
    }
    let needle = part(needle.bytes.as_slice(), 0, needle.len);
    let bytes = text.as_bytes();
    let mut found = None;
    // Sunday search. The byte just beyond the window must align with
    // its nearest occurrence in the needle, or the whole window can
    // move past it. Reverse both the needle and the probe for a backward scan.
    let width = needle.len();
    let size = bytes.len();
    let Some(default_shift) = width.checked_add(1) else { return Err(too_long(path)) };
    let mut skip = [default_shift; 256];
    let mut i = 0;
    while i < width {
        let shift = width - i;
        let pos = if from_end { shift - 1 } else { i };
        let index = byte_index(at(needle, pos));
        if index >= skip.len() { return Err(PinError::new().s("invalid JSON skip table index")) }
        skip[index] = shift;
        let Some(next) = i.checked_add(1) else { return Err(too_long(path)) };
        i = next;
    }
    let Some(last) = size.checked_sub(width) else {
        return Err(PinError::new().s(path).s(": no top-level string `").s(key).s("`"));
    };
    // k <= last keeps the whole window in bounds. The boundary test
    // also puts the probe inside the slice. Every shift index is one byte.
    let mut k = if from_end { last } else { 0 };
    while k <= last && k < bytes.len() {
        if bytes[k] == b'\n' && at(bytes, k.saturating_add(quote)) == b'"' && starts(bytes, k, needle) {
            if found.is_some() {
                return Err(PinError::new().s(path).s(": duplicate top-level key `").s(key).s("`"));
            }
            found = Some(k);
        }
        let probe = if from_end {
            if k < 1 { break }
            k - 1
        } else {
            k.saturating_add(width)
        };
        if probe >= bytes.len() { break }
        let index = byte_index(bytes[probe]);
        if index >= skip.len() { return Err(PinError::new().s("invalid JSON skip table index")) }
        let shift = skip[index];
        if from_end {
            if k < shift { break }
            k -= shift;
        } else {
            k = k.saturating_add(shift);
        }
    }
    let Some(found) = found else { return Err(PinError::new().s(path).s(": no top-level string `").s(key).s("`")) };
    let Some(value) = found.checked_add(width) else { return Err(too_long(path)) };
    if !starts(bytes, value, b" \"") {
        return Err(PinError::new().s(path).s(": expected a string for `").s(key).s("`"));
    }
    let Some(start) = value.checked_add(2) else { return Err(too_long(path)) };
    let mut end = start;
    while end < bytes.len() && at(bytes, end) != b'"' {
        if at(bytes, end) < 0x20 {
            return Err(bad(path, line_of(bytes, end), "control character in JSON pin"));
        }
        if at(bytes, end) == b'\\' {
            end += 1;
            match at(bytes, end) {
                b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {}
                b'u' => {
                    let Some(stop) = end.checked_add(4) else { return Err(too_long(path)) };
                    while end < stop {
                        end += 1;
                        if !at(bytes, end).is_ascii_hexdigit() {
                            return Err(bad(path, line_of(bytes, end), "invalid JSON unicode escape"));
                        }
                    }
                }
                _ => return Err(bad(path, line_of(bytes, end), "invalid JSON escape")),
            }
        }
        let Some(next) = end.checked_add(1) else { return Err(too_long(path)) };
        end = next;
    }
    if end >= bytes.len() {
        return Err(PinError::new().s(path).s(": `").s(key).s("` has no closing quote"));
    }
    // The key search only sees one member per line. Reject a second
    // member on this line instead of silently returning the first value.
    let mut next = end + 1;
    let mut comma = false;
    loop {
        match at(bytes, next) {
            b'\n' if comma => break,
            b'}' if !comma => break,
            b',' if !comma => comma = true,
            b' ' | b'\t' | b'\r' | b'\n' => {}
            _ => return Err(bad(path, line_of(bytes, end), "unexpected text after JSON pin")),
        }
        if next >= bytes.len() { return Err(bad(path, line_of(bytes, end), "unterminated JSON pin")) }
        next += 1;
    }
    slice(path, text, start, end)
}

/// In the raw JSON body of rustc's `-vV` answer, the value of the line starting `name` (up to
/// the escaped line feed `\n`).
const fn try_verbose_field(verbose: &'static str, name: &str) -> Result<&'static str, PinError> {
    let bytes = verbose.as_bytes();
    let mut result = None;
    let mut line = 0;
    while line < bytes.len() {
        let mut end = line;
        while end < bytes.len() && at(bytes, end) != b'\\' {
            end += 1;
        }
        if end < bytes.len() && at(bytes, end + 1) != b'n' {
            return Err(PinError::new().s(ANSWERS_PATH).s(": unexpected escape in `verbose`"));
        }
        if starts(bytes, line, name.as_bytes()) {
            let Some(start) = line.checked_add(name.len()) else { return Err(too_long(ANSWERS_PATH)) };
            if result.is_some() || start >= end {
                return Err(PinError::new().s(ANSWERS_PATH).s(": duplicate or empty `verbose` field ").s(name));
            }
            result = Some(match slice(ANSWERS_PATH, verbose, start, end) {
                Ok(value) => value,
                Err(error) => return Err(error),
            });
        }
        if end >= bytes.len() { break }
        let Some(next) = end.checked_add(2) else { return Err(too_long(ANSWERS_PATH)) };
        line = next;
    }
    let Some(value) = result else {
        return Err(PinError::new().s(ANSWERS_PATH).s(": `verbose` has no `").s(name).s("` line"));
    };
    Ok(value)
}

/// A short text held by value, so a fact read from a large file keeps only its own bytes.
#[derive(Clone, Copy)]
struct Small {
    bytes: [u8; 64],
    len: usize,
}

impl Small {
    const EMPTY: Small = Small { bytes: [0; 64], len: 0 };

    const fn of(path: &str, text: &str) -> Result<Small, PinError> {
        let mut out = Small::EMPTY;
        if out.append(text) { Ok(out) } else { Err(too_long(path)) }
    }

    const fn append(&mut self, text: &str) -> bool {
        let mut rest = text.as_bytes();
        while let Some((&byte, tail)) = rest.split_first() {
            if !self.push(byte) {
                return false;
            }
            rest = tail;
        }
        true
    }

    const fn push(&mut self, byte: u8) -> bool {
        append_byte(&mut self.bytes, &mut self.len, byte)
    }

    const fn as_str(&self) -> Result<&str, PinError> {
        match core::str::from_utf8(part(self.bytes.as_slice(), 0, self.len)) {
            Ok(text) => Ok(text),
            Err(_) => Err(PinError::new().s("a pin's fact is not UTF-8")),
        }
    }
}

const fn too_long(path: &str) -> PinError {
    PinError::new().s(path).s(": a fact over 64 bytes")
}

/// A pin diagnostic with space for up to 512 UTF-8 bytes.
#[derive(Debug)]
pub struct PinError {
    bytes: [u8; 512],
    len: usize,
}

impl PinError {
    const fn new() -> PinError {
        PinError { bytes: [0; 512], len: 0 }
    }

    const fn s(mut self, text: &str) -> PinError {
        let text = text.as_bytes();
        let mut k = 0;
        while k < text.len() && append_byte(&mut self.bytes, &mut self.len, at(text, k)) {
            k += 1;
        }
        self
    }

    const fn n(mut self, mut value: usize) -> PinError {
        let mut digits = [0u8; 20];
        let mut count = 0;
        while count < digits.len() {
            put(&mut digits, count, at(b"0123456789", value % 10));
            count += 1;
            value /= 10;
            if value == 0 {
                break;
            }
        }
        while count > 0 {
            count -= 1;
            if !append_byte(&mut self.bytes, &mut self.len, at(&digits, count)) { break }
        }
        self
    }

    /// A truncated diagnostic ends at the last complete UTF-8 character.
    pub const fn as_str(&self) -> &str {
        let mut len = self.len;
        loop {
            match core::str::from_utf8(part(self.bytes.as_slice(), 0, len)) {
                Ok(text) => return text,
                Err(error) => len = error.valid_up_to(),
            }
        }
    }
}

/// Report: `path:line: what`.
const fn bad(path: &str, line: usize, what: &str) -> PinError {
    PinError::new().s(path).s(":").n(line).s(": ").s(what)
}

/// Report: `path` has no `key` line.
const fn missing(path: &str, key: &str) -> PinError {
    PinError::new().s(path).s(": no `").s(key).s("` line")
}

/// The byte at `k`, or 0 past the end (every caller has checked `k` against the length; 0 is
/// no byte any form looks for).
const fn at(bytes: &[u8], k: usize) -> u8 {
    if k >= bytes.len() {
        return 0;
    }
    bytes[k]
}

const fn append_byte(bytes: &mut [u8], len: &mut usize, byte: u8) -> bool {
    let at = *len;
    let Some(next) = at.checked_add(1) else { return false };
    if !put(bytes, at, byte) { return false }
    *len = next;
    true
}

/// Writes `byte` at `k`; false when `k` is past the end.
const fn put(bytes: &mut [u8], k: usize, byte: u8) -> bool {
    if k >= bytes.len() {
        return false;
    }
    bytes[k] = byte;
    true
}

/// `bytes[start..end]`, clamped to the slice.
const fn part(bytes: &[u8], start: usize, end: usize) -> &[u8] {
    let end = if end > bytes.len() { bytes.len() } else { end };
    let start = if start > end { end } else { start };
    let (head, _) = bytes.split_at(end);
    let (_, part) = head.split_at(start);
    part
}

/// `text[start..end]` (at ASCII boundaries: every field ends at a space, a quote or a line).
const fn slice(path: &str, text: &'static str, start: usize, end: usize) -> Result<&'static str, PinError> {
    match core::str::from_utf8(part(text.as_bytes(), start, end)) {
        Ok(part) => Ok(part),
        Err(_) => Err(PinError::new().s(path).s(":").n(line_of(text.as_bytes(), start)).s(": a field cut inside a character")),
    }
}

const fn line_end(bytes: &[u8], start: usize) -> usize {
    let mut end = start;
    while end < bytes.len() && at(bytes, end) != b'\n' {
        end += 1;
    }
    end
}

const fn line_of(bytes: &[u8], pos: usize) -> usize {
    let (mut k, mut line) = (0, 1usize);
    while k < pos && k < bytes.len() {
        if at(bytes, k) == b'\n' {
            line = line.saturating_add(1);
        }
        k += 1;
    }
    line
}

/// The first space-separated word in `[from, end)`.
const fn word(bytes: &[u8], from: usize, end: usize) -> Option<(usize, usize)> {
    let mut start = from;
    while start < end && at(bytes, start) == b' ' {
        start += 1;
    }
    if start >= end {
        return None;
    }
    let mut stop = start;
    while stop < end && at(bytes, stop) != b' ' {
        stop += 1;
    }
    Some((start, stop))
}

const fn words(bytes: &[u8], start: usize, end: usize) -> usize {
    let (mut from, mut count) = (start, 0usize);
    while let Some((_, stop)) = word(bytes, from, end) {
        // Each word consumes at least one byte.
        count = count.saturating_add(1);
        from = stop;
    }
    count
}

const fn starts(hay: &[u8], from: usize, needle: &[u8]) -> bool {
    if from > hay.len() { return false }
    let (_, tail) = hay.split_at(from);
    if needle.len() > tail.len() { return false }
    let mut k = 0;
    while k < needle.len() {
        if at(tail, k) != at(needle, k) {
            return false;
        }
        k += 1;
    }
    true
}

const fn find(hay: &[u8], from: usize, needle: &[u8]) -> Option<usize> {
    let Some(last) = hay.len().checked_sub(needle.len()) else { return None };
    let mut k = from;
    while k <= last {
        if starts(hay, k, needle) {
            return Some(k);
        }
        if k >= last { break }
        k += 1;
    }
    None
}

const fn eq_bytes(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && starts(a, 0, b)
}

/// Whether two texts are equal, at compile time.
pub const fn eq(a: &str, b: &str) -> bool {
    eq_bytes(a.as_bytes(), b.as_bytes())
}

const fn is_hex(text: &str, len: usize) -> bool {
    let bytes = text.as_bytes();
    if bytes.len() != len {
        return false;
    }
    let mut k = 0;
    while k < len {
        if !matches!(at(bytes, k), b'0'..=b'9' | b'a'..=b'f') {
            return false;
        }
        k += 1;
    }
    true
}

const fn is_date(text: &str) -> bool {
    let bytes = text.as_bytes();
    if bytes.len() != 10 || at(bytes, 4) != b'-' || at(bytes, 7) != b'-' {
        return false;
    }
    let Some(year) = decimal_u16(bytes, 0, 4) else { return false };
    let Some(month) = decimal_u16(bytes, 5, 7) else { return false };
    let Some(day) = decimal_u16(bytes, 8, 10) else { return false };
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let last = match month {
        2 => if leap { 29 } else { 28 },
        4 | 6 | 9 | 11 => 30,
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        _ => return false,
    };
    year > 0 && day > 0 && day <= last
}

const fn decimal(text: &str) -> Option<u64> {
    let bytes = text.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let (mut k, mut value) = (0, 0u64);
    while k < bytes.len() {
        let digit: u64 = match at(bytes, k) {
            b'0' => 0,
            b'1' => 1,
            b'2' => 2,
            b'3' => 3,
            b'4' => 4,
            b'5' => 5,
            b'6' => 6,
            b'7' => 7,
            b'8' => 8,
            b'9' => 9,
            _ => return None,
        };
        let Some(next) = value.checked_mul(10) else { return None };
        let Some(next) = next.checked_add(digit) else { return None };
        value = next;
        k += 1;
    }
    Some(value)
}

/// Parses a decimal `u16` in `bytes[start..end]`; `None` if empty, non-digit, or overflowing `u16`.
const fn decimal_u16(bytes: &[u8], start: usize, end: usize) -> Option<u16> {
    if start >= end || end > bytes.len() {
        return None;
    }
    let (mut k, mut value) = (start, 0u16);
    while k < end {
        let digit: u16 = match at(bytes, k) {
            b'0' => 0,
            b'1' => 1,
            b'2' => 2,
            b'3' => 3,
            b'4' => 4,
            b'5' => 5,
            b'6' => 6,
            b'7' => 7,
            b'8' => 8,
            b'9' => 9,
            _ => return None,
        };
        let Some(next) = value.checked_mul(10) else { return None };
        let Some(next) = next.checked_add(digit) else { return None };
        value = next;
        k += 1;
    }
    Some(value)
}

/// Parses `"MAJOR.MINOR"` (patch 0) or `"MAJOR.MINOR.PATCH"` (RFC 2523 `#[cfg(version("..."))]`)
/// into `(major, minor, patch)`. Returns `None` for any other format (including `".."`).
pub const fn parse_cfg_version(spec: &str) -> Option<(u16, u16, u16)> {
    let bytes = spec.as_bytes();
    let mut dot1 = 0;
    while dot1 < bytes.len() && at(bytes, dot1) != b'.' {
        dot1 += 1;
    }
    if dot1 >= bytes.len() {
        return None;
    }
    let Some(major) = decimal_u16(bytes, 0, dot1) else { return None };
    let mut dot2 = dot1 + 1;
    while dot2 < bytes.len() && at(bytes, dot2) != b'.' {
        dot2 += 1;
    }
    let Some(minor) = decimal_u16(bytes, dot1 + 1, dot2) else { return None };
    if dot2 >= bytes.len() {
        return Some((major, minor, 0));
    }
    let Some(patch) = decimal_u16(bytes, dot2 + 1, bytes.len()) else { return None };
    Some((major, minor, patch))
}

/// Evaluates `#[cfg(version(spec))]` against a compiler release `(major, minor, patch)`:
/// `true` iff `spec` parses as `MAJOR.MINOR[.PATCH]` and `compiler >= spec`. Unrecognized
/// version strings (such as `".."`) evaluate `false` per RFC 2523 / rustc `cfg_version`.
pub const fn cfg_version_holds_for(spec: &str, compiler: (u16, u16, u16)) -> bool {
    let Some(req) = parse_cfg_version(spec) else { return false };
    compiler.0 > req.0
        || (compiler.0 == req.0 && compiler.1 > req.1)
        || (compiler.0 == req.0 && compiler.1 == req.1 && compiler.2 >= req.2)
}

/// Evaluates `#[cfg(version(spec))]` against the pinned nightly's release ([`RUSTC_RELEASE_TRIPLE`]).
/// One home for every cfg evaluator in blaze (`blaze-zir`, `blaze-expand`, `blaze-scope`).
pub const fn cfg_version_holds(spec: &str) -> bool {
    cfg_version_holds_for(spec, RUSTC_RELEASE_TRIPLE)
}

/// Parses `RUST.release` (e.g. `"1.101.0-nightly"`) at compile time into `(major, minor, patch)`.
const fn parse_release_triple(path: &str, release: &str) -> Result<(u16, u16, u16), PinError> {
    let bytes = release.as_bytes();
    let mut end = 0;
    while end < bytes.len() && at(bytes, end) != b'-' {
        end += 1;
    }
    let mut dot1 = 0;
    while dot1 < end && at(bytes, dot1) != b'.' {
        dot1 += 1;
    }
    let mut dot2 = if dot1 < end { dot1 + 1 } else { end };
    while dot2 < end && at(bytes, dot2) != b'.' {
        dot2 += 1;
    }
    if dot1 < end && dot2 < end {
        if let (Some(major), Some(minor), Some(patch)) =
            (decimal_u16(bytes, 0, dot1), decimal_u16(bytes, dot1 + 1, dot2), decimal_u16(bytes, dot2 + 1, end))
        {
            return Ok((major, minor, patch));
        }
    }
    Err(PinError::new().s(path).s(": release `").s(release).s("` is not `MAJOR.MINOR.PATCH[-channel]`"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn archive_lookup_uses_all_three_fields_without_reordering_rows() -> Result<(), PinError> {
        for row in ARCHIVES {
            assert_eq!(archive(row.host, row.package, row.target), Some(row));
            assert_eq!(archive(row.host, row.package, ""), None);
        }
        let rows = try_archives::<2>("pins", concat!(
            "z pkg t aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1\n",
            "a pkg t bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 2",
        ))?;
        let [first, second] = rows;
        assert_eq!((first.host, second.host), ("z", "a"));
        assert_eq!(try_archives::<0>("pins", "")?, []);
        Ok(())
    }

    #[test]
    fn conflicting_nonadjacent_archive_pins_fail() {
        let error = match try_archives::<3>("pins", concat!(
            "h pkg t aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1\n",
            "h pkg tt aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1\n",
            "h pkg t bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 2",
        )) {
            Err(error) => error,
            Ok(value) => panic!("expected Err, got Ok({value:?})"),
        };
        assert!(error.as_str().contains("duplicate archive h pkg t"));
    }

    #[test]
    fn pin_names_and_dates_are_unambiguous() {
        assert!(pin_component("thumbv8m.main-none-eabihf"));
        assert!(pin_component("x86_64-unknown-linux-gnu"));
        for name in ["", "..", "../x", "x/y", "x\\y", "x\ty", "x\0", "x#y"] {
            assert!(!pin_component(name));
        }
        assert!(is_date("2000-02-29"));
        assert!(is_date("2024-02-29"));
        for date in ["1900-02-29", "2026-02-29", "2026-04-31", "2026-00-12", "2026-01-00"] {
            assert!(!is_date(date));
        }
    }

    #[test]
    fn release_channel_must_agree_across_versions() {
        let error = match try_parse_rust("pins", concat!(
            "release nightly-2026-01-01 2026-01-01 nightly\n",
            "rustc 1.90.0-beta (aaaaaaaaa 2025-12-31)\n",
            "cargo 1.90.0-beta (bbbbbbbbb 2025-12-30)\n",
            "commit aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n",
            "manifest aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1",
        )) {
            Err(error) => error,
            Ok(value) => panic!("expected Err, got Ok({value:?})"),
        };
        assert!(error.as_str().contains("inconsistent channel"));
    }

    #[test]
    fn cargo_release_with_arbitrary_tail_is_rejected() {
        let error = match version_parts("pins", "1.90.0-nightly ") {
            Err(error) => error,
            Ok(value) => panic!("expected Err, got Ok({value:?})"),
        };
        assert!(error.as_str().contains("missing commit"));
    }

    #[test]
    fn verbose_fields_are_anchored_to_lines() -> Result<(), PinError> {
        assert_eq!(try_verbose_field("other: commit-hash: bogus\\ncommit-hash: actual", "commit-hash: ")?, "actual");
        Ok(())
    }

    #[test]
    fn duplicate_verbose_fields_fail() {
        let error = match try_verbose_field("release: one\\nrelease: two\\n", "release: ") {
            Err(error) => error,
            Ok(value) => panic!("expected Err, got Ok({value:?})"),
        };
        assert!(error.as_str().contains("duplicate or empty"));
    }

    #[test]
    fn json_pin_ignores_nested_keys_and_preserves_escapes() -> Result<(), PinError> {
        let text = "{\n \"version\": \"a\\\"b\\u00Fa\",\n \"nested\": {\n  \"version\": \"other\"\n }\n}";
        for reverse in [false, true] {
            assert_eq!(try_json_str("pins", text, 1, "version", reverse)?, "a\\\"b\\u00Fa");
        }
        Ok(())
    }

    #[test]
    fn json_empty_value_and_oversized_needle_are_distinct() -> Result<(), PinError> {
        // One newline, two quotes, 60 key bytes and a colon.
        let text = "{\n\"012345678901234567890123456789012345678901234567890123456789\": \"\"\n}";
        let key = "012345678901234567890123456789012345678901234567890123456789";
        for reverse in [false, true] {
            assert_eq!(try_json_str("pins", text, 0, key, reverse)?, "");
            let error = match try_json_str("pins", text, 1, key, reverse) {
                Err(error) => error,
                Ok(value) => panic!("expected Err, got Ok({value:?})"),
            };
            assert_eq!(error.as_str(), "pins: a fact over 64 bytes");
        }
        Ok(())
    }

    #[test]
    fn json_search_retains_near_matches_in_both_directions() -> Result<(), PinError> {
        let text = concat!(
            "{\n  \"ababab\": \"first\",\n  \"abababaX\": \"near\",",
            "\n  \"abababa\": \"exact\",\n  \"Xabababa\": \"near\",",
            "\n  \"bababa\": \"last\"\n}",
        );
        for reverse in [false, true] {
            assert_eq!(try_json_str("pins", text, 2, "ababab", reverse)?, "first");
            assert_eq!(try_json_str("pins", text, 2, "abababa", reverse)?, "exact");
            assert_eq!(try_json_str("pins", text, 2, "bababa", reverse)?, "last");
        }
        Ok(())
    }

    #[test]
    fn forward_search_rejects_duplicates_across_near_misses() {
        let error = match try_json_str("pins", "{\n \"aa\": \"a\",\n \"aaa\": \"b\",\n \"aa\": \"c\"\n}", 1, "aa", false) {
            Err(error) => error,
            Ok(value) => panic!("expected Err, got Ok({value:?})"),
        };
        assert!(error.as_str().contains("duplicate top-level key"));
    }

    #[test]
    fn shadowed_json_pin_is_rejected() {
        let error = match try_json_str("pins", "{\n \"version\": null,\n \"version\": \"other\"\n}", 1, "version", true) {
            Err(error) => error,
            Ok(value) => panic!("expected Err, got Ok({value:?})"),
        };
        assert!(error.as_str().contains("duplicate top-level key"));
    }

    #[test]
    fn invalid_json_escape_is_rejected() {
        let error = match try_json_str("pins", "{\n \"version\": \"\\x\"\n}", 1, "version", false) {
            Err(error) => error,
            Ok(value) => panic!("expected Err, got Ok({value:?})"),
        };
        assert!(error.as_str().contains("invalid JSON escape"));
    }

    #[test]
    fn cfg_version_parses_and_compares_against_pinned_release() {
        assert!(RUSTC_RELEASE_TRIPLE.0 >= 1 && RUSTC_RELEASE_TRIPLE.1 >= 76);
        assert_eq!(parse_cfg_version("1.76"), Some((1, 76, 0)));
        assert_eq!(parse_cfg_version("1.76.0"), Some((1, 76, 0)));
        assert_eq!(parse_cfg_version("1.76.3"), Some((1, 76, 3)));
        assert_eq!(parse_cfg_version(".."), None);
        assert_eq!(parse_cfg_version(""), None);
        assert_eq!(parse_cfg_version("1"), None);
        assert_eq!(parse_cfg_version("1.76.0.1"), None);
        assert_eq!(parse_cfg_version("1.76-nightly"), None);
        assert_eq!(parse_cfg_version("1.76."), None);

        assert!(cfg_version_holds("1.76"));
        assert!(cfg_version_holds("1.76.0"));
        assert!(!cfg_version_holds("99.0"));
        assert!(!cfg_version_holds(".."));

        assert!(cfg_version_holds_for("1.76", (1, 76, 0)));
        assert!(cfg_version_holds_for("1.76.0", (1, 76, 0)));
        assert!(!cfg_version_holds_for("1.76.1", (1, 76, 0)));
        assert!(cfg_version_holds_for("1.76.1", (1, 76, 1)));
        assert!(cfg_version_holds_for("1.76.9", (1, 77, 0)));
        assert!(!cfg_version_holds_for("2.0", (1, 101, 0)));
    }
}
