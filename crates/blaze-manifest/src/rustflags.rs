//! cargo's extra-flags rule for a unit's rustc, as far as a unit's cfg is concerned (the Cargo
//! Book, "Configuration", `build.rustflags`): "There are four mutually exclusive sources of
//! extra flags. They are checked in order, with the first one being used":
//! `CARGO_ENCODED_RUSTFLAGS`, `RUSTFLAGS`, all matching `target.<triple>.rustflags` and
//! `target.<cfg>.rustflags` joined, `build.rustflags`. "If `--target` is passed on the
//! command-line, then the flags will only be passed to the compiler for the target. Things
//! being built for the host, such as build scripts or proc macros, will not receive the args.
//! Without `--target`, the flags will be passed to all compiler invocations."
//!
//! Sans-IO over text (rule 14, rule 75): the caller reads the config files (blaze-cli graph.rs
//! `rustflags_config`, each a row of the units' source, so editing one re-lays the graph) and
//! hands the environment's variables read at its edge. [`choose`] answers the flags' `--cfg`
//! atoms, which go into the unit's cfg and so its key (rule 21), and every other flag, which
//! blaze does not apply, by name ([`Chosen::not_applied`]: never dropped quietly, rule 3).
//!
//! A `target.'cfg(..)'` table is matched against the target's cfg as cargo's `TargetInfo::new`
//! does: first without the cfg tables, then again with the `--cfg`s the first answer holds added
//! to the target's atoms (rustc prints them in `--print cfg`), at most twice
//! ([`Chosen::settled`] says whether the second turn agreed).
//!
//! The one `--cfg` parser ([`cfg_spec`]) reads a spec by the cfg grammar (blaze-cond `cfg`):
//! `name` or `name = "value"`, nothing else.
//!
//! Blaze also accepts quoted words in `RUSTFLAGS` and string config values. Adjacent
//! segments join, and empty quoted words survive. Single quotes are literal inside.
//! Backslash escapes quotes, whitespace and backslash outside quotes, and double quotes
//! and backslash inside double quotes. Direct `--cfg key="value"` keeps the Rust literal
//! intact. Use arrays or encoded flags for exact argument boundaries without unquoting.
//!
//! Not read yet, each named where it matters: config files above the checkout and
//! `$CARGO_HOME/config.toml` (the caller reads the checkout's own); `CARGO_BUILD_RUSTFLAGS` and
//! `CARGO_TARGET_<TRIPLE>_RUSTFLAGS` (cargo merges them into the files' values: refused by name,
//! [`RustflagsError::NotMerged`]); an `include` inside an included file
//! ([`RustflagsError::NestedInclude`]).

use core::fmt;

use blaze_cond::{Atom, ParseError, cfg};
use blaze_own::cap::{BrandedVec, Vec as CapVec};
use blaze_own::{Alloc, Arena, BrandedAlloc, DropWith, Erased, Inline, LinearGuard, String, Vec, replace_linear, swap_linear, take_option};
use blaze_toml::{Document, Kind, Limits};

pub type Text<'a> = String<Alloc<'a>>;

/// The variables of cargo's rule, each read at the command's edge (rule 75), `None` when unset.
#[derive(Clone, Copy, Default, Debug)]
pub struct RustflagsEnv<'e> {
    /// `CARGO_ENCODED_RUSTFLAGS`: flags split on `\x1f`; empty is no flags.
    pub encoded: Option<&'e str>,
    /// `RUSTFLAGS`: whitespace separates arguments outside quotes.
    pub plain: Option<&'e str>,
    /// `CARGO_BUILD_RUSTFLAGS`, which cargo merges into `build.rustflags`.
    pub build: Option<&'e str>,
    /// `CARGO_TARGET_<TRIPLE>_RUSTFLAGS` ([`target_variable`]), merged into the triple's table.
    pub target: Option<&'e str>,
}

/// The variable cargo reads for `target.<triple>.rustflags`: `CARGO_TARGET_`, the triple
/// upper-cased with `-` and `.` as `_`, then `_RUSTFLAGS`.
pub fn target_variable<'a>(triple: &str, alloc: Alloc<'a>) -> Text<'a> {
    let mut out = String::from_str_in("CARGO_TARGET_", alloc);
    for c in triple.chars() {
        out.push(match c {
            '-' | '.' => '_',
            c => c.to_ascii_uppercase(),
        });
    }
    out.push_str("_RUSTFLAGS");
    out
}

/// One `rustflags` value as config files write it, merged: a string (split on whitespace) or
/// an array of strings.
#[blaze::linear]
struct Value<'a> {
    list: CapVec<Text<'a>>,
    string: bool,
}

impl<'a> DropWith<Alloc<'a>> for Value<'a> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.list.drop_with(alloc);
    }
}

/// The `rustflags` of a workspace's config files, merged in precedence order.
pub struct RustflagsConfig<'a> {
    build: Option<Value<'a>>,
    /// `target.<key>.rustflags` by key (a triple or `cfg(..)`), sorted by key as cargo's
    /// `BTreeMap` of the tables is.
    tables: CapVec<(Text<'a>, Value<'a>)>,
    alloc: Alloc<'a>,
}

impl Drop for RustflagsConfig<'_> {
    fn drop(&mut self) {
        take_option(&mut self.build).drop_with(self.alloc);
        let alloc = self.alloc;
        replace_linear(&mut self.tables, CapVec::new()).drop_with_fn(alloc, |(_, value)| value.drop_with(alloc));
    }
}

/// An `include` entry of a config file: the normalized path relative to the file's folder
/// and whether it is optional.
pub struct Include<'a> {
    pub path: Text<'a>,
    pub optional: bool,
}

impl<'a> RustflagsConfig<'a> {
    /// No file read: every source but the environment is unset.
    pub fn new(alloc: Alloc<'a>) -> RustflagsConfig<'a> {
        RustflagsConfig { build: None, tables: CapVec::new(), alloc }
    }

    /// The `include` entries of the file `file` (`text`), in order: what the caller reads and
    /// merges before the file itself (an included file is of lower precedence). An entry is a
    /// string, or a table with `path` and `optional`.
    pub fn includes(file: &str, text: &str, alloc: Alloc<'a>) -> Result<Vec<Include<'a>, Alloc<'a>>, RustflagsError<'a>> {
        Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
            let mut out = Vec::new_in(alloc);
            let Some(include) = doc.root().get("include") else { return Ok(out) };
            match include.kind() {
                Kind::Array => {
                    for entry in include.children() {
                        out.push(include_entry(file, entry, alloc)?);
                    }
                }
                Kind::String | Kind::Table | Kind::Integer | Kind::Float | Kind::Bool | Kind::Datetime => out.push(include_entry(file, include, alloc)?),
            }
            Ok(out)
        })
        .map_err(|error| RustflagsError::Toml { file: String::from_str_in(file, alloc), error })?
    }

    /// The file `file` (`text`) merged over what was read before it (it is of higher
    /// precedence): an array joins after the earlier one, a string replaces it, and an array
    /// over a string (or the reverse) is refused, as cargo's merge refuses it.
    pub fn read(&mut self, file: &str, text: &str) -> Result<(), RustflagsError<'a>> {
        let alloc = self.alloc;
        Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
            let root = doc.root();
            if let Some(flags) = root.get("build").and_then(|build| build.get("rustflags")) {
                let mut value = value_of(file, "build.rustflags", flags, alloc)?;
                match &mut self.build {
                    None => replace_linear(&mut self.build, Some(LinearGuard::dismiss(value))).drop_with(alloc),
                    Some(old) => merge_into(old, &mut value, "build.rustflags", alloc)?,
                }
            }
            if let Some(target) = root.get("target") {
                for table in target.children() {
                    let Some(flags) = table.get("rustflags") else { continue };
                    let key = table.key();
                    let mut value = value_of(file, key, flags, alloc)?;
                    match self.tables.binary_search_by(|(k, _)| k.as_str().cmp(key)) {
                        Ok(at) => {
                            let (_, old) = self.tables.get_mut_at(at).ok_or_else(|| RustflagsError::NotFlags {
                                file: String::from_str_in(file, alloc),
                                key: String::from_str_in(key, alloc),
                                at: flags.span().start,
                            })?;
                            merge_into(old, &mut value, key, alloc)?;
                        }
                        Err(at) => {
                            let key = String::from_str_in(key, alloc);
                            with alloc = alloc {
                                self.tables.reserve(1);
                                self.tables.insert_shift(at, (key, LinearGuard::dismiss(value)));
                            }
                        }
                    }
                }
            }
            Ok(())
        })
        .map_err(|error| RustflagsError::Toml { file: String::from_str_in(file, alloc), error })?
    }
}

/// One `include` entry: a path string, or a table with a `path` string and an `optional` bool.
fn include_entry<'a>(file: &str, entry: blaze_toml::Item<'_, '_, '_>, alloc: Alloc<'a>) -> Result<Include<'a>, RustflagsError<'a>> {
    let bad = |at: usize| RustflagsError::Include { file: String::from_str_in(file, alloc), at };
    let raw = entry.as_str().or_else(|| entry.get("path").and_then(|p| p.as_str())).ok_or_else(|| bad(entry.span().start))?;
    // The CLI only reads files under the including folder and refuses any parent segment.
    // A trailing slash or /. requires a directory. Normalizing it away could
    // silently load a regular file that the original path did not designate.
    if raw.ends_with('/') || raw.ends_with("/.") || raw.split('/').any(|part| part == "..") {
        return Err(bad(entry.span().start));
    }
    let path = crate::layout::join("", raw, alloc).filter(|p| !p.is_empty()).ok_or_else(|| bad(entry.span().start))?;
    let optional = match entry.get("optional") {
        None => false,
        Some(flag) => flag.as_bool().ok_or_else(|| bad(flag.span().start))?,
    };
    Ok(Include { path, optional })
}

/// Only string sources need tokenization. Array and encoded entries are already argv.
/// Keep the double quotes and escapes of an inline cfg value for cfg_spec to decode.
fn words<'a>(text: &str, alloc: Alloc<'a>, mut emit: impl FnMut(Text<'a>)) -> Result<(), usize> {
    if let Some(at) = text.find('\0') {
        return Err(at);
    }
    let mut after_cfg = false;
    let mut chars = text.char_indices();
    let mut word = String::new_in(alloc);
    let mut started = false;
    while let Some((at, c)) = chars.next() {
        if c.is_whitespace() {
            if started {
                after_cfg = word.as_str() == "--cfg";
                emit(word);
                word = String::new_in(alloc);
                started = false;
            }
            continue;
        }
        started = true;
        if c == '\\' {
            let (_, escaped) = chars.next().ok_or(at)?;
            if !escaped.is_whitespace() && !matches!(escaped, '\\' | '"' | '\'') {
                word.push('\\');
            }
            word.push(escaped);
        } else if c == '\'' || c == '"' {
            let literal = c == '"' && word.as_str().ends_with('=')
                && (after_cfg
                    || word.as_str().strip_prefix("--cfg=").is_some_and(|spec| !spec.is_empty()));
            if literal {
                word.push(c);
            }
            loop {
                let (pos, ch) = chars.next().ok_or(at)?;
                if ch == c {
                    if literal {
                        word.push(c);
                    }
                    break;
                }
                if ch == '\\' && c == '"' {
                    let (_, escaped) = chars.next().ok_or(pos)?;
                    if literal || !matches!(escaped, '\\' | '"') {
                        word.push('\\');
                    }
                    word.push(escaped);
                } else {
                    word.push(ch);
                }
            }
        } else {
            word.push(c);
        }
    }
    if started {
        emit(word);
    }
    Ok(())
}

/// A rustflags item is a string of words or an array of literal arguments.
fn value_of<'a>(
    file: &str,
    key: &str,
    item: blaze_toml::Item<'_, '_, '_>,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Value<'a>, impl FnOnce(Value<'a>) + 'a>, RustflagsError<'a>> {
    let not = || RustflagsError::NotFlags { file: String::from_str_in(file, alloc), key: String::from_str_in(key, alloc), at: item.span().start };
    let mut value = LinearGuard::new(
        Value { list: CapVec::new(), string: item.as_str().is_some() },
        move |value: Value<'a>| value.drop_with(alloc),
    );
    if let Some(text) = item.as_str() {
        words(text, alloc, |word| {
            with alloc = alloc { value.list.push(word); }
        }).map_err(|offset| RustflagsError::InvalidWord {
            file: String::from_str_in(file, alloc),
            key: String::from_str_in(key, alloc),
            at: item.span().start,
            offset,
        })?;
        return Ok(value);
    }
    if item.kind() != Kind::Array {
        return Err(not());
    }
    for entry in item.children() {
        let flag = entry.as_str().filter(|s| !s.contains('\0')).ok_or_else(not)?;
        with alloc = alloc { value.list.push(String::from_str_in(flag, alloc)); }
    }
    Ok(value)
}

/// `new` (of higher precedence) over `was`: an array joins after, a string replaces.
fn merge_into<'a>(was: &mut Value<'a>, new: &mut Value<'a>, key: &str, alloc: Alloc<'a>) -> Result<(), RustflagsError<'a>> {
    if was.string != new.string {
        return Err(RustflagsError::Mixed { key: String::from_str_in(key, alloc) });
    }
    match new.string {
        true => swap_linear(was, new),
        false => {
            // Move arguments in file order. The caller's guard releases the empty source.
            new.list.as_mut_slice().reverse();
            with alloc = alloc {
                was.list.reserve(new.list.len());
                while let Some(flag) = new.list.pop() {
                    was.list.push(flag);
                }
            }
        }
    }
    Ok(())
}

/// Whether two flag lists are equal, flag by flag.
fn same(a: &[Text<'_>], b: &[Text<'_>]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.as_str() == y.as_str())
}

/// The one source cargo takes the flags from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FlagsFrom {
    EncodedEnv,
    Env,
    /// `target.<triple>.rustflags` and every matching `target.'cfg(..)'.rustflags`, joined.
    Target,
    Build,
    /// None of the four is set.
    Unset,
    /// A host unit (a build script, a proc macro) of a build given `--target`: no flags.
    HostOfTarget,
}

impl fmt::Display for FlagsFrom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            FlagsFrom::EncodedEnv => "`CARGO_ENCODED_RUSTFLAGS`",
            FlagsFrom::Env => "`RUSTFLAGS`",
            FlagsFrom::Target => "the cargo config's `target.<triple>.rustflags` and matching `target.'cfg(..)'.rustflags`",
            FlagsFrom::Build => "the cargo config's `build.rustflags`",
            FlagsFrom::Unset => "no rustflags source",
            FlagsFrom::HostOfTarget => "no source (a host unit of a `--target` build)",
        })
    }
}

/// Which unit the flags are for: whether the build was given `--target` (blaze takes none
/// today), and whether the unit is a host unit (a build script, a proc macro).
#[derive(Clone, Copy, Debug)]
pub struct Unit {
    pub target_given: bool,
    pub host_unit: bool,
}

/// What [`choose`] answers for a unit.
pub struct Chosen<'a> {
    pub from: FlagsFrom,
    /// Each `--cfg`'s atom, in the flags' order: a name and its value.
    pub cfg: Vec<(Text<'a>, Option<Text<'a>>), Alloc<'a>>,
    /// Every other flag, as written, in order: blaze does not apply it, and says so.
    pub not_applied: Vec<Text<'a>, Alloc<'a>>,
    /// Whether the second turn's flags equal the first's (cargo warns when they do not:
    /// "non-trivial mutual dependency between target-specific configuration and RUSTFLAGS").
    pub settled: bool,
}

/// The flags cargo gives a unit of target `triple`, whose `--print cfg` atoms are `atoms`, and
/// what of them blaze applies (module docs).
pub fn choose<'a>(config: &RustflagsConfig<'_>, env: RustflagsEnv<'_>, triple: &str, atoms: &[(&str, Option<&str>)], unit: Unit, alloc: Alloc<'a>) -> Result<Chosen<'a>, RustflagsError<'a>> {
    if env.build.is_some() {
        return Err(RustflagsError::NotMerged { var: "CARGO_BUILD_RUSTFLAGS" });
    }
    if env.target.is_some() {
        return Err(RustflagsError::NotMerged { var: "CARGO_TARGET_<TRIPLE>_RUSTFLAGS" });
    }
    if unit.target_given && unit.host_unit {
        return Ok(Chosen { from: FlagsFrom::HostOfTarget, cfg: Vec::new_in(alloc), not_applied: Vec::new_in(alloc), settled: true });
    }
    BrandedAlloc::scope(alloc, |cx| {
        let scratch = || LinearGuard::new(BrandedVec::<Text<'a>>::new(), move |v| v.free(cx));
        let mut first = scratch();
        let from = pick(config, env, triple, None, cx, &mut first)?;
        let (first_other, first_cfg) = split(from, &first, alloc)?;
        if matches!(from, FlagsFrom::Env | FlagsFrom::EncodedEnv) {
            return Ok(Chosen { from, cfg: first_cfg, not_applied: first_other, settled: true });
        }
        let with = |cfg: &[(Text<'a>, Option<Text<'a>>)], name: &str, value: Option<&str>| {
            atoms.iter().any(|&(n, v)| n == name && v == value) || cfg.iter().any(|(n, v)| n.as_str() == name && v.as_ref().map(|v| v.as_str()) == value)
        };
        let has_first = |name: &str, value: Option<&str>| with(first_cfg.as_slice(), name, value);
        let mut second = scratch();
        let from2 = pick(config, env, triple, Some(&has_first), cx, &mut second)?;
        if same(&second, &first) {
            return Ok(Chosen { from: from2, cfg: first_cfg, not_applied: first_other, settled: true });
        }
        let (not_applied, cfg) = split(from2, &second, alloc)?;
        let has_second = |name: &str, value: Option<&str>| with(cfg.as_slice(), name, value);
        let mut third = scratch();
        pick(config, env, triple, Some(&has_second), cx, &mut third)?;
        Ok(Chosen { from: from2, cfg, not_applied, settled: same(&third, &second) })
    })
}

type Has<'h> = &'h dyn Fn(&str, Option<&str>) -> bool;

/// Extract a target table's cfg predicate, or return `None` for a triple.
/// Keep an unclosed wrapper intact so the cfg parser rejects even `cfg(unix`.
pub fn platform_predicate(key: &str) -> Option<&str> {
    let key = key.trim();
    let rest = key.strip_prefix("cfg")?.trim_start().strip_prefix('(')?;
    Some(rest.strip_suffix(')').unwrap_or(key))
}

/// The first source of the four that is set, and its flags; `target_cfg` is `None` on cargo's
/// first turn (the `cfg(..)` tables are not looked at).
fn pick<'id, 'a>(
    config: &RustflagsConfig<'_>,
    env: RustflagsEnv<'_>,
    triple: &str,
    target_cfg: Option<Has<'_>>,
    cx: &BrandedAlloc<'id, Alloc<'a>>,
    out: &mut BrandedVec<'id, Text<'a>>,
) -> Result<FlagsFrom, RustflagsError<'a>> {
    let alloc = *cx.alloc();
    let invalid = |key: &str, at| RustflagsError::NotFlags {
        file: String::from_str_in("environment", alloc),
        key: String::from_str_in(key, alloc),
        at,
    };
    if let Some(encoded) = env.encoded {
        if let Some(at) = encoded.find('\0') {
            return Err(invalid("CARGO_ENCODED_RUSTFLAGS", at));
        }
        if !encoded.is_empty() {
            out.extend_from_iter(cx, encoded.split('\x1f').map(|flag| String::from_str_in(flag, alloc)));
        }
        return Ok(FlagsFrom::EncodedEnv);
    }
    if let Some(plain) = env.plain {
        words(plain, alloc, |word| out.push(cx, word)).map_err(|at| invalid("RUSTFLAGS", at))?;
        return Ok(FlagsFrom::Env);
    }
    // cargo's `rustflags_from_target`: the triple's table first, then each matching `cfg(..)`
    // table in key order.
    if let Some((_, value)) = config.tables.iter().find(|(key, _)| key.as_str() == triple) {
        out.extend_from_iter(cx, value.list.iter().map(|flag| String::from_str_in(flag, alloc)));
    }
    if let Some(has) = target_cfg {
        for (key, value) in config.tables.iter() {
            let key = key.as_str();
            let Some(predicate) = platform_predicate(key) else { continue };
            let held = cfg::holds(predicate, |atom| has(atom.name, atom.value))
                .map_err(|error| RustflagsError::Predicate { key: String::from_str_in(key, alloc), error })?;
            if held {
                out.extend_from_iter(cx, value.list.iter().map(|flag| String::from_str_in(flag, alloc)));
            }
        }
    }
    if !out.is_empty() {
        return Ok(FlagsFrom::Target);
    }
    match &config.build {
        Some(build) => {
            out.extend_from_iter(cx, build.list.iter().map(|flag| String::from_str_in(flag, alloc)));
            Ok(FlagsFrom::Build)
        }
        None => Ok(FlagsFrom::Unset),
    }
}

/// The flags split into the ones blaze does not apply and the `--cfg` atoms (`--cfg X` or
/// `--cfg=X`).
fn split<'a>(from: FlagsFrom, flags: &[Text<'_>], alloc: Alloc<'a>) -> Result<(Vec<Text<'a>, Alloc<'a>>, Vec<(Text<'a>, Option<Text<'a>>), Alloc<'a>>), RustflagsError<'a>> {
    let mut other = Vec::new_in(alloc);
    let mut cfg = Vec::new_in(alloc);
    let mut flags = flags.iter();
    while let Some(flag) = flags.next() {
        let flag = flag.as_str();
        let spec = if flag == "--cfg" {
            match flags.next() {
                Some(spec) => Some(spec.as_str()),
                None => return Err(RustflagsError::DanglingCfg { from }),
            }
        } else {
            flag.strip_prefix("--cfg=")
        };
        match spec {
            Some(spec) => cfg.push(cfg_spec(spec, alloc).map_err(|error| RustflagsError::CfgSpec { from, spec: String::from_str_in(spec, alloc), error })?),
            None => other.push(String::from_str_in(flag, alloc)),
        }
    }
    Ok((other, cfg))
}

/// The one `--cfg` parser: a spec `name` or `name = "value"` (rustc's `--cfg`, read by the cfg
/// grammar), as its name and value. Escaped or otherwise transformed values support
/// up to 16 KiB of decoded bytes, matching [`blaze_cond::cfg::holds`].
pub fn cfg_spec<'a>(spec: &str, alloc: Alloc<'a>) -> Result<(Text<'a>, Option<Text<'a>>), CfgSpecError> {
    let copy_atom = |atom: Atom<'_>| {
        (String::from_str_in(atom.name, alloc), atom.value.map(|value| String::from_str_in(value, alloc)))
    };
    match cfg::lone_atom(spec) {
        Ok(Some(atom)) => Ok(copy_atom(atom)),
        Ok(None) => Err(CfgSpecError::NotOneAtom),
        Err(error @ ParseError::NeedsArena { .. }) => {
            const DECODED_BYTES: usize = 16_384;
            const BYTES: usize = DECODED_BYTES + core::mem::size_of::<cfg::Op<'static>>() + core::mem::align_of::<cfg::Op<'static>>();
            let buf = Inline::<BYTES>::new();
            let erased = Erased::new(&buf);
            let expr = match cfg::parse_cfg(Arena::of_frame(&erased), spec) {
                Ok(expr) => expr,
                Err(ParseError::Alloc(_)) => return Err(CfgSpecError::Parse(error)),
                Err(other) => return Err(CfgSpecError::Parse(other)),
            };
            let [cfg::Op::Atom(atom)] = expr.ops else { return Err(CfgSpecError::NotOneAtom) };
            // Unused alignment padding must not extend the decoded value budget.
            if atom.value.is_some_and(|value| value.len() > DECODED_BYTES) {
                return Err(CfgSpecError::Parse(error));
            }
            Ok(copy_atom(*atom))
        }
        Err(error) => Err(CfgSpecError::Parse(error)),
    }
}

/// Why a `--cfg` spec is refused.
#[derive(Clone, Copy, Debug)]
pub enum CfgSpecError {
    /// It does not read by the cfg grammar.
    Parse(ParseError),
    /// It reads as a predicate (`all(..)`, `not(..)`, `true`), not one `name` or `name = "v"`.
    NotOneAtom,
}

/// Why the rustflags could not be read; each names the file, key or variable.
#[derive(Debug)]
pub enum RustflagsError<'a> {
    Toml { file: Text<'a>, error: blaze_toml::Error },
    /// Wrong type, embedded NUL, unmatched quote or dangling escape.
    NotFlags { file: Text<'a>, key: Text<'a>, at: usize },
    /// TOML escapes can change the length. Keep the source position and decoded offset separate.
    InvalidWord { file: Text<'a>, key: Text<'a>, at: usize, offset: usize },
    /// A string over an array (or the reverse) in two files.
    Mixed { key: Text<'a> },
    /// An invalid include path or table.
    Include { file: Text<'a>, at: usize },
    /// An included file that includes another: blaze reads one level.
    NestedInclude { file: Text<'a> },
    /// A non-optional `include` names a file that is not there.
    IncludeMissing { file: Text<'a>, path: Text<'a> },
    /// A `--cfg` spec that is not one atom.
    CfgSpec { from: FlagsFrom, spec: Text<'a>, error: CfgSpecError },
    /// A `--cfg` with nothing after it.
    DanglingCfg { from: FlagsFrom },
    /// A `target.'cfg(..)'` key whose predicate does not parse.
    Predicate { key: Text<'a>, error: ParseError },
    /// A variable cargo merges into the config's values, which blaze does not merge yet.
    NotMerged { var: &'static str },
}

impl fmt::Display for RustflagsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RustflagsError::Toml { file, error } => write!(f, "{}: {error}", file.as_str()),
            RustflagsError::InvalidWord { file, key, at, offset } => write!(f, "{} byte {at}: invalid rustflags in `{}` at decoded byte {offset} (NUL, unmatched quote or dangling escape)", file.as_str(), key.as_str()),
            RustflagsError::NotFlags { file, key, at } => write!(f, "{} byte {at}: invalid rustflags in `{}`; expected a string with balanced quotes and escapes or an array of strings, without NUL", file.as_str(), key.as_str()),
            RustflagsError::Mixed { key } => write!(f, "`{}`: a string in one config file and an array in another, which cargo refuses to merge", key.as_str()),
            RustflagsError::Include { file, at } => write!(f, "{} byte {at}: expected a relative include path without parent segments or a table with that path and an optional boolean", file.as_str()),
            RustflagsError::NestedInclude { file } => write!(f, "{}: an included config file that includes another, which blaze does not read yet", file.as_str()),
            RustflagsError::IncludeMissing { file, path } => write!(f, "{}: its `include` of `{}` (not optional) names no file", file.as_str(), path.as_str()),
            RustflagsError::CfgSpec { from, spec, error } => match error {
                CfgSpecError::Parse(error) => write!(f, "the rustflags of {from}: `--cfg {}` is no cfg spec ({error}); a spec is `name` or `name=\"value\"`", spec.as_str()),
                CfgSpecError::NotOneAtom => write!(f, "the rustflags of {from}: `--cfg {}` is a predicate, not one `name` or `name=\"value\"`", spec.as_str()),
            },
            RustflagsError::DanglingCfg { from } => write!(f, "the rustflags of {from}: a `--cfg` with no spec after it"),
            RustflagsError::Predicate { key, error } => write!(f, "`target.'{}'`: its predicate does not parse: {error}", key.as_str()),
            RustflagsError::NotMerged { var } => write!(f, "`{var}` is set: cargo merges it into the config's rustflags, which blaze does not do yet, so it refuses rather than guess (rule 3)"),
        }
    }
}

#[cfg(test)]
#[path = "rustflags_tests.rs"]
mod tests;
