//! Source lowering (bottom.md 6, "Names"): a crate's text to the records the names tasks read.
//!
//! - [`Cfg`]: one stated configuration, a value with a [`Cfg::digest`] a caller puts in a task's
//!   key, and the evaluation of a `cfg` predicate and of an item's attributes under it
//!   ([`item_attrs`], [`file_attrs`]).
//! - [`walk`]: the module tree from the crate's files, read through [`Files`]: which file each
//!   `mod x;` is, by the rules rustc follows (`x.rs`, `x/mod.rs`, `#[path]`).
//! - [`lower`]: one fragment (a module's own items, or one macro call's expansion) to its
//!   [`DeclsBuilder`] and what a driver keeps beside it: the macros it defines, the calls it
//!   makes, enums' variants, impls, lang items, the modules a macro wrote.
//! - [`crate_root`]: the `CrateRoot` from the lowered root and the graph's [`RootPlan`].
//!
//! Every key is a function of the crate's key and the item's place in the text ([`key_of`]).
//! What the lowering cannot read is a typed note ([`LowerNote`], [`WalkNote`], [`RootNote`])
//! in the output, never dropped. No IO: the text and the files come in through the caller.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use core::fmt;

use blaze_zir::{file_items::Outline, syntax_kind};
use blaze_hash::HashMap;
use blaze_hash::cap::{Map, Set};
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_ids::Hasher;
use blaze_own::blaze_int::idx as wide;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Bump, Int};
use blaze_surface::{
    AttrKind, BuiltinAttr, BuiltinDerive, CallRole, CallShape, ChildModDecl, CrateRootBuilder, CrateRootHead, DeclaredItem,
    DeclsBuilder, Def, DefKind, Dep, Edition, ExternCrateDecl, ExternTarget, Item, ItemDetail, ItemIndex, ItemKind,
    MacroCallDecl, MacroRulesDecl, MacroShapes, MacroUse, NameList, Namespace, Path, PathKind, ProcKind, Range,
    Rename, UseDecl, UseForm, WrittenVis,
};

use blaze_surface::builtin_attrs::{BUILTIN_ATTRS, PRELUDE_ATTR_MACROS, read_by_toolchain};
use blaze_surface::tool_attrs::TOOLS;

use crate::blocks::ModuleOrigin;
use crate::guarded::{CfgAtoms, Guarded, GuardedString, GuardedVec, guard};

use super::Variant;
use super::attr_value::{AttrCall, AttrValueRefusal, attr_string, read_call};

mod helper_checks;

// ---------------------------------------------------------------------------------------------
// Keys.

/// The domain of every key [`make_key`] derives.
const KEY_DOMAIN: &str = "blaze pipeline example key 1";

/// The key of the parts `parts` in the crate `krate`: each part length-prefixed, hashed in
/// [`KEY_DOMAIN`], the first 8 bytes the crate's prefix, and the inner bit clear.
pub fn make_key(krate: CrateItemKey, parts: &[&[u8]]) -> ItemKey {
    let mut hasher = Hasher::new(KEY_DOMAIN);
    for part in parts {
        hasher.part(part);
    }
    let mut id = hasher.finish().0;
    id[..8].copy_from_slice(&krate.prefix());
    id[8] &= !ItemKey::INNER;
    ItemKey(ContentId(id))
}

/// The key of the `index`th entry of `parent` (a module, a call or an item) of kind `tag` and
/// name `name`.
pub fn key_of(krate: CrateItemKey, parent: ItemKey, tag: &str, name: &str, index: u32) -> ItemKey {
    make_key(krate, &[&parent.0.0, tag.as_bytes(), name.as_bytes(), &index.to_le_bytes()])
}

/// The key of the crate's root module.
pub fn root_key(krate: CrateItemKey) -> ItemKey {
    make_key(krate, &[b"crate root"])
}

/// The tag an item's key is derived with: its kind's name as written in [`ItemKind`].
const fn kind_tag(kind: ItemKind) -> &'static str {
    match kind {
        ItemKind::Function => "Function",
        ItemKind::Struct => "Struct",
        ItemKind::Enum => "Enum",
        ItemKind::Union => "Union",
        ItemKind::Trait => "Trait",
        ItemKind::Impl => "Impl",
        ItemKind::Const => "Const",
        ItemKind::Static => "Static",
        ItemKind::TypeAlias => "TypeAlias",
        ItemKind::Module => "Module",
        ItemKind::MacroRules => "MacroRules",
        ItemKind::Use => "Use",
        ItemKind::ExternCrate => "ExternCrate",
        ItemKind::Variant => "Variant",
        ItemKind::Field => "Field",
        ItemKind::Macro2 => "Macro2",
        ItemKind::TraitAlias => "TraitAlias",
        ItemKind::ExternBlock => "ExternBlock",
        ItemKind::MacroCall => "MacroCall",
        ItemKind::Error => "Error",
        ItemKind::Unhandled => "Unhandled",
    }
}

// ---------------------------------------------------------------------------------------------
// cfg: one stated configuration.

/// Names a predicate may hold that are false on purpose in every configuration made here.
pub const KNOWN_FALSE: &[&str] = &[
    "test", "debug_assertions", "doc", "doctest", "miri", "bootstrap", "rustdoc", "clippy",
    "no_global_oom_handling", "no_rc", "no_sync", "overflow_checks", "ub_checks", "fuzzing",
    "kani", "emscripten_wasm_eh", "windows", "target_has_reliable_f16",
    "target_has_reliable_f16_math", "target_has_reliable_f128", "target_has_reliable_f128_math",
    "sanitize", "panic_immediate_abort", "optimize_for_size", "no_fp_fmt_parse", "feature",
];

/// The target a crate is configured for, as a value.
#[derive(Clone, Copy, Debug)]
pub struct Target<'s> {
    pub os: &'s str,
    pub arch: &'s str,
    pub family: &'s str,
    pub pointer_width: &'s str,
    pub endian: &'s str,
    pub env: &'s str,
    pub vendor: &'s str,
    pub debug_assertions: bool,
    /// rustc's `target_has_reliable_f16` (true on aarch64 but Windows).
    pub reliable_f16: bool,
    /// rustc's `target_has_reliable_f128`: `f128` works as a type, its arithmetic and conversions
    /// lowered by the back end or the library's soft-float routines.
    pub reliable_f128: bool,
    /// rustc's `target_has_reliable_f128_math`: the C math functions on `f128` exist too (false
    /// on Apple aarch64, where `long double` is `double`).
    pub reliable_f128_math: bool,
    /// The widths `target_has_atomic` holds (`"8"`, ..., `"ptr"`).
    pub atomic_widths: &'s [&'s str],
    /// The target features on.
    pub target_features: &'s [&'s str],
}

impl Target<'static> {
    /// `aarch64-apple-darwin`, a dev build: what the owner's `blaze run` builds for.
    pub const AARCH64_APPLE_DARWIN: Target<'static> = Target {
        os: "macos",
        arch: "aarch64",
        family: "unix",
        pointer_width: "64",
        endian: "little",
        env: "",
        vendor: "apple",
        debug_assertions: true,
        reliable_f16: true,
        // The pinned rustc's `--print cfg` for the target (pins/answers/rustc.json,
        // `nightly_cfg`) holds `target_has_reliable_f128` and not `target_has_reliable_f128_math`.
        reliable_f128: true,
        reliable_f128_math: false,
        atomic_widths: &["8", "16", "32", "64", "ptr"],
        // The features of CPU `apple-m1`, the target spec's `"cpu"`, sorted: the pinned rustc's
        // `--print cfg` (rustc.json `cfg` and `nightly_cfg`), equal to `target_features::cpus`'s
        // set of `apple-m1` (tests/target_facts.rs asserts it). `fp-armv8` is no cfg feature.
        target_features: &[
            "aes", "crc", "dit", "dotprod", "dpb", "dpb2", "fcma", "fhm", "flagm", "flagm2", "fp16",
            "frintts", "jsconv", "lor", "lse", "lse2", "neon", "paca", "pacg", "pan", "pmuv3", "ras",
            "rcpc", "rcpc2", "rdm", "sb", "sha2", "sha3", "ssbs", "v8.1a", "v8.2a", "v8.3a", "v8.4a",
            "vh",
        ],
    };

    /// `aarch64-unknown-linux-gnu`, a dev build (pins/answers/rustc.json).
    pub const AARCH64_UNKNOWN_LINUX_GNU: Target<'static> = Target {
        os: "linux",
        arch: "aarch64",
        family: "unix",
        pointer_width: "64",
        endian: "little",
        env: "gnu",
        vendor: "unknown",
        debug_assertions: true,
        reliable_f16: true,
        reliable_f128: true,
        reliable_f128_math: true,
        atomic_widths: &["8", "16", "32", "64", "128", "ptr"],
        target_features: &["neon", "outline-atomics"],
    };

    /// `x86_64-unknown-linux-gnu`, a dev build (pins/answers/rustc.json).
    pub const X86_64_UNKNOWN_LINUX_GNU: Target<'static> = Target {
        os: "linux",
        arch: "x86_64",
        family: "unix",
        pointer_width: "64",
        endian: "little",
        env: "gnu",
        vendor: "unknown",
        debug_assertions: true,
        reliable_f16: true,
        reliable_f128: true,
        reliable_f128_math: true,
        atomic_widths: &["8", "16", "32", "64", "ptr"],
        target_features: &["fxsr", "sse", "sse2"],
    };

    /// `x86_64-pc-windows-msvc`, a dev build (from pinned `rustc --print cfg`).
    pub const X86_64_PC_WINDOWS_MSVC: Target<'static> = Target {
        os: "windows",
        arch: "x86_64",
        family: "windows",
        pointer_width: "64",
        endian: "little",
        env: "msvc",
        vendor: "pc",
        debug_assertions: true,
        reliable_f16: true,
        reliable_f128: true,
        reliable_f128_math: false,
        atomic_widths: &["8", "16", "32", "64", "128", "ptr"],
        target_features: &["cmpxchg16b", "fxsr", "lahfsahf", "sse", "sse2", "sse3", "x87"],
    };

    /// `aarch64-pc-windows-msvc`, a dev build (from pinned `rustc --print cfg`).
    pub const AARCH64_PC_WINDOWS_MSVC: Target<'static> = Target {
        os: "windows",
        arch: "aarch64",
        family: "windows",
        pointer_width: "64",
        endian: "little",
        env: "msvc",
        vendor: "pc",
        debug_assertions: true,
        reliable_f16: true,
        reliable_f128: true,
        reliable_f128_math: false,
        atomic_widths: &["8", "16", "32", "64", "128", "ptr"],
        target_features: &["neon"],
    };
}

impl fmt::Display for Target<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "target_os=\"{}\", target_arch=\"{}\", {}, target_pointer_width=\"{}\", target_endian=\"{}\", target_vendor=\"{}\", debug_assertions {}",
            self.os,
            self.arch,
            self.family,
            self.pointer_width,
            self.endian,
            self.vendor,
            if self.debug_assertions { "on" } else { "off" }
        )
    }
}

/// One configuration: the atoms it sets, sorted, a name as `(name, None)` and a
/// `key = "value"` pair as `(key, Some(value))` (blaze-unit-graph's `Unit::cfg` as it is). Any
/// other atom is false.
#[derive(Clone, Debug)]
pub struct Cfg<'s, 'a> {
    atoms: CfgAtoms<'s, 'a>,
    cfg_version: bool,
    // The package policy survives syntax-edition changes in individual files and expansions.
    blaze_edition: Option<edition::BlazeEdition>,
}

/// Same identifier normalization as expansion. Never apply it to literal values.
fn cfg_nfc<'a>(name: &str, alloc: Alloc<'a>) -> Option<GuardedString<'a>> {
    if name.is_ascii() {
        return None;
    }
    let mut parts = GuardedVec::from_iter_in(blaze_unicode::nfd_chars(name), alloc);
    let chars = blaze_unicode::compose_nfd(parts.as_mut_slice());
    if chars.iter().copied().eq(name.chars()) {
        return None;
    }
    let mut text = GuardedString::with_capacity_in(name.len(), alloc);
    for &ch in chars {
        text.push(ch);
    }
    Some(text)
}

/// The most nested a predicate this reads may be (`all(any(not(..)))`): past it, unread.
pub const MOST_CFG_DEPTH: usize = 32;

/// The weak lang items (rustc_hir weak_lang_items.rs, `weak_lang_items!`: `PanicImpl,
/// rust_begin_unwind; EhPersonality, rust_eh_personality; EhCatchTypeinfo,
/// rust_eh_catch_typeinfo`): one crate of a program defines each; another names it by a
/// `#[lang]` foreign fn, a use and no declaration ([`Lower::item`]).
const WEAK_LANG_ITEMS: [&str; 3] = ["panic_impl", "eh_personality", "eh_catch_typeinfo"];

const CFG_DOMAIN: &str = "blaze-scope cfg 2";

// CLI callers bring their own scratch vector. Lowering uses the same walk with
// capability-backed storage, preserving the caller's stack prefix in both cases.
pub(crate) trait AttrStack<'t> {
    fn entries(&mut self) -> &mut [&'t str];
    fn push_attr(&mut self, attr: &'t str);
    fn pop_attr(&mut self) -> Option<&'t str>;
    fn rewind(&mut self, base: usize);
}

impl<'t> AttrStack<'t> for AVec<'_, &'t str> {
    fn entries(&mut self) -> &mut [&'t str] { self.as_mut_slice() }
    fn push_attr(&mut self, attr: &'t str) { self.push(attr) }
    fn pop_attr(&mut self) -> Option<&'t str> { self.pop() }
    fn rewind(&mut self, base: usize) { self.truncate(base) }
}

impl<'t> AttrStack<'t> for GuardedVec<'_, &'t str> {
    fn entries(&mut self) -> &mut [&'t str] { self.as_mut_slice() }
    fn push_attr(&mut self, attr: &'t str) { self.push(attr) }
    fn pop_attr(&mut self) -> Option<&'t str> { self.pop() }
    fn rewind(&mut self, base: usize) { self.truncate(base) }
}

impl<'s, 'a> Cfg<'s, 'a> {
    /// The configuration of `target` with `features` on.
    pub fn of(target: &Target<'s>, features: &[&'s str], alloc: Alloc<'a>) -> Cfg<'s, 'a> {
        let mut atoms: GuardedVec<'a, (&'s str, Option<&'s str>)> = GuardedVec::new_in(alloc);
        let family = target.family;
        atoms.push((family, None));
        atoms.push(("target_thread_local", None));
        if target.debug_assertions {
            atoms.push(("debug_assertions", None));
        }
        if target.reliable_f16 {
            atoms.push(("target_has_reliable_f16", None));
            atoms.push(("target_has_reliable_f16_math", None));
        }
        if target.reliable_f128 {
            atoms.push(("target_has_reliable_f128", None));
        }
        if target.reliable_f128_math {
            atoms.push(("target_has_reliable_f128_math", None));
        }
        let pairs: [(&'s str, &'s str); 11] = [
            ("target_os", target.os),
            ("target_arch", target.arch),
            ("target_family", family),
            ("target_pointer_width", target.pointer_width),
            ("target_endian", target.endian),
            ("target_env", target.env),
            ("target_vendor", target.vendor),
            ("target_abi", ""),
            ("panic", "unwind"),
            ("fmt_debug", "full"),
            ("relocation_model", "pic"),
        ];
        atoms.extend(pairs.iter().map(|&(key, value)| (key, Some(value))));
        for width in target.atomic_widths {
            atoms.push(("target_has_atomic", Some(width)));
            atoms.push(("target_has_atomic_load_store", Some(width)));
            atoms.push(("target_has_atomic_equal_alignment", Some(width)));
        }
        atoms.push(("target_has_atomic", None));
        atoms.push(("target_has_atomic_load_store", None));
        atoms.push(("target_has_atomic_equal_alignment", None));
        for &feature in target.target_features {
            atoms.push(("target_feature", Some(feature)));
        }
        for &feature in features {
            atoms.push(("feature", Some(feature)));
        }
        Cfg::from_owned(atoms)
    }

    /// The configuration that sets `atoms` and nothing else: blaze-unit-graph's `Unit::cfg`,
    /// borrowing values and already-normalized keys from the input.
    pub fn from_atoms(atoms: &[(&'s str, Option<&'s str>)], alloc: Alloc<'a>) -> Cfg<'s, 'a> {
        Cfg::from_owned(GuardedVec::from_slice_in(atoms, alloc))
    }

    /// Sorted, distinct atoms with NFC keys and verbatim literal values.
    pub fn atoms(&self) -> &[(&str, Option<&str>)] {
        self.atoms.as_slice()
    }

    /// Enables RFC 2523 `#[cfg(version("..."))]` predicates when `#![feature(cfg_version)]` is
    /// active in the crate root.
    pub fn with_cfg_version(mut self, enabled: bool) -> Cfg<'s, 'a> {
        self.cfg_version = enabled;
        self
    }

    pub(crate) fn with_blaze_edition(mut self, edition: Option<edition::BlazeEdition>) -> Self {
        self.blaze_edition = edition;
        self
    }

    /// Whether `#![feature(cfg_version)]` is active for this cfg.
    pub fn cfg_version_enabled(&self) -> bool {
        self.cfg_version
    }

    /// The one constructor: `atoms` sorted and each kept once.
    fn from_owned(atoms: GuardedVec<'a, (&'s str, Option<&'s str>)>) -> Cfg<'s, 'a> {
        Cfg { atoms: CfgAtoms::new(atoms, cfg_nfc), cfg_version: false, blaze_edition: None }
    }

    /// What the configuration is, as a key's part: the sorted atoms, so equal atoms give equal
    /// digests whichever constructor made them.
    pub fn digest(&self) -> ContentId {
        let mut hasher = Hasher::new(CFG_DOMAIN);
        hasher.update(&self.atoms().len().widen_to::<u64>().to_le_bytes());
        for &(name, value) in self.atoms() {
            hasher.part(name.as_bytes());
            match value {
                None => hasher.update(&[0]),
                Some(value) => hasher.update(&[1]).part(value.as_bytes()),
            };
        }
        hasher.finish()
    }

    /// Whether the name `prefix` `name` is set (`true` and `false` are themselves).
    fn has_name(&self, prefix: &str, name: &str) -> bool {
        if prefix.is_empty() {
            match name {
                "true" => return true,
                "false" => return false,
                _ => {}
            }
        }
        self.has_by(prefix, unraw(name), |candidate| candidate.cmp(&None))
    }

    /// An expansion or a replay asks about an atom, even for a raw boolean name.
    pub(crate) fn has_atom(&self, name: &str, value: Option<&str>) -> bool {
        self.has_by("", name, |candidate| candidate.cmp(&value))
    }

    /// Search in atom order, comparing the value only when the prefixed name matches.
    fn has_by(&self, prefix: &str, name: &str, cmp_value: impl Fn(Option<&str>) -> Ordering) -> bool {
        let atoms = self.atoms();
        let exact = atoms.binary_search_by(|&(n, v)| {
            n.bytes().cmp(prefix.bytes().chain(name.bytes())).then_with(|| cmp_value(v))
        }).is_ok();
        if exact || name.is_ascii() {
            return exact;
        }
        // Workers share this cfg. Stream both decompositions without touching its allocator.
        // ASCII keys can also match a non-ASCII query (e.g. Kelvin sign normalizes to K).
        atoms.iter().any(|&(key, value)| {
            key.strip_prefix(prefix).is_some_and(|suffix| blaze_unicode::eq_canonical(suffix, name))
                && cmp_value(value) == Ordering::Equal
        })
    }

    /// The predicate's value, `None` when it does not read as one (a token or form this does
    /// not know, an ungated `version(..)` without `#![feature(cfg_version)]`, or nested past
    /// [`MOST_CFG_DEPTH`]).
    pub fn eval(&self, text: &str) -> Option<bool> {
        match self.eval_detail(text) {
            CfgEval::Val(v) => Some(v),
            CfgEval::UnstableCfgVersion | CfgEval::Unread => None,
        }
    }

    /// Like [`Self::eval`], distinguishing an ungated `version(..)` (RFC 2523, E0658) from an
    /// otherwise unread predicate so the feature gate is reported independently of whether the
    /// version would hold.
    fn eval_detail(&self, text: &str) -> CfgEval {
        #[derive(Clone, Copy)]
        enum Op {
            All,
            Any,
            Not,
        }
        #[derive(Clone, Copy)]
        struct Frame {
            op: Op,
            /// Its predicates' names are read with `target_` before them.
            target: bool,
            value: bool,
            count: usize,
        }
        fn finish(frame: Frame) -> Option<bool> {
            match frame.op {
                Op::All | Op::Any => Some(frame.value),
                Op::Not => (frame.count == 1).then_some(frame.value),
            }
        }
        let empty = Frame { op: Op::All, target: false, value: true, count: 0 };
        let mut frames = [empty; MOST_CFG_DEPTH];
        let mut depth = 0usize;
        let mut lex = CLex { text, peeked: None, bad: false };
        'pred: loop {
            let Some(CTok::Ident(name)) = lex.next() else { return CfgEval::Unread };
            let target = depth.checked_sub(1).and_then(|i| frames.get(i)).map_or(false, |f| f.target);
            let prefix = if target { "target_" } else { "" };
            let mut value = match lex.peek() {
                Some(CTok::Open) => {
                    lex.next();
                    if name == "version" && !target {
                        let Some(CTok::Str { token, .. }) = lex.next() else { return CfgEval::Unread };
                        if lex.peek() == Some(CTok::Comma) {
                            lex.next();
                        }
                        if lex.next() != Some(CTok::Close) {
                            return CfgEval::Unread;
                        }
                        let Some(holds) = blaze_expand::eval_cfg_version_literal(token) else {
                            return CfgEval::Unread;
                        };
                        if !self.cfg_version {
                            return CfgEval::UnstableCfgVersion;
                        }
                        holds
                    } else {
                        let op = match name {
                            "all" | "target" => Op::All,
                            "any" => Op::Any,
                            "not" => Op::Not,
                            _ => return CfgEval::Unread,
                        };
                        let Some(frame) = frames.get_mut(depth) else { return CfgEval::Unread };
                        *frame = Frame { op, target: target || name == "target", value: matches!(op, Op::All), count: 0 };
                        depth += 1;
                        if lex.peek() != Some(CTok::Close) {
                            continue 'pred;
                        }
                        lex.next();
                        depth -= 1;
                        let Some(v) = finish(*frame) else { return CfgEval::Unread };
                        v
                    }
                }
                Some(CTok::Eq) => {
                    lex.next();
                    let name = unraw(name);
                    let Some(CTok::Str { body: value, token }) = lex.next() else { return CfgEval::Unread };
                    if token.contains(['\\', '\r']) {
                        // Validate even if the search never reaches a matching key.
                        if !blaze_expand::decode_str_literal(token, |_| {}) {
                            return CfgEval::Unread;
                        }
                        self.has_by(prefix, name, |candidate| match candidate {
                            None => Ordering::Less,
                            Some(candidate) => cmp_str_to_decoded(candidate, token),
                        })
                    } else {
                        self.has_by(prefix, name, |candidate| candidate.cmp(&Some(value)))
                    }
                }
                Some(CTok::Close | CTok::Comma | CTok::Ident(_) | CTok::Str { .. }) | None => self.has_name(prefix, name),
            };
            // A predicate is read: fold it into the lists it ends.
            loop {
                if depth == 0 {
                    // The cfg argument list admits exactly one final comma.
                    if lex.peek() == Some(CTok::Comma) {
                        lex.next();
                    }
                    return if lex.next().is_none() && !lex.bad { CfgEval::Val(value) } else { CfgEval::Unread };
                }
                let Some(frame) = frames.get_mut(depth - 1) else { return CfgEval::Unread };
                match frame.op {
                    Op::All => frame.value &= value,
                    Op::Any => frame.value |= value,
                    Op::Not => frame.value = !value,
                }
                frame.count += 1;
                match lex.next() {
                    Some(CTok::Comma) => {
                        if lex.peek() != Some(CTok::Close) {
                            continue 'pred;
                        }
                        lex.next();
                    }
                    Some(CTok::Close) => {}
                    Some(CTok::Open | CTok::Eq | CTok::Ident(_) | CTok::Str { .. }) | None => return CfgEval::Unread,
                }
                depth -= 1;
                let Some(v) = finish(*frame) else { return CfgEval::Unread };
                value = v;
            }
        }
    }

    /// Normalize the native test marker before both tool checks and test discovery.
    /// Read the original content to check the tail after the marker.
    pub(crate) fn native_attr<'t>(&self, content: &'t str) -> &'t str {
        let content = unraw(skip_attr_trivia(content));
        if self.blaze_edition.is_some_and(|edition| edition.forces_native_entry_and_test()) {
            let relative = skip_attr_trivia(content.strip_prefix("::").unwrap_or(content));
            if let Some(tail) = relative.strip_prefix("blaze").map(skip_attr_trivia)
                .and_then(|s| s.strip_prefix("::")).map(skip_attr_trivia)
                .and_then(|s| s.strip_prefix("test")).map(skip_attr_trivia)
            {
                if tail.is_empty() || tail.starts_with('(') {
                    return "test";
                }
            }
        }
        head(content)
    }

    /// Reads one attribute's content (`cfg(..)`, `path = ".."`, `derive(..)`, ...) into
    /// `attrs`, a true `cfg_attr`'s attributes in its place, in order.
    pub fn attr<'t>(&self, attrs: &mut Attrs<'t, '_>, content: &'t str, stack: &mut GuardedVec<'_, &'t str>) {
        self.scan_attr(attrs, content, stack, false);
    }

    fn scan_attr<'t>(
        &self, attrs: &mut Attrs<'t, '_>, content: &'t str,
        stack: &mut GuardedVec<'_, &'t str>, include_disabled: bool,
    ) {
        let base = stack.len();
        let mut next = Some(content);
        loop {
            let content = match next.take() {
                Some(it) => it,
                None if stack.len() > base => match stack.pop() {
                    Some(it) => it,
                    None => break,
                },
                None => break,
            };
            let content = unraw(skip_attr_trivia(content));
            if content.is_empty() {
                continue;
            }
            let path = self.native_attr(content);
            let name = prelude_attr(path);
            // After a false cfg, only expand wrappers that may still contain a path.
            // In particular, do not report feature gates from inactive attributes.
            let path_only = include_disabled && !attrs.cfg_ok;
            if !path_only {
                if let Some(path) = cells_answer(path) {
                    attrs.checks.push(path);
                }
            }
            match name {
                "cfg" if !path_only => {
                    match self.eval_detail(args(content)) {
                        CfgEval::Val(true) => continue,
                        CfgEval::Val(false) => {}
                        CfgEval::UnstableCfgVersion => {
                            attrs.cfg_unread = attrs.cfg_unread.saturating_add(1);
                            attrs.cfg_version_gated = true;
                        }
                        CfgEval::Unread => attrs.cfg_unread = attrs.cfg_unread.saturating_add(1),
                    }
                    attrs.cfg_ok = false;
                    if !include_disabled {
                        stack.truncate(base);
                        break;
                    }
                }
                "cfg_attr" => {
                    attrs.cfg_attrs = attrs.cfg_attrs.saturating_add(1);
                    let mut parts = SplitTop::new(args(content));
                    let Some(predicate) = parts.next() else { continue };
                    let on = match self.eval_detail(predicate) {
                        CfgEval::Val(on) => on,
                        CfgEval::UnstableCfgVersion | CfgEval::Unread if path_only => false,
                        CfgEval::UnstableCfgVersion => {
                            attrs.cfg_unread = attrs.cfg_unread.saturating_add(1);
                            attrs.cfg_version_gated = true;
                            false
                        }
                        CfgEval::Unread => {
                            attrs.cfg_unread = attrs.cfg_unread.saturating_add(1);
                            false
                        }
                    };
                    if on {
                        let start = stack.entries().len();
                        for part in parts {
                            let part = part.trim();
                            if !part.is_empty() {
                                stack.push(part);
                            }
                        }
                        if let Some(added) = stack.get_mut(start..) {
                            added.reverse();
                        }
                    }
                }
                "unsafe" => next = Some(args(content).trim()),
                // The walk and lowering have the bump needed for escapes and macro calls.
                "path" => (attrs.path, attrs.path_call) = attr_string(content),
                _ if path_only => continue,
                "derive" | "derive_const" => {
                    for path in SplitTop::new(args(content)) {
                        let path = path.trim();
                        if !path.is_empty() {
                            attrs.derives.push(path);
                        }
                    }
                }
                "macro_export" => {
                    attrs.macro_export = true;
                    attrs.local_inner |= SplitTop::new(args(content))
                        .any(|part| blaze_expand::meta_list_ident(part) == Some("local_inner_macros"));
                }
                "macro_use" => {
                    attrs.macro_use = true;
                    let after_head = skip_attr_trivia(content.get(head(content).len()..).unwrap_or(""));
                    if after_head.starts_with('(') {
                        for part in SplitTop::new(args(content)) {
                            if let Some(ident) = blaze_expand::meta_list_ident(part) {
                                attrs.macro_use_names.push(ident);
                            }
                        }
                    } else {
                        attrs.macro_use_all = true;
                    }
                }
                // The Reference, `attributes.testing.test.enabled`: "Test functions are only
                // compiled when in test mode"; out of it the item is gone as a false `cfg`'s
                // is (quick-xml's `#[test] fn pi() { use pretty_assertions::assert_eq; .. }`
                // named a dev-dependency no library build holds).
                // `#[bench]` likewise (core's `bench` expands to nothing out of test mode).
                "test" | "bench" if self.eval("test") != Some(true) => attrs.cfg_ok = false,
                // `#[lang = stringify!($lang)]` (core's `panic_const!`): kept as a call and
                // read in `Lower::attrs` (task/attr_value.rs). `doc` and `deprecated` values
                // are not read here at all: nothing in the build depends on them.
                "lang" => (attrs.lang, attrs.lang_call) = attr_string(content),
                // `#[link_name = concat!(prefix!(), stringify!(f))]` (ring's `prefixed_item!`):
                // a value written as a call is kept for the names' fill, which expands it at the
                // item's place (crate::attr_values). A quoted value is read where it is used.
                "link_name" | "export_name" => {
                    let attr = if name == "link_name" { "link_name" } else { "export_name" };
                    if let (_, Some(call)) = attr_string(content) {
                        attrs.values.push((attr, call));
                    }
                }
                // `#[panic_handler]` files its fn in the lang rows under the attribute's own
                // name (the Reference, [panic.panic_handler.unique]: "There must be a single
                // panic_handler function in the dependency graph"): what a call of core's
                // `#[lang = "panic_impl"]` declaration is bound to (blaze-ladder
                // front2/panic_entry.rs asks the row by this name). No `#[lang]` is named so.
                "panic_handler" => attrs.lang = Some("panic_handler"),
                // The prelude's allocation failure marker registers the original
                // fn (std::alloc::rust_oom). Its Layout argument belongs to the
                // handler, distinct from the allocator shim's size and alignment.
                "alloc_error_handler" => attrs.lang = Some("alloc_error_handler"),
                // `#[global_allocator]` is the prelude's attribute macro (core's
                // `#[rustc_builtin_macro] pub macro global_allocator`): it takes the item, and its
                // expansion (blaze-expand global_allocator.rs) writes the static back with the four
                // `__rust_*` allocator fns beside it, which alloc's `extern "Rust"` declarations
                // bind to (blaze-ladder front2/alloc_shim.rs). The static is also filed in the
                // lang rows under the attribute's own name, keyed as the expansion declares it
                // (`Lower::item`): the ladder asks the row by this name; two are the index's
                // `LangTwice`. No `#[lang]` is named so. The taker is the path as written, which
                // the call's item walk finds the attribute by.
                "global_allocator" => {
                    attrs.lang = Some("global_allocator");
                    let written = head(content).trim();
                    attrs.takers.push(written);
                    if attrs.attr_macro.is_none() {
                        attrs.attr_macro = Some(written);
                    }
                }
                "rustc_builtin_macro" => {
                    attrs.builtin = true;
                    // `#[rustc_builtin_macro(Default, attributes(default))]` (the pinned library,
                    // core/src/default.rs): the name, then the helpers as a proc derive writes
                    // them (`ProcAttr::read`'s split).
                    let mut parts = SplitTop::new(args(content));
                    let arg = parts.next().unwrap_or("").trim();
                    if !arg.is_empty() {
                        attrs.builtin_name = Some(arg);
                    }
                    attrs.builtin_helpers = derive_helpers(parts);
                }
                "proc_macro" | "proc_macro_attribute" | "proc_macro_derive" => {
                    if let Some(it) = ProcAttr::read(content) {
                        attrs.proc_macro = Some(it);
                    }
                }
                "prelude_import" => attrs.prelude_import = true,
                "no_implicit_prelude" => attrs.no_implicit_prelude = true,
                "no_std" => attrs.no_std = true,
                "no_core" => attrs.no_core = true,
                "recursion_limit" => {
                    let parsed = parse_recursion_limit(content).ok_or(content);
                    match (attrs.recursion_limit, parsed) {
                        (None, res) => attrs.recursion_limit = Some(res),
                        (Some(Ok(_)), Err(err)) => attrs.recursion_limit = Some(Err(err)),
                        (Some(Err(_)), _) | (Some(Ok(_)), Ok(_)) => {}
                    }
                }
                "feature" => {
                    for feature in SplitTop::new(args(content)) {
                        let feature = feature.trim();
                        if !feature.is_empty() {
                            attrs.features.push(feature);
                        }
                    }
                }
                "register_tool" => {
                    for tool in SplitTop::new(args(content)) {
                        let tool = tool.trim();
                        if !tool.is_empty() {
                            attrs.tools.push(tool);
                        }
                    }
                }
                _ => {
                    let namespace = tool_segment(name);
                    if namespace == Some("blaze") && let Some([_, rest]) = attr_segments::<2>(name) {
                        // `#![blaze::arbitrary_ints]`, `#[blaze::drop_with]`, `#[blaze::provide]`,
                        // `#[blaze::immovable]` (also handles spaced expansion text `blaze :: ...`).
                        match rest {
                            "arbitrary_ints" => attrs.arbitrary_ints = true,
                            "drop_with" => attrs.drop_with = true,
                            "provide" => attrs.provide = true,
                            "immovable" => attrs.immovable = true,
                            _ => {}
                        }
                    }
                    // An attribute macro: a path no tool owns, or a name neither built in nor
                    // written after a derive (there it is the derive's helper, inert). The
                    // first one, outermost, takes the item (the Reference's order).
                    // A tool's attribute is inert however its path is spaced (task/tool_attr_spaced.rs).
                    // A tool here is one of `TOOLS`; a tool the crate root registers is known to
                    // the lowering alone (`LowerCx::tools`), which takes the first of `takers`
                    // whose first segment is none of the crate's tools (`Lower::attrs`). An item's
                    // own `register_tool` registers nothing (the Reference, `attributes.tool`:
                    // a crate-level attribute).
                    let builtin_contract = namespace.is_some() && matches!(
                        attr_segments::<3>(name),
                        Some(["core" | "std", "contracts", "requires" | "ensures"])
                    );
                    let tool = namespace.map(|first| TOOLS.contains(&first));
                    let builtin = tool.is_none() && is_builtin_attr(name);
                    let candidate = !builtin_contract
                        && match tool {
                            Some(tool) => !tool,
                            None => !builtin && attrs.derives.is_empty(),
                        };
                    if candidate {
                        attrs.takers.push(name);
                        if attrs.attr_macro.is_none() {
                            attrs.attr_macro = Some(name);
                        }
                    }
                    // A path no tool of `TOOLS` owns is a taker wherever it is written, so after a
                    // derive it is one of the item's after-derive calls too (derive_where's
                    // `#[::derive_where::derive_where_visited]`); `Lower::attrs` drops the paths
                    // of the crate's registered tools.
                    if !builtin_contract && tool.map_or(!builtin, |tool| !tool) {
                        attrs.others.push(name);
                        attrs.derives_before.push(attrs.derives.len());
                    }
                }
            }
        }
    }
}

/// The attribute's path as written when the cells answer it, not the lowering (names-G2-G3-2):
/// a one-segment built-in attribute's name (the built-in attribute scope: `Outcome::Inert`, or
/// E0659 when a nearer scope binds an attribute macro of the name), or a path whose first
/// segment is a tool's (`#[rustfmt::skip]`, Reference `attributes.tool`: inert). Not sent:
/// `cfg`, `cfg_attr` and `unsafe(..)`, read before any name exists (rustc strips them before
/// resolution; the attribute inside `unsafe(..)` is read next and sent); the prelude's
/// attribute macros ([`PRELUDE_ATTR_MACROS`]); a `rustc_` name (no table lists them; only the
/// toolchain's crates write them); a derive's helper (sent by `Lower::helper_checks`, after the
/// item's derives, names-attr-4).
#[blaze::max_complexity(O(1))]
fn cells_answer(path: &str) -> Option<&str> {
    let path = path.trim();
    match tool_segment(path) {
        Some(first) => TOOLS.contains(&first).then_some(path),
        None => {
            let read_here = matches!(path, "cfg" | "cfg_attr" | "unsafe")
                || PRELUDE_ATTR_MACROS.binary_search(&path).is_ok();
            (BUILTIN_ATTRS.binary_search(&path).is_ok() && !read_here).then_some(path)
        }
    }
}

/// The first segment of a qualified attribute. An absolute path starts at the
/// extern prelude, so its root cannot name a registered tool.
fn tool_segment(path: &str) -> Option<&str> {
    if path.starts_with("::") {
        return Some("");
    }
    let mut tokens = PLex { text: path };
    let Some(Ok(PTok::Ident(first))) = tokens.next() else { return None };
    (tokens.next() == Some(Ok(PTok::Colons))).then_some(first)
}

/// Compare in UTF-8 lexical order against a validated literal without storing its decoded bytes.
fn cmp_str_to_decoded(candidate: &str, token: &str) -> Ordering {
    let mut chars = candidate.chars();
    let mut order = Ordering::Equal;
    let valid = blaze_expand::decode_str_literal(token, |ch| {
        if order == Ordering::Equal {
            order = chars.next().cmp(&Some(ch));
        }
    });
    debug_assert!(valid);
    order.then_with(|| chars.next().cmp(&None))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CfgEval {
    Val(bool),
    UnstableCfgVersion,
    Unread,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum CTok<'a> {
    Ident(&'a str),
    Str { body: &'a str, token: &'a str },
    Open,
    Close,
    Comma,
    Eq,
}

/// A `cfg` predicate's tokens, one at a time; a byte it does not know ends them and sets `bad`.
struct CLex<'a> {
    text: &'a str,
    peeked: Option<Option<CTok<'a>>>,
    bad: bool,
}

impl<'a> CLex<'a> {
    fn peek(&mut self) -> Option<CTok<'a>> {
        if let Some(it) = self.peeked {
            return it;
        }
        let it = self.lex();
        self.peeked = Some(it);
        it
    }

    fn next(&mut self) -> Option<CTok<'a>> {
        match self.peeked.take() {
            Some(it) => it,
            None => self.lex(),
        }
    }

    fn lex(&mut self) -> Option<CTok<'a>> {
        if self.bad {
            return None;
        }
        let Some(text) = skip_trivia(self.text) else {
            self.bad = true;
            return None;
        };
        let bytes = text.as_bytes();
        let &first = bytes.first()?;
        // A malformed token must never look like a clean end of input.
        self.bad = true;
        let (token, end) = match first {
            b'(' => (CTok::Open, 1),
            b')' => (CTok::Close, 1),
            b',' => (CTok::Comma, 1),
            b'=' => (CTok::Eq, 1),
            b'"' => {
                let mut end = 1;
                while let Some(&byte) = bytes.get(end) {
                    if byte == b'"' {
                        break;
                    }
                    end += if byte == b'\\' { 2 } else { 1 };
                }
                let body = text.get(1..end)?;
                let token = text.get(..=end)?;
                (CTok::Str { body, token }, token.len())
            }
            _ => {
                if let Some((start, hashes)) = raw_str_open(bytes, 0).filter(|_| first == b'r') {
                    let (end, next) = raw_str_close(bytes, start, hashes)?;
                    let body = text.get(start..end)?;
                    let token = text.get(..next)?;
                    (CTok::Str { body, token }, next)
                } else {
                    let (ident, _) = ident_prefix(text)?;
                    (CTok::Ident(ident), ident.len())
                }
            }
        };
        self.text = text.get(end..)?;
        self.bad = false;
        Some(token)
    }
}

/// Whether `b` can continue a Rust identifier (ASCII ident byte or non-ASCII UTF-8 byte).
fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80
}

/// If `bytes[at..]` starts a Rust raw string literal (`r".."`, `r#".."#`, `br#".."#`, raw C strings),
/// returns `(body_start, hashes)` where `bytes[body_start - 1] == b'"'`. Requires the preceding
/// byte not to be an identifier byte so identifiers ending in `r`/`br`/`cr` never trigger.
fn raw_str_open(bytes: &[u8], at: usize) -> Option<(usize, usize)> {
    if at > 0 && is_ident_byte(*bytes.get(at - 1)?) {
        return None;
    }
    let prefix_len = match bytes.get(at)? {
        b'r' => 1,
        b'b' | b'c' if bytes.get(at + 1) == Some(&b'r') => 2,
        _ => return None,
    };
    let mut hashes = 0usize;
    while bytes.get(at + prefix_len + hashes) == Some(&b'#') {
        hashes += 1;
    }
    (bytes.get(at + prefix_len + hashes) == Some(&b'"'))
        .then_some((at + prefix_len + hashes + 1, hashes))
}

/// Scans from `body_start` (immediately after the opening `"`) to the matching `"` followed by
/// `hashes` `#` bytes, returning `Some((body_end, tok_end))`, or `None` if unclosed.
fn raw_str_close(bytes: &[u8], body_start: usize, hashes: usize) -> Option<(usize, usize)> {
    let mut end = body_start;
    while let Some(&b) = bytes.get(end) {
        if b == b'"' {
            let after = end + 1;
            let tok_end = after.checked_add(hashes)?;
            if bytes.get(after..tok_end).map_or(false, |s| s.iter().all(|&x| x == b'#')) {
                return Some((end, tok_end));
            }
        }
        end += 1;
    }
    None
}

/// Given a block comment opener at `at`, return the offset after its matching close.
fn skip_block_comment(bytes: &[u8], at: usize) -> Option<usize> {
    let mut depth: usize = 1;
    let mut i = at + 2;
    while depth > 0 {
        let pair = (*bytes.get(i)?, *bytes.get(i + 1)?);
        if pair == (b'/', b'*') {
            depth += 1;
            i += 2;
        } else if pair == (b'*', b'/') {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    Some(i)
}

/// One home for skipping Rust comments (`//..`, nested `/*..*/`), raw string literals
/// (`r".."`, `r#".."#`, `br#".."#`, raw C strings), quoted string literals (`".."`, `b".."`, C strings),
/// and char/byte literals (`','`, `'"'`, `'\''`, `'\u{..}'`, without confusing lifetimes like `'a`
/// or `'static`) inside attribute text. Returns the byte index immediately after the skipped token
/// or comment (`bytes.len()` if unclosed), or `None` if `bytes[at..]` does not begin one.
pub fn skip_attr_token_or_comment(bytes: &[u8], at: usize) -> Option<usize> {
    let &c = bytes.get(at)?;
    if c == b'/' {
        match bytes.get(at + 1) {
            Some(&b'/') => {
                let mut i = at + 2;
                while bytes.get(i).map_or(false, |&ch| ch != b'\n') {
                    i += 1;
                }
                return Some(i);
            }
            Some(&b'*') => return Some(skip_block_comment(bytes, at).unwrap_or(bytes.len())),
            Some(_) | None => return None,
        }
    }
    if let Some((body_start, hashes)) = raw_str_open(bytes, at) {
        return Some(match raw_str_close(bytes, body_start, hashes) {
            Some((_, tok_end)) => tok_end,
            None => bytes.len(),
        });
    }
    if c == b'"' {
        let mut i = at + 1;
        while let Some(&b) = bytes.get(i) {
            if b == b'\\' {
                i = (i + 2).min(bytes.len());
            } else if b == b'"' {
                return Some(i + 1);
            } else {
                i += 1;
            }
        }
        return Some(bytes.len());
    }
    if c == b'\'' {
        if bytes.get(at + 1) == Some(&b'\\') {
            let mut i = at + 2;
            if bytes.get(i).is_some() {
                i += 1;
            }
            let limit = (at + 16).min(bytes.len());
            while i < limit {
                match *bytes.get(i)? {
                    b'\'' => return Some(i + 1),
                    b'\n' => return None,
                    _ => i += 1,
                }
            }
            return None;
        }
        let &first = bytes.get(at + 1)?;
        if first != b'\'' && first != b'\n' {
            let width = if first < 0x80 {
                1
            } else if first & 0xE0 == 0xC0 {
                2
            } else if first & 0xF0 == 0xE0 {
                3
            } else if first & 0xF8 == 0xF0 {
                4
            } else {
                return None;
            };
            if bytes.get(at + 1 + width) == Some(&b'\'') {
                return Some(at + 1 + width + 1);
            }
        }
        return None;
    }
    None
}

// ---------------------------------------------------------------------------------------------
// Attributes.

/// What one item's attributes say, a true `cfg_attr`'s applied.
#[derive(Clone, Debug)]
pub struct Attrs<'t, 'a> {
    pub cfg_ok: bool,
    pub cfg_attrs: u32,
    /// `cfg` and `cfg_attr` predicates that did not read ([`Cfg::eval`]): each taken as false.
    pub cfg_unread: u32,
    /// `version(..)` was used in `cfg` / `cfg_attr` without `#![feature(cfg_version)]`.
    pub cfg_version_gated: bool,
    pub path: Option<&'t str>,
    /// Active Windows raw-dylib argument list, or an ambiguous declaration.
    pub raw_dylib: Option<Result<&'t str, &'static str>>,
    pub derives: GuardedVec<'a, &'t str>,
    pub macro_export: bool,
    pub local_inner: bool,
    pub macro_use: bool,
    /// Bare `#[macro_use]` (without an allowlist): imports every exported macro.
    pub macro_use_all: bool,
    /// Names listed in `#[macro_use(name1, name2)]` attributes on this item.
    pub macro_use_names: GuardedVec<'a, &'t str>,
    pub lang: Option<&'t str>,
    /// `lang = <macro call>`, read by [`read_call`] where the edition is known.
    pub lang_call: Option<AttrCall<'t>>,
    /// An escaped path literal or macro call, read by [`read_call`] with the walk or lowering bump.
    pub path_call: Option<AttrCall<'t>>,
    /// `link_name = <macro call>` and `export_name = <macro call>`, by the attribute's name:
    /// expanded at the item's place once the crate's names are solved (crate::attr_values).
    pub values: GuardedVec<'a, (&'static str, AttrCall<'t>)>,
    pub builtin: bool,
    pub builtin_name: Option<&'t str>,
    /// What is inside `#[rustc_builtin_macro(Name, attributes(..))]`'s `attributes(..)`, as
    /// [`ProcAttr::helpers`]: a built-in derive's helpers (names-attr-4); empty when none.
    pub builtin_helpers: &'t str,
    pub prelude_import: bool,
    pub no_implicit_prelude: bool,
    pub no_std: bool,
    pub no_core: bool,
    /// `#![blaze::arbitrary_ints]` (docs/plan/design/arbitrary-ints.md).
    pub arbitrary_ints: bool,
    /// `#[blaze::drop_with]` (docs/plan/design/drop-with.md).
    pub drop_with: bool,
    /// `#[blaze::provide]` (`Provide<C>` capability coercion trait).
    pub provide: bool,
    /// `#[blaze::immovable]` (address-stable immovable ADT).
    pub immovable: bool,
    /// `#![recursion_limit = "N"]`: `Ok(limit)` when valid, `Err(content)` when malformed.
    pub recursion_limit: Option<Result<u32, &'t str>>,
    pub tools: GuardedVec<'a, &'t str>,
    /// `#![feature(a, b)]`'s names, as written (a crate root's: the crate root record's
    /// `features`, which a gate of the crate's code reads).
    pub features: GuardedVec<'a, &'t str>,
    /// Attribute names that are neither built in nor a tool's, in written order: a one-segment
    /// name is an attribute macro (the item's taker) or, after a derive, a derive's helper,
    /// which `Lower::helper_checks` sends to the cells (names-attr-4); a path is always an
    /// attribute macro (a helper is one segment).
    pub others: GuardedVec<'a, &'t str>,
    /// For each of `others`, how many of `derives` were written before it: a derive written
    /// after an attribute macro that takes the item is refused (attr-bang-kind-2).
    pub derives_before: GuardedVec<'a, usize>,
    /// The attributes the cells answer ([`cells_answer`]), as written, in order: sent by
    /// `Lower::attr_checks` when the item is kept.
    pub checks: GuardedVec<'a, &'t str>,
    /// The outermost attribute macro, as written (`bstd::main`): the item is its input, and
    /// declares nothing until the call expands. `Cfg::attr` sets the first of `takers`;
    /// `Lower::attrs` sets it again knowing the crate's tools.
    pub attr_macro: Option<&'t str>,
    /// Every attribute that takes the item unless its first segment is a tool the crate root
    /// registers, outermost first (names-attr-3).
    pub takers: GuardedVec<'a, &'t str>,
    /// `#[proc_macro]`, `#[proc_macro_attribute]` or `#[proc_macro_derive(Name, attributes(..))]`
    /// on a function: the macro it exports (the last one written, as rustc refuses two).
    pub proc_macro: Option<ProcAttr<'t>>,
}

/// The macro a proc-macro crate's function exports (the Reference, "Procedural Macros"): a
/// function-like or attribute macro is named by the function, a derive by its attribute's first
/// argument; a derive's helper attributes are the names in `attributes(..)`, as written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProcAttr<'t> {
    pub kind: ProcKind,
    /// The derive's name; `None` for the other kinds (the function's name).
    pub derive: Option<&'t str>,
    /// What is inside `attributes(..)`, comma-separated; empty when there is none.
    pub helpers: &'t str,
}

/// One macro a proc-macro crate's built module declares to the host (blaze-proc-macro's
/// `Exported`, borrowed): the truth about what the crate exports. Its text cannot always say:
/// a derive declared through another macro (`synstructure::decl_derive!`) has no
/// `#[proc_macro_derive]` written anywhere. `helpers` as [`ProcAttr::helpers`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProcExport<'t> {
    pub kind: ProcKind,
    pub name: &'t str,
    pub helpers: &'t str,
}

/// Where a crate's procedural macros are declared from.
#[derive(Clone, Copy, Debug)]
pub enum ProcDecls<'c> {
    /// From the `#[proc_macro*]` attributes of its text: no module is held for it.
    Text,
    /// From its module's list: this fragment declares `here` (the crate root's fragment the
    /// whole list, every other fragment none), and no text attribute declares a macro.
    Module { here: &'c [ProcExport<'c>] },
}

fn derive_helpers<'t>(parts: SplitTop<'t>) -> &'t str {
    for part in parts {
        let part = part.trim();
        if head(part) == "attributes" {
            return args(part);
        }
    }
    ""
}

impl<'t> ProcAttr<'t> {
    /// Reads `proc_macro`, `proc_macro_attribute` or `proc_macro_derive(..)` (an attribute's
    /// content); `None` for any other attribute or a derive without a name.
    pub fn read(content: &'t str) -> Option<ProcAttr<'t>> {
        let kind = match head(content) {
            "proc_macro" => ProcKind::FnLike,
            "proc_macro_attribute" => ProcKind::Attr,
            "proc_macro_derive" => ProcKind::Derive,
            _ => return None,
        };
        if kind != ProcKind::Derive {
            return Some(ProcAttr { kind, derive: None, helpers: "" });
        }
        let mut parts = SplitTop::new(args(content));
        let name = unraw(parts.next()?.trim());
        if name.is_empty() {
            return None;
        }
        let helpers = derive_helpers(parts);
        Some(ProcAttr { kind, derive: Some(name), helpers })
    }

    /// The helper attributes' names, in the order written.
    pub fn helper_names(helpers: &'t str) -> impl Iterator<Item = &'t str> {
        SplitTop::new(helpers).map(|it| unraw(it.trim())).filter(|it| !it.is_empty())
    }
}

impl<'t, 'a> Attrs<'t, 'a> {
    pub(crate) fn resolve_path<'b: 't>(&mut self, edition: Edition, bump: Bump<'b>) -> Result<(), AttrValueRefusal<'t>> {
        if let Some(call) = self.path_call.take() {
            self.path = Some(read_call(call, edition, bump)?);
        }
        Ok(())
    }

    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Attrs {
            cfg_ok: true,
            cfg_attrs: 0,
            cfg_unread: 0,
            cfg_version_gated: false,
            path: None,
            derives: GuardedVec::new_in(alloc),
            macro_export: false,
            local_inner: false,
            macro_use: false,
            macro_use_all: false,
            macro_use_names: GuardedVec::new_in(alloc),
            lang: None,
            lang_call: None,
            path_call: None,
            raw_dylib: None,
            values: GuardedVec::new_in(alloc),
            builtin: false,
            builtin_name: None,
            builtin_helpers: "",
            prelude_import: false,
            no_implicit_prelude: false,
            no_std: false,
            no_core: false,
            arbitrary_ints: false,
            drop_with: false,
            provide: false,
            immovable: false,
            recursion_limit: None,
            tools: GuardedVec::new_in(alloc),
            features: GuardedVec::new_in(alloc),
            others: GuardedVec::new_in(alloc),
            derives_before: GuardedVec::new_in(alloc),
            checks: GuardedVec::new_in(alloc),
            attr_macro: None,
            takers: GuardedVec::new_in(alloc),
            proc_macro: None,
        }
    }
}

/// Parses `#![recursion_limit = "N"]` using Rust literal tokenization and escape decoding
/// (allowing comments around `=`, string escapes like `"\x32\x35\x36"`, raw strings like
/// `r#"256"#`, and one optional leading `+` as `usize::from_str` accepts), preserving the
/// requested limit (up to `u32::MAX`) and returning `None` when the attribute or its
/// decoded value is malformed or overflows `usize`.
fn parse_recursion_limit(content: &str) -> Option<u32> {
    let trimmed = skip_attr_trivia(content);
    let attr = head(trimmed);
    let rest = trimmed.get(attr.len()..)?;
    let mut saw_any = false;
    let mut has_digits = false;
    let mut valid = true;
    let mut value: usize = 0;
    let decoded = blaze_expand::decode_name_value_str(rest, |ch| {
        if !valid {
            return;
        }
        if !saw_any && ch == '+' {
            saw_any = true;
            return;
        }
        saw_any = true;
        let Some(digit) = ch.to_digit(10).and_then(|d| usize::try_from(d).ok()) else {
            valid = false;
            return;
        };
        has_digits = true;
        match value.checked_mul(10).and_then(|v| v.checked_add(digit)) {
            Some(next) => value = next,
            None => valid = false,
        }
    });
    if !decoded || !valid || !has_digits {
        return None;
    }
    Some(u32::try_from(value).unwrap_or(u32::MAX))
}

/// An attribute the lowering never takes for an item's attribute macro by its name alone: a
/// path (a tool's or a macro's, decided by `Cfg::attr` and `Lower::attrs`) or a name the
/// toolchain reads itself (`blaze_surface::builtin_attrs`: built-in attributes, the prelude's
/// attribute macros, `rustc_` names). A derive's helper (`default`) is none of these.
pub fn is_builtin_attr(name: &str) -> bool {
    name.contains("::") || read_by_toolchain(name)
}

/// The attribute's content: `#[a(b)]` and `#![a(b)]` give `a(b)`.
pub fn strip_attr(raw: &str) -> &str {
    let s = raw.trim();
    let s = skip_attr_trivia(s.strip_prefix('#').unwrap_or(s));
    let s = skip_attr_trivia(s.strip_prefix('!').unwrap_or(s));
    let s = s.strip_prefix('[').unwrap_or(s);
    let s = s.strip_suffix(']').unwrap_or(s);
    s.trim()
}

/// The attribute scanner consumes an unterminated block comment to EOF. The cfg
/// and path lexers must instead reject the input.
pub(crate) fn skip_attr_trivia(text: &str) -> &str {
    skip_trivia(text).unwrap_or("")
}

fn pattern_whitespace(c: char) -> bool {
    matches!(c, '\t'..='\r' | ' ' | '\u{85}' | '\u{200e}' | '\u{200f}' | '\u{2028}' | '\u{2029}')
}

fn skip_trivia(mut text: &str) -> Option<&str> {
    loop {
        text = text.trim_start_matches(pattern_whitespace);
        if text.starts_with("/*") {
            text = text.get(skip_block_comment(text.as_bytes(), 0)?..)?;
        } else if text.starts_with("//") {
            text = text.get(skip_attr_token_or_comment(text.as_bytes(), 0)?..)?;
        } else {
            return Some(text);
        }
    }
}

/// Read the complete path, retaining its original spelling and any intervening trivia.
/// A missing segment after `::` must never turn a qualified path into a bare built-in.
pub fn head(content: &str) -> &str {
    let content = skip_attr_trivia(content);
    let mut segment = content.strip_prefix("::").map(skip_attr_trivia).unwrap_or(content);
    loop {
        let Some((_, rest)) = path_ident(segment) else { return "" };
        let tail = skip_attr_trivia(rest);
        let Some(next) = tail.strip_prefix("::") else {
            if tail.starts_with(':') {
                return "";
            }
            return content.get(..content.len() - rest.len()).unwrap_or("");
        };
        segment = skip_attr_trivia(next);
    }
}

/// Match exactly N path segments while leaving the original head intact for span lookup.
fn attr_segments<const N: usize>(path: &str) -> Option<[&str; N]> {
    let mut tokens = PLex { text: path.strip_prefix("::").unwrap_or(path) };
    let mut segments = [""; N];
    for (index, segment) in segments.iter_mut().enumerate() {
        if index != 0 && tokens.next() != Some(Ok(PTok::Colons)) {
            return None;
        }
        let Some(Ok(PTok::Ident(name))) = tokens.next() else { return None };
        *segment = name;
    }
    tokens.next().is_none().then_some(segments)
}

/// Only attribute macros re-exported by the prelude (e.g. `::core::prelude::v1::derive`)
/// have a qualified spelling. Built-in attributes such as `no_core` require a bare name.
pub fn prelude_attr(path: &str) -> &str {
    let Some([krate, "prelude", _, last]) = attr_segments::<4>(path) else {
        return path;
    };
    if matches!(krate, "core" | "std" | "alloc") && PRELUDE_ATTR_MACROS.binary_search(&last).is_ok() {
        last
    } else {
        path
    }
}

/// What is inside an attribute's outer parentheses, or nothing.
pub fn args(content: &str) -> &str {
    let content = skip_attr_trivia(content);
    let bytes = content.as_bytes();
    let mut i = 0usize;
    while let Some(&byte) = bytes.get(i) {
        if let Some(next_i) = skip_attr_token_or_comment(bytes, i) {
            i = next_i;
            continue;
        }
        if byte == b'(' {
            let open = i;
            let mut depth = 1usize;
            i += 1;
            while let Some(&inner) = bytes.get(i) {
                if let Some(next_i) = skip_attr_token_or_comment(bytes, i) {
                    i = next_i;
                    continue;
                }
                match inner {
                    b'(' => depth += 1,
                    b')' => {
                        depth -= 1;
                        if depth == 0 {
                            return content.get(open + 1..i).unwrap_or("");
                        }
                    }
                    _ => {}
                }
                i += 1;
            }
            return "";
        }
        i += 1;
    }
    ""
}

/// The first string literal's inside (plain `".."` or raw `r".."`, `r#".."#`).
pub fn string_value(content: &str) -> Option<&str> {
    let bytes = content.as_bytes();
    let mut i = 0usize;
    while let Some(&byte) = bytes.get(i) {
        if byte == b'/' && matches!(bytes.get(i + 1), Some(b'/' | b'*')) {
            if let Some(next_i) = skip_attr_token_or_comment(bytes, i) {
                i = next_i;
                continue;
            }
        }
        if let Some((body_start, hashes)) = raw_str_open(bytes, i) {
            let (body_end, _) = raw_str_close(bytes, body_start, hashes)?;
            return content.get(body_start..body_end);
        }
        if byte == b'"' {
            let start = i + 1;
            let mut end = start;
            while let Some(&b) = bytes.get(end) {
                if b == b'\\' {
                    end = (end + 2).min(bytes.len());
                } else if b == b'"' {
                    return content.get(start..end);
                } else {
                    end += 1;
                }
            }
            return None;
        }
        i += 1;
    }
    None
}

/// `text` split at the commas outside brackets, comments, char literals, and strings (plain or
/// raw); a last part only when it is not blank.
#[derive(Clone, Debug)]
pub struct SplitTop<'t> {
    text: &'t str,
    at: usize,
    start: usize,
    paren_depth: usize,
    angle_depth: usize,
}

impl<'t> SplitTop<'t> {
    pub fn new(text: &'t str) -> SplitTop<'t> {
        SplitTop { text, at: 0, start: 0, paren_depth: 0, angle_depth: 0 }
    }

    /// Read only the signature after the function name. An empty clause still
    /// selects native entry, so distinguish it from a missing clause.
    pub(crate) fn using_parameters(signature: &'t str) -> Option<impl Iterator<Item = &'t str>> {
        let mut scan = Self::new(signature);
        scan.top_byte(b'(')?;
        scan.top_byte(b')')?;
        let tail = skip_attr_trivia(signature.get(scan.at..)?);
        let tail = if let Some(ret) = tail.strip_prefix("->") {
            ret.get(Self::new(ret).clause_start(true)?..)?
        } else {
            tail
        };
        let after_effects = Self::after_effect_row(tail);
        let tail = after_effects.unwrap_or(tail);
        let clause = if let Some(bounds) = tail.strip_prefix("where").filter(|s| !s.starts_with(blaze_unicode::is_xid_continue)) {
            let next = bounds.get(Self::new(bounds).clause_start(true)?..)?;
            if after_effects.is_none() { Self::after_effect_row(next).unwrap_or(next) } else { next }
        } else {
            tail
        };
        let rest = clause.strip_prefix("using").filter(|s| !s.starts_with(blaze_unicode::is_xid_continue))?;
        let rest = skip_attr_trivia(rest);
        let params = if let Some(inner) = rest.strip_prefix('(') {
            inner.get(..Self::new(inner).top_byte(b')')?)?
        } else if let Some(inner) = rest.strip_prefix('{') {
            inner.get(..Self::new(inner).top_byte(b'}')?)?
        } else {
            let end = Self::new(rest).clause_start(false).unwrap_or(rest.len());
            let bare = rest.get(..end)?;
            if !bare.is_empty() {
                capability_name(bare, true)?;
            }
            bare
        };
        Some(Self::new(params).map_while(|param| capability_name(param, false)))
    }

    fn after_effect_row(text: &'t str) -> Option<&'t str> {
        let row = skip_attr_trivia(text.strip_prefix(['/', '!'])?);
        let tail = if let Some(inner) = row.strip_prefix('{') {
            let mut scan = Self::new(inner);
            scan.top_byte(b'}')?;
            inner.get(scan.at..)?
        } else {
            ident_prefix(row)?.1
        };
        Some(skip_attr_trivia(tail))
    }

    /// Stop at the first clause, before looking inside any contract predicate.
    /// A return type or trait bound can itself be named `using`, including a qualified path.
    fn clause_start(&mut self, scanning_type: bool) -> Option<usize> {
        let text = self.text;
        let mut can_end_type = !scanning_type;
        let mut after_bang = false;
        let mut after_ampersand = false;
        let mut after_fn = false;
        let mut after_fn_params = false;
        let mut word_end = 0;
        self.top_matching(|at, byte| {
            if at < word_end {
                return false;
            }
            if byte == b';' || (byte == b'{' && !after_bang) {
                return true;
            }
            let Some((prefix, rest)) = text.split_at_checked(at) else { return false };
            if rest.starts_with(char::is_whitespace) || rest.starts_with(['\u{200e}', '\u{200f}']) {
                return false;
            }
            after_bang = byte == b'!';
            let len = rest.find(|c| !blaze_unicode::is_xid_continue(c)).unwrap_or(rest.len());
            let Some((word, suffix)) = rest.split_at_checked(len) else { return false };
            word_end = at + len;
            let clause = can_end_type && (word == "where"
                || (scanning_type && (word == "using" || Self::after_effect_row(rest).is_some()))
                || (!scanning_type && !after_fn_params && rest.starts_with("->"))
                || (matches!(word, "requires" | "recommends" | "ensures" | "decreases" | "invariant")
                    && !skip_attr_trivia(suffix).starts_with([':', '<'])));
            // top_matching skips through the closing ')' after visiting '('.
            after_fn_params = after_fn && byte == b'(';
            after_fn = matches!(word, "fn" | "Fn" | "FnMut" | "FnOnce");
            // A lifetime can finish a bound, but a reference still needs its referent.
            can_end_type = !(after_ampersand && prefix.ends_with('\'')) && !(byte == b'>' && prefix.ends_with('-'))
                && !matches!(byte, b':' | b'&' | b'*' | b'+' | b'#' | b'\'')
                && !matches!(word, "mut" | "const" | "dyn" | "impl");
            if byte != b'\'' {
                after_ampersand = byte == b'&';
            }
            clause
        })
    }

    fn top_byte(&mut self, wanted: u8) -> Option<usize> {
        self.top_matching(|_, c| c == wanted)
    }

    fn top_matching(&mut self, mut wanted: impl FnMut(usize, u8) -> bool) -> Option<usize> {
        let bytes = self.text.as_bytes();
        while self.at < bytes.len() {
            let at = self.at;
            if let Some(next_at) = skip_attr_token_or_comment(bytes, at) {
                self.at = next_at;
                continue;
            }
            let c = *bytes.get(at)?;
            self.at += 1;
            if self.paren_depth == 0 && self.angle_depth == 0 && wanted(at, c) {
                return Some(at);
            }
            match c {
                b'(' | b'[' | b'{' => self.paren_depth += 1,
                b')' | b']' | b'}' => self.paren_depth = self.paren_depth.saturating_sub(1),
                b'<' if self.paren_depth == 0 => self.angle_depth += 1,
                b'>' if self.paren_depth == 0 && (at == 0 || !matches!(bytes.get(at - 1), Some(b'-' | b'='))) => {
                    self.angle_depth = self.angle_depth.saturating_sub(1);
                }
                _ => {}
            }
        }
        None
    }
}

/// Keep the source spelling, including a raw prefix, until the caller classifies the token.
fn ident_prefix(text: &str) -> Option<(&str, &str)> {
    let name = unraw(text);
    let first = name.chars().next()?;
    if first != '_' && !blaze_unicode::is_xid_start(first) {
        return None;
    }
    let len = name.find(|c| !blaze_unicode::is_xid_continue(c)).unwrap_or(name.len());
    text.split_at_checked(text.len() - name.len() + len)
}

/// A capability name, optionally mutable or raw, followed by a type or the
/// end of a shorthand parameter. Comments may separate any two tokens.
fn capability_name(param: &str, typed: bool) -> Option<&str> {
    let param = skip_attr_trivia(param);
    let param = param.strip_prefix("mut").filter(|s| !s.starts_with(blaze_unicode::is_xid_continue))
        .map(skip_attr_trivia).unwrap_or(param);
    let (name, tail) = ident_prefix(param)?;
    let tail = skip_attr_trivia(tail);
    if (!typed && tail.is_empty()) || (tail.starts_with(':') && !tail.starts_with("::")) {
        Some(unraw(name))
    } else {
        None
    }
}

impl<'t> Iterator for SplitTop<'t> {
    type Item = &'t str;

    fn next(&mut self) -> Option<&'t str> {
        let text = self.text;
        if let Some(at) = self.top_byte(b',') {
            let part = text.get(self.start..at)?;
            self.start = at + 1;
            return Some(part);
        }
        if self.start < text.len() {
            let part = text.get(self.start..)?;
            self.start = text.len();
            if !part.trim().is_empty() {
                return Some(part);
            }
        }
        None
    }
}

/// A name without its `r#`.
pub fn unraw(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

/// What `item`'s attributes say under `cfg` (`text` is its file's or expansion's).
pub fn item_attrs<'t, 'a>(cfg: &Cfg<'_, '_>, outline: &Outline<'_>, item: &Item, text: &'t str, alloc: Alloc<'a>) -> Attrs<'t, 'a> {
    read_item_attrs(cfg, outline, item, text, alloc, false)
}

pub(crate) fn read_item_attrs<'t, 'a>(
    cfg: &Cfg<'_, '_>, outline: &Outline<'_>, item: &Item, text: &'t str,
    alloc: Alloc<'a>, include_disabled: bool,
) -> Attrs<'t, 'a> {
    let mut attrs = Attrs::new_in(alloc);
    let mut stack: GuardedVec<'a, &'t str> = GuardedVec::new_in(alloc);
    for attr in outline.attrs(item) {
        if attr.kind == AttrKind::Doc {
            continue;
        }
        cfg.scan_attr(&mut attrs, strip_attr(item.text(text, attr.range)), &mut stack, include_disabled);
        if !attrs.cfg_ok && !include_disabled {
            break;
        }
    }
    attrs
}

/// What a file's own inner attributes say under `cfg`. The attributes after a false `#![cfg]`
/// are not read (the Reference, "Conditional compilation", cfg.attr.crate-level-attrs: "When a
/// crate-level cfg has a false predicate, the crate itself still exists. Any crate attributes
/// preceding the cfg are kept, and any crate attributes following the cfg are removed as well
/// as removing all of the following crate contents."): a crate root's `#![no_std]` after it is
/// not the crate's. A module file whose `#![cfg]` is false is not walked at all.
pub fn file_attrs<'t, 'a>(cfg: &Cfg<'_, '_>, outline: &Outline<'_>, text: &'t str, alloc: Alloc<'a>) -> Attrs<'t, 'a> {
    let mut attrs = Attrs::new_in(alloc);
    let mut stack: GuardedVec<'a, &'t str> = GuardedVec::new_in(alloc);
    for attr in outline.file_attrs() {
        if attr.kind == AttrKind::Doc {
            continue;
        }
        cfg.attr(&mut attrs, strip_attr(attr.range.of(text)), &mut stack);
        if !attrs.cfg_ok {
            break;
        }
    }
    attrs
}

/// Whether a file's inner attributes enable `#![feature(<feature>)]` (directly or via an active
/// `#![cfg_attr(..., feature(<feature>))]`), collected independently of crate-level `#![cfg(...)]`
/// attributes so `#![cfg(version("..."))]` written before `#![feature(cfg_version)]` still sees
/// the feature gate (matching rustc's crate-feature collection before cfg stripping).
pub fn file_enables_feature(cfg: &Cfg<'_, '_>, outline: &Outline<'_>, text: &str, feature: &str, alloc: Alloc<'_>) -> bool {
    let mut stack: GuardedVec<'_, &str> = GuardedVec::new_in(alloc);
    for attr in outline.file_attrs() {
        if attr.kind == AttrKind::Doc {
            continue;
        }
        let mut next = Some(strip_attr(attr.range.of(text)));
        stack.clear();
        loop {
            let content = match next.take() {
                Some(it) => it,
                None => match stack.pop() {
                    Some(it) => it,
                    None => break,
                },
            };
            let content = skip_attr_trivia(content);
            if content.is_empty() {
                continue;
            }
            match prelude_attr(head(content)) {
                "feature" => {
                    if SplitTop::new(args(content)).any(|f| f.trim() == feature) {
                        return true;
                    }
                }
                "cfg_attr" => {
                    let mut parts = SplitTop::new(args(content));
                    let Some(predicate) = parts.next() else { continue };
                    if cfg.eval(predicate) == Some(true) {
                        let start = stack.len();
                        for part in parts {
                            let part = part.trim();
                            if !part.is_empty() {
                                stack.push(part);
                            }
                        }
                        if let Some(tail) = stack.get_mut(start..) {
                            tail.reverse();
                        }
                    }
                }
                "unsafe" => next = Some(args(content).trim()),
                _ => {}
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------------------------
// Paths and `use` trees.

#[derive(Clone, Copy, PartialEq, Debug)]
enum PTok<'t> {
    Ident(&'t str),
    Colons,
    Open,
    Close,
    Comma,
    Star,
}

/// Keep the original slice for expansion mark lookup, including on `$crate`.
fn path_ident(text: &str) -> Option<(&str, &str)> {
    if let Some(tail) = text.strip_prefix("$crate") {
        if tail.starts_with(blaze_unicode::is_xid_continue) {
            return None;
        }
        return text.split_at_checked("$crate".len());
    }
    ident_prefix(text)
}

/// A path's tokens, one at a time: `None` at the end, `Some(Err(()))` at a byte it does not
/// know.
struct PLex<'t> {
    text: &'t str,
}

impl<'t> Iterator for PLex<'t> {
    type Item = Result<PTok<'t>, ()>;

    fn next(&mut self) -> Option<Self::Item> {
        let Some(text) = skip_trivia(core::mem::take(&mut self.text)) else {
            return Some(Err(()));
        };
        let (token, len) = match text.as_bytes() {
            [] => return None,
            [b':', b':', ..] => (PTok::Colons, 2),
            [b'{', ..] => (PTok::Open, 1),
            [b'}', ..] => (PTok::Close, 1),
            [b',', ..] => (PTok::Comma, 1),
            [b'*', ..] => (PTok::Star, 1),
            [_, ..] => {
                let Some((name, tail)) = path_ident(text) else { return Some(Err(())) };
                self.text = tail;
                return Some(Ok(PTok::Ident(unraw(name))));
            }
        };
        let Some(tail) = text.get(len..) else { return Some(Err(())) };
        self.text = tail;
        Some(Ok(token))
    }
}

fn path_tokens<'t, 'a>(text: &'t str) -> Option<Guarded<'a, Vec<PTok<'t>>>> using alloc: Alloc<'a> {
    let mut out = guard(Vec::new(), alloc);
    for tok in (PLex { text }) {
        out.0.push(tok.ok()?);
    }
    Some(out)
}

/// The path of `segments` as written (`abs` for a leading `::`) in the crate `krate`, its first
/// segment written by no expansion ([`to_path_marked`] with no mark).
pub fn to_path<'t, 'a>(abs: bool, segments: &[&'t str], krate: CrateItemKey, alloc: Alloc<'a>) -> Path<'a, &'t str> {
    to_path_marked(abs, segments, None, krate, alloc)
}

/// The path of `segments` as written in the crate `krate`; `first_mark` is the mark of its first
/// segment's token in an expansion's text (token-mark-2): a `$crate` or `crate` root is read by it
/// through the one resolver, [`crate::crate_roots::root_by_mark`].
pub fn to_path_marked<'t, 'a>(abs: bool, segments: &[&'t str], first_mark: Option<blaze_expand::origin_column::TextMark>, krate: CrateItemKey, alloc: Alloc<'a>) -> Path<'a, &'t str> {
    let (kind, taken) = to_path_head(abs, segments, first_mark, krate);
    let rest = segments.iter().skip(taken);
    with alloc = alloc { Path::from_segments(kind, rest.copied()) }
}

/// The kind of the path of `segments` as written in the crate `krate`, and how many of its
/// leading segments the kind takes (the rest are the path's own): the one rule, read by
/// [`to_path_marked`], which copies the rest, and by a caller that keeps its segments borrowed
/// (blaze-ladder resolve.rs: a walk's scratch copies no segment). `first_mark` as there.
pub fn to_path_head(abs: bool, segments: &[&str], first_mark: Option<blaze_expand::origin_column::TextMark>, krate: CrateItemKey) -> (PathKind, usize) {
    use crate::crate_roots::Root;
    if abs {
        return (PathKind::Abs, 0);
    }
    let first = segments.first().copied();
    let root = first.map_or(Root::NotARoot, |first| crate::crate_roots::root_by_mark(first, first_mark));
    match (first, root) {
        (Some("crate"), Root::Here) => (PathKind::Crate, 1),
        (Some("crate"), Root::Crate(k)) if k == krate => (PathKind::Crate, 1),
        (_, Root::Here) => (PathKind::DollarCrate(krate), 1),
        (_, Root::Crate(k)) => (PathKind::DollarCrate(k), 1),
        (Some("self" | "super"), Root::NotARoot) => {
            let parents = after_optional_self(segments);
            let prefix = segments.len() - parents.len();
            // The borrowed walker handles parent steps beyond the head's capacity.
            let mut steps = 0u8;
            while steps < u8::MAX && parents.get(usize::from(steps)) == Some(&"super") {
                steps += 1;
            }
            let kind = if steps == 0 { PathKind::SelfMod } else { PathKind::Super(steps) };
            (kind, prefix + usize::from(steps))
        }
        (Some(_) | None, Root::NotARoot) => (PathKind::Plain, 0),
    }
}

fn after_optional_self<'a, 't>(segments: &'a [&'t str]) -> &'a [&'t str] {
    segments.strip_prefix(&["self"]).unwrap_or(segments)
}

// A declaration record's resolver takes all parent steps from its head. Refuse
// an unrepresentable path before writing a suffix it would treat as a name.
fn fits_path_head(segments: &[&str]) -> bool {
    match after_optional_self(segments).get(..=usize::from(u8::MAX)) {
        Some(prefix) => !prefix.iter().all(|&name| name == "super"),
        None => true,
    }
}

/// Like [`to_path_head`], for a function-like macro call (`name!(..)`): when the path is a single
/// plain segment whose token carries a `#[macro_export(local_inner_macros)]` mark, resolves it in
/// the defining crate (`PathKind::DollarCrate(m.site.krate)`), leaving non-macro paths,
/// multi-segment paths, absolute paths, and attribute/derive paths untouched.
pub fn to_fn_macro_path_head(
    abs: bool,
    segments: &[&str],
    first_mark: Option<blaze_expand::origin_column::TextMark>,
    krate: CrateItemKey,
) -> (PathKind, usize) {
    let (kind, taken) = to_path_head(abs, segments, first_mark, krate);
    if !abs && segments.len() == 1 && kind == PathKind::Plain {
        if let Some(m) = first_mark {
            if m.local_inner && m.transparency != blaze_expand::Transparency::Transparent {
                return (PathKind::DollarCrate(m.site.krate), 0);
            }
        }
    }
    (kind, taken)
}

/// A simple path (`a::b`, `crate::a`, `$crate::a`, `::a`); `None` for anything else.
pub fn parse_path<'t, 'a>(text: &'t str, krate: CrateItemKey, alloc: Alloc<'a>) -> Option<Path<'a, &'t str>> {
    parse_path_marked(text, krate, &|_| None, alloc)
}

/// [`parse_path`] in an expansion's text: `mark_of` gives a segment's token's mark, read for the
/// first segment ([`to_path_marked`]).
pub fn parse_path_marked<'t, 'a>(
    text: &'t str,
    krate: CrateItemKey,
    mark_of: &dyn Fn(&'t str) -> Option<blaze_expand::origin_column::TextMark>,
    alloc: Alloc<'a>,
) -> Option<Path<'a, &'t str>> {
    parse_path_marked_in(text, krate, mark_of, alloc, alloc)
}

/// [`parse_path_marked`] keeping the temporary segment buffer in `scratch` and only writing the
/// final [`Path`] into `alloc`.
fn parse_path_marked_in<'t, 'a>(
    text: &'t str,
    krate: CrateItemKey,
    mark_of: &dyn Fn(&'t str) -> Option<blaze_expand::origin_column::TextMark>,
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
) -> Option<Path<'a, &'t str>> {
    parse_path_marked_with(text, krate, mark_of, false, scratch, alloc)
}

/// Like [`parse_path_marked_in`], applying `#[macro_export(local_inner_macros)]` token hygiene
/// when `fn_macro` is true (function-like macro calls only).
fn parse_path_marked_with<'t, 'a>(
    text: &'t str,
    krate: CrateItemKey,
    mark_of: &dyn Fn(&'t str) -> Option<blaze_expand::origin_column::TextMark>,
    fn_macro: bool,
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
) -> Option<Path<'a, &'t str>> {
    let mut tokens = (PLex { text }).peekable();
    let mut abs = false;
    let mut segments = GuardedVec::new_in(scratch);
    if tokens.peek() == Some(&Ok(PTok::Colons)) {
        abs = true;
        tokens.next();
    }
    loop {
        let Some(Ok(PTok::Ident(name))) = tokens.next() else { return None };
        segments.push(name);
        match tokens.next() {
            None => break,
            Some(Ok(PTok::Colons)) => {}
            Some(Ok(PTok::Ident(_) | PTok::Open | PTok::Close | PTok::Comma | PTok::Star) | Err(())) => return None,
        }
    }
    if !fits_path_head(&segments) {
        return None;
    }
    let first_mark = segments.first().copied().and_then(mark_of);
    let (kind, taken) = match fn_macro {
        true => to_fn_macro_path_head(abs, &segments, first_mark, krate),
        false => to_path_head(abs, &segments, first_mark, krate),
    };
    let rest = segments.get(taken..)?;
    Some(with alloc = alloc { Path::from_segments(kind, rest.iter().copied()) })
}

/// One leaf of a `use` tree.
#[derive(Clone, Debug)]
pub struct UseLeaf<'t, 'a> {
    /// Written with a leading `::`.
    pub abs: bool,
    pub segments: GuardedVec<'a, &'t str>,
    pub form: UseForm<&'t str>,
}

/// The leaves of a `use` tree, in the order written; `None` when it does not read.
pub fn use_leaves<'t, 'a>(text: &'t str, alloc: Alloc<'a>) -> Option<GuardedVec<'a, UseLeaf<'t, 'a>>> {
    /// One open `{ .. }`: the length of the path before it and whether that path is absolute.
    #[derive(Clone, Copy)]
    struct Group {
        base: usize,
        abs: bool,
    }
    let tokens = with alloc = alloc { path_tokens(text) }?;
    let t = tokens.0.as_slice();
    let mut out = GuardedVec::new_in(alloc);
    let mut segments: GuardedVec<'a, &'t str> = GuardedVec::new_in(alloc);
    let mut groups: GuardedVec<'a, Group> = GuardedVec::new_in(alloc);
    let mut at = 0;
    'tree: loop {
        // One tree starts at `at`, under the innermost group (or at the top).
        let (base, mut abs) = groups.last().map_or((0, false), |g| (g.base, g.abs));
        segments.truncate(base);
        if base == 0 && t.get(at) == Some(&PTok::Colons) {
            abs = true;
            at += 1;
        }
        // Whether the tree ends in a named leaf (not a glob or an empty group).
        let mut named = true;
        loop {
            match t.get(at).copied() {
                Some(PTok::Ident(name)) => {
                    segments.push(name);
                    at += 1;
                    if t.get(at) == Some(&PTok::Colons) {
                        at += 1;
                        continue;
                    }
                    break;
                }
                Some(PTok::Open) => {
                    at += 1;
                    if t.get(at) == Some(&PTok::Close) {
                        at += 1;
                        named = false;
                        break;
                    }
                    groups.push(Group { base: segments.len(), abs });
                    continue 'tree;
                }
                Some(PTok::Star) => {
                    at += 1;
                    if !fits_path_head(&segments) {
                        return None;
                    }
                    out.push(UseLeaf { abs, segments: GuardedVec::from_slice_in(&segments, alloc), form: UseForm::Glob });
                    named = false;
                    break;
                }
                Some(PTok::Colons | PTok::Close | PTok::Comma) | None => return None,
            }
        }
        if named {
            if !fits_path_head(&segments) {
                return None;
            }
            let mut rename = Rename::Same;
            if t.get(at) == Some(&PTok::Ident("as")) {
                at += 1;
                rename = match t.get(at).copied() {
                    Some(PTok::Ident("_")) => Rename::Underscore,
                    Some(PTok::Ident(name)) => Rename::To(name),
                    Some(PTok::Colons | PTok::Open | PTok::Close | PTok::Comma | PTok::Star) | None => return None,
                };
                at += 1;
            }
            let mut written = GuardedVec::from_slice_in(&segments, alloc);
            let mut types_only = false;
            if written.len() > 1 && written.last() == Some(&"self") {
                written.pop();
                types_only = true;
            }
            out.push(UseLeaf { abs, segments: written, form: UseForm::Named { rename, types_only } });
        }
        // A tree is read: close the groups it ends.
        loop {
            if groups.is_empty() {
                return (at == t.len()).then_some(out);
            }
            match t.get(at) {
                Some(PTok::Comma) => {
                    at += 1;
                    if t.get(at) != Some(&PTok::Close) {
                        continue 'tree;
                    }
                    at += 1;
                }
                Some(PTok::Close) => at += 1,
                Some(PTok::Colons | PTok::Open | PTok::Ident(_) | PTok::Star) | None => return None,
            }
            groups.pop();
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Places.

/// A place in a source file: the file's index and a byte offset. Turned into `file:line` only
/// when printed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loc {
    pub file: u32,
    pub offset: u32,
}

/// Where a fragment's text is: a source file, or an expansion (whose places are its call's).
#[derive(Clone, Copy, Debug)]
pub enum Where {
    File(u32),
    Expansion(Loc),
}

// ---------------------------------------------------------------------------------------------
// The module tree.

/// A crate's files as the walk reads them; the caller has read them.
pub trait Files<'t> {
    /// The file at `path` (absolute, `/`-separated, without `.` or `..`), if the crate has it.
    fn find(&self, path: &str) -> Option<u32>;
    /// The file's text.
    fn text(&self, file: u32) -> &'t str;
    /// The file's outline.
    fn outline(&self, file: u32) -> &Outline<'_>;
}

/// Whether a module is one of the tree's, and whether its own attributes mark it `macro_use`.
pub trait Walked {
    fn walked(&self, module: ItemKey) -> bool;
    /// Whether the walked module carries `#![macro_use]` (or `#[macro_use]` on its declaration).
    fn macro_use(&self, _module: ItemKey) -> bool {
        false
    }
}

/// One module the walk found.
#[derive(Debug)]
pub struct Module<'t, 'a> {
    pub key: ItemKey,
    /// Its parent's index in [`Tree::modules`].
    pub parent: Option<usize>,
    pub name: Option<&'t str>,
    pub file: u32,
    /// The inline `mod` item it is, in `file`; `None` for a file's own items.
    pub item: Option<ItemIndex>,
    /// Where its `mod x;` children's files are.
    pub dir: GuardedString<'a>,
    /// What its children's `#[path]` is relative to.
    pub path_dir: GuardedString<'a>,
    pub no_implicit_prelude: bool,
    /// Its outer `#[macro_use]` or inner `#![macro_use]` (for an out-of-line module file).
    pub macro_use: bool,
    /// `krate::a::b`.
    pub path: GuardedString<'a>,
}

/// What the walk could not follow.
#[derive(Debug)]
pub enum WalkNote<'t, 'a> {
    /// Both `x.rs` and `x/mod.rs` exist: `x.rs` taken.
    BothFiles { at: Loc },
    /// Multiple conflicting module files exist (e.g. both `x.bl` and `x.rs`, or `x/mod.bl` and
    /// `x/mod.rs`): explicit error naming both files, neither silently chosen.
    AmbiguousFiles { at: Loc, name: &'t str, first: GuardedString<'a>, second: GuardedString<'a> },
    /// Neither `x.rs` nor `x/mod.rs` (nor `.bl` equivalents) exists: both places, as the walk
    /// looked for them (the finding names them: blaze-cli names/module_missing.rs, rustc's E0583).
    NeitherFile { at: Loc, name: &'t str, rs: GuardedString<'a>, mod_rs: GuardedString<'a> },
    /// A `#[path]` names a file the crate does not have.
    PathFileNotFound { at: Loc, path: GuardedString<'a> },
    /// A cycle, more than [`MOST_MODULES`] modules or a branch past [`crate::MAX_MODULE_DEPTH`].
    TooManyModules { at: Loc },
    /// A `#[path = <macro call>]` that does not read to a string: the module is not walked.
    PathValueRefused { at: Loc, refusal: AttrValueRefusal<'t> },
    /// `#[cfg(version(..))]` used without `#![feature(cfg_version)]` at the crate root.
    UnstableCfgVersion { at: Loc },
}

impl fmt::Display for WalkNote<'_, '_> {
    /// The kind of note, as a failure's kind is printed.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            WalkNote::BothFiles { .. } => "module: both x.rs and x/mod.rs exist (x.rs taken)",
            WalkNote::AmbiguousFiles { .. } => "module: ambiguous module file (multiple .bl/.rs candidates exist)",
            WalkNote::NeitherFile { .. } => "module: neither x.rs nor x/mod.rs exists",
            WalkNote::PathFileNotFound { .. } => "module: #[path] file not found",
            WalkNote::TooManyModules { .. } => "module: more modules than the walk takes",
            WalkNote::PathValueRefused { .. } => "module: #[path] value is a macro call that does not read to a string",
            WalkNote::UnstableCfgVersion { .. } => "module: #[cfg(version(..))] requires #![feature(cfg_version)]",
        })
    }
}

/// The modules of a crate, root first, each after its parent.
#[derive(Debug)]
pub struct Tree<'t, 'a> {
    pub modules: GuardedVec<'a, Module<'t, 'a>>,
    /// Each module's index in `modules`.
    pub by_key: HashMap<ItemKey, usize, Alloc<'a>>,
    pub notes: GuardedVec<'a, WalkNote<'t, 'a>>,
    /// Files a `mod x;` may be that the crate does not have: a caller that reads them and walks
    /// again finds the modules they are.
    pub missing: GuardedVec<'a, GuardedString<'a>>,
}

impl Walked for Tree<'_, '_> {
    fn walked(&self, module: ItemKey) -> bool {
        self.by_key.contains_key(&module)
    }

    fn macro_use(&self, module: ItemKey) -> bool {
        self.by_key.get(&module).and_then(|&i| self.modules.get(i)).map_or(false, |m| m.macro_use)
    }
}

/// What [`walk`] reads of one module's own text to make its children: one row per `mod` item
/// it follows, in text order (one cfg'd out, or whose `#[path = m!()]` does not read, is none).
/// A one-group solve compares a member's rows with the module tree record's
/// ([`crate::tree_record`]): equal rows, and an unchanged file set, make the same children.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct WalkRow<'t> {
    pub name: &'t str,
    pub inline: bool,
    /// Its `#[no_implicit_prelude]`.
    pub no_implicit_prelude: bool,
    /// Its `#[macro_use]`.
    pub macro_use: bool,
    /// Its `#[path]`, read.
    pub path: Option<&'t str>,
}

/// The [`WalkRow`]s of module `item` of the file (`None`: the file's own items) and, for a
/// file's own items, its inner `#![cfg]`'s verdict, `#![no_implicit_prelude]`, and `#![macro_use]`:
/// what the walk read of this text alone.
pub fn walk_rows<'t, 'a: 't>(
    cfg: &Cfg<'_, '_>,
    o: &Outline<'_>,
    text: &'t str,
    item: Option<ItemIndex>,
    edition: Edition,
    out: &mut GuardedVec<'a, WalkRow<'t>>,
    bump: Bump<'a>,
) -> Option<(bool, bool, bool)> {
    if item.map_or(false, |idx| idx.at() >= o.items().len()) {
        return None;
    }
    let alloc = bump.alloc();
    // A file whose own `#![cfg]` is false has no `mod` lines to walk ([`walk`]).
    let own = item.is_none().then(|| {
        let f = file_attrs(cfg, o, text, alloc);
        (f.cfg_ok, f.no_implicit_prelude, f.macro_use)
    });
    if own.map_or(false, |(cfg_ok, _, _)| !cfg_ok) {
        return own;
    }
    for (_, child) in o.children(item) {
        let ItemDetail::Mod { inline, .. } = child.detail else { continue };
        let mut attrs = item_attrs(cfg, o, child, text, alloc);
        if !attrs.cfg_ok {
            continue;
        }
        let Some(name) = child.name.map(|r| unraw(child.text(text, r))) else { continue };
        // The walk alone reports PathValueRefused. A refused module has no row.
        if attrs.resolve_path(edition, bump).is_err() {
            continue;
        }
        out.push(WalkRow { name, inline, no_implicit_prelude: attrs.no_implicit_prelude, macro_use: attrs.macro_use, path: attrs.path });
    }
    own
}

/// Where the inline module `name` of module `parent` of the file stands in the file's outline
/// now: the first child the walk keeps ([`walk_rows`]: a `mod` item on under the cfg) of that
/// name that is inline. A position moves with every item added before it in the file, so the
/// module tree record keeps a module's name, and a reader of the record finds it here.
pub fn inline_child(cfg: &Cfg<'_, '_>, o: &Outline<'_>, text: &str, parent: Option<ItemIndex>, name: &str, alloc: Alloc<'_>) -> Option<ItemIndex> {
    cfg.find_inline_child(o, text, parent, alloc, |child, at| (child == name).then_some(at))
}

impl Cfg<'_, '_> {
    /// The enabled inline modules in source order, for one lookup or a whole sibling index.
    pub(crate) fn find_inline_child<'t>(
        &self, o: &Outline<'_>, text: &'t str, parent: Option<ItemIndex>, alloc: Alloc<'_>,
        mut visit: impl FnMut(&'t str, ItemIndex) -> Option<ItemIndex>,
    ) -> Option<ItemIndex> {
        if parent.map_or(false, |idx| idx.at() >= o.items().len()) {
            return None;
        }
        for (at, child) in o.children(parent) {
            let ItemDetail::Mod { inline: true, .. } = child.detail else { continue };
            let Some(name) = child.name.map(|r| unraw(child.text(text, r))) else { continue };
            if item_attrs(self, o, child, text, alloc).cfg_ok {
                if let Some(value) = visit(name, at) {
                    return Some(value);
                }
            }
        }
        None
    }
}

/// The most modules one walk makes.
pub const MOST_MODULES: usize = 1_000_000;

/// `part` joined onto the path `out`, `.` and `..` taken out by text alone (a part starting
/// with `/` starts again from the root). Report whether every `..` popped a
/// component, even when the normalized output hides a climb above the root.
fn join_into(out: &mut GuardedString<'_>, part: &str) -> bool {
    let mut matched = true;
    if part.starts_with('/') {
        out.clear();
        out.push('/');
    }
    for piece in part.split('/') {
        match piece {
            "" | "." => {}
            ".." => {
                if out.is_empty() || out.as_str() == "/" {
                    matched = false;
                }
                pop_dir(out);
            }
            piece => {
                if !out.is_empty() && !out.ends_with('/') {
                    out.push('/');
                }
                out.push_str(piece);
            }
        }
    }
    matched
}

/// Match discovery's slash-only inventory before '..' can erase an invalid prefix.
fn has_invalid_inventory_attr_syntax(path: &str) -> bool {
    path.contains('\\') || path.contains('\0')
        || matches!(path.as_bytes(), [drive, b':', ..] if drive.is_ascii_alphabetic())
}

/// A reset or an unmatched parent cannot identify a file in a relative inventory.
pub(crate) fn inventory_target<'a>(dir: &str, path: &str, alloc: Alloc<'a>) -> Option<GuardedString<'a>> {
    if dir.starts_with('/') || path.starts_with('/') || has_invalid_inventory_attr_syntax(dir) {
        return None;
    }
    module_path_target(dir, path, alloc)
}

/// Absolute attributes ignore the walk directory. Reject unmatched parents before they get clamped.
pub(crate) fn module_path_target<'a>(dir: &str, path: &str, alloc: Alloc<'a>) -> Option<GuardedString<'a>> {
    if has_invalid_inventory_attr_syntax(path) {
        return None;
    }
    let mut out = GuardedString::new_in(alloc);
    if (!path.starts_with('/') && !join_into(&mut out, dir)) || !join_into(&mut out, path) {
        return None;
    }
    Some(out)
}

/// `out` without its last component (the root stays).
pub(crate) fn pop_dir(out: &mut GuardedString<'_>) {
    match out.rfind('/') {
        Some(0) => out.truncate(1),
        Some(at) => out.truncate(at),
        None => out.clear(),
    }
}

pub(crate) fn joined<'a>(dir: &str, parts: &[&str], alloc: Alloc<'a>) -> GuardedString<'a> {
    let mut out = GuardedString::new_in(alloc);
    join_into(&mut out, dir);
    for part in parts {
        join_into(&mut out, part);
    }
    out
}

pub(crate) fn module_candidates<'a>(dir: &str, name: &str, alloc: Alloc<'a>) -> [GuardedString<'a>; 4] {
    let mut bl = joined(dir, &[name], alloc);
    let mut rs = bl.clone();
    bl.push_str(".bl");
    rs.push_str(".rs");
    [bl, rs, joined(dir, &[name, "mod.bl"], alloc), joined(dir, &[name, "mod.rs"], alloc)]
}

/// The module tree of the crate `krate` (named `name`) whose root file is `root`, in the
/// directory `root_dir`: each `mod` item that is on under `cfg`, inline or in its file.
pub fn walk<'t, 'a: 't, F: Files<'t> + ?Sized>(
    files: &F,
    cfg: &Cfg<'_, '_>,
    krate: CrateItemKey,
    name: &str,
    root: u32,
    root_dir: &str,
    edition: Edition,
    bump: Bump<'a>,
) -> Tree<'t, 'a> {
    walk_with_dirs(files, cfg, krate, name, root, root_dir, edition, bump, None)
}

pub(crate) fn walk_with_dirs<'t, 'a: 't, F: Files<'t> + ?Sized>(
    files: &F,
    cfg: &Cfg<'_, '_>,
    krate: CrateItemKey,
    name: &str,
    root: u32,
    root_dir: &str,
    edition: Edition,
    bump: Bump<'a>,
    mut dirs: Option<&mut crate::dir_modules::DirWalk<'t, 'a>>,
) -> Tree<'t, 'a> {
    let alloc = bump.alloc();
    let mut tree = Tree {
        modules: GuardedVec::new_in(alloc),
        by_key: HashMap::new_in(alloc),
        notes: GuardedVec::new_in(alloc),
        missing: GuardedVec::new_in(alloc),
    };
    let root_attrs = file_attrs(cfg, files.outline(root), files.text(root), alloc);
    if root_attrs.cfg_version_gated {
        tree.notes.push(WalkNote::UnstableCfgVersion { at: Loc { file: root, offset: 0 } });
    }
    let root_dir = joined(root_dir, &[], alloc);
    tree.modules.push(Module {
        key: root_key(krate),
        parent: None,
        name: None,
        file: root,
        item: None,
        dir: root_dir.clone(),
        path_dir: root_dir,
        no_implicit_prelude: root_attrs.no_implicit_prelude,
        macro_use: root_attrs.macro_use,
        path: GuardedString::from_str_in(name, alloc),
    });
    // A false crate-level `#![cfg]` removes "all of the following crate contents" (the
    // Reference, cfg.attr.crate-level-attrs; [`file_attrs`]): the root is the one module,
    // its `mod` lines not followed (turso's testing/stress/tests/shuttle_mvcc.rs,
    // `#![cfg(shuttle)]`, was walked and named `shuttle` unresolved, c1814).
    let mut at = if root_attrs.cfg_ok { 0 } else { tree.modules.len() };
    // This is a breadth-first queue. Its tail at the start of each level
    // bounds that level, even if #[path] repeatedly selects an ancestor.
    let mut level_end = tree.modules.len();
    let mut depth = 0usize;
    while let Some(m) = tree.modules.get(at) {
        if let Some(dirs) = dirs.as_deref_mut() {
            dirs.enter(at, m.parent);
        }
        if at == level_end {
            depth += 1;
            level_end = tree.modules.len();
        }
        let (file, item, key) = (m.file, m.item, m.key);
        let o = files.outline(file);
        let text = files.text(file);
        'children: for (idx, child) in o.children(item) {
            let ItemDetail::Mod { inline, .. } = child.detail else { continue };
            let mut attrs = read_item_attrs(cfg, o, child, text, alloc, !inline && dirs.is_some());
            if attrs.cfg_version_gated {
                tree.notes.push(WalkNote::UnstableCfgVersion { at: Loc { file, offset: child.range.start } });
            }
            if !attrs.cfg_ok {
                // An inactive declaration still owns its target, even if
                // the path attribute follows the false cfg.
                if !inline {
                    if let (Some(dirs), Some(parent)) = (dirs.as_deref_mut(), tree.modules.get(at)) {
                        // A refused path expression names no file.
                        if attrs.resolve_path(edition, bump).is_err() {
                            continue;
                        }
                        if let Some(path) = attrs.path {
                            if let Some(target) = module_path_target(&parent.path_dir, path, alloc) {
                                dirs.claim_target(at, &target);
                            }
                        } else if let Some(name) = child.name.map(|r| unraw(child.text(text, r))) {
                            let candidates = module_candidates(&parent.dir, name, alloc);
                            dirs.claim_plain(at, &parent.dir, name, &candidates);
                        }
                    }
                }
                continue;
            }
            let Some(name) = child.name.map(|r| unraw(child.text(text, r))) else { continue };
            let loc = Loc { file, offset: child.range.start };
            if let Err(refusal) = attrs.resolve_path(edition, bump) {
                tree.notes.push(WalkNote::PathValueRefused { at: loc, refusal });
                continue;
            }
            if depth >= crate::MAX_MODULE_DEPTH || tree.modules.len() >= MOST_MODULES {
                tree.notes.push(WalkNote::TooManyModules { at: loc });
                break;
            }
            let ckey = key_of(krate, key, "mod", name, 0);
            // Reborrow for this child only. Inserting a module can move its parent.
            let Some(parent) = tree.modules.get(at) else {
                tree.notes.push(WalkNote::TooManyModules { at: loc });
                break;
            };
            let (dir, path_dir) = (&parent.dir, &parent.path_dir);
            let explicit = if let Some(path) = attrs.path {
                if dirs.is_some() {
                    let Some(target) = module_path_target(path_dir, path, alloc) else {
                        tree.notes.push(WalkNote::PathFileNotFound {
                            at: loc, path: GuardedString::from_str_in(path, alloc),
                        });
                        continue;
                    };
                    Some(target)
                } else {
                    Some(joined(path_dir, &[path], alloc))
                }
            } else {
                None
            };
            let mut cpath = GuardedString::with_capacity_in(parent.path.len() + 2 + name.len(), alloc);
            cpath.push_str(parent.path.as_str());
            cpath.push_str("::");
            cpath.push_str(name);
            if inline {
                // An inline module's `#[path]` names its directory against the directory a
                // `#[path]` of this module resolves against (`path_dir`: a non-mod-rs file's own
                // folder, without the file's module name); without one, the directory is the
                // module's own (`dir`) plus its name.
                let d = match explicit {
                    Some(target) => target,
                    None => joined(dir, &[name], alloc),
                };
                tree.modules.push(Module {
                    key: ckey,
                    parent: Some(at),
                    name: Some(name),
                    file,
                    item: Some(idx),
                    dir: d.clone(),
                    path_dir: d,
                    no_implicit_prelude: attrs.no_implicit_prelude,
                    macro_use: attrs.macro_use,
                    path: cpath,
                });
                continue;
            }
            let (target, cdir, cpdir) = if let Some(target) = explicit {
                if let Some(dirs) = dirs.as_deref_mut() {
                    dirs.claim_target(at, &target);
                }
                let mut parent = target.clone();
                pop_dir(&mut parent);
                (target, parent.clone(), parent)
            } else {
                let candidates = module_candidates(dir, name, alloc);
                if let Some(dirs) = dirs.as_deref_mut() {
                    dirs.claim_plain(at, dir, name, &candidates);
                }
                let [a_bl, a_rs, b_bl, b_rs] = candidates;
                let sub = joined(dir, &[name], alloc);
                let has_a_bl = files.find(&a_bl).is_some();
                let has_a_rs = files.find(&a_rs).is_some();
                let has_b_bl = files.find(&b_bl).is_some();
                let has_b_rs = files.find(&b_rs).is_some();
                match (has_a_bl, has_a_rs, has_b_bl, has_b_rs) {
                    // Explicit ambiguity errors when both `.bl` and `.rs` exist for the same module,
                    // or when a `.bl` file conflicts with a directory `mod.{bl,rs}` file.
                    (true, true, _, _) => {
                        tree.notes.push(WalkNote::AmbiguousFiles { at: loc, name, first: a_bl, second: a_rs });
                        continue;
                    }
                    (_, _, true, true) => {
                        tree.notes.push(WalkNote::AmbiguousFiles { at: loc, name, first: b_bl, second: b_rs });
                        continue;
                    }
                    (true, false, true, false) => {
                        tree.notes.push(WalkNote::AmbiguousFiles { at: loc, name, first: a_bl, second: b_bl });
                        continue;
                    }
                    (true, false, false, true) => {
                        tree.notes.push(WalkNote::AmbiguousFiles { at: loc, name, first: a_bl, second: b_rs });
                        continue;
                    }
                    (false, true, true, false) => {
                        tree.notes.push(WalkNote::AmbiguousFiles { at: loc, name, first: a_rs, second: b_bl });
                        continue;
                    }
                    // Pure Rust `x.rs` + `x/mod.rs`: preserve existing `WalkNote::BothFiles` behavior.
                    (false, true, false, true) => {
                        tree.notes.push(WalkNote::BothFiles { at: loc });
                        tree.missing.push(a_bl);
                        tree.missing.push(b_bl);
                        (a_rs, sub, dir.clone())
                    }
                    (true, false, false, false) => {
                        tree.missing.push(a_rs);
                        tree.missing.push(b_bl);
                        tree.missing.push(b_rs);
                        (a_bl, sub, dir.clone())
                    }
                    (false, true, false, false) => {
                        tree.missing.push(a_bl);
                        tree.missing.push(b_bl);
                        tree.missing.push(b_rs);
                        (a_rs, sub, dir.clone())
                    }
                    (false, false, true, false) => {
                        tree.missing.push(a_bl);
                        tree.missing.push(a_rs);
                        tree.missing.push(b_rs);
                        (b_bl, sub.clone(), sub)
                    }
                    (false, false, false, true) => {
                        tree.missing.push(a_bl);
                        tree.missing.push(a_rs);
                        tree.missing.push(b_bl);
                        (b_rs, sub.clone(), sub)
                    }
                    (false, false, false, false) => {
                        tree.notes.push(WalkNote::NeitherFile { at: loc, name, rs: a_rs.clone(), mod_rs: b_rs.clone() });
                        tree.missing.push(a_bl);
                        tree.missing.push(a_rs);
                        tree.missing.push(b_bl);
                        tree.missing.push(b_rs);
                        continue;
                    }
                }
            };
            let Some(cfile) = files.find(&target) else {
                tree.missing.push(target.clone());
                tree.notes.push(WalkNote::PathFileNotFound { at: loc, path: target });
                continue;
            };
            // Repeating the same file and lookup directories on this branch
            // would enqueue the same children forever. Siblings may share files.
            let mut ancestor = Some(at);
            while let Some(index) = ancestor {
                let Some(prior) = tree.modules.get(index) else {
                    tree.notes.push(WalkNote::TooManyModules { at: loc });
                    continue 'children;
                };
                if prior.item.is_none() && prior.file == cfile
                    && prior.dir.as_str() == cdir.as_str() && prior.path_dir.as_str() == cpdir.as_str()
                {
                    tree.notes.push(WalkNote::TooManyModules { at: loc });
                    continue 'children;
                }
                ancestor = prior.parent;
            }
            let fattrs = file_attrs(cfg, files.outline(cfile), files.text(cfile), alloc);
            if fattrs.cfg_version_gated {
                tree.notes.push(WalkNote::UnstableCfgVersion { at: Loc { file: cfile, offset: 0 } });
            }
            if !fattrs.cfg_ok {
                continue;
            }
            tree.modules.push(Module {
                key: ckey,
                parent: Some(at),
                name: Some(name),
                file: cfile,
                item: None,
                dir: cdir,
                path_dir: cpdir,
                no_implicit_prelude: attrs.no_implicit_prelude || fattrs.no_implicit_prelude,
                macro_use: attrs.macro_use || fattrs.macro_use,
                path: cpath,
            });
        }
        if let Some(dirs) = dirs.as_deref_mut() {
            dirs.append(&mut tree, at, depth, files, cfg, krate);
        }
        at += 1;
    }
    for (i, m) in tree.modules.iter().enumerate() {
        tree.by_key.insert(m.key, i);
    }
    tree
}

// ---------------------------------------------------------------------------------------------
// Lowering one fragment.

/// A macro's definition as written.
#[derive(Clone, Copy, Debug)]
pub enum MacroBody<'t> {
    Rules(&'t str),
    Macro2 { params: Option<&'t str>, body: &'t str },
    BuiltinFn(&'t str),
    /// A builtin derive (`#[rustc_builtin_macro(Default, attributes(default))] macro Default`):
    /// run by blaze-expand's builtin derives. `helpers` as [`ProcAttr::helpers`], the library's
    /// own text, kept in the records (names-attr-4).
    BuiltinDerive { helpers: &'t str },
    /// A builtin attribute (`#[rustc_builtin_macro] macro test`): not run here. A derive is
    /// [`MacroBody::BuiltinDerive`].
    BuiltinOther(CallShape),
    /// A proc macro a proc-macro crate exports: run by the crate's module, never here.
    /// `helpers` as [`ProcAttr::helpers`].
    Proc { kind: ProcKind, helpers: &'t str },
}

impl MacroBody<'_> {
    /// Whether a deferred function-like invocation can select this definition.
    pub fn accepts_fn_like(self, edition: Edition, alloc: Alloc<'_>) -> bool {
        match self {
            Self::Rules(body) | Self::Macro2 { params: None, body } => {
                rules_shapes(body, edition, alloc).accepts(CallShape::FnLike)
            }
            Self::Macro2 { params: Some(_), .. } | Self::BuiltinFn(_)
            | Self::Proc { kind: ProcKind::FnLike, .. } => true,
            Self::BuiltinOther(shape) => shape == CallShape::FnLike,
            Self::BuiltinDerive { .. } | Self::Proc { kind: ProcKind::Attr | ProcKind::Derive, .. } => false,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct MacroSrc<'t> {
    pub name: &'t str,
    pub body: MacroBody<'t>,
    pub module: ItemKey,
    pub export: bool,
    pub local_inner: bool,
    /// When an expansion of ANOTHER crate wrote this macro definition and every `$crate` in its
    /// body names that crate (`token-mark-3`), that crate's key; `None` when every `$crate` names
    /// the crate defining this macro (or the body has none).
    pub dollar_crate: Option<CrateItemKey>,
}

#[derive(Clone, Copy, Debug)]
pub struct CallSrc<'t> {
    pub module: ItemKey,
    /// The trait or impl whose body the call stands in (an associated-item position): its
    /// expansion's items are that owner's members ([`Fragment::members_of`]); `None` in a module.
    pub owner: Option<ItemKey>,
    pub name: &'t str,
    pub input: &'t str,
    pub kind: CallShape,
    pub loc: Loc,
    /// The absolute path of the call's `Loc` file ([`Fragment::written`]). Where an
    /// `include!` call reads from (core `macros/mod.rs`: "relative to the current file").
    pub written: &'t str,
    pub depth: u32,
    /// An attribute call no attribute in the text names ([`IMPLICIT_MAIN`], D104): it stands
    /// outermost, and its item is the whole input (blaze-expand `ItemAttrs::implicit_call`).
    pub implicit: bool,
    /// Where the call stands in its text: what a finding in its expansion maps back through
    /// (crate::expansion_origins). `None` for a check call, which is never expanded.
    pub place: Option<crate::expansion_origins::CallInText>,
    /// Where the input's tokens come from: a file's text, or (a call written in an
    /// expansion) a range of that expansion's sealed tokens, each keeping its context
    /// (crate::nested_input). `input` is then read only for its place and length.
    pub tokens: crate::nested_input::CallTokens<'t>,
    /// A keep call's ([`CallRole::Keep`], attr-order-1): how many of its item's after-derive
    /// names ([`Attrs::others`]) the calls before it answer; its expansion's
    /// [`Fragment::kept`]. 0 for every other call.
    pub answered: u32,
    /// A derive call's: the name of the item it is written on (unraw), the self type of the
    /// impls a derive writes. What its refusal leaves a named gap at (D193 point 5:
    /// [`crate::items_record::each_refused_impl_row`], and the names record's failed row says
    /// it). `None` for every other call.
    pub on: Option<&'t str>,
}

/// Legacy implicit entry macro (D104). Native Blaze entries bypass this call.
pub const IMPLICIT_MAIN: &str = "::std::main";

/// The proc-macro harness call's path (D175, [`CallRole::ProcMacroHarness`]): a word no path
/// lookup reads (the cells answer the role, never the path), shown in notes.
const HARNESS_PATH: &str = "proc_macro_harness";
/// The kind tag of the harness call's key ([`key_of`]): no item kind's.
const HARNESS_TAG: &str = "proc-macro harness";
/// The name the harness's static is declared with (rustc's `sym::_DECLS`), never bound.
pub const PROC_MACRO_DECLS: &str = "_DECLS";
/// The C-ABI symbol exporting the proc-macro crate's `Client` slice base pointer for native
/// Tier-2 proc-macro executables (bound directly at link time, zero `dlopen`/`dlsym`).
pub const PROC_MACRO_DECLS_FN: &str = "__blaze_pm_decls";
/// The C-ABI symbol exporting the proc-macro crate's `Client` slice length for native Tier-2
/// proc-macro executables.
pub const PROC_MACRO_DECLS_LEN_FN: &str = "__blaze_pm_decls_len";
/// Both generated lists may name deprecated macros, even under a crate-wide deny.
const HARNESS_LINT: &str = concat!("#[", "allow(deprecated)", "]\n");
/// The list of clients exported by each copy of the harness.
const HARNESS_LIST: &str = ": &[::proc_macro::bridge::client::Client] = &[";
/// One entry's path up to its constructor.
const HARNESS_CLIENT: &str = "::proc_macro::bridge::client::Client::";

/// One `#[proc_macro]`, `#[proc_macro_attribute]`, or `#[proc_macro_derive(..)]` function
/// declared in a proc-macro crate's root module (either directly in `lib.rs` or via a
/// root-level macro expansion such as `derive_more-impl`'s `create_derive!`). Used to build
/// both the crate's `_DECLS` harness static and the native proc-macro export manifest
/// in identical order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProcHarnessEntry<'a> {
    pub kind: ProcKind,
    pub macro_name: &'a str,
    pub helpers: &'a str,
    pub fn_name: &'a str,
}

/// The key of the synthetic harness call whose expansion defines crate `krate`'s `_DECLS` static.
pub fn proc_macro_harness_call(krate: CrateItemKey) -> ItemKey {
    key_of(krate, root_key(krate), HARNESS_TAG, HARNESS_PATH, 0)
}

fn push_harness_entries(text: &mut GuardedString<'_>, entries: &[ProcHarnessEntry<'_>]) {
    for entry in entries {
        text.push_str(HARNESS_CLIENT);
        text.push_str(match entry.kind {
            ProcKind::Derive | ProcKind::FnLike => "expand1(crate::",
            ProcKind::Attr => "expand2(crate::",
        });
        text.push_str(entry.fn_name);
        text.push_str("), ");
    }
}

/// Formats the `#[rustc_proc_macro_decls] pub static _DECLS` static and (on non-wasm targets)
/// the link-time C-ABI accessors `__blaze_pm_decls` and `__blaze_pm_decls_len` for `entries`
/// in order.
pub fn proc_macro_harness_text<'a>(entries: &[ProcHarnessEntry<'a>], bump: Bump<'a>) -> &'a str {
    let mut text = GuardedString::new_in(bump.alloc());
    text.push_str("#[rustc_proc_macro_decls]\n#[used]\n");
    text.push_str(HARNESS_LINT);
    text.push_str("pub static _DECLS");
    text.push_str(HARNESS_LIST);
    push_harness_entries(&mut text, entries);
    text.push_str("];\n");
    text.push_str(
        "#[cfg(not(any(target_arch = \"wasm32\", target_arch = \"wasm64\")))]\n\
         #[unsafe(export_name = \"__blaze_pm_decls\")]\n",
    );
    text.push_str(HARNESS_LINT);
    text.push_str("pub extern \"C\" fn __blaze_pm_decls() -> *const ::proc_macro::bridge::client::Client {\n    static DECLS");
    text.push_str(HARNESS_LIST);
    push_harness_entries(&mut text, entries);
    text.push_str(
        "];\n\
         \x20   DECLS.as_ptr()\n\
         }\n\
         #[cfg(not(any(target_arch = \"wasm32\", target_arch = \"wasm64\")))]\n\
         #[unsafe(export_name = \"__blaze_pm_decls_len\")]\n\
         pub extern \"C\" fn __blaze_pm_decls_len() -> usize {\n\
         \x20   ",
    );
    let _ = core::fmt::Write::write_fmt(&mut text, format_args!("{}usize\n}}\n", entries.len()));
    bump.alloc_str(text.as_str())
}

/// The key of crate `krate`'s `_DECLS` static (D175): the static's key in the harness call's
/// expansion, the call being the root's one entry of its tag. A function of the crate's key
/// alone (rule 71): what a code-record program names it by (blaze-ladder front2
/// `proc_macro_decls`). Only a proc-macro crate (`Implicit::proc_macro`) has the item.
pub fn proc_macro_decls_key(krate: CrateItemKey) -> ItemKey {
    let call = proc_macro_harness_call(krate);
    key_of(krate, call, kind_tag(ItemKind::Static), PROC_MACRO_DECLS, 0)
}

/// The key of crate `krate`'s native link-time `__blaze_pm_decls` accessor fn (non-wasm targets).
pub fn proc_macro_decls_fn_key(krate: CrateItemKey) -> ItemKey {
    let call = proc_macro_harness_call(krate);
    key_of(krate, call, kind_tag(ItemKind::Function), PROC_MACRO_DECLS_FN, 0)
}

/// The key of crate `krate`'s native link-time `__blaze_pm_decls_len` accessor fn (non-wasm targets).
pub fn proc_macro_decls_len_fn_key(krate: CrateItemKey) -> ItemKey {
    let call = proc_macro_harness_call(krate);
    key_of(krate, call, kind_tag(ItemKind::Function), PROC_MACRO_DECLS_LEN_FN, 0)
}

/// The symbol of a hosted program's start (bstd's `guest::start`, run.md "The hosted world").
const HOSTED_START: &str = "bstd_hosted_start";

/// Whether the root file's text exports the program's entry itself (D104): a free fn, at the
/// file's top or in inline modules, its `cfg` true, exported as `bstd_hosted_start` or `main`
/// by `#[no_mangle]`, `#[unsafe(no_mangle)]` or `#[export_name = ".."]`. Such a file writes its
/// own start, and its `fn main` is nobody's input. A loop over the outline, no recursion.
fn exports_entry(cfg: &Cfg<'_, '_>, outline: &Outline<'_>, text: &str, alloc: Alloc<'_>) -> bool {
    outline.items().iter().any(|item| {
        if !matches!(item.detail, ItemDetail::Fn { .. }) {
            return false;
        }
        let mut up = item.parent;
        while let Some(p) = up {
            let parent = outline.item(p);
            if !matches!(parent.detail, ItemDetail::Mod { inline: true, .. }) {
                return false;
            }
            up = parent.parent;
        }
        let own_name = || item.name.map(|r| unraw(item.text(text, r)));
        let exported = outline.attrs(item).iter().filter(|a| a.kind != AttrKind::Doc).find_map(|a| {
            let content = strip_attr(item.text(text, a.range));
            match head(content) {
                "no_mangle" => own_name(),
                "unsafe" if args(content).trim() == "no_mangle" => own_name(),
                "export_name" => attr_string(content).0,
                _ => None,
            }
        });
        matches!(exported, Some(HOSTED_START | "main")) && item_attrs(cfg, outline, item, text, alloc).cfg_ok
    })
}

#[derive(Clone, Copy, Debug)]
pub struct ImplSrc<'t> {
    pub module: ItemKey,
    pub key: ItemKey,
    pub header: &'t str,
    pub loc: Loc,
    /// The marks of the text `header` is a slice of ([`Fragment::marks`], token-mark-2): the
    /// items record reads each header path's root by them (R2).
    pub marks: Option<crate::crate_roots::TextMarks<'t>>,
}

/// A `fn`, `const` or `static` (an item or a member) whose text may write an `impl` in a
/// block: its outline flag says its body holds items and its text holds the word. The driver
/// scans it ([`blaze_zir::nested::scan`]) and makes its blocks' modules
/// ([`crate::blocks`]).
#[derive(Clone, Copy, Debug)]
pub struct BodySrc<'t> {
    pub key: ItemKey,
    /// The module its names are read in.
    pub module: ItemKey,
    /// Its whole text.
    pub text: &'t str,
    pub loc: Loc,
    /// The file its text is written in ([`CallSrc::written`]): what its block modules' calls read from.
    pub written: &'t str,
    /// The folder of the file an `include!` read this body from (`None` for a body written in a
    /// module's own file or inside a module made from an included file): where a `#[path]` or
    /// inline `mod` inside the body's blocks resolves from, matching `Made::dir`.
    pub included_dir: Option<&'t str>,
    /// How many expansions (and bodies) deep its text is.
    pub depth: u32,
    /// Where it is written: the fragment (its owner's key: the module's own text, or a call's
    /// expansion) and the last ordered entry's place before it there (`0`: none). A block's
    /// module reads the textual scope from this place on outward (Reference
    /// `macro.decl.scope.textual`: a `macro_rules!` is in scope "after the definition .. up
    /// until its surrounding scope, typically a module, is closed": a body's block is inside it).
    pub place: (ItemKey, u32),
    /// The marks of the text `text` is a slice of ([`Fragment::marks`]): `None` for a body
    /// written in a file. A block's module text is rewritten from `text`; its rows are moved
    /// with each slice it copies (crate_roots `remapped`), so a local item's `crate` written for
    /// another crate's `$crate` keeps the mark that names that crate.
    pub marks: Option<crate::crate_roots::TextMarks<'t>>,
    /// The tokens that place the text `text` is a slice of ([`Fragment::tokens`]): `None` for
    /// a body written in a file. A block's module text moves them with each slice it copies
    /// ([`crate::nested_input::ExpansionTokens::moved`]), so a call in a block of a body a
    /// macro wrote takes its input as the expansion's tokens (a `$crate` in it keeps its crate).
    pub tokens: Option<crate::nested_input::ExpansionTokens<'t>>,
}

impl<'t> BodySrc<'t> {
    /// The expression-bearing text and whether it may write an item or macro block.
    ///
    /// For `Impl`, `header` is the impl header without its `{ ... }` assoc-item body; for
    /// `Trait`, `blaze_zir::nested::trait_head(text)` strips its `{ ... }` assoc-item
    /// body; for every other item form (`Fn`, `Const`, `Static`, `TypeAlias`, `TraitAlias`,
    /// `Struct`, `Enum`, `Union`, and associated members), the whole item text is scanned.
    fn of(
        detail: ItemDetail,
        sig: &'t str,
        impl_header: Option<&'t str>,
        text: &'t str,
    ) -> Option<(&'t str, bool)> {
        Some(match detail {
            ItemDetail::Fn { body_holds_items }
            | ItemDetail::Const { body_holds_items }
            | ItemDetail::Static { body_holds_items } => (
                text,
                (body_holds_items && blaze_zir::nested::may_write_block(text))
                    || blaze_zir::nested::has_writing_block(sig),
            ),
            ItemDetail::TypeAlias | ItemDetail::TraitAlias => {
                (text, blaze_zir::nested::has_writing_block(text))
            }
            ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union => {
                (text, blaze_zir::nested::adt_has_writing_block(text))
            }
            ItemDetail::Trait => {
                let head = blaze_zir::nested::trait_head(text);
                (head, blaze_zir::nested::has_writing_block(head))
            }
            ItemDetail::Impl => {
                let header = impl_header?;
                (header, blaze_zir::nested::has_writing_block(header))
            }
            ItemDetail::Mod { .. } | ItemDetail::Use { .. } | ItemDetail::ExternCrate { .. }
            | ItemDetail::ExternBlock { .. } | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef
            | ItemDetail::MacroCall { .. } | ItemDetail::Variant { .. } | ItemDetail::Field { .. }
            | ItemDetail::Error | ItemDetail::Unhandled { .. } => return None,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub struct LangSrc<'t> {
    pub name: &'t str,
    pub key: ItemKey,
    pub loc: Loc,
}

/// A `mod` item written by a macro, or inside a module one wrote.
#[derive(Clone, Copy, Debug)]
pub struct ModMade<'t> {
    pub origin: ModuleOrigin,
    pub key: ItemKey,
    pub name: &'t str,
    /// The item in the outline it was lowered from.
    pub item: ItemIndex,
    pub inline: bool,
    pub path_attr: Option<&'t str>,
    pub no_implicit_prelude: bool,
    pub loc: Loc,
}

/// An item's whole text and the module its names are read in.
#[derive(Clone, Copy, Debug)]
pub struct ItemText<'t> {
    pub key: ItemKey,
    pub module: ItemKey,
    /// Its entry in the fragment's outline: its kind and attributes are read there.
    pub item: ItemIndex,
    pub name: Option<&'t str>,
    pub impl_header: Option<&'t str>,
    pub text: &'t str,
}

/// A member of a trait or an impl: an associated fn, const or type (or a macro call).
#[derive(Clone, Copy, Debug)]
pub struct Member<'t> {
    pub key: ItemKey,
    pub name: Option<&'t str>,
    /// Its entry in the outline of the text its owner is in.
    pub item: ItemIndex,
    pub detail: ItemDetail,
    /// Its whole text, attributes included.
    pub text: &'t str,
    /// The call whose expansion it is in (its outline is that expansion's:
    /// `CrateNames::expansions`); `None` when written in its owner's body.
    pub written_by: Option<ItemKey>,
}

/// A `#[prelude_import] use path::*;`.
#[derive(Clone, Debug)]
pub struct PreludeImport<'t, 'a> {
    pub abs: bool,
    pub segments: GuardedVec<'a, &'t str>,
    pub loc: Loc,
}

/// What the lowering of an item could not read, one kind per reason.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LowerNoteKind<'t> {
    /// An attribute that is neither built in nor a tool's: an attribute macro.
    AttrMacroNotLowered { attr: &'t str },
    DerivePathNotRead,
    UseWithoutTree,
    UseTreeNotRead,
    /// A user glob in a Blaze package. The note carries the use tree and source offset.
    WildcardImport { file: &'t str, edition: edition::BlazeEdition },
    PreludeImportNotOneGlob,
    MacroRulesWithoutBody,
    MacroWithoutBody,
    MacroCallWithoutPathOrInput,
    MacroCallPathNotRead,
    ItemNotRead,
    /// An item of a syntax kind the outline does not take apart.
    UnhandledItem { syntax: u16 },
    /// A `#[lang = ..]` or `#[path = ..]` whose macro-call value does not read to a string
    /// (`include_str!`, `env!`, a macro only resolution can tell): no lang row, no path.
    AttrValueRefused(AttrValueRefusal<'t>),
    /// A generated macro definition mixes `$crate` tokens from two different crates (token-mark-3).
    MixedDollarCrate,
    /// `#[cfg(version(..))]` used without `#![feature(cfg_version)]` at the crate root (E0658).
    UnstableCfgVersion,
}

impl fmt::Display for LowerNoteKind<'_> {
    /// The kind of note, as a failure's kind is printed.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LowerNoteKind::AttrMacroNotLowered { attr } => write!(f, "attribute macro not lowered: #[{attr}]"),
            LowerNoteKind::DerivePathNotRead => f.write_str("derive path not read"),
            LowerNoteKind::UseWithoutTree => f.write_str("use without a tree"),
            LowerNoteKind::UseTreeNotRead => f.write_str("use tree not read"),
            LowerNoteKind::WildcardImport { file, edition } => {
                write!(f, "{} forbids wildcard imports in {file}. Import each name explicitly", edition.manifest())
            }
            LowerNoteKind::PreludeImportNotOneGlob => f.write_str("#[prelude_import] that is not one glob"),
            LowerNoteKind::MacroRulesWithoutBody => f.write_str("macro_rules! without a body"),
            LowerNoteKind::MacroWithoutBody => f.write_str("macro without a body"),
            LowerNoteKind::MacroCallWithoutPathOrInput => f.write_str("macro call without a path or an input"),
            LowerNoteKind::MacroCallPathNotRead => f.write_str("macro call path not read"),
            LowerNoteKind::ItemNotRead => f.write_str("an item the outline could not read"),
            LowerNoteKind::UnhandledItem { syntax } => write!(f, "unhandled item form: {:?}", syntax_kind(*syntax)),
            LowerNoteKind::AttrValueRefused(refusal) => write!(f, "{refusal}"),
            LowerNoteKind::MixedDollarCrate => f.write_str("macro definition mixes `$crate` from different crates"),
            LowerNoteKind::UnstableCfgVersion => f.write_str("`cfg(version(..))` requires `#![feature(cfg_version)]`"),
        }
    }
}

/// One thing the lowering could not read.
#[derive(Clone, Copy, Debug)]
pub struct LowerNote<'t> {
    pub kind: LowerNoteKind<'t>,
    /// What it is about as written: the item's name, the path or tree, the item's first line
    /// (empty where there is none).
    pub what: &'t str,
    /// The item's place (its call's, in an expansion).
    pub at: Loc,
    pub in_expansion: bool,
}

/// One `#[macro_use] extern crate` lowered from a fragment: the dependency name written and an
/// optional selective allowlist (`None` = bare `#[macro_use]`, `Some(names)` = `#[macro_use(..)]`).
#[derive(Debug)]
pub struct MacroUseImport<'t, 'a> {
    pub name: &'t str,
    pub only: Option<GuardedVec<'a, &'t str>>,
}

/// One fragment lowered: a module's own text, or one call's expansion.
#[derive(Debug)]
pub struct Lowered<'t, 'a, 's> {
    pub decls: Guarded<'a, DeclsBuilder<'a, &'t str>>,
    /// A false file-level cfg excludes implicit children even when the root still exists.
    pub(crate) cfg_disabled: bool,
    /// Written modules omitted from `decls.mods` still block implicit directory children.
    pub(crate) reserved_mod_names: GuardedVec<'s, &'t str>,
    pub macros: GuardedVec<'s, (ItemKey, MacroSrc<'t>)>,
    pub calls: GuardedVec<'s, (ItemKey, CallSrc<'t>)>,
    pub enums: GuardedVec<'s, (ItemKey, GuardedVec<'a, Variant<&'t str>>)>,
    pub impls: GuardedVec<'s, ImplSrc<'t>>,
    pub langs: GuardedVec<'s, LangSrc<'t>>,
    /// Where each of `decls.uses` is written, by index.
    pub use_locs: GuardedVec<'a, Loc>,
    pub prelude: Option<PreludeImport<'t, 'a>>,
    /// The crates of `#[macro_use] extern crate x;` items, by the name written and optional allowlist.
    pub macro_use: GuardedVec<'a, MacroUseImport<'t, 'a>>,
    /// Each item's text (an impl's too).
    pub texts: GuardedVec<'s, ItemText<'t>>,
    /// The items and members whose body may write an impl in a block ([`BodySrc`]).
    pub bodies: GuardedVec<'s, BodySrc<'t>>,
    /// The `mod` items of a module a macro wrote (or of one inside it): modules the walk did
    /// not see, for the driver to make.
    pub mods_made: GuardedVec<'s, ModMade<'t>>,
    /// Each trait's and impl's members on under the cfg, in declaration order, by its key.
    pub members: GuardedVec<'s, (ItemKey, GuardedVec<'a, Member<'t>>)>,
    /// The tuple and unit structs: each is its own constructor's key.
    pub ctors: GuardedVec<'s, ItemKey>,
    pub notes: GuardedVec<'s, LowerNote<'t>>,
    /// The `link_name`/`export_name` values written as macro calls, each at its item's place.
    pub values: GuardedVec<'s, crate::attr_values::ValueSite<'t>>,
    /// Root-level `#[proc_macro*]` functions lowered in this fragment (when `LowerCx::harness` is true).
    pub proc_harness: GuardedVec<'s, ProcHarnessEntry<'t>>,
}

impl Lowered<'_, '_, '_> {
    /// The declarations' entries.
    pub fn entries(&self) -> usize {
        let d = &self.decls.0;
        d.items.len() + d.mods.len() + d.uses.len() + d.extern_crates.len() + d.macro_rules.len() + d.calls.len()
    }
}

/// What every fragment of a crate is lowered under.
pub struct LowerCx<'c, 'p, W: ?Sized> {
    pub krate: CrateItemKey,
    /// The crate's tools ([`crate_tools`]: `TOOLS` and the root's `register_tool`s): an
    /// attribute whose path starts with one never takes its item (names-attr-3).
    pub tools: &'c [&'c str],
    /// The crate's edition: a `macro_rules!` body's arms are lexed in it ([`rules_shapes`]).
    pub edition: Edition,
    pub cfg: &'c Cfg<'c, 'c>,
    /// The modules the walk found.
    pub walked: &'c W,
    /// Where its procedural macros are declared from.
    pub procs: ProcDecls<'p>,
    /// The root fragment of a crate with `Implicit::entry` set. Only legacy entries use
    /// [`IMPLICIT_MAIN`], subject to written attributes and [`exports_entry`].
    pub entry: bool,
    /// D175: this is the root module's own fragment of a proc-macro crate
    /// (`Implicit::proc_macro`): it ends with the crate's harness call
    /// ([`Lower::proc_macro_harness`]), whose expansion is the `_DECLS` static. False for every
    /// other module, every expansion and every other crate.
    pub harness: bool,
    /// How a derived item's derives and the names after them are sent: [`AttrOrder::Written`]
    /// for every real source (resolve.rs `SourceTexts::attr_order`).
    pub order: AttrOrder,
}

/// How a derived item's attributes are sent to the cells (attr-order-1). The Reference,
/// "Attributes" and "Procedural macros" (rustc's `take_first_attr`): an item's outer attributes
/// are taken in written order, a `cfg_attr` replaced first by what it holds; a derive runs on
/// the item as it stands when the derive is reached; the first attribute macro after it takes
/// the item with every attribute written after it, a later `#[derive]` among them unexpanded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AttrOrder {
    /// That order, one stage a fragment (`Lower::after_derive_takers`): the derives before the
    /// next name, the names up to the next derive, the keep call, whose fragment goes on.
    Written,
    /// The planted bug, before attr-order-1 (the control of tests/attr_order.rs): every derive
    /// of the item sent at once with all its names, so a derive written after an attribute
    /// macro would run on the item as written; the cells refuse the macro
    /// `DeriveAfterAttrMacro`, which blaze-cli printed as "no `name` in `path`".
    DerivesAtOnce,
}

impl<W: ?Sized> Clone for LowerCx<'_, '_, W> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<W: ?Sized> Copy for LowerCx<'_, '_, W> {}

/// How a [`Fragment`] supplies the rendered tokens of a macro expansion to lowering: absent for a
/// source file, already materialized, or lazily cloned into the crate frame on first consumer
/// (nested call, attribute value call, or body that may write a block module) so expansions with
/// none keep zero token/place/word tables in the crate frame (rule 11).
#[derive(Clone, Copy)]
pub enum FragmentTokens<'c, 't> {
    None,
    Ready(crate::nested_input::ExpansionTokens<'t>),
    Lazy(&'c dyn Fn() -> crate::nested_input::ExpansionTokens<'t>),
    /// Like [`FragmentTokens::Lazy`], but leaves [`BodySrc::tokens`] as `None` because the caller
    /// (`resolve.rs::blocks_of`) runs `nested::scan` immediately and materializes tokens ONLY if
    /// `nested.writes()` is true, avoiding cloning `TokenStream` for bodies that merely contain
    /// `assert!()` / `panic!()` (rule 11).
    LazyDeferBody(&'c dyn Fn() -> crate::nested_input::ExpansionTokens<'t>),
    /// Like [`FragmentTokens::Lazy`], but the lazy producer may yield `None` (e.g. a block
    /// module whose body text was not placed by the enclosing expansion's tokens).
    LazyOpt(&'c dyn Fn() -> Option<crate::nested_input::ExpansionTokens<'t>>),
}

impl<'t> FragmentTokens<'_, 't> {
    pub fn from_option(tokens: Option<crate::nested_input::ExpansionTokens<'t>>) -> Self {
        match tokens {
            Some(tokens) => FragmentTokens::Ready(tokens),
            None => FragmentTokens::None,
        }
    }

    pub fn get(self) -> Option<crate::nested_input::ExpansionTokens<'t>> {
        match self {
            FragmentTokens::None => None,
            FragmentTokens::Ready(tokens) => Some(tokens),
            FragmentTokens::Lazy(make) | FragmentTokens::LazyDeferBody(make) => Some(make()),
            FragmentTokens::LazyOpt(make) => make(),
        }
    }

    pub fn get_for_body(self) -> Option<crate::nested_input::ExpansionTokens<'t>> {
        match self {
            FragmentTokens::None | FragmentTokens::LazyDeferBody(_) => None,
            FragmentTokens::Ready(tokens) => Some(tokens),
            FragmentTokens::Lazy(make) => Some(make()),
            FragmentTokens::LazyOpt(make) => make(),
        }
    }
}

/// One fragment's text and place.
#[derive(Clone, Copy)]
pub struct Fragment<'c, 't> {
    /// Sorted name offsets emitted by the block renderer in `text`, empty for ordinary source.
    pub synthetic_blocks: &'c [u32],
    /// The module its names are declared in.
    pub module: ItemKey,
    /// Its key: the module's, or the call's.
    pub owner: ItemKey,
    pub text: &'t str,
    pub outline: &'c Outline<'c>,
    /// The entries it is: the outline's own (`None`) or an inline module's.
    pub items: Option<ItemIndex>,
    pub at: Where,
    /// How many expansions deep it is.
    pub depth: u32,
    /// A module the walk did not see (a macro wrote it or its parent): its `mod` items are
    /// made, not looked up in the tree.
    pub made: bool,
    /// An expansion of a call in this trait's or impl's body: its entries are the owner's
    /// members ([`Lower::assoc`]), not a module's items.
    pub members_of: Option<ItemKey>,
    /// The file its text is written in: a file's own path; for an expansion, the file an
    /// `include!` read, else the calling call's [`CallSrc::written`]. Copied into every call
    /// and body it lowers.
    pub written: &'t str,
    /// A derived item's keep call's expansion (attr-bang-kind-2, attr-order-1): `Some(n)`, the
    /// first `n` after-derive names of its one item ([`Attrs::others`]) were answered by the
    /// fragments before it, every one inert, and the derives written before them ran there; the
    /// item's attribute walk goes on from the next name (`Lower::after_derive_takers`), none of
    /// what was sent is sent again. `None`: any other fragment.
    pub kept: Option<u32>,
    /// The marks of an expansion's text (token-mark-2, crate::crate_roots): a path's first
    /// segment's mark resolves its root. `None`: a file, or a text no column carries.
    pub marks: Option<crate::crate_roots::TextMarks<'t>>,
    /// The tokens `text` was rendered from (an expansion's; crate::nested_input): a call in it
    /// takes its input as a range of them.
    pub tokens: FragmentTokens<'c, 't>,
}

/// Lowers `fragment`'s items under `cx`.
pub fn lower<'p: 't, 't, 'a: 't, W: Walked + ?Sized>(cx: LowerCx<'_, 'p, W>, fragment: Fragment<'_, 't>, bump: Bump<'a>) -> Lowered<'t, 'a, 'a> {
    lower_in_out(cx, fragment, bump.alloc(), bump.alloc(), bump)
}

/// Lowers `fragment`'s items under `cx`, keeping ephemeral lowering scratch and the transient
/// outer output lists of [`Lowered`] in `scratch` (while long-lived `decls`, `use_locs`,
/// `prelude`, `macro_use`, and moved member/enum lists stay in `bump`) so dropping `Lowered` after
/// `Tables::add` leaves zero dead vectors in the crate frame (rule 11).
pub fn lower_in<'p: 't, 't, 's, 'a: 't, W: Walked + ?Sized>(cx: LowerCx<'_, 'p, W>, fragment: Fragment<'_, 't>, scratch: Alloc<'s>, bump: Bump<'a>) -> Lowered<'t, 'a, 's> {
    lower_in_out(cx, fragment, scratch, scratch, bump)
}

/// Like [`lower_in`], with distinct allocators for the returned transient [`Lowered`] vectors
/// (`out_alloc`) and per-call temporaries (`scratch`).
pub fn lower_in_out<'p: 't, 't, 'o, 's, 'a: 't, W: Walked + ?Sized>(cx: LowerCx<'_, 'p, W>, fragment: Fragment<'_, 't>, out_alloc: Alloc<'o>, scratch: Alloc<'s>, bump: Bump<'a>) -> Lowered<'t, 'a, 'o> {
    lower_with_copies(cx, fragment, None, out_alloc, scratch, bump)
}

/// A rewritten block retains file positions for the source slices copied into it.
pub(crate) fn lower_with_copies<'p: 't, 't, 'o, 's, 'a: 't, W: Walked + ?Sized>(
    cx: LowerCx<'_, 'p, W>,
    fragment: Fragment<'_, 't>,
    copies: Option<(u32, &[crate::crate_roots::Copied])>,
    out_alloc: Alloc<'o>,
    scratch: Alloc<'s>,
    bump: Bump<'a>,
) -> Lowered<'t, 'a, 'o> {
    let alloc = bump.alloc();
    let entry = cx.entry
        && fragment.items.is_none()
        && fragment.depth == 0
        && matches!(fragment.at, Where::File(_))
        && !exports_entry(cx.cfg, fragment.outline, fragment.text, scratch);
    let harness = cx.harness && fragment.items.is_none() && fragment.members_of.is_none();
    let mut tools = guard(Set::new(), scratch);
    with alloc = scratch {
        for &tool in cx.tools {
            tools.0.insert(tool);
        }
    }
    let mut low = Lower {
        entry,
        harness,
        krate: cx.krate,
        tools,
        edition: cx.edition,
        cfg: cx.cfg,
        walked: cx.walked,
        module: fragment.module,
        owner: fragment.owner,
        text: fragment.text,
        outline: fragment.outline,
        at: fragment.at,
        copies,
        written: fragment.written,
        depth: fragment.depth,
        made: fragment.made,
        synthetic_blocks: fragment.synthetic_blocks,
        kept: fragment.kept,
        order: cx.order,
        marks: fragment.marks,
        tokens: fragment.tokens,
        pos: 0,
        procs: cx.procs,
        alloc,
        scratch,
        bump,
        stack: GuardedVec::new_in(scratch),
        seen: guard(Map::new(), scratch),
        checked: guard(Set::new(), scratch),
        checks_sent: 0,
        out: Lowered {
            decls: guard(DeclsBuilder::new(), alloc),
            cfg_disabled: false,
            reserved_mod_names: GuardedVec::new_in(out_alloc),
            macros: GuardedVec::new_in(out_alloc),
            calls: GuardedVec::new_in(out_alloc),
            enums: GuardedVec::new_in(out_alloc),
            impls: GuardedVec::new_in(out_alloc),
            langs: GuardedVec::new_in(out_alloc),
            use_locs: GuardedVec::new_in(alloc),
            prelude: None,
            macro_use: GuardedVec::new_in(alloc),
            texts: GuardedVec::new_in(out_alloc),
            bodies: GuardedVec::new_in(out_alloc),
            mods_made: GuardedVec::new_in(out_alloc),
            members: GuardedVec::new_in(out_alloc),
            ctors: GuardedVec::new_in(out_alloc),
            notes: GuardedVec::new_in(out_alloc),
            values: GuardedVec::new_in(out_alloc),
            proc_harness: GuardedVec::new_in(out_alloc),
        },
    };
    // The entries left to lower, each a run of siblings (`at..end`): an extern block's items
    // are lowered in its place, before its next sibling.
    let outline = fragment.outline;
    if fragment.items.map_or(false, |idx| idx.at() >= outline.items().len()) {
        low.note(LowerNoteKind::ItemNotRead, 0, "module outside fragment outline");
        return low.out;
    }
    if let Some(owner) = fragment.members_of {
        low.assoc(None, owner);
        return low.out;
    }
    // A file's own items under a false `#![cfg]` are not there (the Reference,
    // cfg.attr.crate-level-attrs: "removing all of the following crate contents"). The walk
    // keeps no module file whose `#![cfg]` is false, so this is the crate root's: the crate
    // exists and is empty (a proc-macro crate's harness lists nothing).
    if fragment.items.is_none() && fragment.depth == 0 && matches!(fragment.at, Where::File(_)) {
        let fattrs = file_attrs(low.cfg, outline, low.text, scratch);
        if fattrs.cfg_version_gated {
            low.note(LowerNoteKind::UnstableCfgVersion, 0, "cfg(version(..))");
        }
        if !fattrs.cfg_ok {
            low.out.cfg_disabled = true;
            return low.out;
        }
    }
    // A macro crate's module list: the root's fragment declares each macro it names.
    if let ProcDecls::Module { here } = low.procs {
        for export in here {
            low.proc_macro(*export);
        }
    }
    with alloc = scratch {
        // Body readers reconstruct each generated key at index zero. Reserve just those
        // sibling slots before any identically named user module can claim one.
        if !fragment.synthetic_blocks.is_empty() {
            for (_, child) in outline.children(fragment.items) {
                if matches!(child.detail, ItemDetail::Mod { inline: true, .. })
                    && ModuleOrigin::of_item(child, fragment.synthetic_blocks).is_block()
                {
                    if let Some(name) = child.name {
                        low.seen.0.insert((fragment.owner, "mod", child.text(fragment.text, name)), 1);
                    }
                }
            }
        }
        let mut runs = guard(Vec::new(), scratch);
        runs.0.push(children_run(outline, fragment.items));
        while let Some(run) = runs.0.as_mut_slice().last_mut() {
            if run.0 >= run.1 {
                runs.0.pop();
                continue;
            }
            let at = run.0;
            let Some(item) = outline.items().get(at) else {
                low.note(LowerNoteKind::ItemNotRead, 0, "item outside fragment outline");
                break;
            };
            let Ok(index) = u32::try_from(at) else {
                low.note(LowerNoteKind::ItemNotRead, item.range.start, "item index outside u32");
                break;
            };
            if item.end.at() <= at || item.end.at() > run.1 {
                low.note(LowerNoteKind::ItemNotRead, item.range.start, "invalid item subtree");
                break;
            }
            run.0 = item.end.at();
            let idx = ItemIndex(index);
            let mods_before = low.out.decls.0.mods.len();
            if low.item(idx, item) {
                runs.0.push(children_run(outline, Some(idx)));
            }
            // A missing #[path] target, cfg or an attribute macro can suppress the row.
            // Keep just those names, so ordinary walked modules need no second list.
            if matches!(item.detail, ItemDetail::Mod { .. }) && low.out.decls.0.mods.len() == mods_before {
                if let Some(range) = item.name {
                    low.out.reserved_mod_names.push(unraw(item.text(fragment.text, range)));
                }
            }
        }
    }
    low.out
}

/// The entries directly in `parent` (in the file itself, for `None`), as `at..end`.
fn children_run(outline: &Outline<'_>, parent: Option<ItemIndex>) -> (usize, usize) {
    match parent {
        None => (0, outline.items().len()),
        Some(parent) => (parent.at() + 1, outline.item(parent).end.at()),
    }
}

struct Lower<'c, 'o, 's, 't, 'a, W: ?Sized> {
    /// [`LowerCx::entry`], and the file exports no entry of its own.
    entry: bool,
    /// [`LowerCx::harness`], and this fragment is the root module or a root-level expansion.
    harness: bool,
    krate: CrateItemKey,
    /// [`LowerCx::tools`].
    tools: Guarded<'s, Set<&'c str>>,
    edition: Edition,
    cfg: &'c Cfg<'c, 'c>,
    walked: &'c W,
    module: ItemKey,
    owner: ItemKey,
    text: &'t str,
    outline: &'c Outline<'c>,
    at: Where,
    /// Physical base and relative ranges in this fragment, sorted by destination.
    copies: Option<(u32, &'c [crate::crate_roots::Copied])>,
    /// [`Fragment::written`].
    written: &'t str,
    depth: u32,
    made: bool,
    synthetic_blocks: &'c [u32],
    /// [`Fragment::kept`].
    kept: Option<u32>,
    /// [`LowerCx::order`].
    order: AttrOrder,
    /// [`Fragment::marks`].
    marks: Option<crate::crate_roots::TextMarks<'t>>,
    /// [`Fragment::tokens`].
    tokens: FragmentTokens<'c, 't>,
    pos: u32,
    procs: ProcDecls<'t>,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
    bump: Bump<'a>,
    /// `cfg_attr`'s attributes not yet read, for [`Cfg::attr`].
    stack: GuardedVec<'s, &'t str>,
    /// How many entries of each owner, kind and name this fragment has keyed: [`Lower::key`].
    seen: Guarded<'s, Map<(ItemKey, &'t str, &'t str), u32>>,
    /// The attribute checks sent, by path and textual span: [`Lower::attr_checks`].
    checked: Guarded<'s, Set<(&'t str, usize)>>,
    /// How many of `out.decls.calls` are attribute checks.
    checks_sent: usize,
    out: Lowered<'t, 'a, 'o>,
}

impl<'o, 's, 't, 'a: 't, W: Walked + ?Sized> Lower<'_, 'o, 's, 't, 'a, W> {
    /// The key of `owner`'s next entry of kind `tag` named `name`. Its index counts only the
    /// earlier entries of that owner, kind and name (two `impl`s, two `_` consts, one item
    /// under two `#[cfg]`s): an item added, removed or moved changes no other item's key, so
    /// no record that names one changes with it (rule 71: positions are never in a key).
    fn key(&mut self, owner: ItemKey, tag: &'t str, name: &'t str) -> ItemKey {
        with alloc = self.scratch {
            let n = self.seen.0.entry((owner, tag, name)).or_insert(0);
            let key = key_of(self.krate, owner, tag, name, *n);
            *n += 1;
            key
        }
    }

    fn copied_offset(&self, offset: u32, len: u32) -> Option<u32> {
        let (base, copies) = self.copies?;
        let end = copies.partition_point(|copy| copy.to <= offset);
        let copy = copies.get(end.checked_sub(1)?)?;
        let within = offset - copy.to;
        if len > copy.len.checked_sub(within)? {
            return None;
        }
        base.checked_add(copy.from)?.checked_add(within)
    }

    fn loc(&self, offset: u32) -> Loc {
        match self.at {
            Where::File(file) => Loc { file, offset },
            Where::Expansion(loc) => match self.copied_offset(offset, 1) {
                Some(offset) => Loc { file: loc.file, offset },
                // Generated wrappers and ordinary macro output stand at their invocation.
                None => loc,
            },
        }
    }

    fn body(&mut self, item: &Item, key: ItemKey, whole: &'t str, impl_header: Option<&'t str>) {
        let Some((text, writes)) = BodySrc::of(
            item.detail, item.text(self.text, item.signature), impl_header, whole,
        ) else { return };
        // A block containing only a use does not need a rendered module.
        if let Some(edition) = self.cfg.blaze_edition
            && edition.denies_glob_imports()
            && text.contains("use") && text.contains('*')
        {
            self.local_wildcards(text, edition, item.range.start);
        }
        if !writes {
            return;
        }
        let mut body = BodySrc {
            key,
            module: self.module,
            text,
            loc: self.loc(item.range.start),
            written: self.written,
            included_dir: None,
            depth: self.depth,
            place: (self.owner, self.pos),
            marks: self.marks,
            tokens: self.tokens.get_for_body(),
        };
        if self.copies.is_some() {
            // Keep the slice indexed by the writer's marks and tokens. Carry its
            // physical start separately, including for a trimmed impl header.
            let Some(start) = crate::expansion_origins::offset_in(self.text, body.text) else {
                self.note(LowerNoteKind::ItemNotRead, item.range.start, "local body outside fragment");
                return;
            };
            let Ok(len) = u32::try_from(body.text.len()) else {
                self.note(LowerNoteKind::ItemNotRead, start, "local body too large");
                return;
            };
            let Some(from) = self.copied_offset(start, len) else {
                self.note(LowerNoteKind::ItemNotRead, start, "local body crosses a block copy boundary");
                return;
            };
            body.loc.offset = from;
        }
        self.out.bodies.push(body);
    }

    fn local_wildcards(&mut self, whole: &'t str, edition: edition::BlazeEdition, item_start: u32) {
        use blaze_zir::nested::{NestedEnd, NestedKind, scan};

        let mut pending = GuardedVec::new_in(self.scratch);
        pending.push(whole);
        while let Some(text) = pending.pop() {
            let nested = with alloc = self.scratch { scan(text) };
            if nested.end != NestedEnd::Whole {
                let at = crate::expansion_origins::offset_in(self.text, text).unwrap_or(item_start);
                self.note(LowerNoteKind::ItemNotRead, at, "incomplete block scan while checking wildcard imports");
                self.failed_import(to_path_marked(false, &[], None, self.krate, self.alloc), at);
                return;
            }
            // Written blocks go through ItemDetail::Use with their copied file
            // offsets. Only inspect items that the renderer will omit.
            let written = crate::expanded_blocks::written(&nested, self.scratch);
            for local in nested.items.iter().filter(|local| {
                written.get(wide(local.block)) == Some(&false)
                    && matches!(local.kind, NestedKind::Use | NestedKind::Fn | NestedKind::Const | NestedKind::Static)
            }) {
                let Some(part) = local.range.get(text).filter(|s| s.contains('*') && s.contains("use")) else { continue };
                let mut gated = GuardedString::new_in(self.scratch);
                let mut parent = Some(local.block);
                while let Some(block) = parent.and_then(|b| nested.blocks.get(wide(b))) {
                    for range in [block.attrs, block.elem_attrs] {
                        crate::expanded_blocks::emit_cfg_attrs(text, range, &mut gated, &mut |_| {}, self.scratch);
                    }
                    parent = block.parent;
                }
                let prefix = gated.len();
                let source = if gated.is_empty() {
                    part
                } else {
                    gated.push_str(part);
                    gated.as_str()
                };
                let outline = blaze_zir::file_items::outline_item(source, self.edition, self.scratch);
                let Some(item) = outline.items().first() else { continue };
                let attrs = item_attrs(self.cfg, &outline, item, source, self.scratch);
                if !attrs.cfg_ok || attrs.prelude_import {
                    continue;
                }
                if local.kind != NestedKind::Use {
                    pending.push(part);
                    continue;
                }
                let ItemDetail::Use { tree: Some(tree) } = item.detail else { continue };
                let Some(at) = crate::expansion_origins::offset_in(self.text, part) else { continue };
                let range = item.in_file(tree).to_usize();
                let Some(tree_text) = range.start.checked_sub(prefix)
                    .and_then(|start| part.get(start..start.checked_add(range.len())?)) else {
                    self.note(LowerNoteKind::UseTreeNotRead, at, part);
                    continue;
                };
                if let Some(leaves) = use_leaves(tree_text, self.scratch) {
                    self.reject_wildcard(&leaves, edition, at, tree_text);
                } else {
                    self.note(LowerNoteKind::UseTreeNotRead, at, tree_text);
                }
            }
        }
    }

    /// Keep one failed import site per tree. A refused star is a literal path
    /// segment, never a glob edge or a binding. Cells fails at that segment
    /// even if nobody reads the name.
    fn reject_wildcard(&mut self, leaves: &[UseLeaf<'t, '_>], edition: edition::BlazeEdition, at: u32, tree: &'t str) {
        let Some(leaf) = leaves.iter().find(|leaf| matches!(leaf.form, UseForm::Glob)) else { return };
        self.note(LowerNoteKind::WildcardImport { file: self.written, edition }, at, tree);
        let mark = leaf.segments.first().and_then(|s| self.mark_of(s));
        self.failed_import(to_path_marked(leaf.abs, &leaf.segments, mark, self.krate, self.alloc), at);
    }

    fn failed_import(&mut self, mut path: Path<'a, &'t str>, at: u32) {
        let pos = self.next_pos();
        with alloc = self.alloc {
            path.segments.push("*");
            self.out.decls.0.uses.push(UseDecl {
                path,
                leaf: UseForm::Named { rename: Rename::Underscore, types_only: false },
                vis: WrittenVis::Private,
                pos,
            });
        }
        let loc = self.loc(at);
        self.out.use_locs.push(loc);
    }

    fn note(&mut self, kind: LowerNoteKind<'t>, offset: u32, what: &'t str) {
        let note = LowerNote { kind, what, at: self.loc(offset), in_expansion: matches!(self.at, Where::Expansion(_)) };
        self.out.notes.push(note);
    }

    fn next_pos(&mut self) -> u32 {
        self.pos += 1;
        self.pos
    }

    /// Sends a kept item's `checks` (its attributes [`cells_answer`] picks) to the cells as
    /// attribute calls with no input (names-G2-G3-2): each is answered there and never
    /// expanded (`Outcome::Inert`; `Ambiguous(BuiltinAttr)`, E0659, when a nearer scope binds an
    /// attribute macro of a built-in's name; a tool's path inert as read). One per path and
    /// textual span: a one-segment attribute reads its module's scope, the same along the whole
    /// fragment, and the textual scope, which grows only at a `macro_rules!`, a `mod` or a call;
    /// so a later check of the same path in the same span reads what the first read.
    fn attr_checks(&mut self, idx: ItemIndex, at: u32, checks: &[&'t str]) {
        for &path in checks {
            let d = &self.out.decls.0;
            let span = d.macro_rules.len() + d.mods.len() + d.calls.len() - self.checks_sent;
            let first = with alloc = self.scratch {
                self.checked.0.insert((path, span))
            };
            if !first {
                continue;
            }
            let Some(parsed) = parse_path_marked_in(path, self.krate, &|s| self.mark_of(s), self.scratch, self.alloc) else {
                self.note(LowerNoteKind::AttrMacroNotLowered { attr: path }, at, path);
                continue;
            };
            let call = self.key(self.owner, "attr check", path);
            let pos = self.next_pos();
            with alloc = self.alloc { self.out.decls.0.calls.push(MacroCallDecl { call, path: parsed, kind: CallShape::Attr, pos, item: Some(idx.0), role: CallRole::Call }); }
            // No input: a check is never `Called`, so never expanded; only its place is read
            // (an error's location, blaze-cli names.rs).
            let src = CallSrc { module: self.module, owner: None, name: path, input: "", kind: CallShape::Attr, loc: self.loc(at), written: self.written, depth: self.depth, implicit: false, place: None, tokens: crate::nested_input::CallTokens::Text, answered: 0, on: None };
            self.out.calls.push((call, src));
            self.checks_sent += 1;
        }
    }

    fn attrs(&mut self, item: &Item) -> Attrs<'t, 's> {
        let mut attrs = Attrs::new_in(self.scratch);
        let outline = self.outline;
        for attr in outline.attrs(item) {
            if attr.kind == AttrKind::Doc {
                continue;
            }
            self.cfg.attr(&mut attrs, strip_attr(item.text(self.text, attr.range)), &mut self.stack);
            if !attrs.cfg_ok {
                break;
            }
        }
        // The item's taker: the first attribute that takes it whose first segment is none of the
        // crate's tools (a tool the root registers included: the Reference, `attributes.tool`).
        // A tool's attribute is inert and the item is kept, never the input of a call the cells
        // then skip (names-attr-3: the item vanished).
        attrs.attr_macro = attrs.takers.iter().copied().find(|p| tool_segment(p).map_or(true, |t| !self.tools.0.contains(&t)));
        // Keep names and their derive counts in lockstep and in source order.
        let mut kept = 0;
        for read in 0..attrs.others.len() {
            if attrs.others.get(read).and_then(|&path| tool_segment(path)).map_or(false, |t| self.tools.0.contains(&t)) {
                continue;
            }
            if kept != read {
                attrs.others.swap(kept, read);
                attrs.derives_before.swap(kept, read);
            }
            kept += 1;
        }
        attrs.others.truncate(kept);
        attrs.derives_before.truncate(kept);
        // A value written as a macro call (`#[lang = stringify!(x)]`), read where the crate's
        // edition and the allocator are at hand (task/attr_value.rs); one that does not read
        // is refused by name and leaves the attribute unset.
        if let Some(call) = attrs.lang_call.take() {
            match read_call(call, self.edition, self.bump) {
                Ok(name) => attrs.lang = Some(name),
                Err(refusal) => self.note(LowerNoteKind::AttrValueRefused(refusal), item.range.start, call.expr),
            }
        }
        if let Err(refusal) = attrs.resolve_path(self.edition, self.bump) {
            self.note(LowerNoteKind::AttrValueRefused(refusal), item.range.start, refusal.expr);
        }
        attrs
    }

    /// The mark of a path's first segment in this fragment's expansion text (token-mark-2). A
    /// segment that is no slice of the text (a path blaze writes itself, `KEEP_PATH`) was
    /// written by no expansion: it has none ([`crate::crate_roots::MarkMiss`]).
    fn mark_of(&self, segment: &str) -> Option<blaze_expand::origin_column::TextMark> {
        self.marks.and_then(|marks| marks.mark_of(segment).ok().flatten())
    }

    fn vis(&self, item: &Item) -> WrittenVis<Path<'a, &'t str>> {
        let path = |r| {
            let text = item.text(self.text, r);
            match parse_path_marked_in(text, self.krate, &|s| self.mark_of(s), self.scratch, self.alloc) {
                Some(path) => path,
                None => to_path(false, &[text], self.krate, self.alloc),
            }
        };
        match item.visibility {
            WrittenVis::Private => WrittenVis::Private,
            WrittenVis::Pub => WrittenVis::Pub,
            WrittenVis::Crate => WrittenVis::Crate,
            WrittenVis::Super => WrittenVis::Super,
            WrittenVis::SelfOnly => WrittenVis::SelfOnly,
            WrittenVis::In(r) => WrittenVis::In(path(r)),
            WrittenVis::WithoutIn(r) => WrittenVis::WithoutIn(path(r)),
        }
    }

    fn declare(&mut self, name: &'t str, ns: Namespace, key: ItemKey, kind: DefKind, vis: WrittenVis<Path<'a, &'t str>>) {
        with alloc = self.alloc { self.out.decls.0.items.push(DeclaredItem { name, ns, def: Def { key, kind }, vis }); }
    }

    /// The macro the function `function` exports (the Reference, "Procedural Macros"): bound
    /// in the macro namespace of the module the function is in (rustc requires the crate root),
    /// public, so a dependent names it and re-exports it like any macro. A derive and a trait of
    /// one name do not meet: they are in different namespaces. Its own key, so the function stays
    /// a value of its own.
    fn proc_macro(&mut self, proc: ProcExport<'t>) {
        let name = proc.name;
        let shape = match proc.kind {
            ProcKind::FnLike => MacroShapes::FN_LIKE,
            ProcKind::Attr => MacroShapes::ATTR,
            ProcKind::Derive => MacroShapes::DERIVE,
        };
        let key = self.key(self.owner, "proc_macro", name);
        self.declare(name, Namespace::Macros, key, DefKind::Macro(shape), WrittenVis::Pub);
        let src = MacroSrc { name, body: MacroBody::Proc { kind: proc.kind, helpers: proc.helpers }, module: self.module, export: true, local_inner: false, dollar_crate: None };
        self.out.macros.push((key, src));
    }

    /// Lowers one entry; true when its children are to be lowered next, in its place (an
    /// extern block's).
    fn item(&mut self, idx: ItemIndex, item: &Item) -> bool {
        let text = self.text;
        let Some(whole) = text.get(item.range.to_usize()) else {
            self.note(LowerNoteKind::ItemNotRead, item.range.start, "item outside fragment text");
            return false;
        };
        let mut attrs = self.attrs(item);
        if attrs.cfg_version_gated {
            self.note(LowerNoteKind::UnstableCfgVersion, item.range.start, "cfg(version(..))");
        }
        if !attrs.cfg_ok {
            // A function-like call's place still counts: calls have no name, so a call's key is
            // its place among its owner's calls, and the body side numbers a block's calls from
            // the scan alone, which cannot read a `cfg` (front2 scope_table.rs
            // `statement_call`). Counting the removed ones keeps both numberings one; a call
            // under a false `cfg` is otherwise not lowered.
            if matches!(item.detail, ItemDetail::MacroCall { .. }) {
                let name = item.name.map(|r| unraw(item.text(text, r)));
                let _ = self.key(self.owner, kind_tag(ItemKind::MacroCall), name.unwrap_or(""));
            }
            return false;
        }
        let at = item.range.start;
        let name = item.name.map(|r| unraw(item.text(text, r)));
        let key = self.key(self.owner, kind_tag(item.detail.kind()), name.unwrap_or(""));
        // A procedural macro's function under another attribute macro (alloy-sol-macro's
        // `#[proc_macro] #[proc_macro_error] pub fn sol`) is declared from its text: the
        // Reference, "Procedural Macros": a proc-macro crate exports only its procedural
        // macros, so the attribute can change the function's body, which no name outside the
        // crate reads, and not what the crate exports. Its call is not made.
        let proc_fn = attrs.proc_macro.is_some() && matches!(item.detail, ItemDetail::Fn { .. });
        // Blaze builds the host wrapper directly only for a native capability
        // signature. A plain main still supplies the implicit attribute's input.
        let implicit = self.entry
            && !proc_fn
            && attrs.attr_macro.is_none()
            && item.parent.is_none()
            && name == Some("main")
            && matches!(item.detail, ItemDetail::Fn { .. })
            && !(self.cfg.blaze_edition.is_some_and(|edition| edition.forces_native_entry_and_test()) && item.name.is_some_and(|r| {
                SplitTop::using_parameters(item.text(text, Range::new(r.end, item.signature.end))).is_some()
            }));
        // rustc's `take_first_attr` takes attributes in written order, a derive among them: the
        // first taker written after a derive (a path `::derive_where::derive_where_visited` is
        // always one) runs after that derive, on the item the derive saw. And in an expansion a
        // one-segment name may be the helper of a derive on the item the expansion came from
        // (rustc's `Scope::DeriveHelpers` walks the parent expansions: derive_where's output
        // keeps `#[derive_where(..)]`, reth-codecs' `add_arbitrary_tests` keeps
        // `#[reth_codecs(..)]`). Either way which name takes the item is the cells' answer, so
        // the item goes as after-derive calls (`Lower::after_derive_takers`), never one call.
        // In an expansion a one-segment taker written before the item's derives is such a helper
        // too (reth-codecs' `add_arbitrary_tests` writes `#[serde(..)] #[derive(Arbitrary)]`
        // back when the `derive` stood after it, attr-order-1): the cells answer it first.
        let derive_target = matches!(item.detail, ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union);
        let after_derive = derive_target
            && attrs.attr_macro.map_or(false, |taker| {
                let derived_first = attrs.others.iter().position(|&o| o == taker)
                    .and_then(|k| attrs.derives_before.get(k))
                    .map_or(false, |&count| count > 0);
                let underived = attrs.derives.is_empty() || self.order == AttrOrder::Written;
                derived_first || (self.depth > 0 && underived && !taker.contains("::"))
            });
        let written = attrs.attr_macro.filter(|_| !proc_fn && !after_derive);
        if let Some(path) = written.or(implicit.then_some(IMPLICIT_MAIN)) {
            // The item is the call's input: what it declares is the expansion's (its derives
            // and later attribute macros too, lowered from the expansion).
            let call = self.key(self.owner, "attr", path);
            let Some(parsed) = parse_path_marked_in(path, self.krate, &|s| self.mark_of(s), self.scratch, self.alloc) else {
                self.note(LowerNoteKind::AttrMacroNotLowered { attr: path }, at, name.unwrap_or("_"));
                return false;
            };
            let pos = self.next_pos();
            with alloc = self.alloc { self.out.decls.0.calls.push(MacroCallDecl { call, path: parsed, kind: CallShape::Attr, pos, item: Some(idx.0), role: CallRole::Call }); }
            let place = self.call_in_text(idx, item, whole);
            let tokens = self.call_tokens(whole, crate::nested_input::InputCut::Whole);
        let src = CallSrc { module: self.module, owner: None, name: path, input: whole, kind: CallShape::Attr, loc: self.loc(at), written: self.written, depth: self.depth, implicit, place, tokens, answered: 0, on: None };
            self.out.calls.push((call, src));
            // `#[global_allocator]` writes the static back first in its expansion, whose fragment
            // is owned by the call (resolve.rs `expand_decls`'s `Fragment::owner`), so the static's
            // key there is the first of its kind and name under `call`: filed here, where the
            // attribute is still on the item.
            let allocator = attrs.lang == Some("global_allocator") && prelude_attr(path) == "global_allocator";
            if let (true, ItemDetail::Static { .. }, Some(name)) = (allocator, item.detail, name) {
                let key = key_of(self.krate, call, kind_tag(item.detail.kind()), name, 0);
                let loc = self.loc(at);
                self.out.langs.push(LangSrc { name: "global_allocator", key, loc });
            }
            return false;
        }
        // A one-segment attribute written after a derive on the item itself is that derive's
        // helper (inert) or an attribute macro that takes the item: rustc takes the derive, then
        // each later attribute with the derive's helpers innermost (`take_first_attr`). Which
        // one is the cells' answer, so the item is sent as calls and kept by its keep call when
        // none took it (`Lower::after_derive_takers`, attr-bang-kind-2). One stage a fragment
        // (attr-order-1): the derives before the next name, the names up to the next derive, the
        // keep call; the keep call's own fragment (`kept`) goes on from there, and once every
        // name is answered the item is lowered here with the derives written after the last.
        let answered = self.kept.map_or(0, wide);
        if answered > attrs.others.len() {
            self.note(LowerNoteKind::ItemNotRead, at, "kept attribute count exceeds item attributes");
            return false;
        }
        // Earlier fragments ran the derives preceding the last answered attribute.
        let Some(previous) = attrs.derives_before.get(..answered) else {
            self.note(LowerNoteKind::ItemNotRead, at, "missing kept attribute counts");
            return false;
        };
        let run = match (self.kept, self.order) {
            (Some(_), AttrOrder::DerivesAtOnce) => attrs.derives.len(),
            (None, AttrOrder::DerivesAtOnce) | (_, AttrOrder::Written) => previous.last().copied().unwrap_or(0),
        };
        let Some(remaining) = attrs.derives.get(run..) else {
            self.note(LowerNoteKind::ItemNotRead, at, "invalid kept derive count");
            return false;
        };
        let staged = derive_target && (after_derive || (!attrs.derives.is_empty() && !attrs.others.is_empty()));
        if staged && answered < attrs.others.len() && (self.kept.is_none() || self.order == AttrOrder::Written) {
            self.after_derive_takers(idx, item, &attrs, whole, answered, run);
            return false;
        }
        // The item's own text, only now: an item an attribute macro takes is replaced by the
        // macro's output (the Reference, "Procedural Macros", "Attribute macros": "The item to
        // which the attribute is applied is replaced by the zero or more items in the returned
        // TokenStream"), so the input has no text of its own; the expansion's items have theirs.
        let impl_header = matches!(item.detail, ItemDetail::Impl).then(|| self.impl_header(item));
        self.out.texts.push(ItemText { key, module: self.module, item: idx, name, impl_header, text: whole });
        // Each value written as a call, at the item's place: where its macros are looked up.
        for &(attr, call) in attrs.values.iter() {
            let tokens = self.call_tokens(call.expr, crate::nested_input::InputCut::Whole);
            let loc = self.loc(at);
            let place = (self.owner, self.pos);
            self.out.values.push(crate::attr_values::ValueSite {
                item: key, attr, module: self.module, depth: self.depth, place, loc, written: self.written, value: call.expr, tokens,
            });
        }
        self.attr_checks(idx, at, &attrs.checks);
        // The derives the stages before this fragment did not send: all of them on an item no
        // name stands after; none in a keep call's fragment under the planted order.
        self.derive_calls(idx, item, at, remaining, whole);
        self.helper_checks(idx, item, &attrs, run);
        // A `#[lang]` on an item of an `extern` block naming a WEAK lang item is a use of the
        // item another crate defines, not a declaration of it: rustc's lang item collector takes
        // no foreign item, and its weak-items pass reads `#[lang = "panic_impl"] fn panic_impl(..);`
        // in an extern block as "this crate needs `panic_impl`" (rustc_passes weak_lang_items.rs,
        // `visit_foreign_item`; a non-weak name there is E0264, "unknown external lang item").
        // The definition is the `#[panic_handler]` fn (std's). core declares the use twice, in
        // `panic_fmt`'s and `panic_nounwind_fmt`'s bodies: filed as rows, two keys for one name
        // stopped every check that links core (front2 index.rs `LangTwice`) once those bodies'
        // blocks were written as modules.
        let foreign = item.parent.and_then(|p| self.outline.items().get(p.at()))
            .map_or(false, |parent| matches!(parent.detail, ItemDetail::ExternBlock { .. }));
        let declared_lang = attrs.lang.filter(|lang| !(foreign && WEAK_LANG_ITEMS.contains(lang)));
        if let Some(lang) = declared_lang {
            let loc = self.loc(at);
            self.out.langs.push(LangSrc { name: lang, key, loc });
        } else if attrs.drop_with && matches!(item.detail, ItemDetail::Trait { .. }) {
            let loc = self.loc(at);
            self.out.langs.push(LangSrc { name: "blaze_drop_with", key, loc });
        } else if attrs.provide && matches!(item.detail, ItemDetail::Trait { .. }) {
            let loc = self.loc(at);
            self.out.langs.push(LangSrc { name: "blaze_provide", key, loc });
        }
        let impl_header = matches!(item.detail, ItemDetail::Impl).then(|| self.impl_header(item));
        self.body(item, key, whole, impl_header);
        match item.detail {
            ItemDetail::Fn { .. } | ItemDetail::Const { .. } | ItemDetail::Static { .. } => {
                if let Some(name) = name.filter(|it| *it != "_") {
                    // Declared from the text only when no module's list is held.
                    let from_text = matches!(item.detail, ItemDetail::Fn { .. }) && matches!(self.procs, ProcDecls::Text);
                    if let Some(proc) = attrs.proc_macro.filter(|_| from_text) {
                        self.proc_macro(ProcExport { kind: proc.kind, name: proc.derive.unwrap_or(name), helpers: proc.helpers });
                    }
                    // The harness's list (D175): read from the text in both `ProcDecls` modes
                    // (both directly in `lib.rs` and from root-level macro expansions), as rustc's
                    // collector reads the root's `#[proc_macro*]` fns after expansion.
                    if self.harness && item.parent.is_none() && matches!(item.detail, ItemDetail::Fn { .. }) {
                        if let (Some(proc), Some(range)) = (attrs.proc_macro, item.name) {
                            self.out.proc_harness.push(ProcHarnessEntry {
                                kind: proc.kind,
                                macro_name: proc.derive.unwrap_or(name),
                                helpers: proc.helpers,
                                fn_name: item.text(text, range),
                            });
                        }
                    }
                    self.declare(name, Namespace::Values, key, DefKind::Other, self.vis(item));
                }
            }
            ItemDetail::Struct => {
                let Some(name) = name else { return false };
                let shape = item.body.map(|r| item.text(text, r).trim_start().as_bytes().first().copied());
                let value = matches!(shape, None | Some(Some(b'(')));
                if value {
                    // The constructor of a tuple or unit struct is the struct's own key, bound
                    // in the value namespace.
                    self.declare(name, Namespace::Values, key, DefKind::Other, self.vis(item));
                    self.out.ctors.push(key);
                }
                self.declare(name, Namespace::Types, key, DefKind::Other, self.vis(item));
            }
            ItemDetail::Union | ItemDetail::TypeAlias | ItemDetail::TraitAlias => {
                if let Some(name) = name {
                    self.declare(name, Namespace::Types, key, DefKind::Other, self.vis(item));
                }
            }
            ItemDetail::Enum => {
                let Some(name) = name else { return false };
                self.declare(name, Namespace::Types, key, DefKind::Enum, self.vis(item));
                let mut variants = GuardedVec::new_in(self.alloc);
                let outline = self.outline;
                for (_, v) in outline.children(Some(idx)) {
                    if !matches!(v.detail, ItemDetail::Variant { .. }) {
                        continue;
                    }
                    let vattrs = self.attrs(v);
                    if !vattrs.cfg_ok {
                        continue;
                    }
                    let Some(vname) = v.name.map(|r| unraw(v.text(text, r))) else { continue };
                    let record = v.body.map_or(false, |r| v.text(text, r).trim_start().starts_with('{'));
                    let vkey = self.key(key, "variant", vname);
                    // `#[lang]` on a variant (core's `ControlFlow::{Continue, Break}`, `Option::{Some,
                    // None}`, `Result::{Ok, Err}`, `Poll::{Ready, Pending}`): `?` desugars to them.
                    if let Some(lang) = vattrs.lang {
                        let loc = self.loc(v.range.start);
                        self.out.langs.push(LangSrc { name: lang, key: vkey, loc });
                    }
                    variants.push(Variant { name: vname, key: vkey, record });
                }
                self.out.enums.push((key, variants));
            }
            ItemDetail::Trait => {
                if let Some(name) = name {
                    self.declare(name, Namespace::Types, key, DefKind::Trait, self.vis(item));
                }
                self.assoc(Some(idx), key);
            }
            ItemDetail::Impl => {
                let header = impl_header.unwrap_or_else(|| self.impl_header(item));
                let loc = self.loc(at);
                self.out.impls.push(ImplSrc { module: self.module, key, header, loc, marks: self.marks });
                self.assoc(Some(idx), key);
            }
            ItemDetail::Mod { inline, .. } => {
                let Some(name) = name else { return false };
                if self.made || matches!(self.at, Where::Expansion(_)) {
                    // Keyed by the fragment it is written in (the call, or the made module).
                    let pos = self.next_pos();
                    let origin = ModuleOrigin::of_item(item, self.synthetic_blocks);
                    let key = match origin {
                        ModuleOrigin::Named => self.key(self.owner, "mod", name),
                        ModuleOrigin::AnonBlock => key_of(self.krate, self.owner, "mod", name, 0),
                    };
                    let loc = self.loc(at);
                    self.out.mods_made.push(ModMade {
                        origin,
                        key,
                        name,
                        item: idx,
                        inline,
                        path_attr: attrs.path,
                        no_implicit_prelude: attrs.no_implicit_prelude,
                        loc,
                    });
                    let vis = self.vis(item);
                    with alloc = self.alloc { self.out.decls.0.mods.push(ChildModDecl { name, module: key, vis, macro_use: attrs.macro_use, pos }); }
                    return false;
                }
                let module = key_of(self.krate, self.module, "mod", name, 0);
                if !self.walked.walked(module) {
                    // Not walked: its file is missing or cfg'd out; the walk noted it.
                    return false;
                }
                let pos = self.next_pos();
                let vis = self.vis(item);
                let macro_use = attrs.macro_use || self.walked.macro_use(module);
                with alloc = self.alloc {
                    self.out.decls.0.mods.push(ChildModDecl { name, module, vis, macro_use, pos });
                }
            }
            ItemDetail::Use { tree } => {
                let Some(tree) = tree else {
                    self.note(LowerNoteKind::UseWithoutTree, at, "");
                    return false;
                };
                let tree_text = item.text(text, tree);
                let Some(mut leaves) = use_leaves(tree_text, self.scratch) else {
                    self.note(LowerNoteKind::UseTreeNotRead, at, tree_text);
                    return false;
                };
                if attrs.prelude_import {
                    match leaves.as_slice() {
                        [UseLeaf { abs, segments, form: UseForm::Glob }] => {
                            let loc = self.loc(at);
                            self.out.prelude = Some(PreludeImport { abs: *abs, segments: GuardedVec::from_slice_in(segments, self.alloc), loc });
                        }
                        [] | [UseLeaf { form: UseForm::Named { .. }, .. }] | [_, _, ..] => {
                            self.note(LowerNoteKind::PreludeImportNotOneGlob, at, tree_text);
                        }
                    }
                    return false;
                }
                // Only the renderer's leading lexical edge is exempt. A second
                // identical use written by the caller is still a wildcard.
                let lexical = self.out.decls.0.uses.is_empty()
                    && item.parent.and_then(|p| self.outline.items().get(p.at()))
                        .is_some_and(|parent| ModuleOrigin::of_item(parent, self.synthetic_blocks).is_block())
                    && tree_text == "super::*";
                if let Some(edition) = self.cfg.blaze_edition.filter(|edition| !lexical && edition.denies_glob_imports()) {
                    self.reject_wildcard(&leaves, edition, at, tree_text);
                    leaves.retain(|leaf| !matches!(leaf.form, UseForm::Glob));
                }
                for leaf in leaves {
                    let pos = self.next_pos();
                    let first_mark = leaf.segments.first().and_then(|s| self.mark_of(s));
                    let path = to_path_marked(leaf.abs, &leaf.segments, first_mark, self.krate, self.alloc);
                    let vis = self.vis(item);
                    with alloc = self.alloc { self.out.decls.0.uses.push(UseDecl { path, leaf: leaf.form, vis, pos }); }
                    let loc = self.loc(at);
                    self.out.use_locs.push(loc);
                }
            }
            ItemDetail::ExternCrate { rename } => {
                let Some(name) = name else { return false };
                let target = if name == "self" { ExternTarget::SelfCrate } else { ExternTarget::Dep(name) };
                let rename = rename.map(|r| unraw(item.text(text, r)));
                let rename = match rename {
                    Rename::To("_") => Rename::Underscore,
                    other => other,
                };
                let pos = self.next_pos();
                let macro_use = if !attrs.macro_use {
                    MacroUse::None
                } else if attrs.macro_use_all {
                    MacroUse::All
                } else {
                    let names = &mut attrs.macro_use_names;
                    names.sort_unstable();
                    names.dedup();
                    MacroUse::Only(NameList::from_iter_in(names.iter().copied(), self.alloc))
                };
                if let ExternTarget::Dep(written) = target {
                    match &macro_use {
                        MacroUse::None => {}
                        MacroUse::All => self.out.macro_use.push(MacroUseImport { name: written, only: None }),
                        MacroUse::Only(names) => self.out.macro_use.push(MacroUseImport {
                            name: written,
                            only: Some(GuardedVec::from_slice_in(names, self.alloc)),
                        }),
                    }
                }
                let vis = self.vis(item);
                with alloc = self.alloc { self.out.decls.0.extern_crates.push(ExternCrateDecl { target, rename, vis, macro_use, pos }); }
            }
            ItemDetail::ExternBlock { .. } => return true,
            ItemDetail::MacroRules { exported } => {
                let Some(name) = name else { return false };
                let Some(body) = item.body.map(|r| inside(item.text(text, r))) else {
                    self.note(LowerNoteKind::MacroRulesWithoutBody, at, name);
                    return false;
                };
                let dollar_crate = if attrs.builtin {
                    None
                } else if let Some(marks) = self.marks {
                    match crate::crate_roots::dollar_crate_in(&marks, &[body], self.krate) {
                        Ok(dc) => dc,
                        Err(_) => {
                            self.note(LowerNoteKind::MixedDollarCrate, at, name);
                            return false;
                        }
                    }
                } else {
                    None
                };
                let pos = self.next_pos();
                let export = exported || attrs.macro_export;
                let shapes = if attrs.builtin { MacroShapes::FN_LIKE } else { rules_shapes(body, self.edition, self.scratch) };
                with alloc = self.alloc { self.out.decls.0.macro_rules.push(MacroRulesDecl { name, def: key, pos, export, shapes }); }
                let body = if attrs.builtin { MacroBody::BuiltinFn(attrs.builtin_name.unwrap_or(name)) } else { MacroBody::Rules(body) };
                let src = MacroSrc { name, body, module: self.module, export, local_inner: attrs.local_inner, dollar_crate };
                self.out.macros.push((key, src));
            }
            ItemDetail::MacroDef => {
                let Some(name) = name else { return false };
                let Some(body_range) = item.body else {
                    self.note(LowerNoteKind::MacroWithoutBody, at, name);
                    return false;
                };
                let (shape, body, dollar_crate) = if attrs.builtin {
                    let which = attrs.builtin_name.unwrap_or(name);
                    if BuiltinDerive::ALL.into_iter().any(|it| it.name() == which) {
                        (MacroShapes::DERIVE, MacroBody::BuiltinDerive { helpers: attrs.builtin_helpers }, None)
                    } else if BuiltinAttr::ALL.into_iter().any(|it| it.name() == which) {
                        (MacroShapes::ATTR, MacroBody::BuiltinOther(CallShape::Attr), None)
                    } else {
                        (MacroShapes::FN_LIKE, MacroBody::BuiltinFn(which), None)
                    }
                } else {
                    let params = item.name.map(|r| {
                        let between = Range::new(r.end, body_range.start);
                        item.text(text, between).trim()
                    });
                    let params = params.filter(|it| it.starts_with('(')).map(inside);
                    let body = inside(item.text(text, body_range));
                    let dollar_crate = if let Some(marks) = self.marks {
                        let slices = [params.unwrap_or(""), body];
                        match crate::crate_roots::dollar_crate_in(&marks, &slices, self.krate) {
                            Ok(dc) => dc,
                            Err(_) => {
                                self.note(LowerNoteKind::MixedDollarCrate, at, name);
                                return false;
                            }
                        }
                    } else {
                        None
                    };
                    // `macro m(..) {..}` is one function-like rule; `macro m {..}` has arms.
                    let shapes = match params {
                        Some(_) => MacroShapes::FN_LIKE,
                        None => rules_shapes(body, self.edition, self.scratch),
                    };
                    (shapes, MacroBody::Macro2 { params, body }, dollar_crate)
                };
                self.declare(name, Namespace::Macros, key, DefKind::Macro(shape.as_macro2()), self.vis(item));
                let src = MacroSrc { name, body, module: self.module, export: false, local_inner: false, dollar_crate };
                self.out.macros.push((key, src));
            }
            ItemDetail::MacroCall { .. } => self.fn_like_call(idx, item, key, None),
            ItemDetail::Variant { .. } | ItemDetail::Field { .. } => {}
            ItemDetail::Error => {
                let line = first_line(item.text(text, Range::new(0, item.range.end - item.range.start)));
                self.note(LowerNoteKind::ItemNotRead, at, line);
            }
            ItemDetail::Unhandled { syntax } => {
                self.note(LowerNoteKind::UnhandledItem { syntax }, at, name.unwrap_or("_"));
            }
        }
        false
    }

    /// Where a call whose input is `input` (a slice of this fragment's text) stands: its outline
    /// entry and its input's bytes from the entry's first byte (item-relative, rule 71). The
    /// calling text is set when the tables take the call (`Tables::add`). `None`: `input` is no
    /// slice of the text, which `expansion_origins::write` refuses by name.
    fn call_in_text(&self, idx: ItemIndex, item: &Item, input: &str) -> Option<crate::expansion_origins::CallInText> {
        let at = crate::expansion_origins::offset_in(self.text, input)?;
        Some(crate::expansion_origins::CallInText {
            text: None,
            item: idx,
            input_start: at.checked_sub(item.range.start)?,
            input_len: u32::try_from(input.len()).ok()?,
        })
    }

    /// Where the tokens of a call's input `input` (a slice of this fragment's text) come from:
    /// a file's text, or the range of the expansion's tokens it was rendered from. A range not
    /// found is kept as the refusal it is, for the expansion to report (rule 3).
    fn call_tokens(&self, input: &'t str, cut: crate::nested_input::InputCut) -> crate::nested_input::CallTokens<'t> {
        use crate::nested_input::CallTokens;
        match self.tokens.get() {
            None => CallTokens::Text,
            Some(tokens) => match tokens.input(input, cut) {
                Ok(input) => CallTokens::Expansion(input),
                Err(error) => CallTokens::Refused(error),
            },
        }
    }

    /// A function-like macro call `item` keyed `call`: its path declared for the solver at this
    /// position and its source kept for the fill. `owner`: the trait or impl whose body it
    /// stands in (its expansion's items are that owner's members), `None` in a module.
    fn fn_like_call(&mut self, idx: ItemIndex, item: &Item, call: ItemKey, owner: Option<ItemKey>) {
        let text = self.text;
        let at = item.range.start;
        let ItemDetail::MacroCall { path: Some(path), input: Some(input) } = item.detail else {
            self.note(LowerNoteKind::MacroCallWithoutPathOrInput, at, "");
            return;
        };
        let path_text = item.text(text, path);
        let Some(parsed) = parse_path_marked_with(path_text, self.krate, &|s| self.mark_of(s), true, self.scratch, self.alloc) else {
            self.note(LowerNoteKind::MacroCallPathNotRead, at, path_text);
            return;
        };
        let pos = self.next_pos();
        with alloc = self.alloc { self.out.decls.0.calls.push(MacroCallDecl { call, path: parsed, kind: CallShape::FnLike, pos, item: None, role: CallRole::Call }); }
        let tokens = self.call_tokens(inside(item.text(text, input)), crate::nested_input::InputCut::Inside);
        let src = CallSrc {
            tokens,
            module: self.module,
            owner,
            name: path_text,
            input: inside(item.text(text, input)),
            place: self.call_in_text(idx, item, inside(item.text(text, input))),
            kind: CallShape::FnLike,
            // The call's place is its path's start, not the item's (an attribute before the
            // call is no part of it): where `line!()`/`column!()` in its eager input count from.
            loc: self.loc(item.in_file(path).start),
            written: self.written,
            depth: self.depth,
            implicit: false,
            answered: 0,
            on: None,
        };
        self.out.calls.push((call, src));
    }

    /// A trait's or an impl's members that are on under the cfg, in declaration order, and the
    /// lang items among them: the entries in `parent` (written in the owner's body), or, for
    /// `None`, this fragment's top-level entries (an expansion of a call in the owner's body:
    /// the Reference, "Macro invocation": a macro may be invoked where an associated item is
    /// expected, inside `impl` and `trait` blocks, and expands to zero or more associated
    /// items). A member that is itself a macro call, or that carries an attribute macro, is
    /// declared like a module's call ([`Lower::fn_like_call`], [`Lower::item`]) with
    /// `parent_key` as its owner: the fill expands it through the same hook, and what it writes
    /// joins `parent_key`'s members, a call it writes in turn the same way (an item taken by an
    /// attribute macro is replaced by its expansion, never kept beside it). A named member is
    /// keyed by its owner, kind and name wherever it is written; a call written by an expansion
    /// by that expansion's call (its owner's own calls are counted in the owner's body, an
    /// expansion's in its own text).
    fn assoc(&mut self, parent: Option<ItemIndex>, parent_key: ItemKey) {
        let outline = self.outline;
        let text = self.text;
        let written_by = parent.is_none().then_some(self.owner);
        let mut members = GuardedVec::new_in(self.alloc);
        for (idx, item) in outline.children(parent) {
            let Some(whole) = text.get(item.range.to_usize()) else {
                self.note(LowerNoteKind::ItemNotRead, item.range.start, "member outside fragment text");
                continue;
            };
            let attrs = self.attrs(item);
            if attrs.cfg_version_gated {
                self.note(LowerNoteKind::UnstableCfgVersion, item.range.start, "cfg(version(..))");
            }
            if !attrs.cfg_ok {
                continue;
            }
            let name = item.name.map(|r| unraw(item.text(text, r)));
            if let Some(path) = attrs.attr_macro {
                // The item is the call's input: what it declares is the expansion's (any later
                // attribute macros too, lowered from the expansion with `members_of = Some(parent_key)`).
                let at = item.range.start;
                let call_owner = written_by.unwrap_or(parent_key);
                let call = self.key(call_owner, "attr", path);
                let Some(parsed) = parse_path_marked_in(path, self.krate, &|s| self.mark_of(s), self.scratch, self.alloc) else {
                    self.note(LowerNoteKind::AttrMacroNotLowered { attr: path }, at, name.unwrap_or("_"));
                    continue;
                };
                let pos = self.next_pos();
                with alloc = self.alloc { self.out.decls.0.calls.push(MacroCallDecl { call, path: parsed, kind: CallShape::Attr, pos, item: Some(idx.0), role: CallRole::Call }); }
                let place = self.call_in_text(idx, item, whole);
                let tokens = self.call_tokens(whole, crate::nested_input::InputCut::Whole);
                let src = CallSrc { module: self.module, owner: Some(parent_key), name: path, input: whole, kind: CallShape::Attr, loc: self.loc(at), written: self.written, depth: self.depth, implicit: false, place, tokens, answered: 0, on: None };
                self.out.calls.push((call, src));
                continue;
            }
            let is_call = matches!(item.detail, ItemDetail::MacroCall { .. });
            let key_owner = match written_by {
                Some(call) if is_call => call,
                Some(_) | None => parent_key,
            };
            let key = self.key(key_owner, "assoc", name.unwrap_or(""));
            members.push(Member { key, name, item: idx, detail: item.detail, text: whole, written_by });
            self.attr_checks(idx, item.range.start, &attrs.checks);
            self.body(item, key, whole, None);
            if is_call {
                self.fn_like_call(idx, item, key, Some(parent_key));
            }
            if let Some(lang) = attrs.lang {
                let loc = self.loc(item.range.start);
                self.out.langs.push(LangSrc { name: lang, key, loc });
            }
        }
        if !members.is_empty() {
            self.out.members.push((parent_key, members));
        }
    }

    /// An impl's header without its outer attributes: `unsafe impl<T> Tr for S<T> where ..`.
    fn impl_header(&self, item: &Item) -> &'t str {
        let outer_end = self.outline.attrs(item).iter().filter(|it| !it.inner).map(|it| it.range.end).max().unwrap_or(0);
        let start = outer_end.min(item.signature.end);
        item.text(self.text, Range::new(start, item.signature.end)).trim()
    }
}

/// The inside of a delimited token tree's text: `{ a }` gives ` a `.
pub fn inside(text: &str) -> &str {
    let t = text.trim();
    t.strip_prefix('(').and_then(|s| s.strip_suffix(')'))
        .or_else(|| t.strip_prefix('[').and_then(|s| s.strip_suffix(']')))
        .or_else(|| t.strip_prefix('{').and_then(|s| s.strip_suffix('}')))
        .unwrap_or(t)
}

/// The call shapes a macro's rules (`body`, inside its braces) are written for, as the pinned
/// nightly reads an arm: `[unsafe] attr(..) (..) => {..}` is an attribute rule,
/// `[unsafe] derive(..) (..) => {..}` a derive rule, any other a function-like rule; arms end
/// at a `;` outside every group. Lexed (in `edition`, into `alloc`) only when the text holds
/// `attr` or `derive` at all, so most bodies are not lexed here. A body with no arm, or one
/// that does not lex, is function-like: its definition refuses it by name when called
/// ([`crate::resolve::definition_of`]).
pub fn rules_shapes(body: &str, edition: Edition, alloc: Alloc<'_>) -> MacroShapes {
    use blaze_expand::TokenKind;
    if !body.contains("attr") && !body.contains("derive") {
        return MacroShapes::FN_LIKE;
    }
    let Ok(stream) = blaze_expand::lex(body, edition, alloc) else { return MacroShapes::FN_LIKE };
    let tokens = stream.tokens();
    let ident = |at: usize| match tokens.get(at) {
        Some(t) if matches!(t.kind, TokenKind::Ident { .. }) => Some(stream.text_of(t)),
        Some(_) | None => None,
    };
    let mut shapes: Option<MacroShapes> = None;
    let mut at = 0;
    while at < tokens.len() {
        let head = if ident(at) == Some("unsafe") { at + 1 } else { at };
        let opens = matches!(tokens.get(head + 1).map(|t| t.kind), Some(TokenKind::Open(_)));
        let shape = match ident(head) {
            Some("attr") if opens => CallShape::Attr,
            Some("derive") if opens => CallShape::Derive,
            Some(_) | None => CallShape::FnLike,
        };
        shapes = Some(shapes.map_or(MacroShapes::of(shape), |s| s.with(shape)));
        while let Some(token) = tokens.get(at) {
            match token.kind {
                TokenKind::Open(_) => at = stream.close_of(at).map_or(tokens.len(), |close| close + 1),
                TokenKind::Punct { char: ';', .. } => {
                    at += 1;
                    break;
                }
                TokenKind::Punct { .. } | TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Close(_) => at += 1,
            }
        }
    }
    shapes.unwrap_or(MacroShapes::FN_LIKE)
}

/// The first line of `text` that is not blank, trimmed, at most 80 characters.
pub fn first_line(text: &str) -> &str {
    let line = text.lines().find(|it| !it.trim().is_empty()).unwrap_or("").trim();
    line.char_indices().nth(80).and_then(|(at, _)| line.get(..at)).unwrap_or(line)
}

// ---------------------------------------------------------------------------------------------
// The crate root.

/// What a crate's root has from the graph: the crates named by their root modules, and the
/// standard prelude found in the finished crate.
#[derive(Clone, Debug)]
pub struct RootPlan<'t, 'a> {
    /// Sorted by name.
    pub extern_prelude: GuardedVec<'a, (&'t str, ItemKey)>,
    /// Sorted by name.
    pub deps: GuardedVec<'a, Dep<&'t str>>,
    /// The injected `#[macro_use] extern crate`'s root.
    pub macro_use: Option<ItemKey>,
    /// The standard prelude module, found; `Err` says why not.
    pub prelude: Option<Result<ItemKey, &'t str>>,
    /// The injected `extern crate`'s name (`std`, or `core` under `#![no_std]`).
    pub injected: Option<&'t str>,
}

/// What the crate root takes from the lowered crate.
pub struct RootInput<'r, 't, 'a> {
    pub krate: CrateItemKey,
    pub root_file: ContentId,
    pub edition: Edition,
    /// The root file's own attributes.
    pub attrs: &'r Attrs<'t, 'a>,
    pub tree: &'r Tree<'t, 'a>,
    /// The root's `#[prelude_import]`.
    pub prelude_import: Option<&'r PreludeImport<'t, 'a>>,
    /// The root's `extern crate` items (the injected one included).
    pub extern_crates: &'r [ExternCrateDecl<&'t str, Path<'a, &'t str>, NameList<'a, &'t str>>],
    /// The root's `#[macro_use] extern crate` items, in order.
    pub macro_use: &'r [MacroUseImport<'t, 'a>],
    /// Every `#[macro_export]` `macro_rules!` of the crate's text, in module order.
    pub macro_exports: &'r [(&'t str, ItemKey, MacroShapes)],
    /// Whether the crate's edition enables arbitrary-width integer builtins by default
    /// (`true` on Blaze editions, `false` on Rust `2015`–`2024`).
    pub default_arbitrary_ints: bool,
    /// Language features enabled automatically by the crate's edition (`&[]` on Rust editions).
    pub default_features: &'static [&'static str],
}

/// What the crate root could not make.
#[derive(Clone, Debug)]
pub enum RootNote<'t, 'a> {
    /// `#[prelude_import]` of a path that is not a path of modules from the root.
    PreludeNotModules { at: Loc, segments: GuardedVec<'a, &'t str> },
    /// `#[prelude_import]` of `::path`: another crate's.
    PreludeOfAnotherCrate { at: Loc, segments: GuardedVec<'a, &'t str> },
    /// The graph names a standard prelude its crate does not have.
    StdPreludeNotFound { why: &'t str },
    /// No core or std crate in the graph.
    NoStdPrelude,
    ExternCrateNotInGraph { name: &'t str },
    MacroUseNotInGraph { name: &'t str },
    /// A `#[macro_export]` name exported twice: the first kept.
    MacroExportedTwice { name: &'t str },
}

impl fmt::Display for RootNote<'_, '_> {
    /// The kind of note, as a failure's kind is printed.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            RootNote::PreludeNotModules { .. } => "#[prelude_import] path is not a path of modules",
            RootNote::PreludeOfAnotherCrate { .. } => "#[prelude_import] of another crate (no dependencies in this run)",
            RootNote::StdPreludeNotFound { .. } => "standard prelude not found in its crate",
            RootNote::NoStdPrelude => "no standard prelude: no core or std crate in the graph",
            RootNote::ExternCrateNotInGraph { .. } => "extern crate of a crate not in the graph",
            RootNote::MacroUseNotInGraph { .. } => "#[macro_use] extern crate of a crate not in the graph",
            RootNote::MacroExportedTwice { .. } => "#[macro_export] name exported twice (first kept)",
        })
    }
}

/// The crate root of the lowered crate `input` under the graph's `plan`; what it could not
/// make is pushed to `notes`.
pub fn crate_root<'t, 'a>(
    input: &RootInput<'_, 't, '_>,
    plan: &RootPlan<'t, '_>,
    notes: &mut GuardedVec<'_, RootNote<'t, 'a>>,
    alloc: Alloc<'a>,
) -> CrateRootBuilder<'a, &'t str> {
    let attrs = input.attrs;
    let tree = input.tree;
    let root = tree.modules.first().map_or_else(|| root_key(input.krate), |module| module.key);
    let prelude = match input.prelude_import {
        Some(PreludeImport { abs: false, segments, loc }) => {
            // `use prelude::rust_2024::*` at the root: a path of modules from the root.
            let mut at = 0usize;
            let mut found = !tree.modules.is_empty();
            for segment in segments.iter() {
                if *segment == "self" || *segment == "crate" {
                    continue;
                }
                match tree.modules.iter().position(|m| m.parent == Some(at) && m.name == Some(*segment)) {
                    Some(next) => at = next,
                    None => {
                        found = false;
                        break;
                    }
                }
            }
            if let Some(module) = tree.modules.get(at).filter(|_| found) {
                Some(module.key)
            } else {
                notes.push(RootNote::PreludeNotModules { at: *loc, segments: GuardedVec::from_slice_in(segments, alloc) });
                None
            }
        }
        Some(PreludeImport { abs: true, segments, loc }) => {
            notes.push(RootNote::PreludeOfAnotherCrate { at: *loc, segments: GuardedVec::from_slice_in(segments, alloc) });
            None
        }
        None => match plan.prelude {
            Some(Ok(module)) => Some(module),
            Some(Err(why)) => {
                notes.push(RootNote::StdPreludeNotFound { why });
                None
            }
            None => {
                if !attrs.no_core {
                    notes.push(RootNote::NoStdPrelude);
                }
                None
            }
        },
    };
    let head = CrateRootHead {
        krate: input.krate,
        root_module: root,
        root_file: input.root_file,
        edition: input.edition,
        no_std: attrs.no_std,
        no_core: attrs.no_core,
        arbitrary_ints: attrs.arbitrary_ints || input.default_arbitrary_ints,
        recursion_limit: attrs.recursion_limit.and_then(Result::ok).unwrap_or(u32::from(crate::RECURSION_LIMIT)),
        prelude,
    };
    with alloc = alloc {
        let mut cr = CrateRootBuilder::new(head, alloc);
        // The root's language features plus any edition defaults (deduplicated; the record sorts them).
        cr.features.extend_from_slice(&attrs.features);
        for &feat in input.default_features {
            if !cr.features.iter().any(|&existing| existing == feat) {
                cr.features.push(feat);
            }
        }
        // The extern prelude: the root's non-macro `extern crate` items shadow the graph's
        // `--extern` prelude of the same name (Reference `names.preludes.extern`), and earlier root
        // declarations win over later ones (including the injected `std`/`core` item appended last
        // in 2015). Carry insertion order so an in-place sort needs no global scratch allocation.
        let mut externs = GuardedVec::<(&'t str, usize, ItemKey)>::with_capacity_in(
            input.extern_crates.len() + plan.extern_prelude.len(), alloc,
        );
        for e in input.extern_crates {
            let target = match e.target {
                ExternTarget::SelfCrate => Some(root),
                ExternTarget::Dep(name) => plan.deps.iter().find(|d| d.name == name).map(|d| d.root),
            };
            let bound = match e.rename {
                Rename::To(name) => Some(name),
                Rename::Same => match e.target {
                    ExternTarget::Dep(name) => Some(name),
                    ExternTarget::SelfCrate => None,
                },
                Rename::Underscore => None,
            };
            match (target, bound) {
                (Some(target), Some(name)) => externs.push((name, externs.len(), target)),
                (None, _) => {
                    if let ExternTarget::Dep(name) = e.target {
                        notes.push(RootNote::ExternCrateNotInGraph { name });
                    }
                }
                (Some(_), None) => {}
            }
        }
        for &(name, target) in &plan.extern_prelude {
            externs.push((name, externs.len(), target));
        }
        externs.sort_unstable_by_key(|&(name, order, _)| (name, order));
        externs.dedup_by_key(|it| it.0);
        cr.extern_prelude.extend_from_iter(externs.iter().map(|&(name, _, target)| (name, target)));
        cr.deps.extend_from_slice(&plan.deps);
        // The `#[macro_use]` prelude: the injected crate's, then the root's `#[macro_use] extern
        // crate` items in order.
        if let Some(injected) = plan.macro_use {
            cr.macro_use.push_all(injected);
        }
        for entry in input.macro_use {
            match plan.deps.iter().find(|d| d.name == entry.name) {
                Some(d) => match &entry.only {
                    Some(names) => cr.macro_use.push_only(d.root, names.iter().copied()),
                    None => cr.macro_use.push_all(d.root),
                },
                None => notes.push(RootNote::MacroUseNotInGraph { name: entry.name }),
            }
        }
        {
            let mut seen = guard(Set::<&'t str>::new(), alloc);
            for &(name, def, shapes) in input.macro_exports {
                if seen.0.insert(name) {
                    cr.macro_exports.push((name, def, shapes));
                } else {
                    notes.push(RootNote::MacroExportedTwice { name });
                }
            }
            cr.macro_exports.sort_unstable();
        }
        // The tool namespaces (`blaze` among them): the lowering's own set, the same function.
        cr.tools.extend_from_slice(&crate_tools(attrs, alloc));
        // The built-in attribute scope: built-in attributes only (sorted in their one home); the
        // prelude's attribute macros (`test`, `derive`) are macros an import may shadow.
        cr.builtin_attrs.extend_from_slice(BUILTIN_ATTRS);
        cr
    }
}

/// The crate's tool namespaces: `TOOLS` (`blaze` among them) and the root's
/// `#![register_tool(..)]`s (`root` is the root file's attributes), sorted, each once. What every
/// module's lowering reads ([`LowerCx::tools`]) and the root record holds (the cells' tools).
pub fn crate_tools<'t, 'a>(root: &Attrs<'t, '_>, alloc: Alloc<'a>) -> GuardedVec<'a, &'t str> {
    let mut tools: GuardedVec<'a, &'t str> = GuardedVec::from_slice_in(&TOOLS, alloc);
    tools.extend_from_slice(&root.tools);
    tools.sort_unstable();
    tools.dedup();
    tools
}

#[cfg(test)]
mod tests {
    use super::{Cfg, skip_attr_token_or_comment, use_leaves};

    #[test]
    fn inside_requires_matching_ascii_delimiters() {
        assert_eq!(super::inside(" (é) "), "é");
        assert_eq!(super::inside("(é"), "(é");
        assert_eq!(super::inside("[é}"), "[é}");
    }

    #[test]
    fn path_cycle_stops_before_enqueuing_the_root_again() {
        const TEXT: &str = r#"#[path = "lib.rs"] mod cycle;"#;
        struct Source(super::Outline<'static>);
        impl super::Files<'static> for Source {
            fn find(&self, path: &str) -> Option<u32> {
                (path == "/src/lib.rs").then_some(0)
            }
            fn text(&self, _file: u32) -> &'static str { TEXT }
            fn outline(&self, _file: u32) -> &super::Outline<'_> { &self.0 }
        }
        let bump = blaze_own::testing::bump();
        let edition = super::Edition::E2021;
        let files = Source(blaze_zir::file_items::outline(TEXT, edition, bump.alloc()));
        let cfg = Cfg::from_atoms(&[], bump.alloc());
        let krate = super::CrateItemKey(super::ContentId([1; 32]));
        let tree = super::walk(&files, &cfg, krate, "root", 0, "/src", edition, bump);
        assert_eq!(tree.modules.len(), 1);
        assert!(matches!(tree.notes.as_slice(), [super::WalkNote::TooManyModules { .. }]));
    }

    #[test]
    fn attribute_paths_ignore_trivia_and_preserve_source_spelling() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = Cfg::from_atoms(&[], alloc);
        let mut stack = super::GuardedVec::new_in(alloc);
        for path in ["core::prelude::v1::test", "core/**/::prelude::v1::test", "core/* :: */::prelude::v1::test"] {
            assert_eq!(super::head(path), path);
            assert_eq!(super::prelude_attr(path), "test");
            let mut attrs = super::Attrs::new_in(alloc);
            cfg.attr(&mut attrs, path, &mut stack);
            assert!(!attrs.cfg_ok);
        }
        for path in ["blaze::provide", "blaze\u{200e}::provide", "blaze/* :: */::/**/provide"] {
            let mut attrs = super::Attrs::new_in(alloc);
            cfg.attr(&mut attrs, path, &mut stack);
            assert!(attrs.provide);
            assert_eq!(attrs.attr_macro, None);
            assert_eq!(attrs.checks.as_slice(), &[path]);
        }
    }

    #[test]
    fn unicode_identifiers_and_pattern_whitespace_are_token_boundaries() {
        let alloc = blaze_own::testing::heap().alloc();
        for path in [
            "prelude_importé::marker", "no_coreé::marker", "no_std\u{200e}::μ", "no_implicit_prelude/**/::x",
            "core::prelude::v1::no_core", "std::prelude::rust_2021::prelude_import",
        ] {
            assert_eq!(super::prelude_attr(super::head(path)), path);
        }
        assert_eq!(super::head("\u{200f}no_core\u{2028}"), "no_core");
        let cfg = Cfg::from_atoms(&[("β", None), ("é", Some("x"))], alloc);
        assert_eq!(cfg.eval("all\u{85}(β\u{b},é=\u{2029}r\"x\")"), Some(true));
        assert_eq!(cfg.eval("r#true"), Some(false));
        let leaves = use_leaves("a\u{2028}::T", alloc);
        assert!(leaves.as_ref().is_some_and(|items| matches!(items.as_slice(), [leaf] if leaf.segments.as_slice() == ["a", "T"])));
        let glob = use_leaves("a::\u{c}*", alloc);
        assert!(glob.as_ref().is_some_and(|items| matches!(items.as_slice(), [leaf] if leaf.segments.as_slice() == ["a"])));
    }

    #[test]
    fn parent_steps_are_never_discarded() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = super::CrateItemKey(super::ContentId([1; 32]));
        let supers = ["super"; 256];
        assert_eq!(super::to_path_head(false, &["self", "super", "X"], None, krate), (super::PathKind::Super(1), 2));
        assert_eq!(super::to_path_head(false, &["self", "X"], None, krate), (super::PathKind::SelfMod, 1));
        let (kind, taken) = super::to_path_head(false, &supers, None, krate);
        assert_eq!(kind, super::PathKind::Super(255));
        assert_eq!(&supers[taken..], &["super"]);
        let mut path = super::GuardedString::new_in(alloc);
        for _ in 0..256 {
            path.push_str("super::");
        }
        path.push_str("X");
        let limit = &path["super::".len()..];
        assert!(use_leaves(limit, alloc).is_some());
        assert_eq!(super::parse_path(limit, krate, alloc).map(|path| path.kind), Some(super::PathKind::Super(255)));
        assert!(use_leaves(&path, alloc).is_none());
        assert!(super::parse_path(&path, krate, alloc).is_none());
        let mut prefixed = super::GuardedString::new_in(alloc);
        prefixed.push_str("self::");
        prefixed.push_str(&path);
        assert!(use_leaves(&prefixed, alloc).is_none());
    }

    #[test]
    fn use_path_skips_only_closed_nested_comments() {
        let alloc = blaze_own::testing::heap().alloc();
        let Some(leaves) = use_leaves("a::/* outer /* inner */ still */X", alloc) else {
            panic!("valid use path");
        };
        assert_eq!(leaves.len(), 1);
        assert_eq!(leaves[0].segments.as_slice(), &["a", "X"]);

        let unclosed = "a::/* outer /* inner */X";
        assert!(use_leaves(unclosed, alloc).is_none());
        assert_eq!(skip_attr_token_or_comment(unclosed.as_bytes(), 3), Some(unclosed.len()));
    }

    #[test]
    fn macro_export_uses_only_the_named_option() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = Cfg::from_atoms(&[], alloc);
        for (content, local) in [
            ("macro_export(/* local_inner_macros */)", false),
            ("macro_export(/* ( */ local_inner_macros,)", true),
            ("r#macro_export(r#local_inner_macros)", true),
        ] {
            let mut attrs = super::Attrs::new_in(alloc);
            cfg.attr(&mut attrs, content, &mut super::GuardedVec::new_in(alloc));
            assert!(attrs.macro_export);
            assert_eq!(attrs.local_inner, local);
        }
    }

    #[test]
    fn cfg_argument_list_accepts_one_trailing_comma() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = Cfg::from_atoms(&[], alloc);
        for raw in ["#[cfg(true,)]", "#[cfg(all(), /* end */)]"] {
            let mut attrs = super::Attrs::new_in(alloc);
            cfg.attr(&mut attrs, super::strip_attr(raw), &mut super::GuardedVec::new_in(alloc));
            assert!(attrs.cfg_ok);
            assert_eq!(attrs.cfg_unread, 0);
        }
        assert_eq!(cfg.eval("true,"), Some(true));
        assert_eq!(cfg.eval("all(),"), Some(true));
        assert_eq!(cfg.eval("false,"), Some(false));
        assert_eq!(cfg.eval("true,,"), None);
        assert_eq!(cfg.eval("true, false"), None);
        assert_eq!(cfg.eval("true, /*"), None);
    }

    #[test]
    fn cfg_normalizes_identifier_keys_but_preserves_literal_values() {
        let alloc = blaze_own::testing::heap().alloc();
        let composed = Cfg::from_atoms(&[("é", None), ("é", Some("é")), ("z", None)], alloc);
        let decomposed = Cfg::from_atoms(&[("e\u{301}", None), ("e\u{301}", Some("é")), ("z", None)], alloc);
        let both = Cfg::from_atoms(&[("é", None), ("e\u{301}", None), ("é", Some("é")), ("z", None)], alloc);
        let cloned = Cfg::from_atoms(&[("e\u{301}", Some("e\u{301}"))], alloc).clone();
        assert_eq!(cloned.atoms(), &[("é", Some("e\u{301}"))]);
        for cfg in [&composed, &decomposed, &both] {
            assert_eq!(cfg.digest(), composed.digest());
            assert_eq!(cfg.atoms(), &[("z", None), ("é", None), ("é", Some("é"))]);
            assert!(cfg.has_atom("é", None));
            assert_eq!(cfg.eval("é"), Some(true));
            assert_eq!(cfg.eval("r#e\u{301}"), Some(true));
            assert_eq!(cfg.eval("e\u{301} = \"é\""), Some(true));
            assert_eq!(cfg.eval("é = \"e\u{301}\""), Some(false));
        }
    }

    #[test]
    fn cfg_unicode_lookups_leave_the_coordinator_allocator_untouched() {
        let counting = blaze_own::Erased::new(blaze_own::testing::Counting::new(std::alloc::System));
        let long = "é".repeat(300);
        let query = "e\u{301}".repeat(300);
        let atoms = [("K", None), ("target_café", Some("yes")), ("target_os", None), (long.as_str(), None)];
        let cfg = Cfg::from_atoms(&atoms, counting.handle());
        let built = counting.inner().allocations();
        assert!(built > 0);
        assert_eq!(cfg.eval("target(cafe\u{301} = \"yes\")"), Some(true));
        assert_eq!(cfg.eval("target(cafe\u{301} = \"no\")"), Some(false));
        assert_eq!(cfg.eval("cafe\u{301} = \"yes\""), Some(false));
        assert!(cfg.has_atom("\u{212a}", None));
        assert!(cfg.has_atom(&long, None));
        assert!(cfg.has_atom(&query, None));
        assert_eq!(counting.inner().allocations(), built);
    }

    #[test]
    fn cfg_compares_decoded_string_values() {
        let alloc = blaze_own::testing::heap().alloc();
        let atoms = [("feature", None), ("feature", Some("fo")), ("feature", Some("foo")), ("feature", Some("food"))];
        let cfg = Cfg::from_atoms(&atoms, alloc);
        assert_eq!(cfg.eval(r#"feature = "\x66oo""#), Some(true));
        assert_eq!(cfg.eval(r#"feature = r"foo""#), Some(true));
        assert_eq!(cfg.eval(r#"feature = "\x66ooo""#), Some(false));
        assert_eq!(cfg.eval(r#"feature = "\q""#), None);
        assert_eq!(cfg.eval(r#"missing = "\q""#), None);
    }
}
