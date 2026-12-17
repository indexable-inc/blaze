//! What a crate root, or a module file's own top, says of the code under it: the inner
//! attributes `#![no_std]`, `#![blaze::sans_io]` (a sans-IO core, D170 C5), `#![blaze::driver]`
//! (the thin driver over a core, which may do IO and holds only handles and straight-line calls)
//! and the lint levels `#![allow|expect|warn|deny|forbid(blaze::..)]` of the lints the rules
//! here are ([`Rule::lint`]). Read from the file's text with the tree's lexer, at the top only:
//! an inner attribute is only ever there.
//!
//! A driver turns these into the file's [`Scope`] ([`RootMarks::scope`]), the rules it runs
//! ([`RootMarks::rules`]) and their levels ([`RootMarks::levels`]). As in Rust, an inner lint
//! attribute at a crate root sets the level for the WHOLE crate: [`RootMarks::inherited`] of the
//! root is what each file of its module tree is under ([`CrateMarks::under`]), the file's own
//! inner attributes then overriding (a `forbid` excepted). A crate that denies `blaze::std_use`
//! gets `ambient` as an error in every file of that crate, and in no other. Nothing here turns
//! a rule on for a crate that did not ask. A FILE MARK (rules.rs `FILE_MARKS`, an opt-out
//! hatch) is never inherited: it counts for the file it is written in alone.

use core::iter::Peekable;

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, Tokens, tokenize};
use edition::BlazeEdition;

use crate::{FileMarks, Level, Levels, Rule, RuleMask, RuleSet, Scope, TestBits};

/// The level an inner lint attribute sets (Rust's lint levels; `#![expect(..)]` reads as
/// `allow`: whether the expectation was met is not checked here).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelSet {
    Allow,
    Warn,
    Deny,
    Forbid,
}

/// The lint levels a scope's inner attributes set, a [`Rule::bit`] mask per level: each rule in
/// at most one mask (the last attribute that names it wins, as in Rust), none for a rule no
/// attribute names. `refused`: the rules a `forbid` holds that a later or inner attribute tried
/// to lower (Rust's E0453). `attempted` retains every non-forbid directive, including
/// those superseded by a local forbid before the enclosing scope is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct LintLevels {
    allow: RuleMask,
    warn: RuleMask,
    deny: RuleMask,
    forbid: RuleMask,
    refused: RuleMask,
    attempted: RuleMask,
}

impl LintLevels {
    /// No level set.
    pub const NONE: LintLevels = LintLevels {
        allow: RuleMask::EMPTY,
        warn: RuleMask::EMPTY,
        deny: RuleMask::EMPTY,
        forbid: RuleMask::EMPTY,
        refused: RuleMask::EMPTY,
        attempted: RuleMask::EMPTY,
    };

    /// `self` with `level` set for the rules of `bits`: each leaves the mask it was in. A rule
    /// `self` forbids keeps `forbid`, and an attempt to lower it is kept in `refused`.
    pub const fn set(self, bits: RuleMask, level: LevelSet) -> LintLevels {
        let attempted = match level {
            LevelSet::Forbid => RuleMask::EMPTY,
            LevelSet::Allow | LevelSet::Warn | LevelSet::Deny => bits,
        };
        let lowered = attempted.intersect(self.forbid);
        let bits = bits.without(lowered);
        let mut out = LintLevels {
            allow: self.allow.without(bits),
            warn: self.warn.without(bits),
            deny: self.deny.without(bits),
            forbid: self.forbid.without(bits),
            refused: self.refused.union(lowered),
            attempted: self.attempted.union(attempted),
        };
        match level {
            LevelSet::Allow => out.allow = out.allow.union(bits),
            LevelSet::Warn => out.warn = out.warn.union(bits),
            LevelSet::Deny => out.deny = out.deny.union(bits),
            LevelSet::Forbid => out.forbid = out.forbid.union(bits),
        }
        out
    }

    /// The levels of an inner scope (`inner`, a module file's own top) under `self` (its crate
    /// root's): `inner`'s set over `self`'s, each rule's inner level winning but over a `forbid`.
    pub const fn under(self, inner: LintLevels) -> LintLevels {
        let out = self.set(inner.allow, LevelSet::Allow)
            .set(inner.warn, LevelSet::Warn)
            .set(inner.deny, LevelSet::Deny)
            .set(inner.forbid, LevelSet::Forbid);
        LintLevels {
            refused: self.refused.union(inner.refused).union(self.forbid.intersect(inner.attempted)),
            attempted: self.attempted.union(inner.attempted),
            ..out
        }
    }

    /// The level set for `rule`, if any attribute names it.
    pub const fn of(&self, rule: Rule) -> Option<LevelSet> {
        if self.forbid.contains(rule) {
            Some(LevelSet::Forbid)
        } else if self.deny.contains(rule) {
            Some(LevelSet::Deny)
        } else if self.warn.contains(rule) {
            Some(LevelSet::Warn)
        } else if self.allow.contains(rule) {
            Some(LevelSet::Allow)
        } else {
            None
        }
    }

    /// Whether a `forbid` of `rule` refused an attribute that tried to lower it (E0453).
    pub const fn refused(&self, rule: Rule) -> bool {
        self.refused.contains(rule)
    }

    /// The canonical bytes of the levels, including both history masks.
    pub const fn key(&self) -> [u8; LintLevels::KEY_BYTES] {
        let masks: [RuleMask; Self::MASKS] =
            [self.allow, self.warn, self.deny, self.forbid, self.refused, self.attempted];
        let mut out = [0u8; LintLevels::KEY_BYTES];
        let mut mask = 0;
        // Each mask is encoded low word first, little endian within each word.
        let mut at = 0;
        while mask < masks.len() {
            let mut word = 0;
            while word < masks[mask].0.len() {
                let bytes = masks[mask].0[word].to_le_bytes();
                let mut byte = 0;
                while byte < bytes.len() {
                    out[at] = bytes[byte];
                    byte += 1;
                    at += 1;
                }
                word += 1;
            }
            mask += 1;
        }
        out
    }

    const MASKS: usize = 6;
    pub const KEY_BYTES: usize = Self::MASKS * (RuleMask::BITS / 8);
}

/// What a module file is under ([`RootMarks::inherited`] of the file that declares it: its crate
/// root, or a module file, whose marks are its own crate's joined with its own top, so a
/// module's `#![allow(..)]` reaches its submodules as in Rust): the lint levels and the
/// crate-wide marks (`no_std`, a core, a driver, a trust of `unsafe`, `uniq`, a module declared
/// in test code), never a file mark (an escape hatch is one counted file). A crate root is under
/// none: its marks are [`RootMarks::read`] of its own text, `#![no_std]` included; so is an
/// integration test (`tests/it.rs`), its own crate's root.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct CrateMarks(RootMarks);

impl CrateMarks {
    /// What a crate whose root marks nothing gives its module files.
    pub const NONE: CrateMarks = CrateMarks(RootMarks::NONE);

    /// The marks of a file whose own top says `file`, in this crate ([`RootMarks::join`]).
    pub const fn under(self, file: RootMarks) -> RootMarks {
        self.0.join(file)
    }

    /// The same, for a module its parent declares in test code (`#[cfg(test)] mod x;`, or any
    /// `mod` inside a `#[cfg(test)]` region): every file under it is test code
    /// ([`RootMarks::scope`]: the file's scope gets [`TestBits::CFG`]), as in Rust.
    pub const fn in_test(self) -> CrateMarks {
        CrateMarks(RootMarks { declared_test: true, ..self.0 })
    }

    /// The canonical bytes of what the crate gives, for the key of each file's lint record in it:
    /// its levels and crate-wide marks, nothing of the root's other text.
    pub const fn key(&self) -> MarksKey {
        self.0.key()
    }
}

/// [`RootMarks::key`]: every mark as canonical bytes, for a record's key.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MarksKey(pub [u8; MarksKey::BYTES]);

impl MarksKey {
    /// The levels ([`LintLevels::key`]), eight flags in one byte, the file marks (four bytes).
    pub const BYTES: usize = LintLevels::KEY_BYTES + 1 + 4;
}

/// The marks of one file's top: what its inner attributes say.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct RootMarks {
    /// `#![no_std]`.
    pub no_std: bool,
    /// `#![blaze::sans_io]`: the code under it is a sans-IO core.
    pub sans_io: bool,
    /// `#![blaze::driver]`: the code under it is a core's driver, which does the IO.
    pub driver: bool,
    /// `#![blaze::trust(unsafe, reason = "..")]`: the crate root explains why it uses `unsafe`.
    pub trust_unsafe: bool,
    /// `#![blaze::uniq]`: crate uses `&uniq` / `ref uniq`, turning on `blaze::mut_ref` deprecation.
    pub uniq: bool,
    /// `#![blaze::constant_time]`: code under it is verified constant-time (enables `blaze::constant_time`).
    pub constant_time: bool,
    /// The manifest or a recognized `#![blaze::edition = "..."]` opts into Blaze.
    pub blaze_edition: bool,
    /// The module was declared in test code by its parent ([`CrateMarks::in_test`]): never read
    /// from a text, a fact of where the file is.
    pub declared_test: bool,
    /// The levels the file's (and, joined, its crate root's) lint attributes set.
    pub levels: LintLevels,
    /// The file marks of the module rules (rules.rs `FILE_MARKS`): `#![blaze::host_glue]`,
    /// `#![blaze::spelling_table = "<why>"]`. The file's own only ([`RootMarks::join`]).
    pub file_marks: FileMarks,
}

impl RootMarks {
    /// No mark: a file whose top says none of these.
    pub const NONE: RootMarks = RootMarks {
        no_std: false,
        sans_io: false,
        driver: false,
        trust_unsafe: false,
        uniq: false,
        constant_time: false,
        blaze_edition: false,
        declared_test: false,
        levels: LintLevels::NONE,
        file_marks: FileMarks::NONE,
    };

    /// Sets the edition fact supplied by the package layout or source reader.
    pub const fn with_blaze_edition(self, blaze_edition: bool) -> RootMarks {
        RootMarks { blaze_edition, ..self }
    }

    /// The marks `text`'s leading inner attributes give. Comments and doc comments between them
    /// are passed over; the first token that does not start an inner attribute ends the read.
    /// An attribute this does not know (`#![feature(..)]`, `#![cfg_attr(..)]`) marks nothing.
    pub fn read(text: &str) -> RootMarks {
        let text = text.strip_prefix('\u{feff}').unwrap_or(text);
        // A script's shebang is outside the token stream. Distinguish it from #![..]
        // even when whitespace or a comment separates the bang from the bracket.
        let text = if let Some(rest) = text.strip_prefix("#!") {
            let mut tokens = Sig { text: rest, pos: 0, tokens: tokenize(rest, FrontmatterAllowed::No, Cpu::BASELINE) };
            if matches!(tokens.next(), Some((TokenKind::OpenBracket, _))) {
                text
            } else {
                text.split_once('\n').map_or("", |(_, tail)| tail)
            }
        } else {
            text
        };
        let mut marks = RootMarks::NONE;
        let mut sig = Sig { text, pos: 0, tokens: tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) }.peekable();
        // Bounded: each turn reads one inner attribute of the text, or ends the loop.
        loop {
            let opens = next_is(&mut sig, TokenKind::Pound)
                && next_is(&mut sig, TokenKind::Bang)
                && next_is(&mut sig, TokenKind::OpenBracket);
            if !opens {
                return marks;
            }
            marks.attribute(&mut sig);
        }
    }

    /// The marks of a file under a crate root: the root's, with what the file's own top adds
    /// (a module may be a core in a crate that is not), the file's lint levels over the root's
    /// ([`LintLevels::under`]: Rust's, a `forbid` standing). `no_std` is the root's alone.
    /// Reached through [`CrateMarks::under`]: a crate's marks as its root gives them.
    const fn join(self, file: RootMarks) -> RootMarks {
        RootMarks {
            no_std: self.no_std,
            sans_io: self.sans_io || file.sans_io,
            driver: self.driver || file.driver,
            trust_unsafe: self.trust_unsafe || file.trust_unsafe,
            uniq: self.uniq || file.uniq,
            constant_time: self.constant_time || file.constant_time,
            blaze_edition: self.blaze_edition || file.blaze_edition,
            declared_test: self.declared_test,
            levels: self.levels.under(file.levels),
            // A file mark is the file's own: a crate root's escapes the root file alone, never
            // the whole crate (an escape hatch is one counted file).
            file_marks: file.file_marks,
        }
    }

    /// What this file gives each module file it declares: all but its file marks.
    pub const fn inherited(self) -> CrateMarks {
        CrateMarks(RootMarks { file_marks: FileMarks::NONE, ..self })
    }

    /// Everything the marks say as canonical bytes, for a record's key: two marks with one key
    /// are equal. The rules they add ([`RootMarks::rules`]) and the levels they give
    /// ([`RootMarks::levels`]) are a function of it, so a key that has it covers them.
    pub const fn key(&self) -> MarksKey {
        const fn flag(value: bool) -> u8 {
            if value { 1 } else { 0 }
        }

        let mut out = [0u8; MarksKey::BYTES];
        let levels = self.levels.key();
        let mut at = 0;
        // Bounded: one turn per byte of the levels' key.
        while at < LintLevels::KEY_BYTES {
            out[at] = levels[at];
            at += 1;
        }
        out[LintLevels::KEY_BYTES] = flag(self.uniq)
            | flag(self.no_std) << 1
            | flag(self.sans_io) << 2
            | flag(self.driver) << 3
            | flag(self.trust_unsafe) << 4
            | flag(self.declared_test) << 5
            | flag(self.constant_time) << 6
            | flag(self.blaze_edition) << 7;
        let file_marks = self.file_marks.0.to_le_bytes();
        out[LintLevels::KEY_BYTES + 1] = file_marks[0];
        out[LintLevels::KEY_BYTES + 2] = file_marks[1];
        out[LintLevels::KEY_BYTES + 3] = file_marks[2];
        out[LintLevels::KEY_BYTES + 4] = file_marks[3];
        MarksKey(out)
    }

    /// Whether the marks deny or forbid `rule`'s lint.
    pub const fn denies(&self, rule: Rule) -> bool {
        matches!(self.levels.of(rule), Some(LevelSet::Deny | LevelSet::Forbid))
    }

    /// `scope` as the marks make it: in a core where the file is one, test code where its parent
    /// declared it in test code, with `trust_unsafe` where the crate root carries a valid
    /// `#![blaze::trust(unsafe, reason = "..")]`, and in a constant-time scope where
    /// `#![blaze::constant_time]` is present.
    pub const fn scope(&self, scope: Scope) -> Scope {
        let scope = if self.sans_io { scope.in_core() } else { scope };
        let scope = if self.declared_test { Scope { test: scope.test.union(TestBits::CFG), ..scope } } else { scope };
        let scope = scope.with_marks(scope.marks.union(self.file_marks));
        let scope = if self.trust_unsafe { scope.with_trust_unsafe() } else { scope };
        let scope = if self.blaze_edition { scope.in_blaze_edition() } else { scope };
        if self.constant_time { scope.in_constant_time() } else { scope }
    }

    /// `base` and the token rules the marks ask for: each untyped rule whose lint is warned, denied or
    /// forbidden, `sans-io-core` in a core, `mut-ref` when `uniq` is set, and `constant-time` in
    /// a constant-time crate/mod. Allowed rules normally still run at [`Level::Off`]. When a
    /// file lowers the macro policy, the mandatory edition gates own its definitions instead.
    pub const fn rules(&self, base: RuleSet) -> RuleSet {
        let mut rules = base;
        let mut at = 0;
        // Bounded: one turn per rule.
        while at < Rule::ALL.len() {
            let rule = Rule::ALL[at];
            if matches!(self.levels.of(rule), Some(LevelSet::Warn | LevelSet::Deny | LevelSet::Forbid)) && !rule.typed() {
                rules = rules.with(rule);
            }
            at += 1;
        }
        if self.sans_io {
            rules = rules.with(Rule::SansIoCore);
        }
        if self.uniq {
            rules = rules.with(Rule::MutRef);
        }
        if self.constant_time {
            rules = rules.with(Rule::ConstantTime);
        }
        let mut rules = rules.with_edition(self.blaze_edition);
        if rules.macro_policy(self.blaze_edition)
            && matches!(self.levels.of(Rule::NoMacrosInBlazeEdition), Some(LevelSet::Allow | LevelSet::Warn))
        {
            rules.enabled = rules.enabled.without(Rule::NoMacrosInBlazeEdition.bit());
        }
        // Inherited allows have no tokens in the child file. Remove them before
        // choosing between overlapping diagnostics or emitting automatic fixes.
        const SUPPRESSIBLE: RuleMask = RuleSet::only(&[
            Rule::LegacyVecInBlazeEdition,
            Rule::GlobImport,
            Rule::LegacyEffectAttr,
            Rule::ReversedSyntaxSugar,
            Rule::AmbiguousPositionalArgs,
            Rule::UncheckedIntArith,
            Rule::LegacyContainerWrapper,
            Rule::AsyncAwaitInEdition,
            Rule::LegacyProofSyntax,
            Rule::AdHocConstOrSafePrefix,
        ]).enabled;
        rules.enabled = rules.enabled.without(self.levels.allow.intersect(SUPPRESSIBLE));
        rules
    }

    /// `base` with each level the marks set: a denied or forbidden rule an error, a warned one
    /// advice, an allowed one off. The crate's and the file's own words, for its findings.
    pub const fn levels(&self, base: Levels) -> Levels {
        let mut levels = base.0;
        let mut at = 0;
        // Bounded: one turn per rule.
        while at < Rule::ALL.len() {
            let rule = Rule::ALL[at];
            if rule.is_blaze_edition_gate() {
                levels[at] = if self.blaze_edition { Level::Error } else { Level::Off };
            } else if RuleSet::SAFETY_MASK.contains(rule) && !self.blaze_edition {
                levels[at] = Level::Off;
            } else {
                match self.levels.of(rule) {
                    Some(LevelSet::Deny | LevelSet::Forbid) => levels[at] = Level::Error,
                    Some(LevelSet::Warn) => levels[at] = Level::Advice,
                    Some(LevelSet::Allow) => levels[at] = Level::Off,
                    None if self.blaze_edition && (
                        RuleSet::EDITION_DEFAULTS.contains(rule)
                        || (matches!(rule, Rule::WildcardEnumMatch) && BlazeEdition::LATEST.denies_finite_enum_wildcards())
                    ) => levels[at] = Level::Error,
                    None => {}
                }
            }
            at += 1;
        }
        Levels(levels)
    }

    /// One inner attribute, its `#![` read: what it marks, then the rest of it up to its `]`.
    fn attribute(&mut self, sig: &mut Peekable<Sig<'_>>) {
        let head = match sig.next() {
            Some((TokenKind::Ident, head)) => head,
            Some((kind, _)) => {
                close(sig, depth_of(kind, 1));
                return;
            }
            None => return,
        };
        match head {
            "no_std" if peek_is(sig, TokenKind::CloseBracket) => self.no_std = true,
            "allow_unsafe" if peek_is(sig, TokenKind::CloseBracket) => {
                self.levels = self.levels.set(Rule::ForbidUnsafeByDefault.bit(), LevelSet::Allow);
            }
            "blaze" => match blaze_path(sig) {
                Some("sans_io") if peek_is(sig, TokenKind::CloseBracket) => self.sans_io = true,
                Some("driver") if peek_is(sig, TokenKind::CloseBracket) => self.driver = true,
                Some("uniq") if peek_is(sig, TokenKind::CloseBracket) => self.uniq = true,
                Some("constant_time") if peek_is(sig, TokenKind::CloseBracket) => self.constant_time = true,
                Some("edition") if edition_mark(sig) => self.blaze_edition = true,
                Some("edition") => {}
                Some("trust") if peek_is(sig, TokenKind::OpenParen) => {
                    if trust_unsafe(sig) && peek_is(sig, TokenKind::CloseBracket) {
                        self.trust_unsafe = true;
                    }
                }
                // A module rule's file mark (rules.rs `FILE_MARKS`): bare, or `= "<why>"` for
                // one that takes a reason; written otherwise it marks nothing.
                Some(name) => {
                    if let Some((mark, reason)) = FileMarks::named(name) {
                        let given = match reason {
                            false => peek_is(sig, TokenKind::CloseBracket),
                            true => mark_reason(sig),
                        };
                        if given {
                            self.file_marks = self.file_marks.union(mark);
                        }
                    }
                }
                None => {}
            },
            "allow" | "expect" | "warn" | "deny" | "forbid" if peek_is(sig, TokenKind::OpenParen) => {
                let level = match head {
                    "allow" | "expect" => LevelSet::Allow,
                    "warn" => LevelSet::Warn,
                    "deny" => LevelSet::Deny,
                    _ => LevelSet::Forbid,
                };
                self.levels = self.levels.set(lint_list(sig, head), level);
            }
            _ => {}
        }
        close(sig, 1);
    }
}

/// The IO module names (engine.rs `IO_MODULES`: fs, net, process, io, os, thread, env) a file makes its own: declared there
/// (`mod io;`, `mod io { .. }`) or imported from anything but `std` (`use crate::io;`,
/// `use super::{fs, x};`, `use core::net;`: core's are data, never IO). A bare path head (`io::Plan`) resolves only to a
/// name in scope, so in such a file it is the crate's module, never std's, and `sans-io-core`
/// does not report it; in a file that imports it from std (`use std::io;`), or names none, it is
/// std's. Read from the whole file's tokens with the tree's lexer; a `use` inside a function
/// makes the name the file's own too (the rule then says less, never more). A bit per name, in
/// that list's order; in [`Scope::own_heads`] and so in the key.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct OwnHeads(pub u8);

impl OwnHeads {
    pub const NONE: OwnHeads = OwnHeads(0);

    /// The IO module names `text` declares or imports as its own.
    pub fn read(text: &str) -> OwnHeads {
        use crate::rules::prefer_bstd_battery::{Sig as ImportTokens, UseEvent, skip_balanced, walk_use_after_keyword};

        let mut bits = 0u8;
        let mut sig = ImportTokens::new(text).peekable();
        let bit = |name: &str| crate::engine::IO_MODULES.iter().position(|m| *m == name).map_or(0, |at| 1u8 << at);
        while let Some((kind, _, word)) = sig.next() {
            // Tokens in attribute payloads never declare module bindings.
            if kind == TokenKind::Pound {
                sig.next_if(|t| t.0 == TokenKind::Bang);
                if sig.next_if(|t| t.0 == TokenKind::OpenBracket).is_some() {
                    skip_balanced(&mut sig, TokenKind::OpenBracket, TokenKind::CloseBracket);
                }
            }
            if kind != TokenKind::Ident {
                continue;
            }
            match word {
                "mod" => {
                    if let Some(&(TokenKind::Ident | TokenKind::RawIdent, _, name)) = sig.peek() {
                        bits |= bit(name);
                    }
                }
                "use" => walk_use_after_keyword(&mut sig, |event| {
                    if let UseEvent::Binding { root, name, .. } = event {
                        if root != "std" {
                            bits |= bit(name);
                        }
                    }
                }),
                _ => {}
            }
        }
        OwnHeads(bits)
    }
}

/// The significant tokens of a text: whitespace and comments passed over, each with its text.
struct Sig<'t> {
    text: &'t str,
    pos: usize,
    tokens: Tokens<'t>,
}

impl<'t> Iterator for Sig<'t> {
    type Item = (TokenKind, &'t str);

    fn next(&mut self) -> Option<(TokenKind, &'t str)> {
        // Bounded: each turn takes one token of the text.
        loop {
            let token = self.tokens.next()?;
            let start = self.pos;
            self.pos = start.checked_add(crate::index(token.len))?;
            if matches!(token.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
                continue;
            }
            if token.kind == TokenKind::Eof {
                return None;
            }
            return Some((token.kind, self.text.get(start..self.pos)?));
        }
    }
}

fn next_is(sig: &mut Peekable<Sig<'_>>, kind: TokenKind) -> bool {
    matches!(sig.next(), Some((k, _)) if k == kind)
}

fn peek_is(sig: &mut Peekable<Sig<'_>>, kind: TokenKind) -> bool {
    matches!(sig.peek(), Some((k, _)) if *k == kind)
}

/// `depth` after `kind`: one deeper for an opening bracket, one shallower for a closing one.
fn depth_of(kind: TokenKind, depth: usize) -> usize {
    if matches!(kind, TokenKind::OpenBracket | TokenKind::OpenParen | TokenKind::OpenBrace) {
        depth + 1
    } else if matches!(kind, TokenKind::CloseBracket | TokenKind::CloseParen | TokenKind::CloseBrace) {
        depth.saturating_sub(1)
    } else {
        depth
    }
}

/// Reads up to and with the bracket that takes `depth` to zero (the text's end at most).
fn close(sig: &mut Peekable<Sig<'_>>, depth: usize) {
    let mut depth = depth;
    // Bounded: each turn takes one token of the text.
    while depth > 0 {
        let Some((kind, _)) = sig.next() else { return };
        depth = depth_of(kind, depth);
    }
}

/// `::name` after a `blaze`: the name, when the path is two segments. Takes only the tokens of
/// the path: a bracket after `blaze` is left for the caller's depth.
fn blaze_path<'t>(sig: &mut Peekable<Sig<'t>>) -> Option<&'t str> {
    for _ in 0..2 {
        if !peek_is(sig, TokenKind::Colon) {
            return None;
        }
        sig.next();
    }
    if !peek_is(sig, TokenKind::Ident) {
        return None;
    }
    sig.next().map(|(_, name)| name)
}

/// `= "<why>" ]` after a file mark's name: a string literal that says something, then the
/// attribute's `]` (left for the caller).
fn mark_reason(sig: &mut Peekable<Sig<'_>>) -> bool {
    if !peek_is(sig, TokenKind::Eq) {
        return false;
    }
    sig.next();
    let Some(&(TokenKind::Literal { .. }, value)) = sig.peek() else { return false };
    sig.next();
    crate::engine::says_something(value) && peek_is(sig, TokenKind::CloseBracket)
}

/// The quoted version in a Blaze edition attribute. Leave the closing bracket to the caller.
fn edition_mark(sig: &mut Peekable<Sig<'_>>) -> bool {
    if !peek_is(sig, TokenKind::Eq) {
        return false;
    }
    sig.next();
    let Some(&(TokenKind::Literal { .. }, value)) = sig.peek() else { return false };
    let version = value.strip_prefix('"').and_then(|value| value.strip_suffix('"'));
    if version.and_then(BlazeEdition::from_version).is_none() {
        return false;
    }
    sig.next();
    peek_is(sig, TokenKind::CloseBracket)
}

/// `(blaze::a, blaze::b, other, reason = "..")` after a lint level (`allow`, `expect`, `warn`,
/// `deny`, `forbid`): the rules of the `blaze::` lints named, as bits; the list read up to and
/// with its `)`.
fn lint_list(sig: &mut Peekable<Sig<'_>>, head: &str) -> RuleMask {
    sig.next(); // The caller checked the opening parenthesis.
    let mut bits = RuleMask::EMPTY;
    let mut depth = 1usize;
    let mut at_start = true;
    let mut direct = false;
    let mut documented = false;
    while let Some((kind, word)) = sig.next() {
        depth = depth_of(kind, depth);
        if depth == 0 {
            // As for local attributes, only a documented direct expect may suppress this rule.
            if head == "allow" || (head == "expect" && !(direct && documented)) {
                bits = bits.without(Rule::PreferExpectOverAllow.bit());
            }
            return if kind == TokenKind::CloseParen && peek_is(sig, TokenKind::CloseBracket) { bits } else { RuleMask::EMPTY };
        }
        if at_start && kind == TokenKind::Ident && word == "blaze" {
            if let Some(name) = blaze_path(sig) {
                if matches!(sig.peek(), Some(&(TokenKind::Comma | TokenKind::CloseParen, _))) {
                    bits = bits.union(Rule::lint_bits(name));
                    direct |= Rule::PreferExpectOverAllow.lint() == Some(name);
                }
            }
        } else if at_start && kind == TokenKind::Ident && word == "unsafe_code"
            && matches!(sig.peek(), Some(&(TokenKind::Comma | TokenKind::CloseParen, _)))
        {
            bits = bits.union(Rule::ForbidUnsafeByDefault.bit());
        } else if at_start && kind == TokenKind::Ident && word == "reason" && peek_is(sig, TokenKind::Eq) {
            sig.next();
            if let Some(&(TokenKind::Literal { .. }, value)) = sig.peek() {
                sig.next();
                documented = crate::engine::says_something(value)
                    && matches!(sig.peek(), Some(&(TokenKind::Comma | TokenKind::CloseParen, _)));
            }
        }
        at_start = depth == 1 && kind == TokenKind::Comma;
    }
    RuleMask::EMPTY
}

/// `(unsafe, reason = "..")` after `blaze::trust`: consumes from `(` through its matching `)`,
/// returning `true` iff `unsafe` and a non-empty `reason = "<text>"` are both present at depth 1
/// and well-formed.
fn trust_unsafe(sig: &mut Peekable<Sig<'_>>) -> bool {
    let Some((TokenKind::OpenParen, _)) = sig.next() else { return false };
    let mut has_unsafe = false;
    let mut has_reason = false;
    // Parse exactly the same two arguments as the engine's item-level trust.
    // On an error leave the iterator past the group so later marks still apply.
    while let Some(&(kind, word)) = sig.peek() {
        if kind == TokenKind::CloseParen {
            sig.next();
            return has_unsafe && has_reason;
        }
        if kind == TokenKind::Ident && word == "unsafe" && !has_unsafe {
            sig.next();
            has_unsafe = true;
        } else if kind == TokenKind::Ident && word == "reason" && !has_reason {
            sig.next();
            if !peek_is(sig, TokenKind::Eq) {
                break;
            }
            sig.next();
            let Some(&(TokenKind::Literal { .. }, val)) = sig.peek() else { break };
            if !crate::engine::says_something(val) {
                break;
            }
            sig.next();
            has_reason = true;
        } else {
            break;
        }
        if peek_is(sig, TokenKind::Comma) {
            sig.next();
        } else if !peek_is(sig, TokenKind::CloseParen) {
            break;
        }
    }
    close(sig, 1);
    false
}

#[cfg(test)]
mod tests {
    use super::{LevelSet, OwnHeads, RootMarks, Rule};

    #[test]
    fn only_direct_unsafe_opt_ins_are_inherited_and_forbid_stands() {
        let rule = Rule::ForbidUnsafeByDefault;
        for attr in ["#![allow_unsafe(extra)]", "#![allow(other::unsafe_code)]", "#![cfg_attr(test, allow_unsafe)]"] {
            assert_eq!(RootMarks::read(attr).levels.of(rule), None);
        }
        let root = RootMarks::read("#![forbid(unsafe_code)]").inherited();
        for attr in ["#![allow_unsafe]", "#![allow(dead_code, unsafe_code)]"] {
            let local = RootMarks::read(attr);
            assert_eq!(local.inherited().under(RootMarks::NONE).levels.of(rule), Some(LevelSet::Allow));
            let child = root.under(local);
            assert_eq!(child.levels.of(rule), Some(LevelSet::Forbid));
            assert!(child.levels.refused(rule));
        }
    }

    #[test]
    fn inherited_forbid_checks_even_superseded_directives() {
        let rule = Rule::ForbidUnsafeByDefault;
        let strict = RootMarks::read("#![forbid(unsafe_code)]");
        for text in [
            "#![allow(unsafe_code)] #![forbid(unsafe_code)]",
            "#![warn(unsafe_code)] #![forbid(unsafe_code)]",
            "#![deny(unsafe_code)] #![forbid(unsafe_code)]",
        ] {
            let local = RootMarks::read(text);
            assert_eq!(local.levels.of(rule), Some(LevelSet::Forbid));
            assert!(!local.levels.refused(rule));
            assert_ne!(local.key(), strict.key());
            assert!(strict.inherited().under(local).levels.refused(rule));
            assert!(strict.inherited().under(RootMarks::NONE.join(local)).levels.refused(rule));
        }
    }

    #[test]
    fn malformed_trust_never_grants_crate_wide_exemption() {
        for attr in [
            r#"#![blaze::trust(unsafe, unsafe, reason = "ffi")]"#,
            r#"#![blaze::trust(extra, unsafe, reason = "ffi")]"#,
            r#"#![blaze::trust(unsafe, reason = "ffi") junk]"#,
            r#"#![blaze::trust(unsafe, reason = "ffi", reason = "again")]"#,
        ] {
            assert!(!RootMarks::read(attr).trust_unsafe);
        }
        assert!(RootMarks::read(r#"#![blaze::trust(reason = "ffi", unsafe,)]"#).trust_unsafe);
    }

    #[test]
    fn leading_script_and_bad_mark_do_not_hide_later_denies() {
        let src = "\u{feff}#!/usr/bin/env script\n#![blaze::spelling_table]\n#![deny(blaze::workspace_unsafe)]";
        assert!(RootMarks::read(src).denies(Rule::WorkspaceUnsafe));
        assert!(!RootMarks::read("#![deny(other::blaze::workspace_unsafe)]").denies(Rule::WorkspaceUnsafe));
    }

    #[test]
    fn imports_only_bind_their_local_name_and_keep_distinct_roots() {
        assert_eq!(
            OwnHeads::read("#![tool(use crate::io;)] #[blaze::reflect] #[tool(mod fs)] mod net;"),
            OwnHeads::read("mod net;"),
        );
        assert_eq!(OwnHeads::read("use crate::fs as local_fs;"), OwnHeads::NONE);
        assert_eq!(OwnHeads::read("use {crate::x, std::{fs, io}, core::net};"), OwnHeads::read("use core::net;"));
        assert_eq!(OwnHeads::read("use {std::fs, crate::local as io};"), OwnHeads::read("mod io;"));
        assert_eq!(OwnHeads::read("use crate::io::{self, X};"), OwnHeads::read("mod io;"));
        assert_eq!(OwnHeads::read("use std::io::{self, X};"), OwnHeads::NONE);
        assert_eq!(OwnHeads::read("use crate::io::{self as fs, X};"), OwnHeads::read("mod fs;"));
        assert_eq!(
            OwnHeads::read("use {std::net::{self}, crate::io::{fs::{self}, self}};"),
            OwnHeads::read("mod io; mod fs;"),
        );
    }
}
