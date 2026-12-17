//! Why no arm matched: the exhaustive exact pass also keeps
//! the furthest any got, the token there and what the arm expected (rustc's
//! `failed_to_match_macro`). Run only for a call that fails, so a call that expands pays nothing.

use crate::atoms::wide;
use core::fmt::{self, Write as _};

use super::{
    At, Bound, Budget, Def, DefTok, Engine, Loc, NONE, Program, SITE, Sep,
    input::{Level, View},
    write_literal,
};
use crate::{
    error::ExpandError,
    expand::Out,
    expansion::Diagnostic,
    tokens::{Delim, Edition, Raw, Spacing, TokenKind},
};

/// A location of an arm, as the tracker last saw it.
#[derive(Clone, Copy, Debug)]
struct Seen {
    dot: u32,
    sep_matched: bool,
}

/// The input token where a match stopped, described when it is reported.
#[derive(Clone, Copy, Debug)]
enum Found {
    Puncts { at: u32, len: u8 },
    Lifetime { name: u32 },
    Ident(u32),
    Literal(u32),
    Delim { delim: Delim, closing: bool },
}

#[derive(Clone, Copy, Debug)]
struct Best {
    position: u32,
    found: Option<Found>,
    at: At,
    remaining: Seen,
    /// The rule (definition order) that got here.
    arm: u32,
}

/// The tracker the matcher calls at each location and token.
pub(crate) struct Tracker {
    start_steps: u64,
    position: u32,
    remaining: Option<Seen>,
    best: Option<Best>,
    /// The rule being matched now, in definition order.
    pub(super) arm: u32,
}

impl Tracker {
    pub(super) fn new(start_steps: u64) -> Self {
        Tracker { start_steps, position: 0, remaining: None, best: None, arm: 0 }
    }

    /// The old diagnostic replay visited exactly the same locations as the exact pass.
    fn charge_replay(&self, budget: &mut Budget) -> Result<(), Bound> {
        let replay_steps = budget.steps - self.start_steps;
        budget.charge(replay_steps)
    }

    pub(crate) fn start(&mut self) {
        self.position = 0;
    }

    pub(crate) fn before_loc(&mut self, program: &Program<'_>, dot: u32, sep_matched: bool, last: bool) {
        if self.remaining.is_none() || (last && program.locs.get(wide(dot)) != Some(&Loc::Eof)) {
            self.remaining = Some(Seen { dot, sep_matched });
        }
    }

    pub(crate) fn bump(&mut self, tokens: u32) {
        self.position += tokens;
    }

    pub(crate) fn fail(&mut self, view: &View<'_, '_>, src: Option<Level>) {
        if self.best.as_ref().map_or(false, |best| self.position <= best.position) {
            return;
        }
        let Some(remaining) = self.remaining else { return };
        let (found, at) = match src {
            None => (None, SITE),
            Some(src) => {
                Self::token_at(view, src).map_or((None, SITE), |(token, at)| (Some(token), at))
            }
        };
        self.best = Some(Best { position: self.position, found, at, remaining, arm: self.arm });
    }

    fn token_at(view: &View<'_, '_>, src: Level) -> Option<(Found, At)> {
        if src.is_empty() {
            // Top-level EOF is passed as None. An inner level ends at its checked close.
            let TokenKind::Close(delim) = view.kind(src.end) else {
                return None;
            };
            return Some((Found::Delim { delim, closing: true }, view.origin(src.end)));
        }
        let at = src.at;
        Some(match view.kind(at) {
            TokenKind::Punct { .. } => {
                let len = view.glued(at, src.end);
                if view.lifetime_at(at, src.end) {
                    return Some((Found::Lifetime { name: at + 1 }, view.origin(at)));
                }
                (Found::Puncts { at, len }, view.origin(at))
            }
            TokenKind::Ident { .. } => (Found::Ident(at), view.origin(at)),
            TokenKind::Literal { .. } => (Found::Literal(at), view.origin(at)),
            TokenKind::Open(delim) => (Found::Delim { delim, closing: false }, view.origin(at)),
            TokenKind::Close(delim) => (Found::Delim { delim, closing: true }, view.origin(at)),
        })
    }
}

/// The tokens rustc's parser would count in `from..to`: a group two, glued punctuation one.
pub(crate) fn tokens(view: &View<'_, '_>, from: u32, to: u32) -> u32 {
    let mut count = 0;
    let mut joined = false;
    for at in from..to {
        match view.kind(at) {
            TokenKind::Open(_) => {
                count += 2;
                joined = false;
            }
            TokenKind::Close(_) => {}
            kind @ (TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. }) => {
                if !joined {
                    count += 1;
                }
                joined = matches!(kind, TokenKind::Punct { spacing: Spacing::Joint, .. });
            }
        }
    }
    count
}

/// The error of a call no arm matched: the best of every arm's failures, if any made one.
pub(crate) fn match_failure(
    engine: &mut Engine<'_, '_, '_>,
    track: &Tracker,
    view: &View<'_, '_>,
    out: &mut Out<'_, '_>,
) -> Result<Result<Option<Diagnostic>, ExpandError>, Bound> {
    // Charge only on this diagnostic path, even when the tracker found no candidate.
    track.charge_replay(&mut engine.budget)?;
    let Some(best) = track.best else { return Ok(Ok(None)) };
    let def = engine.def;
    let rules = crate::tokens::index(engine.program.arms.len());
    let token = match best.found {
        Some(found) => match out.note_display(&FoundText { found, view }) {
            Ok(text) => Some(text),
            Err(error) => return Ok(Err(error)),
        },
        None => None,
    };
    let expected = match out.note_display(&Describe { program: engine.program, def, seen: best.remaining }) {
        Ok(text) => text,
        Err(error) => return Ok(Err(error)),
    };
    Ok(Ok(Some(Diagnostic::NoRuleMatched { rules, closest: Some(best.arm), token, expected, at: Some(best.at) })))
}

#[cfg(test)]
#[test]
fn diagnostic_budget_counts_only_the_exact_pass_twice() {
    use super::{RulesLimit, STEP_BOUND};

    for left in [0, 1, 4, 5, 6] {
        let mut budget = Budget { steps: STEP_BOUND - 5 - left };
        let track = Tracker::new(budget.steps);
        for _ in 0..5 {
            crate::ok(budget.step());
        }
        let charged = track.charge_replay(&mut budget);
        if left < 5 {
            assert_eq!(charged, Err(Bound::Limit(RulesLimit::Steps)));
            assert_eq!(budget.steps, STEP_BOUND + 1);
        } else {
            assert_eq!(charged, Ok(()));
            assert_eq!(budget.steps, STEP_BOUND + 5 - left);
        }
    }
}

/// Which keyword an identifier is, for its description.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Keyword {
    ReservedIdent,
    Used,
    Unused,
}

fn keyword(text: &str, edition: Edition) -> Option<Keyword> {
    const USED: &[&str] = &[
        "as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn",
        "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref",
        "return", "self", "Self", "static", "struct", "super", "trait", "true", "type", "unsafe",
        "use", "where", "while",
    ];
    const UNUSED: &[&str] = &[
        "abstract", "become", "box", "do", "final", "macro", "override", "priv", "typeof",
        "unsized", "virtual", "yield",
    ];
    let at_least_2018 = edition >= Edition::E2018;
    if matches!(text, "_" | "$crate") {
        Some(Keyword::ReservedIdent)
    } else if USED.contains(&text) || (at_least_2018 && matches!(text, "async" | "await" | "dyn")) {
        Some(Keyword::Used)
    } else if UNUSED.contains(&text)
        || (at_least_2018 && text == "try")
        || (edition >= Edition::E2024 && text == "gen")
    {
        Some(Keyword::Unused)
    } else {
        None
    }
}

fn write_ident(f: &mut fmt::Formatter<'_>, text: &str, raw: Raw, edition: Edition) -> fmt::Result {
    let prefix = if raw == Raw::Yes { "r#" } else { "" };
    let kind = match raw {
        Raw::Yes => None,
        Raw::No => keyword(text, edition),
    };
    match kind {
        Some(Keyword::ReservedIdent) => write!(f, "reserved identifier `{prefix}{text}`"),
        Some(Keyword::Used) => write!(f, "keyword `{prefix}{text}`"),
        Some(Keyword::Unused) => write!(f, "reserved keyword `{prefix}{text}`"),
        None => write!(f, "`{prefix}{text}`"),
    }
}

fn delimiter_descr(delim: Delim, closing: bool) -> &'static str {
    match (delim, closing) {
        (Delim::Paren, false) => "`(`",
        (Delim::Paren, true) => "`)`",
        (Delim::Brace, false) => "`{`",
        (Delim::Brace, true) => "`}`",
        (Delim::Bracket, false) => "`[`",
        (Delim::Bracket, true) => "`]`",
        (Delim::Invisible, _) => "metavariable",
    }
}

fn raw_of(kind: TokenKind) -> Raw {
    match kind {
        TokenKind::Ident { raw, .. } => raw,
        TokenKind::Literal { .. } | TokenKind::Punct { .. }
        | TokenKind::Open(_) | TokenKind::Close(_) => Raw::No,
    }
}

fn write_lifetime(f: &mut fmt::Formatter<'_>, text: &str, kind: TokenKind) -> fmt::Result {
    let prefix = if raw_of(kind) == Raw::Yes { "r#" } else { "" };
    write!(f, "`'{prefix}{text}`")
}

struct FoundText<'v, 'c, 'f> {
    found: Found,
    view: &'v View<'c, 'f>,
}

impl fmt::Display for FoundText<'_, '_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let view = self.view;
        match self.found {
            Found::Puncts { at, len } => {
                f.write_str("`")?;
                for i in 0..u32::from(len) {
                    f.write_char(view.char(at.checked_add(i).ok_or(fmt::Error)?).ok_or(fmt::Error)?)?;
                }
                f.write_str("`")
            }
            Found::Lifetime { name } => write_lifetime(f, view.text(name), view.kind(name)),
            Found::Ident(at) => write_ident(f, view.text(at), raw_of(view.kind(at)), view.edition(at)),
            Found::Literal(at) => {
                let TokenKind::Literal { kind, suffix_len, .. } = view.kind(at) else {
                    return Err(fmt::Error);
                };
                f.write_str("`")?;
                write_literal(f, kind, view.text(at), suffix_len)?;
                f.write_str("`")
            }
            Found::Delim { delim, closing } => f.write_str(delimiter_descr(delim, closing)),
        }
    }
}

/// What the arm expected at a location.
struct Describe<'p, 'd> {
    program: &'p Program<'p>,
    def: Def<'d>,
    seen: Seen,
}

fn write_def_literal(f: &mut fmt::Formatter<'_>, def: Def<'_>, tok: DefTok) -> fmt::Result {
    let TokenKind::Literal { kind, suffix_len, .. } = def.kind(tok) else {
        return Err(fmt::Error);
    };
    f.write_str("`")?;
    write_literal(f, kind, def.text(tok), suffix_len)?;
    f.write_str("`")
}

fn write_def_puncts(f: &mut fmt::Formatter<'_>, def: Def<'_>, at: DefTok, len: u8) -> fmt::Result {
    f.write_str("`")?;
    for i in 0..u32::from(len) {
        f.write_char(def.char(DefTok(at.0.checked_add(i).ok_or(fmt::Error)?)))?;
    }
    f.write_str("`")
}

impl fmt::Display for Describe<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let def = self.def;
        match *self.program.locs.get(wide(self.seen.dot)).ok_or(fmt::Error)? {
            Loc::Literal(tok) => write_def_literal(f, def, tok),
            Loc::Ident(tok) => write_ident(f, def.text(tok), raw_of(def.kind(tok)), def.edition(tok)),
            Loc::Crate(tok) => write_ident(f, "$crate", Raw::No, def.edition(tok)),
            Loc::Punct { at, len } => write_def_puncts(f, def, at, len),
            Loc::Var { name, spec, .. } => {
                write!(f, "meta-variable `${}:{}`", def.text(name), def.text(spec))
            }
            Loc::Subtree(_) => f.write_str("delimiter"),
            Loc::Open(delim) => f.write_str(delimiter_descr(delim, false)),
            Loc::Close(delim) => f.write_str(delimiter_descr(delim, true)),
            Loc::RepStart(_) => f.write_str("sequence start"),
            Loc::RepEnd(rep) => {
                let rep = self.program.reps.get(wide(rep)).ok_or(fmt::Error)?;
                if rep.sep == NONE || self.seen.sep_matched {
                    return f.write_str("sequence end");
                }
                match *self.program.seps.get(wide(rep.sep)).ok_or(fmt::Error)? {
                    Sep::Literal(tok) => write_def_literal(f, def, tok),
                    Sep::Ident(tok) => {
                        write_ident(f, def.text(tok), raw_of(def.kind(tok)), def.edition(tok))
                    }
                    Sep::Puncts { at, len } => write_def_puncts(f, def, at, len),
                    Sep::Lifetime { name, .. } => write_lifetime(f, def.text(name), def.kind(name)),
                }
            }
            Loc::Eof => f.write_str("end of macro"),
        }
    }
}
