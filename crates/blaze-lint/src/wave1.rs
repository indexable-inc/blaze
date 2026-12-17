//! Token-only lint recognizers. Each rule has a fixed trigger and uses bounded lookaround
//! and delimiter links from the shared lex. Unresolved syntax is left to later lint passes.

use blaze_lint_defs::{Level, LintId, LintSet};
use blaze_own::{Alloc, cap::Vec};

use crate::sequences::{byte_index, word_index};
use crate::engine::{K, NO_MATCH_POS, Tok};
use crate::{Findings, LintError, Linted, Rule, RuleSet, Scratch, Span, Unit, Variants};

#[derive(Clone, Copy)]
pub(crate) enum Anchor {
    Punct(u8),
    Word(&'static str),
    Int,
    Float,
    Lit,
    Life,
    AnyWord,
}

use Anchor::{AnyWord, Float, Punct, Word};

/// Each spec's position is also its activation bit and the discriminant of its check.
#[derive(Clone, Copy)]
pub(super) struct CheckSpec<C: Copy> {
    pub(super) check: C,
    pub(super) name: &'static str,
    pub(super) anchor: Anchor,
}

pub(super) const fn check_spec<C: Copy>(
    check: C,
    name: &'static str,
    anchor: Anchor,
) -> CheckSpec<C> {
    CheckSpec { check, name, anchor }
}

pub(super) const fn spec_checks<C: Copy, const N: usize>(specs: &[CheckSpec<C>; N]) -> [C; N] {
    assert!(N > 0);
    let mut checks = [specs[0].check; N];
    let mut i = 1;
    while i < N {
        checks[i] = specs[i].check;
        i += 1;
    }
    checks
}

pub(super) const fn spec_ids<C: Copy, const N: usize>(specs: &[CheckSpec<C>; N]) -> [LintId; N] {
    assert!(N > 0);
    let mut ids = [LintId::named(specs[0].name); N];
    let mut i = 1;
    while i < N {
        ids[i] = LintId::named(specs[i].name);
        i += 1;
    }
    ids
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum Check {
    WhileTrue,
    DoubleNegations,
    RedundantSemicolons,
    UnusedParens,
    UnusedBraces,
    SnakeCase,
    CamelCase,
    UpperCase,
    AlmostSwapped,
    EmptyRanges,
    ApproxConstant,
    ZeroDivided,
    BadMask,
    AssignmentFormatting,
    DuplicateArgument,
    DoubleComparisons,
    SameCondition,
    MutRangeBound,
    NeedlessBool,
    IdentityOp,
    ClosureCall,
    NeedlessElse,
    NeedlessReturn,
    CollapseIf,
    CollapseElseIf,
    RedundantField,
    UnneededField,
    LetAndReturn,
    RangeContains,
    AsciiCheck,
    VecPush,
    FormatString,
    RedundantVisibility,
    SharedBranches,
    DebugMut,
    CognitiveComplexity,
    ExcessivePrecision,
    UseSelf,
}

const SPECS: [CheckSpec<Check>; 38] = [
    check_spec(Check::WhileTrue, "while_true", Word("while")),
    check_spec(Check::DoubleNegations, "double_negations", Punct(b'-')),
    check_spec(Check::RedundantSemicolons, "redundant_semicolons", Punct(b';')),
    check_spec(Check::UnusedParens, "unused_parens", Punct(b'(')),
    check_spec(Check::UnusedBraces, "unused_braces", Punct(b'{')),
    check_spec(Check::SnakeCase, "non_snake_case", Word("fn")),
    check_spec(Check::CamelCase, "non_camel_case_types", Word("struct")),
    check_spec(Check::UpperCase, "non_upper_case_globals", Word("const")),
    check_spec(Check::AlmostSwapped, "clippy::almost_swapped", Punct(b';')),
    check_spec(Check::EmptyRanges, "clippy::reversed_empty_ranges", Punct(b'.')),
    check_spec(Check::ApproxConstant, "clippy::approx_constant", Float),
    check_spec(Check::ZeroDivided, "clippy::zero_divided_by_zero", Punct(b'/')),
    check_spec(Check::BadMask, "clippy::bad_bit_mask", Punct(b'&')),
    check_spec(
        Check::AssignmentFormatting,
        "clippy::suspicious_assignment_formatting",
        Punct(b'='),
    ),
    check_spec(Check::DuplicateArgument, "clippy::duplicate_underscore_argument", Word("fn")),
    check_spec(Check::DoubleComparisons, "clippy::double_comparisons", Punct(b'|')),
    check_spec(Check::SameCondition, "clippy::ifs_same_cond", Word("if")),
    check_spec(Check::MutRangeBound, "clippy::mut_range_bound", Word("for")),
    check_spec(Check::NeedlessBool, "clippy::needless_bool", Word("if")),
    check_spec(Check::IdentityOp, "clippy::identity_op", Punct(b'+')),
    check_spec(Check::ClosureCall, "clippy::redundant_closure_call", Punct(b'(')),
    check_spec(Check::NeedlessElse, "clippy::needless_else", Word("else")),
    check_spec(Check::NeedlessReturn, "clippy::needless_return", Word("return")),
    check_spec(Check::CollapseIf, "clippy::collapsible_if", Word("if")),
    check_spec(Check::CollapseElseIf, "clippy::collapsible_else_if", Word("else")),
    check_spec(Check::RedundantField, "clippy::redundant_field_names", Punct(b':')),
    check_spec(Check::UnneededField, "clippy::unneeded_field_pattern", Punct(b':')),
    check_spec(Check::LetAndReturn, "clippy::let_and_return", Word("let")),
    check_spec(Check::RangeContains, "clippy::manual_range_contains", Punct(b'&')),
    check_spec(Check::AsciiCheck, "clippy::manual_is_ascii_check", Punct(b'&')),
    check_spec(Check::VecPush, "clippy::vec_init_then_push", Word("let")),
    check_spec(Check::FormatString, "clippy::to_string_in_format_args", Word("to_string")),
    check_spec(Check::RedundantVisibility, "clippy::redundant_pub_crate", Word("pub")),
    check_spec(Check::SharedBranches, "clippy::branches_sharing_code", Word("if")),
    check_spec(Check::DebugMut, "clippy::debug_assert_with_mut_call", Word("mut")),
    check_spec(Check::CognitiveComplexity, "clippy::cognitive_complexity", Word("fn")),
    check_spec(Check::ExcessivePrecision, "clippy::excessive_precision", Float),
    check_spec(Check::UseSelf, "clippy::use_self", AnyWord),
];

const _: () = {
    let mut i = 0;
    while i < SPECS.len() {
        let tag = core::intrinsics::discriminant_value(&SPECS[i].check);
        assert!(crate::sequences::byte_index(tag) == i);
        i += 1;
    }
};

const CHECK_LIST: [Check; SPECS.len()] = crate::wave1::spec_checks(&SPECS);
const ID_LIST: [blaze_lint_defs::LintId; SPECS.len()] = crate::wave1::spec_ids(&SPECS);
pub(super) const CHECKS: &[Check] = &CHECK_LIST;
pub(super) const IDS: &[blaze_lint_defs::LintId] = &ID_LIST;
pub(super) const MASKS: [u128; crate::wave1::OTHER_CLASS + 1] = crate::wave1::spec_masks(&SPECS);

const fn bit(check: Check) -> u128 {
    1 << core::intrinsics::discriminant_value(&check)
}

/// Dense activation bits for both waves of the syntax/token recognizers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ActiveLintMask(u128, u128);

impl ActiveLintMask {
    pub const EMPTY: Self = Self(0, 0);
    pub const ALL: Self = Self((1 << IDS.len()) - 1, crate::wave2::ALL);
    pub const LINTS: LintSet = LintSet::of(&ALL_IDS);

    pub const fn is_empty(self) -> bool {
        self.0 | self.1 == 0
    }

    pub(crate) const fn waves(self) -> (bool, bool) {
        (self.0 != 0, self.1 != 0)
    }

    pub fn from_set(set: &LintSet) -> Self {
        Self::from_levels(|id| if set.contains(id) { Level::Warn } else { Level::Allow })
    }

    /// Resolve activation once, using the caller's effective levels.
    pub fn from_levels(mut level: impl FnMut(LintId) -> Level) -> Self {
        let mut bits = 0;
        for (i, &id) in IDS.iter().enumerate() {
            if level(id) != Level::Allow {
                bits |= 1 << i;
            }
        }
        Self(bits, crate::wave2::activate(&mut level))
    }

    pub fn upstream_defaults() -> Self {
        Self::from_levels(|id| id.lint().default_level)
    }
}

const ALL_IDS: [LintId; IDS.len() + crate::wave2::IDS.len()] = {
    let mut ids = [IDS[0]; IDS.len() + crate::wave2::IDS.len()];
    let mut i = 0;
    while i < ids.len() {
        ids[i] = if i < IDS.len() { IDS[i] } else { crate::wave2::IDS[i - IDS.len()] };
        let mut j = 0;
        while j < i {
            assert!(ids[j].index() != ids[i].index());
            j += 1;
        }
        i += 1;
    }
    ids
};

/// Configuration for the opt-in syntax/token walk.
#[derive(Clone, Copy, Debug, Default)]
pub struct Wave1Options {
    pub active: ActiveLintMask,
}

/// A syntax/token finding in the unit's own text, with its canonical registry identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SyntaxFinding {
    pub lint: LintId,
    pub range: Span,
}

/// Lint one unit with Blaze rules and the selected canonical syntax checks from both waves.
/// Canonical findings use a separate sink so existing Blaze finding records retain their format.
/// Supply an empty new vector or one grown with this same allocator.
pub fn lint_with_wave1<'a>(
    rules: &RuleSet,
    unit: &Unit<'_>,
    options: Wave1Options,
    alloc: Alloc<'a>,
    out: &mut Findings<'a>,
    syntax: &mut Vec<SyntaxFinding>,
) -> Result<Linted<'a>, LintError> {
    let variants = if rules.runs(Rule::VariantCount) {
        Variants::gather(unit.text, alloc)?
    } else {
        Variants::new_in(alloc)
    };
    let mut scratch = Scratch::new_in(alloc);
    let mut stream = Stream::new(options.active, unit.holes.is_empty(), syntax, alloc);
    let done = crate::lint_in_scratch_with_wave1(
        rules, unit, &variants, 0, &mut scratch, out, &mut stream,
    )?;
    Ok(Linted {
        findings: done.findings,
        children: crate::copy_children(&scratch)?,
        test_at_end: done.test_at_end,
        cost: done.cost,
        tokens: done.tokens,
    })
}

pub(crate) const PUNCT_CLASSES: usize = 128;
pub(crate) const FLOAT_CLASS: usize = PUNCT_CLASSES;
pub(crate) const INT_CLASS: usize = FLOAT_CLASS + 1;
pub(crate) const LIT_CLASS: usize = INT_CLASS + 1;
pub(crate) const LIFE_CLASS: usize = LIT_CLASS + 1;
pub(crate) const WORD_BASE: usize = LIFE_CLASS + 1;
pub(crate) const OTHER_WORD: usize = WORD_BASE + crate::sequences::WORDS.len();
pub(crate) const OTHER_CLASS: usize = OTHER_WORD + 1;

pub(super) const fn spec_masks<C: Copy, const N: usize>(
    specs: &[CheckSpec<C>; N],
) -> [u128; OTHER_CLASS + 1] {
    assert!(N <= 128);
    let mut masks = [0; OTHER_CLASS + 1];
    let mut i = 0;
    while i < N {
        let bits = 1u128 << i;
        match specs[i].anchor {
            Anchor::Punct(p) => {
                let class = byte_index(p);
                assert!(class < PUNCT_CLASSES);
                masks[class] |= bits;
            }
            Anchor::Word(w) => masks[WORD_BASE + word_index(w)] |= bits,
            Anchor::Int => masks[INT_CLASS] |= bits,
            Anchor::Float => masks[FLOAT_CLASS] |= bits,
            Anchor::Lit => masks[LIT_CLASS] |= bits,
            Anchor::Life => masks[LIFE_CLASS] |= bits,
            Anchor::AnyWord => {
                let mut word = WORD_BASE;
                while word <= OTHER_WORD {
                    masks[word] |= bits;
                    word += 1;
                }
            }
        }
        i += 1;
    }
    masks
}

pub(crate) const CLASS_LINT_MASK: [u128; OTHER_CLASS + 1] = {
    let mut masks = MASKS;
    masks[byte_index(b'-')] |= bit(Check::IdentityOp);
    masks[byte_index(b'*')] |= bit(Check::IdentityOp);
    masks[byte_index(b'/')] |= bit(Check::IdentityOp);
    masks[byte_index(b'&')] |= bit(Check::DoubleComparisons);
    masks[byte_index(b':')] |= bit(Check::DuplicateArgument);
    masks[byte_index(b'=')] |= bit(Check::MutRangeBound);
    masks[WORD_BASE + word_index("mod")] |=
        bit(Check::SnakeCase) | bit(Check::RedundantVisibility);
    masks[WORD_BASE + word_index("let")] |= bit(Check::SnakeCase);
    masks[WORD_BASE + word_index("enum")] |= bit(Check::CamelCase);
    masks[WORD_BASE + word_index("trait")] |= bit(Check::CamelCase);
    masks[WORD_BASE + word_index("type")] |= bit(Check::CamelCase);
    masks[WORD_BASE + word_index("union")] |= bit(Check::CamelCase);
    masks[WORD_BASE + word_index("static")] |= bit(Check::UpperCase);
    masks[WORD_BASE + word_index("if")] |= bit(Check::CognitiveComplexity);
    masks[WORD_BASE + word_index("match")] |= bit(Check::CognitiveComplexity);
    masks[WORD_BASE + word_index("for")] |= bit(Check::CognitiveComplexity);
    masks[WORD_BASE + word_index("while")] |= bit(Check::CognitiveComplexity);
    masks[WORD_BASE + word_index("loop")] |= bit(Check::CognitiveComplexity);
    masks
};

pub(crate) fn class(t: Tok) -> usize {
    match t.k {
        K::P(p) if usize::from(p) < PUNCT_CLASSES => usize::from(p),
        K::Ident if t.word() != crate::sequences::NO_WORD => WORD_BASE + usize::from(t.word()),
        K::Ident | K::Raw => OTHER_WORD,
        K::Float => FLOAT_CLASS,
        K::Int => INT_CLASS,
        K::Lit => LIT_CLASS,
        K::Life => LIFE_CLASS,
        K::P(_) | K::Hole | K::Other => OTHER_CLASS,
    }
}

#[derive(Clone, Copy)]
enum MacroBody {
    Opaque,
    Format,
    Debug,
}

pub(crate) struct Stream<'o, 'a> {
    wave2_state: Option<crate::wave2::State<'a>>,
    pub(crate) cap_types: u16,
    pub(crate) active: ActiveLintMask,
    out: Option<&'o mut Vec<SyntaxFinding>>,
    macro_body: MacroBody,
    macro_first: usize,
    macro_bang: usize,
    macro_end: usize,
    module_end: usize,
    impl_type: Option<Span>,
    impl_end: usize,
    pending_function: Option<usize>,
    function: Option<Function>,
    enclosing_functions: Option<crate::LintOutput<'a, Vec<Function>>>,
    parameters: Parameters,
    range_loop: Option<RangeLoop>,
    #[cfg(test)]
    pub(crate) handlers: usize,
}

struct Function {
    start: usize,
    end: usize,
    score: u32,
    control_end: usize,
}

struct Parameters {
    end: usize,
    start: usize,
    names: [Span; 12],
    count: usize,
}

struct RangeLoop {
    body: usize,
    end: usize,
    lower: Span,
    upper: Span,
    reported: bool,
}

impl<'o, 'a> Stream<'o, 'a> {
    pub(crate) const fn disabled() -> Self {
        Self {
            wave2_state: None,
            cap_types: 0,
            active: ActiveLintMask::EMPTY,
            out: None,
            macro_body: MacroBody::Opaque,
            macro_first: 0,
            macro_bang: usize::MAX,
            macro_end: 0,
            module_end: 0,
            impl_type: None,
            impl_end: 0,
            pending_function: None,
            function: None,
            enclosing_functions: None,
            parameters: Parameters { end: 0, start: 0, names: [Span::new(0, 0); 12], count: 0 },
            range_loop: None,
            #[cfg(test)]
            handlers: 0,
        }
    }

    pub(crate) fn new(active: ActiveLintMask, complete: bool, out: &'o mut Vec<SyntaxFinding>, alloc: Alloc<'a>) -> Self {
        let wave2_state = if complete {
            crate::wave2::State::new(active.1, alloc)
        } else {
            None
        };
        let enclosing_functions = (active.0 & bit(Check::CognitiveComplexity) != 0)
            .then(|| crate::LintOutput::keep(Vec::new(), alloc));
        Self { active, wave2_state, enclosing_functions, out: Some(out), ..Self::disabled() }
    }

    pub(crate) fn runs_sequences(&self) -> bool {
        self.active.0 & bit(Check::FormatString) != 0
    }

    pub(crate) fn sequence(&mut self, mask: u128, last: usize) {
        if mask & self.active.0 != 0 && last == self.macro_bang {
            self.macro_body = MacroBody::Format;
        }
    }

    pub(crate) fn token<const WAVE1: bool, const WAVE2: bool>(
        &mut self,
        text: &str,
        toks: &[Tok],
        links: &[u32],
        i: usize,
        in_use: bool,
        function_end: Option<usize>,
        parent: usize,
    ) -> Result<(), LintError> using alloc: Alloc<'_> {
        let v = Tokens { text, toks, links };
        let t = toks[i];
        // The engine identifies the actual function body, including after generics,
        // return types, where constraints and using clauses. Start scoring at its
        // first token so signature keywords never add to the score.
        if let (true, Some(stack)) = (WAVE1, &mut self.enclosing_functions) {
            if let (Some(start), Some(end)) = (self.pending_function, function_end) {
                if start < parent && parent.checked_add(1) == Some(i) && end < toks.len() {
                    self.pending_function = None;
                    if let Some(outer) = self.function.take() {
                        with alloc = stack.allocator() {
                            stack.columns_mut().try_push(outer)?;
                        }
                    }
                    self.function = Some(Function { start, end, score: 0, control_end: 0 });
                }
            }
            // Empty bodies open and close on the same visit. A local function
            // must not consume the enclosing function's score or nesting.
            if self.function.as_ref().is_some_and(|f| i == f.end) {
                self.function = stack.columns_mut().pop();
            }
        }
        let in_macro = i < self.macro_end;
        if WAVE2 && !in_use && !in_macro {
            if let (Some(state), Some(out)) = (&mut self.wave2_state, &mut self.out) {
                state.token(v, i, parent, out)?;
            }
        }
        if t.in_attr() {
            return Ok(());
        }
        if WAVE2 && !in_macro {
            if let Some(out) = &mut self.out {
                crate::wave2::token(self.active.1, class(t), v, i, in_use, function_end, out)?;
            }
        }
        if !in_macro && t.k == K::P(b'!') {
            self.enter_macro(v, i);
        }
        if !WAVE1 {
            return Ok(());
        }
        let allowed = if in_macro {
            match self.macro_body {
                MacroBody::Opaque => 0,
                MacroBody::Format => bit(Check::FormatString),
                MacroBody::Debug => bit(Check::DebugMut),
            }
        } else {
            !(bit(Check::FormatString) | bit(Check::DebugMut))
        };
        let mut checks = (crate::sequences::CLASS_LINT_MASK[class(t)] & allowed) & self.active.0;
        while checks != 0 {
            let at = crate::index(checks.trailing_zeros());
            checks &= checks - 1;
            #[cfg(test)]
            {
                self.handlers += 1;
            }
            if let Some(range) = self.check(CHECKS[at], v, i, in_use, function_end) {
                if let Some(out) = &mut self.out {
                    out.try_push(SyntaxFinding { lint: IDS[at], range })?;
                }
            }
        }
        Ok(())
    }

    fn enter_macro(&mut self, v: Tokens<'_>, bang: usize) {
        let Some(name) = bang.checked_sub(1) else { return };
        if !v.ident(name) || matches!(v.at(name),
            "if" | "while" | "match" | "return" | "break" | "else" | "in")
        {
            return;
        }
        let open = if v.is(name, "macro_rules") { bang + 2 } else { bang + 1 };
        let Some(end) = v.close(open) else { return };
        self.macro_end = end + 1;
        self.macro_first = open + 1;
        self.macro_bang = if v.is(open, "(") { bang } else { usize::MAX };
        self.macro_body = MacroBody::Opaque;
        if self.active.0 & bit(Check::DebugMut) != 0 && v.is(open, "(")
            && matches!(v.at(name), "debug_assert" | "debug_assert_eq" | "debug_assert_ne")
        {
            self.macro_body = MacroBody::Debug;
        }
    }
}

pub(crate) const FORMAT_SEQUENCE_MASK: u128 = bit(Check::FormatString);

#[derive(Clone, Copy)]
pub(crate) struct Tokens<'t> {
    pub(crate) text: &'t str,
    pub(crate) toks: &'t [Tok],
    pub(crate) links: &'t [u32],
}

impl<'t> Tokens<'t> {
    pub(crate) fn at(self, i: usize) -> &'t str {
        self.toks.get(i).filter(|t| t.k != K::Hole)
            .map_or("", |t| Span::new(t.start, t.end).of(self.text))
    }

    pub(crate) fn is(self, i: usize, spelling: &str) -> bool {
        self.at(i) == spelling
    }

    pub(crate) fn prev(self, i: usize) -> &'t str {
        self.at(i.wrapping_sub(1))
    }

    pub(crate) fn is_kind(self, i: usize, kind: K) -> bool {
        self.toks.get(i).is_some_and(|t| t.k == kind)
    }

    pub(crate) fn ident(self, i: usize) -> bool {
        self.is_kind(i, K::Ident) || self.is_kind(i, K::Raw)
    }

    pub(crate) fn atom(self, i: usize) -> bool {
        self.ident(i) || matches!(self.toks.get(i).map(|t| t.k), Some(K::Int | K::Float | K::Lit))
    }

    pub(crate) fn close(self, open: usize) -> Option<usize> {
        let end = *self.links.get(open)?;
        (end != NO_MATCH_POS && crate::index(end) > open).then_some(crate::index(end))
    }

    pub(crate) fn span(self, first: usize, last: usize) -> Span {
        Span::new(self.toks[first].start, self.toks[last].end)
    }

    pub(crate) fn pair(self, i: usize, a: &str, b: &str) -> bool {
        let Some([left, right, ..]) = self.toks.get(i..) else { return false };
        left.end == right.start && self.is(i, a) && self.is(i + 1, b)
    }

    /// Index of the operator in `expr.match { ... }` or `expr |> match { ... }`.
    pub(crate) fn match_operator(self, keyword: usize) -> Option<usize> {
        if !self.is(keyword, "match") || !self.is(keyword + 1, "{") {
            return None;
        }
        if self.prev(keyword) == "." {
            return keyword.checked_sub(1);
        }
        keyword.checked_sub(2).filter(|&op| self.pair(op, "|", ">"))
    }

    pub(crate) fn word_trigger(self, i: usize) -> bool {
        let t = self.toks[i];
        t.k == K::Ident && !t.after_dot() && !t.after_colons() && self.prev(i) != "$"
    }

    pub(crate) fn uint(self, i: usize) -> Option<u128> {
        if !self.is_kind(i, K::Int) {
            return None;
        }
        let (value, overflow) = Self::integer_digits(self.at(i))?;
        (!overflow).then_some(value)
    }

    /// Parse the entire unsuffixed magnitude. Even after overflow, validate the
    /// remaining digits so an unknown literal suffix cannot look like an integer.
    pub(crate) fn integer_digits(text: &str) -> Option<(u128, bool)> {
        let (radix, digits) = if let Some(rest) = text.strip_prefix("0x") {
            (16, rest)
        } else if let Some(rest) = text.strip_prefix("0b") {
            (2, rest)
        } else if let Some(rest) = text.strip_prefix("0o") {
            (8, rest)
        } else {
            (10, text)
        };
        let mut value = 0u128;
        let mut overflow = false;
        let mut seen = false;
        for c in digits.chars().filter(|&c| c != '_') {
            let digit = u128::from(c.to_digit(radix)?);
            let (product, high) = value.overflowing_mul(u128::from(radix));
            let (sum, carry) = product.overflowing_add(digit);
            overflow |= high || carry;
            value = sum;
            seen = true;
        }
        seen.then_some((value, overflow))
    }
}

impl Stream<'_, '_> {
    fn check(
        &mut self,
        check: Check,
        v: Tokens<'_>,
        i: usize,
        in_use: bool,
        function_end: Option<usize>,
    ) -> Option<Span> {
        use Check::{
            AlmostSwapped, ApproxConstant, AsciiCheck, AssignmentFormatting, BadMask, CamelCase,
            ClosureCall, CognitiveComplexity, CollapseElseIf, CollapseIf, DebugMut,
            DoubleComparisons, DoubleNegations, DuplicateArgument, EmptyRanges,
            ExcessivePrecision, FormatString, IdentityOp, LetAndReturn, MutRangeBound,
            NeedlessBool, NeedlessElse, NeedlessReturn, RangeContains, RedundantField,
            RedundantSemicolons, RedundantVisibility, SameCondition, SharedBranches, SnakeCase,
            UnneededField, UnusedBraces, UnusedParens, UpperCase, UseSelf, VecPush, WhileTrue,
            ZeroDivided,
        };
        let prev = i.wrapping_sub(1);
        let before_prev = i.wrapping_sub(2);
        let next = i + 1;
        if v.is_kind(i, K::Ident) && !v.word_trigger(i) && !matches!(check, FormatString)
            && !(matches!(check, CognitiveComplexity) && v.match_operator(i).is_some())
        {
            return None;
        }
        let end = match check {
            WhileTrue if v.is(next, "true") && v.is(i + 2, "{") => next,
            DoubleNegations if v.is(next, "-") && v.atom(i + 2)
                && matches!(v.prev(i), "" | "=" | "(" | "[" | "{" | ";" | "," | "return" | ":") => next,
            RedundantSemicolons if matches!(v.prev(i), ";" | "{") && !in_use => i,
            UnusedParens => {
                let context = v.prev(i);
                let end = v.close(i)?;
                let safe_use = match context {
                    "if" | "while" | "match" => v.is(end + 1, "{"),
                    "return" => matches!(v.at(end + 1), ";" | "}"),
                    "=" => v.is(end + 1, ";") && v.let_binding(before_prev),
                    _ => false,
                };
                if !safe_use || end != i + 2 || !v.atom(next) {
                    return None;
                }
                end
            }
            UnusedBraces => {
                let end = v.close(i)?;
                if !v.is(end + 1, ";") || end != i + 2 || !v.atom(next) {
                    return None;
                }
                let import = in_use && v.pair(before_prev, ":", ":")
                    && !matches!(v.at(next), "self" | "super" | "crate");
                let initializer = v.is(prev, "=") && v.let_binding(before_prev);
                if !import && !initializer {
                    return None;
                }
                end
            }
            SnakeCase | CamelCase | UpperCase => {
                if v.is(i, "type") && i.checked_sub(2).is_some_and(|arrow| v.pair(arrow, "-", ">")) {
                    return None;
                }
                let name = next + usize::from(v.is(next, "mut"));
                if !v.ident(name) {
                    return None;
                }
                let spelling = v.at(name).strip_prefix("r#").unwrap_or(v.at(name));
                let start = spelling.trim_start_matches('_');
                let bad = if matches!(check, SnakeCase) {
                    (!v.is(i, "let") || matches!(v.at(name + 1), "=" | ":" | ";"))
                        && spelling.chars().any(char::is_uppercase)
                } else if matches!(check, CamelCase) {
                    start.starts_with(char::is_lowercase) || start.trim_end_matches('_').contains('_')
                } else {
                    v.is(name + 1, ":") && spelling.chars().any(char::is_lowercase)
                };
                return bad.then(|| v.span(name, name));
            }
            AlmostSwapped => {
                let left = i.wrapping_sub(3);
                if !v.ident(left) || !v.ident(prev) || v.at(left) == v.at(prev)
                    || !v.is(before_prev, "=") || !v.is(i + 2, "=") || !v.is(i + 4, ";")
                    || !v.is(next, v.at(prev)) || !v.is(i + 3, v.at(left))
                    || !matches!(v.prev(left), "{" | ";" | "}" | "")
                {
                    return None;
                }
                return Some(v.span(left, i + 4));
            }
            EmptyRanges if v.pair(i, ".", ".") => {
                let inclusive = v.is(i + 2, "=");
                let upper = i + 2 + usize::from(inclusive);
                let lo = v.uint(prev)?;
                let hi = v.uint(upper)?;
                if lo < hi || (inclusive && lo == hi)
                    || !matches!(v.prev(prev), "in" | "[" | "=" | "(" | "," | "{" | "return")
                    || !matches!(v.at(upper + 1), "{" | "]" | ")" | "," | ";" | "}" | "")
                {
                    return None;
                }
                return Some(v.span(prev, upper));
            }
            ApproxConstant if approx_constant(v.at(i)) => i,
            ZeroDivided if v.float(prev).is_some_and(|(x, _)| x == 0.0)
                && v.float(next).is_some_and(|(x, _)| x == 0.0) => {
                return Some(v.span(prev, next));
            }
            BadMask => {
                if !v.ident(prev) {
                    return None;
                }
                let mask = v.uint(next)?;
                let op = i + 2 + usize::from(v.is(i + 2, ")") && v.prev(prev) == "(");
                if !v.pair(op, "=", "=") && !v.pair(op, "!", "=") {
                    return None;
                }
                let select = v.uint(op + 2)?;
                if mask != 0 && select & !mask == 0 {
                    return None;
                }
                if !matches!(v.at(op + 3), "{" | ")" | ";" | "}" | "") {
                    return None;
                }
                op + 2
            }
            AssignmentFormatting if v.ident(prev)
                && matches!(v.at(next), "-" | "*" | "!")
                && v.toks[i].end == v.toks[next].start
                && v.atom(i + 2)
                && v.toks[next].end < v.toks[i + 2].start => next,
            DuplicateArgument => return self.parameters.check(v, i),
            DoubleComparisons => return double_comparison(v, i),
            SameCondition | NeedlessBool | CollapseIf | SharedBranches => {
                return check_if(check, v, i);
            }
            MutRangeBound => return self.mutated_bound(v, i),
            IdentityOp => return identity(v, i),
            ClosureCall if v.pair(next, "|", "|") && (v.atom(i + 3) || v.is(i + 3, "{")) => {
                let end = v.close(i)?;
                v.close(end + 1).filter(|_| v.is(end + 1, "("))?
            }
            NeedlessElse if v.is(next, "{") && v.is(i + 2, "}") => i + 2,
            NeedlessReturn if v.atom(next) && v.is(i + 2, ";")
                && function_end == Some(i + 3) => i + 2,
            CollapseElseIf if v.is(next, "{") && v.is(i + 2, "if") => {
                let (_, inner) = if_body(v, i + 2)?;
                if !v.is(inner + 1, "}") || v.close(next) != Some(inner + 1) {
                    return None;
                }
                inner + 1
            }
            RedundantField | UnneededField => {
                if !v.ident(prev) || !matches!(v.at(i + 2), "," | "}")
                    || !matches!(v.prev(prev), "{" | ",")
                {
                    return None;
                }
                let expected = if matches!(check, RedundantField) { v.at(prev) } else { "_" };
                return v.is(next, expected).then(|| v.span(prev, next));
            }
            LetAndReturn if v.ident(next) && v.is(i + 2, "=") && v.atom(i + 3)
                && v.is(i + 4, ";") && v.is(i + 5, v.at(next)) && v.is(i + 6, "}") => i + 5,
            RangeContains | AsciiCheck => return range_comparison(check, v, i),
            // The standard vec! replacement would change the allocator and result type.
            VecPush if self.cap_types & crate::rules::prefer_bstd_battery::parse_collection_bit("Vec") == 0 => {
                return vec_push(v, i);
            }
            FormatString if before_prev == self.macro_first + 2
                && v.is(self.macro_first, "\"{}\"") && v.is(prev, ".") && v.atom(before_prev)
                && v.is(next, "(") && v.is(i + 2, ")")
                && matches!(v.at(i + 3), "," | ")")
                && v.prev(before_prev) == "," => return Some(v.span(before_prev, i + 2)),
            RedundantVisibility => {
                if v.is(i, "mod") {
                    self.observe_scope(v, i);
                    return None;
                }
                if i >= self.module_end || !v.is(next, "(")
                    || !v.is(i + 2, "crate") || !v.is(i + 3, ")")
                {
                    return None;
                }
                i + 3
            }
            DebugMut if v.is(prev, "&") && v.ident(next) => next,
            CognitiveComplexity => return self.complexity(v, i),
            ExcessivePrecision if excessive_precision(v, i) => i,
            UseSelf => return self.use_self(v, i),
            WhileTrue | DoubleNegations | RedundantSemicolons | EmptyRanges | ApproxConstant
            | ZeroDivided | AssignmentFormatting | ClosureCall | NeedlessElse | NeedlessReturn
            | CollapseElseIf | LetAndReturn | VecPush | FormatString | DebugMut
            | ExcessivePrecision => return None,
        };
        Some(v.span(i, end))
    }

    fn observe_scope(&mut self, v: Tokens<'_>, i: usize) {
        if v.is(i, "mod") && v.ident(i + 1) && v.is(i + 2, "{")
            && !matches!(v.prev(i), "pub" | ")" | ":")
            && i >= self.module_end
        {
            self.module_end = v.close(i + 2).unwrap_or(i);
        }
    }

    fn complexity(&mut self, v: Tokens<'_>, i: usize) -> Option<Span> {
        if v.is(i, "fn") && v.ident(i + 1) {
            self.pending_function = Some(i);
            return None;
        }
        let f = self.function.as_mut()?;
        if i >= f.end {
            return None;
        }
        if matches!(v.at(i), "if" | "while" | "for" | "match" | "loop") {
            let previous = f.score;
            f.score = f.score.saturating_add(1 + u32::from(i < f.control_end));
            let open = match v.at(i) {
                "loop" => i + 1,
                "match" if v.match_operator(i).is_some() => i + 1,
                "for" => i + 4,
                _ => i + 2,
            };
            if v.is(open, "{") {
                if let Some(end) = v.close(open) {
                    f.control_end = f.control_end.max(end);
                }
            }
            if previous <= 25 && f.score > 25 {
                return Some(v.span(f.start, f.start + 1));
            }
        }
        None
    }

    fn use_self(&mut self, v: Tokens<'_>, i: usize) -> Option<Span> {
        if v.is(i, "impl") && v.ident(i + 1) && v.is(i + 2, "{") {
            self.impl_type = Some(v.span(i + 1, i + 1));
            self.impl_end = v.close(i + 2)?;
            return None;
        }
        if i < self.impl_end && v.ident(i) && !v.is(i, "Self")
            && v.is(i, self.impl_type?.of(v.text))
            && (v.pair(i.wrapping_sub(2), "-", ">")
                || (v.pair(i + 1, ":", ":") && v.prev(i) != ":"))
        {
            return Some(v.span(i, i));
        }
        None
    }
}

impl Tokens<'_> {
    fn let_binding(self, name: usize) -> bool {
        self.ident(name) && (self.prev(name) == "let"
            || (self.prev(name) == "mut" && self.is(name.wrapping_sub(2), "let")))
    }

    fn float(self, i: usize) -> Option<(f64, bool)> {
        self.is_kind(i, K::Float).then_some(())?;
        let s = self.at(i);
        let f32 = s.ends_with("f32");
        let bare = s.strip_suffix("f32").or_else(|| s.strip_suffix("f64")).unwrap_or(s);
        let mut bytes = [0; 96];
        let mut len = 0;
        for b in bare.bytes().filter(|&b| b != b'_') {
            *bytes.get_mut(len)? = b;
            len += 1;
        }
        Some((core::str::from_utf8(&bytes[..len]).ok()?.parse().ok()?, f32))
    }
}

fn if_body(v: Tokens<'_>, i: usize) -> Option<(usize, usize)> {
    let open = if v.is(i + 1, "(") { v.close(i + 1)? + 1 } else { i + 2 };
    if !v.atom(i + 1) && !v.is(i + 1, "(") || !v.is(open, "{") {
        return None;
    }
    Some((open, v.close(open)?))
}

fn check_if(check: Check, v: Tokens<'_>, i: usize) -> Option<Span> {
    let (open, end) = if_body(v, i)?;
    if matches!(check, Check::CollapseIf) {
        let (_, inner) = if_body(v, open + 1)?;
        return (v.is(open + 1, "if") && inner + 1 == end && !v.is(end + 1, "else"))
            .then(|| v.span(i, end));
    }
    if !v.is(end + 1, "else") {
        return None;
    }
    let other = end + 2;
    if matches!(check, Check::SameCondition) && v.is(other, "if") {
        let (other_open, _) = if_body(v, other)?;
        return (open == i + 2 && other_open == other + 2 && v.is(other + 1, v.at(i + 1)))
            .then(|| v.span(other + 1, other + 1));
    }
    if !v.is(other, "{") {
        return None;
    }
    if matches!(check, Check::NeedlessBool) {
        let a = v.at(open + 1);
        let b = v.at(other + 1);
        return (end == open + 2 && v.is(other + 2, "}")
            && matches!((a, b), ("true", "false") | ("false", "true")))
            .then(|| v.span(i, other + 2));
    }
    let call = open + 1;
    let second_call = other + 1;
    (matches!(check, Check::SharedBranches)
        && v.ident(call) && v.is(second_call, v.at(call))
        && v.is(call + 1, "(") && v.is(call + 2, ")") && v.is(call + 3, ";")
        && v.is(second_call + 1, "(") && v.is(second_call + 2, ")")
        && v.is(second_call + 3, ";"))
        .then(|| v.span(call, call + 3))
}

impl Parameters {
    fn check(&mut self, v: Tokens<'_>, i: usize) -> Option<Span> {
        if v.is(i, "fn") {
            if v.ident(i + 1) && v.is(i + 2, "(") {
                self.end = v.close(i + 2)?;
                self.start = i + 3;
                self.count = 0;
            }
            return None;
        }
        let name = i.checked_sub(1)?;
        if i >= self.end || name != self.start || !v.ident(name) || !v.ident(i + 1)
            || !matches!(v.at(i + 2), "," | ")")
        {
            return None;
        }
        self.start = i + 3;
        let spelling = v.at(name);
        if spelling != "_" && self.names[..self.count].iter().any(|&old| {
            let old = old.of(v.text);
            spelling.strip_prefix('_') == Some(old) || old.strip_prefix('_') == Some(spelling)
        }) {
            return Some(v.span(name, name));
        }
        if let Some(slot) = self.names.get_mut(self.count) {
            *slot = v.span(name, name);
            self.count += 1;
        }
        None
    }
}

impl Stream<'_, '_> {
    fn mutated_bound(&mut self, v: Tokens<'_>, i: usize) -> Option<Span> {
        if v.is(i, "for") {
            if self.range_loop.as_ref().is_some_and(|r| i < r.end)
                || !v.ident(i + 1) || !v.is(i + 2, "in") || !v.atom(i + 3)
                || !v.pair(i + 4, ".", ".")
            {
                return None;
            }
            let upper = i + 6 + usize::from(v.is(i + 6, "="));
            let body = upper + 1;
            if v.atom(upper) && v.is(body, "{")
                && ![v.at(i + 3), v.at(upper)].contains(&v.at(i + 1))
            {
                self.range_loop = Some(RangeLoop {
                    body,
                    end: v.close(body)?,
                    lower: v.span(i + 3, i + 3),
                    upper: v.span(upper, upper),
                    reported: false,
                });
            }
            return None;
        }
        let r = self.range_loop.as_mut()?;
        if i <= r.body || i >= r.end || r.reported || v.pair(i, "=", "=") {
            return None;
        }
        let compound = matches!(v.prev(i), "+" | "-" | "*" | "/")
            && v.pair(i - 1, v.prev(i), "=");
        let assigned = i.checked_sub(1 + usize::from(compound))?;
        if !v.ident(assigned) || v.prev(assigned) != ";" && assigned != r.body + 1
            || ![r.lower.of(v.text), r.upper.of(v.text)].contains(&v.at(assigned))
        {
            return None;
        }
        r.reported = true;
        Some(v.span(assigned, assigned))
    }
}

fn identity(v: Tokens<'_>, i: usize) -> Option<Span> {
    let left = i.wrapping_sub(1);
    let right = i + 1;
    if !v.atom(left) || !v.atom(right)
        || !matches!(v.at(i + 2), ";" | ")" | "," | "}" | "")
        || !matches!(v.prev(left), "" | "=" | "(" | "," | "{" | "return")
    {
        return None;
    }
    let a = v.uint(left);
    let b = v.uint(right);
    let useless = match v.at(i) {
        "+" => a == Some(0) || b == Some(0),
        "-" => b == Some(0),
        "*" => a == Some(1) || b == Some(1),
        "/" => b == Some(1),
        _ => false,
    };
    useless.then(|| v.span(left, right))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Compare {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

use Compare::{Eq, Ge, Gt, Le, Lt, Ne};

fn comparison(v: Tokens<'_>, start: usize) -> Option<(Compare, usize)> {
    let eq = v.pair(start, v.at(start), "=");
    let op = match (v.at(start), eq) {
        ("<", false) => Lt,
        ("<", true) => Le,
        (">", false) => Gt,
        (">", true) => Ge,
        ("=", true) => Eq,
        ("!", true) => Ne,
        _ => return None,
    };
    Some((op, start + 1 + usize::from(eq)))
}

fn comparisons(v: Tokens<'_>, i: usize) -> Option<(usize, Compare, usize, Compare, usize)> {
    if !v.pair(i, "&", "&") && !v.pair(i, "|", "|") {
        return None;
    }
    let width = usize::from(v.is(i.wrapping_sub(2), "="));
    let left = i.checked_sub(3 + width)?;
    let (a, rhs) = comparison(v, left + 1)?;
    let (b, end) = comparison(v, i + 3)?;
    if rhs != i - 1 || !v.atom(left) || !v.atom(rhs) || !v.atom(i + 2) || !v.atom(end)
        || !matches!(v.at(end + 1), "{" | ")" | ";" | "}" | "")
        || !matches!(v.prev(left), "if" | "while" | "=" | "(" | "{" | "return" | "")
    {
        return None;
    }
    Some((left, a, rhs, b, end))
}

fn double_comparison(v: Tokens<'_>, i: usize) -> Option<Span> {
    let (left, a, rhs, b, end) = comparisons(v, i)?;
    if !v.is(i + 2, v.at(left)) || !v.is(end, v.at(rhs)) {
        return None;
    }
    let simplify = if v.is(i, "|") {
        matches!((a, b), (Eq, Lt | Gt) | (Lt | Gt, Eq) | (Lt, Gt) | (Gt, Lt))
    } else {
        matches!((a, b), (Ne, Le | Ge) | (Le | Ge, Ne))
    };
    simplify.then(|| v.span(left, end))
}

fn range_comparison(check: Check, v: Tokens<'_>, i: usize) -> Option<Span> {
    let (left, a, rhs, b, end) = comparisons(v, i)?;
    if !v.is(i, "&") {
        return None;
    }
    if !matches!(b, Lt | Le) {
        return None;
    }
    let (lo, variable) = match a {
        Ge => (rhs, left),
        Le => (left, rhs),
        Lt | Gt | Eq | Ne => return None,
    };
    if !v.ident(variable) || !v.is(i + 2, v.at(variable)) {
        return None;
    }
    let hi = end;
    let inclusive = b == Le;
    let ascii = inclusive && matches!((v.at(lo), v.at(hi)),
        ("'a'", "'z'") | ("'A'", "'Z'") | ("'0'", "'9'")
        | ("b'a'", "b'z'") | ("b'A'", "b'Z'") | ("b'0'", "b'9'"));
    let lint = if ascii { Check::AsciiCheck } else { Check::RangeContains };
    let numeric = v.uint(lo).zip(v.uint(hi)).is_some_and(|(lo, hi)| lo < hi);
    (check == lint && (ascii || numeric)).then(|| v.span(left, end))
}

fn vec_push(v: Tokens<'_>, i: usize) -> Option<Span> {
    let name = i + 2;
    if !v.is(i + 1, "mut") || !v.ident(name) || !v.is(i + 3, "=")
        || !v.is(i + 4, "Vec") || !v.pair(i + 5, ":", ":")
        || !v.is(i + 7, "new") || !v.is(i + 8, "(") || !v.is(i + 9, ")")
        || !v.is(i + 10, ";") || !v.is(i + 11, v.at(name))
        || !v.is(i + 12, ".") || !v.is(i + 13, "push") || !v.is(i + 14, "(")
    {
        return None;
    }
    let end = v.close(i + 14)?;
    v.is(end + 1, ";").then(|| v.span(i, end + 1))
}

fn approx_constant(s: &str) -> bool {
    use core::f64::consts::{
        E, FRAC_1_PI, FRAC_1_SQRT_2, FRAC_2_PI, FRAC_2_SQRT_PI, FRAC_PI_2, FRAC_PI_3,
        FRAC_PI_4, FRAC_PI_6, FRAC_PI_8, LN_2, LN_10, LOG2_10, LOG2_E, LOG10_2, LOG10_E,
        PI, SQRT_2, TAU,
    };
    const CONSTANTS: &[f64] = &[PI, TAU, FRAC_PI_2, FRAC_PI_3, FRAC_PI_4,
        FRAC_PI_6, FRAC_PI_8, FRAC_1_PI, FRAC_2_PI, FRAC_2_SQRT_PI, SQRT_2,
        FRAC_1_SQRT_2, E, LOG2_E, LOG10_E, LN_2, LN_10, LOG2_10, LOG10_2];
    let s = s.strip_suffix("f32").or_else(|| s.strip_suffix("f64")).unwrap_or(s);
    let Some((_, fraction)) = s.split_once('.') else { return false };
    if !(3..=15).contains(&fraction.len()) || !fraction.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    let Ok(value) = s.parse::<f64>() else { return false };
    let unit = (0..fraction.len()).fold(1.0, |unit, _| unit * 0.1);
    CONSTANTS.iter().any(|&constant| constant - value >= -0.5 * unit && constant - value < unit)
}

fn excessive_precision(v: Tokens<'_>, i: usize) -> bool {
    let Some((value, f32)) = v.float(i) else { return false };
    let s = v.at(i);
    let mantissa = s.strip_suffix("f32").or_else(|| s.strip_suffix("f64")).unwrap_or(s)
        .split(['e', 'E']).next().unwrap_or("");
    let mut digits = 0;
    let mut significant = 0;
    for b in mantissa.bytes().filter(u8::is_ascii_digit) {
        if digits != 0 || b != b'0' {
            digits += 1;
        }
        if b != b'0' {
            significant = digits;
        }
    }
    if f32 {
        // Round-to-nearest overflows at half a spacing above the largest finite f32.
        let max = f64::from(f32::MAX);
        let previous = f64::from(f32::from_bits(f32::MAX.to_bits() - 1));
        let overflow = max + (max - previous) * 0.5;
        significant > 9 && value.abs() < overflow
    } else {
        significant > 17 && value.is_finite()
    }
}
