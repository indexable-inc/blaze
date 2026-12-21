//! blaze-2026.11 source targets. Reuse the indexer's lexer,
//! delimiter pairs and cfg evaluator. Offsets are half-open UTF-8 byte spans.
#![blaze::sans_io]

use super::{Token, at, ident, keyword, lex, seek};
use crate::json::{self, Value, list, object, of, text};
use std::collections::BTreeSet;

mod llm;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum FailureClass {
    MacroRules,
    LegacyAllocator,
    NarrowingAs,
    ProductionPanic,
    LossyMapErr,
    EnumWildcard,
    GlobImport,
    LegacyEffectAttr,
    ReversedSyntaxSugar,
    AmbiguousPositionalArgs,
    UncheckedIntArith,
    LegacyFormattingOrGuard,
}

impl FailureClass {
    pub const ALL: [Self; 12] = [
        Self::MacroRules,
        Self::LegacyAllocator,
        Self::NarrowingAs,
        Self::ProductionPanic,
        Self::LossyMapErr,
        Self::EnumWildcard,
        Self::GlobImport,
        Self::LegacyEffectAttr,
        Self::ReversedSyntaxSugar,
        Self::AmbiguousPositionalArgs,
        Self::UncheckedIntArith,
        Self::LegacyFormattingOrGuard,
    ];

    pub const fn rule(self) -> &'static str {
        match self {
            Self::MacroRules => "macro-rules",
            Self::LegacyAllocator => "legacy-allocator",
            Self::NarrowingAs => "narrowing-as",
            Self::ProductionPanic => "production-panic",
            Self::LossyMapErr => "lossy-map-err",
            Self::EnumWildcard => "enum-wildcard",
            Self::GlobImport => "glob-import",
            Self::LegacyEffectAttr => "legacy-effect-attr",
            Self::ReversedSyntaxSugar => "reversed-syntax-sugar",
            Self::AmbiguousPositionalArgs => "ambiguous-positional-args",
            Self::UncheckedIntArith => "unchecked-int-arith",
            Self::LegacyFormattingOrGuard => "legacy-formatting-or-guard",
        }
    }

    fn action(self) -> &'static str {
        match self {
            Self::MacroRules => "replace declarative macro with typed code",
            Self::LegacyAllocator => "migrate to a supported allocator shape",
            Self::NarrowingAs => "prove range and use checked conversion",
            Self::ProductionPanic => "handle failure explicitly",
            Self::LossyMapErr => "preserve the original error",
            Self::EnumWildcard => "enumerate remaining variants explicitly",
            Self::GlobImport => "import referenced names explicitly",
            Self::LegacyEffectAttr => "declare effects on the signature",
            Self::ReversedSyntaxSugar => "spell out the expression",
            Self::AmbiguousPositionalArgs => "name adjacent arguments with matching types",
            Self::UncheckedIntArith => "prove the interval or use checked arithmetic",
            Self::LegacyFormattingOrGuard => "use standard formatting or container types",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct SourceFinding {
    pub item_id: String,
    pub def_hash: String,
    pub rule: String,
    pub item_target: String,
    pub path: String,
    pub recommended_action: String,
    pub gain: f64,
    pub cost: usize,
}

impl SourceFinding {
    pub(crate) fn visible_in_test(&self) -> bool {
        if self.rule != FailureClass::ProductionPanic.rule() {
            return self.rule == FailureClass::GlobImport.rule();
        }
        let tokens = lex(&self.item_target);
        tokens.last().is_some_and(|last| {
            last.text == ")"
                && last.mate > 0
                && matches!(at(&tokens, last.mate - 1), "unwrap" | "expect")
        })
    }

    pub(crate) fn row(&self) -> Value {
        object([
            ("item_id", text(&self.item_id)),
            ("kind", text("origin")),
            ("def_hash", text(&self.def_hash)),
            ("rule", text(&self.rule)),
            ("item_target", text(&self.item_target)),
            ("paths", list([text(&self.path)])),
            ("recommended_action", text(&self.recommended_action)),
            ("gain", of(&self.gain)),
            ("cost", of(&self.cost)),
        ])
    }
}

pub(crate) fn worklist(findings: &[SourceFinding]) -> Value {
    object([("items", list(findings.iter().map(SourceFinding::row)))])
}

pub fn findings_worklist_json(findings: &[SourceFinding]) -> String {
    json::to_string(&worklist(findings))
}

/// Scan a single source snapshot without reading the filesystem.
pub fn scan_source(path: &str, source: &str) -> Result<Vec<SourceFinding>, String> {
    scan(path, source, &lex(source))
}

struct Hit {
    first: usize,
    end: usize,
    class: FailureClass,
}

fn close(tokens: &[Token<'_>], open: usize) -> Option<usize> {
    let end = tokens.get(open)?.mate;
    (end > open).then_some(end)
}

// The contents of an unexpanded macro need not even be Rust expressions.
pub(super) fn macro_end(tokens: &[Token<'_>], i: usize) -> Option<usize> {
    let name = at(tokens, i);
    if !ident(name) || keyword(name) || at(tokens, i + 1) != "!" {
        return None;
    }
    close(tokens, i + 2 + usize::from(name == "macro_rules"))
}

fn path_start(tokens: &[Token<'_>], mut i: usize) -> usize {
    while i > 0 && at(tokens, i - 1) == "::" {
        i -= 1;
        if i == 0 || !ident(at(tokens, i - 1)) {
            break;
        }
        let segment = at(tokens, i - 1);
        if keyword(segment) && !matches!(segment, "crate" | "self" | "super" | "Self") {
            break;
        }
        i -= 1;
    }
    i
}

fn turbofish_start(tokens: &[Token<'_>], mut end: usize) -> Option<usize> {
    let mut depth = 1usize;
    while let Some(i) = end.checked_sub(1) {
        let t = tokens.get(i)?;
        if t.text == ">" {
            depth += 1;
        } else if t.text == "<" {
            depth -= 1;
            if depth == 0 {
                let prev = i.checked_sub(1)?;
                return (at(tokens, prev) == "::").then_some(prev);
            }
        } else if matches!(t.text, ";" | "=" | "{") {
            break;
        }
        end = t.mate.min(i);
    }
    None
}

// Walk back over postfix projections, calls, indexing and qualified names.
// Stop before binary operators or expression-introducing keywords.
fn receiver(tokens: &[Token<'_>], mut end: usize) -> Option<usize> {
    loop {
        let i = end.checked_sub(1)?;
        let token = tokens.get(i)?;
        if token.text == "?" {
            end = i;
            continue;
        }
        let mut first = token.mate.min(i);
        if token.text == "}" {
            first = block_start(tokens, first)?;
        }
        let Some(prev) = first.checked_sub(1) else {
            return Some(first);
        };
        let before = at(tokens, prev);
        if first < i && before == "!" && prev > 0 && macro_end(tokens, prev - 1) == Some(i) {
            return Some(path_start(tokens, prev - 1));
        } else if matches!(before, "." | "::") {
            end = prev;
        } else if first < i
            && before == ">"
            && let Some(start) = turbofish_start(tokens, prev)
        {
            end = start;
        } else if first < i
            && ((ident(before) && !keyword(before))
                || matches!(before, ")" | "]" | "?" | "Self" | "self"))
        {
            end = first;
        } else {
            return Some(first);
        }
    }
}

// Include the scrutinee of a match or the entire if/else chain.
fn block_start(tokens: &[Token<'_>], mut open: usize) -> Option<usize> {
    let mut pos = open;
    while let Some(prev) = pos.checked_sub(1) {
        let token = tokens[prev];
        if token.text == "match" {
            return Some(prev);
        }
        if matches!(token.text, ";" | "{" | "(" | "[" | "}" | "=" | "=>" | "," | "else") {
            break;
        }
        pos = token.mate.min(prev);
    }
    while open > 0 && at(tokens, open - 1) == "else" {
        let then_end = open.checked_sub(2)?;
        if at(tokens, then_end) != "}" {
            return None;
        }
        let mut pos = tokens[then_end].mate;
        loop {
            let prev = pos.checked_sub(1)?;
            let token = tokens[prev];
            if token.text == "if" {
                open = prev;
                break;
            }
            if matches!(token.text, ";" | "{" | "(" | "[") {
                return None;
            }
            pos = token.mate.min(prev);
        }
    }
    Some(open)
}

// A bare block in operand position can be followed by a binary operator.
// After a statement block, the same token starts a fresh unary expression.
fn value_block(tokens: &[Token<'_>], end: usize) -> bool {
    let Some(open) = block_start(tokens, tokens[end].mate) else {
        return false;
    };
    open < end && open > 0 && matches!(
        at(tokens, open - 1),
        "=" | "(" | "[" | "," | "return" | "=>" | "+" | "-" | "*" | "/" | "%"
            | "&" | "|" | "^" | "&&" | "||" | "==" | "!=" | "<" | ">" | "<=" | ">="
            | "<<" | ">>"
    )
}

fn cast_start(tokens: &[Token<'_>], mut end: usize) -> Option<usize> {
    let mut first = receiver(tokens, end)?;
    while first > 0 && at(tokens, first - 1) == "as" {
        end = first - 1;
        first = receiver(tokens, end)?;
    }
    // Unary operators bind more tightly than casts. A negative literal must
    // never be submitted for proof as a positive literal with the same digits.
    while first > 0 && matches!(at(tokens, first - 1), "-" | "!" | "*" | "&") {
        if first >= 2 {
            let before = at(tokens, first - 2);
            if (ident(before) && !keyword(before))
                || matches!(before, ")" | "]" | "?" | "self" | "true" | "false")
                || (before == "}" && value_block(tokens, first - 2))
                || before.starts_with(|c: char| c.is_ascii_digit())
            {
                break;
            }
        }
        first -= 1;
    }
    Some(first)
}

// Return a byte boundary, since the last token may also contain an outer
// type's closing angle or the assignment operator.
fn legacy_type_end(tokens: &[Token<'_>], i: usize) -> Option<usize> {
    let name = at(tokens, i);
    let open = i + 1 + usize::from(at(tokens, i + 1) == "::");
    let generic = at(tokens, open) == "<";
    if !matches!(
        name,
        "Vec" | "GuardedVec" | "LinearGuard" | "CapVec" | "ABox"
    ) && !name.starts_with("Frame")
        && !name.starts_with("Unmanaged")
    {
        return None;
    }
    if !generic {
        return (name != "Vec").then_some(tokens.get(i)?.end);
    }
    let mut depth = 1usize;
    let mut pos = open + 1;
    let mut args = 0usize;
    let mut arg_start = pos;
    while let Some(t) = tokens.get(pos) {
        let closers = super::generic_closers(t.text);
        if closers >= depth {
            args += usize::from(pos > arg_start);
            return (name != "Vec" || args == 2).then_some(t.start + depth);
        }
        if t.text == "<" {
            depth += 1;
        } else if t.text == "," && depth == 1 {
            if pos == arg_start {
                return None;
            }
            args += 1;
            arg_start = pos + 1;
        } else if t.text == ";" || (depth == 1 && t.text == "=") || t.mate < pos {
            return None;
        } else {
            depth -= closers;
        }
        pos = t.mate + 1;
    }
    None
}

fn variant_path(tokens: &[Token<'_>], sep: usize) -> bool {
    let owner = at(tokens, sep.saturating_sub(1));
    let label = at(tokens, sep + 1);
    super::starts_with_upper(owner)
        && super::starts_with_upper(label)
        && at(tokens, sep + 2) != "::"
        && label.chars().any(char::is_lowercase)
}

// Walk visible blocks from innermost to outermost. Jump over completed
// groups, respect local shadowing, and stop at the owning function's params.
fn enum_binding(tokens: &[Token<'_>], mut pos: usize, name: &str, enums: &BTreeSet<&str>) -> bool {
    while let Some(prev) = pos.checked_sub(1) {
        let t = tokens[prev];
        pos = t.mate.min(prev);
        if t.text == "let" {
            let binding = prev + 1 + usize::from(at(tokens, prev + 1) == "mut");
            if at(tokens, binding) == name {
                return at(tokens, binding + 1) == ":" && enums.contains(at(tokens, binding + 2));
            }
        }
        if t.text != "{" {
            continue;
        }
        let mut header = prev;
        while let Some(k) = header.checked_sub(1) {
            let part = tokens[k];
            if matches!(part.text, ";" | "{" | "}" | "let" | "=") {
                break;
            }
            if part.text == "fn" && ident(at(tokens, k + 1)) {
                let params = seek(tokens, k + 2, prev, &["("]);
                if params == prev {
                    return false;
                }
                let mut finite = false;
                super::parts(tokens, params, |_, param| {
                    let n = usize::from(at(param, 0) == "mut");
                    if at(param, n) == name && at(param, n + 1) == ":" {
                        finite = enums.contains(at(param, n + 2));
                    }
                });
                return finite;
            }
            header = part.mate.min(k);
        }
    }
    false
}

// A wildcard alone is insufficient evidence. Require enum patterns at this
// match level, or a scrutinee explicitly typed as a locally declared enum.
fn wildcard(tokens: &[Token<'_>], i: usize, enums: &BTreeSet<&str>) -> Option<usize> {
    let open = seek(tokens, i + 1, tokens.len(), &["{", ";"]);
    if at(tokens, open) != "{" {
        return None;
    }
    let end = close(tokens, open)?;
    let mut arm = open + 1;
    let mut finite = false;
    let mut wildcard = false;
    let mut pattern = true;
    while arm < end {
        let t = tokens.get(arm)?;
        if pattern {
            if t.text == "_" && at(tokens, arm + 1) == "=>" {
                wildcard = true;
            }
            if (matches!(t.text, "Some" | "None" | "Ok" | "Err") && at(tokens, arm - 1) != "::")
                || (t.text == "::" && variant_path(tokens, arm))
            {
                finite = true;
            }
        }
        if matches!(t.text, "=>" | "if") {
            pattern = false;
        } else if matches!(t.text, "," | "{") {
            pattern = true;
        }
        arm = t.mate.max(arm) + 1;
    }
    if wildcard && !finite && open == i + 2 {
        let name = at(tokens, i + 1);
        finite = enum_binding(tokens, i, name, enums);
    }
    (finite && wildcard).then_some(end)
}

// A pointer-sized integer has no portable fixed width, so retain conversions
// involving usize/isize for review unless the types are identical.
fn numeric_type(name: &str) -> Option<(char, u16)> {
    let kind = name.chars().next()?;
    let width = name.get(1..)?;
    match (kind, width) {
        ('u' | 'i', "size") => Some((kind, 0)),
        ('u' | 'i', "8" | "16" | "32" | "64" | "128") | ('f', "32" | "64") => {
            Some((kind, width.parse().ok()?))
        }
        _other => None,
    }
}

fn cast_may_lose(tokens: &[Token<'_>], i: usize, target: &str) -> bool {
    let Some((to, bits)) = numeric_type(target) else {
        return false;
    };
    let Some(last) = i.checked_sub(1) else {
        return false;
    };
    let operand = at(tokens, last);
    let source = if last > 0 && at(tokens, last - 1) == "as" {
        numeric_type(operand)
    } else if operand.starts_with(|c: char| c.is_ascii_digit()) {
        // Hex digits such as the f in 0xff32 are not floating-point suffixes.
        let prefixes = if operand.starts_with("0x") {
            "ui"
        } else {
            "uif"
        };
        operand
            .rfind(|c: char| prefixes.contains(c))
            .and_then(|start| numeric_type(&operand[start..]))
    } else {
        None
    };
    let Some((from, width)) = source else {
        return true;
    };
    if width == 0 || bits == 0 {
        return (from, width) != (to, bits);
    }
    if from == to {
        return width > bits;
    }
    if to == 'f' {
        return width > if bits == 32 { 24 } else { 53 };
    }
    !(from == 'u' && to == 'i' && width < bits)
}

fn discards_error(tokens: &[Token<'_>], mut first: usize) -> bool {
    if at(tokens, first) == "async" {
        first += 1;
    }
    if at(tokens, first) == "move" {
        first += 1;
    }
    at(tokens, first) == "|" && at(tokens, first + 1) == "_" && at(tokens, first + 2) == "|"
}

// Starting at the first segment after Option:: or Result::, consume at
// most one turbofish. Skip delimited const arguments and nested types.
fn associated_panic_end(tokens: &[Token<'_>], mut pos: usize) -> Option<usize> {
    if at(tokens, pos) == "<" {
        let mut depth = 1usize;
        pos += 1;
        while depth > 0 {
            let t = tokens.get(pos)?;
            if t.mate < pos || matches!(t.text, ";" | ">=" | ">>=") {
                return None;
            }
            if t.text == "<" {
                depth += 1;
            } else {
                depth = depth.checked_sub(super::generic_closers(t.text))?;
            }
            pos = t.mate + 1;
        }
        if at(tokens, pos) != "::" {
            return None;
        }
        pos += 1;
    }
    if !matches!(at(tokens, pos), "unwrap" | "expect") || at(tokens, pos + 1) != "(" {
        return None;
    }
    close(tokens, pos + 1)
}

fn detect(tokens: &[Token<'_>], i: usize, enums: &BTreeSet<&str>) -> Option<Hit> {
    let word = at(tokens, i);
    let next = at(tokens, i + 1);
    let arg = at(tokens, i + 2);
    let (first, last, class) = match word {
        "macro_rules" if next == "!" => (i, close(tokens, i + 3)?, FailureClass::MacroRules),
        "as" if cast_may_lose(tokens, i, next) => {
            (cast_start(tokens, i)?, i + 1, FailureClass::NarrowingAs)
        }
        "." if matches!(next, "unwrap" | "expect") && arg == "(" => (
            receiver(tokens, i)?,
            close(tokens, i + 2)?,
            FailureClass::ProductionPanic,
        ),
        "Option" | "Result" if next == "::" => (
            path_start(tokens, i),
            associated_panic_end(tokens, i + 2)?,
            FailureClass::ProductionPanic,
        ),
        "panic" | "todo" | "unimplemented" | "unreachable" if next == "!" => (
            path_start(tokens, i),
            close(tokens, i + 2)?,
            FailureClass::ProductionPanic,
        ),
        "." if next == "map_err" && arg == "(" && discards_error(tokens, i + 3) => (
            receiver(tokens, i)?,
            close(tokens, i + 2)?,
            FailureClass::LossyMapErr,
        ),
        "match" if i == 0 || at(tokens, i - 1) != "." => {
            (i, wildcard(tokens, i, enums)?, FailureClass::EnumWildcard)
        }
        "format_into" | "format_in" if next == "!" => (
            path_start(tokens, i),
            close(tokens, i + 2)?,
            FailureClass::LegacyFormattingOrGuard,
        ),
        "LinearGuard" | "GuardedVec" | "CapVec" | "ABox" => {
            return Some(Hit {
                first: i,
                end: legacy_type_end(tokens, i)?,
                class: FailureClass::LegacyFormattingOrGuard,
            });
        }
        _name => {
            return Some(Hit {
                first: i,
                end: legacy_type_end(tokens, i)?,
                class: FailureClass::LegacyAllocator,
            });
        }
    };
    Some(Hit {
        first,
        end: tokens.get(last)?.end,
        class,
    })
}

// Attributes can gate complete modules as well as individual statements.
// Skip whole delimiter groups even when nested expressions contain commas.
fn after_test_item(tokens: &[Token<'_>], mut i: usize) -> usize {
    if matches!(
        at(tokens, i),
        "pub"
            | "fn"
            | "enum"
            | "type"
            | "impl"
            | "struct"
            | "mod"
            | "trait"
            | "const"
            | "async"
            | "unsafe"
    ) {
        i = seek(tokens, i, tokens.len(), &[";", "{"]);
        if i > 0
            && at(tokens, i - 1) == "!"
            && at(tokens, i) == "{"
            && let Some(end) = close(tokens, i)
            && matches!(at(tokens, end + 1), "{" | "where" | ";")
        {
            i = seek(tokens, end + 1, tokens.len(), &[";", "{"]);
        }
    }
    while let Some(t) = tokens.get(i) {
        if t.mate < i {
            break;
        }
        i = t.mate + 1;
        if matches!(t.text, "{" | "," | ";") {
            break;
        }
    }
    i
}

pub(super) fn scan(
    path: &str,
    source: &str,
    tokens: &[Token<'_>],
) -> Result<Vec<SourceFinding>, String> {
    if path.contains('\0') || path.starts_with('/') || path.split('/').any(|p| p == "..") {
        return Err(format!("invalid source path {path:?}"));
    }
    let path = path
        .split('/')
        .filter(|p| !matches!(*p, "." | ""))
        .collect::<Vec<_>>()
        .join("/");
    if path.is_empty() {
        return Err("empty source path".into());
    }
    let mut rows = Vec::new();
    for Hit { first, end, class } in llm::collect(tokens) {
        let start = tokens.get(first).ok_or("invalid target start")?.start;
        let target = source.get(start..end).ok_or("invalid target span")?;
        let rule = class.rule();
        let item_id = format!("{path}:{start}..{end}");
        let hash = crate::identity::rewrite(&item_id, rule, target)?;
        rows.push(SourceFinding {
            item_id,
            def_hash: hash,
            rule: rule.into(),
            item_target: target.into(),
            path: path.clone(),
            recommended_action: class.action().into(),
            gain: 1.0,
            cost: 1,
        });
    }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::{BTreeSet, findings_worklist_json, scan_source};

    #[test]
    fn precise_worklist_for_all_classes() {
        assert_eq!(check_precise_worklist_for_all_classes(), Ok(()));
    }

    fn check_precise_worklist_for_all_classes() -> Result<(), String> {
        let source = r#"
            macro_rules! seven { () => { 7 } }
            enum E { A, B }
            type Buffer = Vec<Result<A, B>, Global>;
            fn inspect(x: E, r: Result<u8, E>) {
                let n = 7 as u8;
                let v = Some(7).unwrap();
                let e = r.map_err(|_| 7);
                match x { E::A => 1, _ => 2 }
            }
        "#;
        let path = "src/check.rs";
        let findings = scan_source("./src//check.rs", source)?;
        let expected = [
            ("macro-rules", "macro_rules! seven { () => { 7 } }"),
            ("legacy-allocator", "Vec<Result<A, B>, Global>"),
            ("narrowing-as", "7 as u8"),
            ("production-panic", "Some(7).unwrap()"),
            ("lossy-map-err", "r.map_err(|_| 7)"),
            ("enum-wildcard", "match x { E::A => 1, _ => 2 }"),
        ];
        assert_eq!(findings.len(), expected.len());
        for (row, (rule, target)) in findings.iter().zip(expected) {
            let start = source.find(target).ok_or("missing target")?;
            let id = format!("{path}:{start}..{}", start + target.len());
            assert_eq!(row.item_id, id);
            assert_eq!(row.rule, rule);
            assert_eq!(row.item_target, target);
            let mut key = b"blaze-2026.11\0".to_vec();
            for part in [id.as_str(), rule, target] {
                let len = u64::try_from(part.len()).map_err(|e| e.to_string())?;
                key.extend_from_slice(&len.to_le_bytes());
                key.extend_from_slice(part.as_bytes());
            }
            assert_eq!(row.def_hash, crate::identity::digest(&key)?);
        }
        let audit = crate::audit_sources(&[(path, source)])?;
        assert_eq!(audit.findings, findings);
        let payload = audit.to_all_findings_worklist_json()?;
        assert_eq!(payload, findings_worklist_json(&findings));
        assert_eq!(payload, findings_worklist_json(&scan_source(path, source)?));
        assert!(scan_source("../outside.rs", source).is_err());
        Ok(())
    }

    #[test]
    fn skip_trivia_tests_non_enum_matches_and_single_arg_vecs() {
        assert_eq!(
            check_skip_trivia_tests_non_enum_matches_and_single_arg_vecs(),
            Ok(())
        );
    }

    fn check_skip_trivia_tests_non_enum_matches_and_single_arg_vecs() -> Result<(), String> {
        let source = r###"
            // Vec<T, A> macro_rules! a { () => {} }
            /* outer /* panic!() */ FrameVec */
            const S: &str = r##"v.unwrap() as u8"##;
            #[cfg(all(unix, test))] mod tests { fn check() { todo!() } }
            #[test] fn check() { unimplemented!() }
            fn f(x: u32) {
                #[cfg(test)] { panic!("ignore"); }
                let _ = "r.map_err(|_| f())";
                let _ = Vec::<(u8, u8)>::new();
                let v: Vec<Result<u8, u32>,> = make();
                match x { 0 => Some(1), _ => None };
            }
        "###;
        assert!(scan_source("a.rs", source)?.is_empty());
        assert!(scan_source("b.bl", "#![cfg(test)] fn f() { panic!() }")?.is_empty());
        Ok(())
    }

    #[test]
    fn all_production_shapes_have_distinct_spans() {
        assert_eq!(check_all_production_shapes_have_distinct_spans(), Ok(()));
    }

    fn check_all_production_shapes_have_distinct_spans() -> Result<(), String> {
        let source = r#"
            #[cfg(not(test))]
            fn run(x: UnmanagedList<u8>, y: FrameVec<usize>) {
                x.expect("reason"); panic!(); todo!(); unimplemented!(); unreachable!();
                y.unwrap(); y.unwrap();
                let _ = (x as i16, y as usize, y as isize);
            }
        "#;
        let rows = scan_source("a.rs", source)?;
        assert_eq!(rows.len(), 12);
        assert_eq!(
            rows.iter()
                .map(|r| &r.def_hash)
                .collect::<BTreeSet<_>>()
                .len(),
            rows.len()
        );
        Ok(())
    }

    #[test]
    fn captures_typed_error_receiver() {
        assert_eq!(check_captures_typed_error_receiver(), Ok(()));
    }

    fn check_captures_typed_error_receiver() -> Result<(), String> {
        let expression = "Ok::<_, ()>(7).map_err(|_| 1i32)";
        let rows = scan_source("x.rs", &format!("fn f() {{ let _ = {expression}; }}"))?;
        assert!(matches!(rows.as_slice(), [r] if r.item_target == expression));
        Ok(())
    }

    #[test]
    fn cast_operands_retain_prefix_and_postfix_operators() {
        assert_eq!(
            check_cast_operands_retain_prefix_and_postfix_operators(),
            Ok(())
        );
    }

    fn check_cast_operands_retain_prefix_and_postfix_operators() -> Result<(), String> {
        let rows = scan_source(
            "x.rs",
            r#"
            #[cfg(test)] fn ignored<A, B>() { panic!() }
            fn f() { let a = -7 as u8; let b = r.f()[0] as u32 as u16; }
        "#,
        )?;
        let targets: Vec<_> = rows.iter().map(|r| r.item_target.as_str()).collect();
        assert_eq!(
            targets,
            ["-7 as u8", "r.f()[0] as u32", "r.f()[0] as u32 as u16"]
        );
        Ok(())
    }
}

#[cfg(test)]
mod expression_regressions {
    use super::scan_source;

    fn check(source: &str, expected: &[(&str, &str)]) {
        let rows = scan_source("src/lib.rs", source);
        assert!(rows.is_ok());
        if let Ok(hits) = rows {
            let actual: Vec<_> = hits
                .iter()
                .map(|hit| (hit.rule.as_str(), hit.item_target.as_str()))
                .collect();
            assert_eq!(actual.as_slice(), expected);
        }
    }

    #[test]
    fn assertion_arguments_are_scanned_in_inline_and_external_tests() {
        for name in [
            "assert",
            "assert_eq",
            "assert_ne",
            "debug_assert",
            "debug_assert_eq",
            "debug_assert_ne",
        ] {
            let args = if matches!(name, "assert" | "debug_assert") {
                r#"x.unwrap() == y.expect("msg")"#
            } else {
                r#"x.unwrap(), y.expect("msg")"#
            };
            let body = format!("fn t() {{ {name}!({args}); stringify!(z.unwrap()); }}");
            let expected = [
                ("production-panic", "x.unwrap()"),
                ("production-panic", r#"y.expect("msg")"#),
            ];
            check(&format!("#[test] {body}"), &expected);
            let audit = crate::audit_sources(&[
                ("src/lib.rs", "#[cfg(test)] mod tests;"),
                ("src/tests.rs", body.as_str()),
            ]);
            assert!(audit.is_ok());
            if let Ok(report) = audit {
                let targets: Vec<_> = report.findings.iter()
                    .map(|row| (row.rule.as_str(), row.item_target.as_str()))
                    .collect();
                assert_eq!(targets.as_slice(), &expected);
            }
        }
    }

    #[test]
    fn associated_panics_accept_only_a_complete_turbofish() {
        check(
            r#"#[test] fn t() {
                Option::<u8>::unwrap(x);
                Result::<u8, E>::expect(x, "msg");
                core::option::Option::<Vec<u8>>::unwrap(x);
                Option::<u8>::unwrap_or(x, 1);
                Result::<u8, E>::ok(x);
            }"#,
            &[
                ("production-panic", "Option::<u8>::unwrap(x)"),
                ("production-panic", r#"Result::<u8, E>::expect(x, "msg")"#),
                ("production-panic", "core::option::Option::<Vec<u8>>::unwrap(x)"),
            ],
        );
    }

    #[test]
    fn opaque_macro_arguments_are_not_executable() {
        check(
            r#"const S: &str = stringify!(7 as u8);
               path::quote! { panic!(); Some(1).unwrap(); }
               macro_rules! example { () => { todo!() } }
               panic!("{}", 7 as u8);"#,
            &[
                ("macro-rules", "macro_rules! example { () => { todo!() } }"),
                ("production-panic", r#"panic!("{}", 7 as u8)"#),
            ],
        );
    }

    #[test]
    fn macro_receivers_and_panic_paths_retain_exact_spans() {
        check(
            "fn f() { vec![Some(1)][0].unwrap(); core::panic!(); std::panic!(); }",
            &[
                ("production-panic", "vec![Some(1)][0].unwrap()"),
                ("production-panic", "core::panic!()"),
                ("production-panic", "std::panic!()"),
            ],
        );
    }

    #[test]
    fn widening_literals_are_safe_but_lossy_or_unknown_casts_remain() {
        check(
            "fn f() { (1u8 as u64, 1u16 as u32, 1i8 as i32, 1u8 as i16,
                       1.5f32 as f64, 1.5f64 as f32, 1u64 as usize, 1usize as u32,
                       1i32 as u32, 1u32 as i32, n as u8, 1u64 as u16); }",
            &[
                ("narrowing-as", "1.5f64 as f32"),
                ("narrowing-as", "1u64 as usize"),
                ("narrowing-as", "1usize as u32"),
                ("narrowing-as", "1i32 as u32"),
                ("narrowing-as", "1u32 as i32"),
                ("narrowing-as", "n as u8"),
                ("narrowing-as", "1u64 as u16"),
            ],
        );
    }

    #[test]
    fn associated_panics_and_modified_error_closures() {
        check(
            r#"fn f() { Option::unwrap(x); Result::unwrap(x);
               Option::expect(x, "a"); Result::expect(x, "b");
               r.map_err(move |_| 1); r.map_err(async move |_| 2);
               r.map_err(async |_| 3); r.map_err(move |e| e); }"#,
            &[
                ("production-panic", "Option::unwrap(x)"),
                ("production-panic", "Result::unwrap(x)"),
                ("production-panic", r#"Option::expect(x, "a")"#),
                ("production-panic", r#"Result::expect(x, "b")"#),
                ("lossy-map-err", "r.map_err(move |_| 1)"),
                ("lossy-map-err", "r.map_err(async move |_| 2)"),
                ("lossy-map-err", "r.map_err(async |_| 3)"),
            ],
        );
    }
}

#[cfg(test)]
mod enum_and_allocator_regressions {
    use super::scan_source;

    fn targets(source: &str) -> Result<Vec<String>, String> {
        Ok(scan_source("src/lib.rs", source)?
            .into_iter()
            .map(|row| row.item_target)
            .collect())
    }

    #[test]
    fn constants_and_primitive_paths_are_not_variant_evidence() {
        let source = r#"
            fn inspect(n: u8) {
                match n { u8::MAX => 1, _ => 0 };
                match n { usize::BITS => 1, _ => 0 };
                match n { Limits::MAX_COUNT => 1, _ => 0 };
                match n { i32::Constant => 1, _ => 0 };
                match n { u64::Some => 1, _ => 0 };
            }
        "#;
        assert_eq!(targets(source), Ok(Vec::new()));
    }

    #[test]
    fn only_visible_enum_annotations_count() {
        let source = r#"
            enum State { On, Off }
            fn earlier(n: State) { match n { On => 1, _ => 0 } }
            fn later(n: u8) {
                match n { 0 => 1, _ => 0 };
                { let n: State = make(); match n { Off => 2, _ => 3 } }
                match n { 1 => 0, _ => 1 };
            }
            fn shadow(n: State) {
                let n = 2;
                match n { 2 => 0, _ => 1 };
            }
        "#;
        assert_eq!(
            targets(source),
            Ok(vec![
                "match n { On => 1, _ => 0 }".to_owned(),
                "match n { Off => 2, _ => 3 }".to_owned(),
            ])
        );
    }

    #[test]
    fn allocator_span_ends_before_adjacent_assignment_or_outer_angle() {
        let source = r#"
            fn run() {
                let a: Vec<u8, Global>=make();
                let b: Option<Vec<u8, Global>> = make();
                let c: Option<Vec<u8, Global>>=make();
                let d: Vec<Result<u8, u8>>=make();
                let e: Vec<u8, Pool<u8>>=make();
                let f: Vec<u8,>=make();
            }
        "#;
        assert_eq!(
            targets(source),
            Ok(vec![
                "Vec<u8, Global>".to_owned(),
                "Vec<u8, Global>".to_owned(),
                "Vec<u8, Global>".to_owned(),
                "Vec<u8, Pool<u8>>".to_owned(),
            ])
        );
    }
}
