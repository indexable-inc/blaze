//! Adapt capability signature delimiters and position to the parser's grammar.
//! ZIR still consumes the original source tokens in order.

use blaze_own::{Alloc, DropWith, cap::Vec};
use parser::{OutlineStep, Output, Step, SyntaxKind as K, Tokens, TopEntryPoint};

use crate::{Edition, Extensions, ZirFile};

struct Clause {
    start: usize,
    end: usize,
    first_event: usize,
    end_event: usize,
}

pub(super) struct Prefixes {
    output: Output,
    clauses: Vec<Clause>,
}

impl DropWith<Alloc<'_>> for Prefixes {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.clauses.drop_with(alloc);
    }
}

fn input_len(step: &OutlineStep<'_>) -> usize {
    match step {
        OutlineStep::Step(Step::Token { n_input_tokens, .. }) => usize::from(*n_input_tokens),
        OutlineStep::Step(Step::FloatSplit { .. }) => 1,
        OutlineStep::Lazy { n_input_tokens, .. } => *n_input_tokens as usize,
        _ => 0,
    }
}

fn parse(words: &[u32], ext: Extensions, entry: TopEntryPoint, outline: bool) -> Output {
    let tokens = Tokens::new(words, false).with_extensions(ext);
    if outline { entry.parse_outline(tokens) } else { entry.parse(tokens) }
}

fn braced_clause_end(words: &[u32], open: usize) -> Option<usize> {
    let kind = |at| words.get(at).copied().map(parser::word_kind);
    let name = open + 1 + usize::from(kind(open + 1) == Some(K::MUT_KW));
    if kind(open) != Some(K::L_CURLY)
        || kind(name) != Some(K::IDENT)
        || kind(name + 1) != Some(K::COLON)
    {
        return None;
    }
    let mut depth = 1;
    for (offset, &word) in words[open + 1..].iter().enumerate() {
        match parser::word_kind(word) {
            K::L_CURLY => depth += 1,
            K::R_CURLY => {
                depth -= 1;
                if depth == 0 { return Some(open + 1 + offset); }
            }
            _ => (),
        }
    }
    None
}

pub(super) fn normalize(
    file: &ZirFile, edition: Edition, ext: Extensions, entry: TopEntryPoint, outline: bool,
    mut output: Output,
) -> (Output, Option<Prefixes>) using alloc: Alloc<'_> {
    let using = parser::word(K::IDENT, K::USING_KW, edition);
    if !file.raw_tokens.iter().any(|&word| word & !parser::JOINT == using) {
        return (output, None);
    }
    let mut words = Vec::new();
    let mut at = 0;
    for step in output.steps() {
        if matches!(step, OutlineStep::Step(Step::Enter { kind: K::USING_CLAUSE })) {
            let open = at + 1;
            if let Some(close) = braced_clause_end(&file.raw_tokens, open) {
                if words.is_empty() { words.extend_from_slice(&file.raw_tokens); }
                words[open] = parser::word(K::L_PAREN, K::L_PAREN, edition);
                words[close] = parser::word(K::R_PAREN, K::R_PAREN, edition);
            }
        }
        at += input_len(&step);
    }
    if !words.is_empty() { output = parse(&words, ext, entry, outline); }
    let source = if words.is_empty() { &*file.raw_tokens } else { &*words };
    let mut clauses = Vec::new();
    let mut event = 0;
    let mut token = 0;
    let mut clause = None;
    let mut depth = 0;
    while let Some((step, next)) = output.step(event) {
        match step {
            OutlineStep::Step(Step::Enter { kind: K::USING_CLAUSE }) => {
                clause = Some((token, event));
                depth = 1;
            }
            OutlineStep::Step(Step::Enter { .. }) if depth > 0 => depth += 1,
            OutlineStep::Step(Step::Exit) if depth > 0 => {
                depth -= 1;
                if depth == 0 {
                    if let Some((start, first_event)) = clause.take() {
                        if parser::word_kind(source[token]) == K::MINUS
                            && source[token] & parser::JOINT != 0
                            && parser::word_kind(source[token + 1]) == K::R_ANGLE
                        {
                            clauses.push(Clause { start, end: token, first_event, end_event: next });
                        }
                    }
                }
            }
            _ => (),
        }
        token += input_len(&step);
        event = next;
    }
    if clauses.is_empty() {
        clauses.drop_with(alloc);
        words.drop_with(alloc);
        return (output, None);
    }
    // The main parse reads the return type in its normal position. The
    // capability events come from the original clause's own parser subtree.
    let mut filtered = Vec::new();
    let mut copied = 0;
    for clause in clauses.iter() {
        filtered.extend_from_slice(&source[copied..clause.start]);
        copied = clause.end;
    }
    filtered.extend_from_slice(&source[copied..]);
    let main = parse(&filtered, ext, entry, outline);
    filtered.drop_with(alloc);
    words.drop_with(alloc);
    (main, Some(Prefixes { output, clauses }))
}

pub(super) fn steps<'a>(
    output: &'a Output, prefixes: Option<&'a Prefixes>,
) -> impl Iterator<Item = OutlineStep<'a>> {
    let mut main = output.steps().peekable();
    let mut clause_index = 0;
    let mut clause_event = None;
    let mut at = 0;
    core::iter::from_fn(move || {
        if let Some(prefixes) = prefixes {
            if let Some(clause) = prefixes.clauses.get(clause_index) {
                // Close the parameter list before placing the clause beside it.
                if clause_event.is_none() && at == clause.start
                    && !matches!(main.peek(), Some(OutlineStep::Step(Step::Exit)))
                {
                    clause_event = Some(clause.first_event);
                }
                if let Some(event) = clause_event {
                    let (step, next) = prefixes.output.step(event).expect("recorded clause event");
                    if next == clause.end_event {
                        clause_index += 1;
                        clause_event = None;
                    } else {
                        clause_event = Some(next);
                    }
                    at += input_len(&step);
                    return Some(step);
                }
            }
        }
        let step = main.next()?;
        at += input_len(&step);
        Some(step)
    })
}

pub(super) fn source_token_kind(words: &[u32], at: u32, kind: K) -> K {
    match (kind, words.get(at as usize).copied().map(parser::word_kind)) {
        (K::L_PAREN, Some(K::L_CURLY)) => K::L_CURLY,
        (K::R_PAREN, Some(K::R_CURLY)) => K::R_CURLY,
        _ => kind,
    }
}

#[test]
fn temporary_capability_parser_probe() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let text = "struct Cap(i64); fn start(x: i64) using cap: Cap -> i64 { x } fn middle(x: i64) using { cap: Cap } -> i64 { x } fn end(x: i64) -> i64 using { cap: Cap } { x }";
        let eager = ZirFile::parse(text).expect("eager capability syntax");
        let outline = crate::lower_file(text.as_bytes(), Edition::CURRENT, Extensions::NONE)
            .expect("outline capability syntax");
        assert_eq!(eager.item_count(), 5);
        assert_eq!(eager.item_sig_tokens.as_slice(), outline.item_sig_tokens.as_slice());
        assert_eq!(eager.tags.iter().filter(|&&tag| tag == crate::ZirTag::UsingClause as u8).count(), 3);
        assert_eq!(outline.tags.iter().filter(|&&tag| tag == crate::ZirTag::UsingClause as u8).count(), 3);
        assert_eq!(eager.tags.iter().filter(|&&tag| tag == crate::ZirTag::Capability as u8).count(), 3);
        eager.drop_with(alloc);
        outline.drop_with(alloc);
    }
}
