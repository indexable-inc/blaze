use core::cell::Cell;

use crate::{
    ChunkPar, Edition, LexedStr, Message, SerialChunkPar, SyntaxKind, TopEntryPoint::SourceFile,
    Sink, TreeSink, event, grammar, parser::Parser, sink::EventSink,
};

/// Dispatch interleaved lanes backwards, then return each result at its original index.
/// Keep the thread count bounded even for one job per item.
#[derive(Default)]
struct StdScopedChunkPar {
    largest_batch: Cell<usize>,
}

impl ChunkPar for StdScopedChunkPar {
    fn map_chunks<T: Send>(&self, count: usize, f: &(dyn Fn(usize) -> T + Sync)) -> Vec<T> {
        self.largest_batch.set(self.largest_batch.get().max(count));
        std::thread::scope(|scope| {
            let mut jobs = Vec::new();
            let lanes = count.min(4);
            for lane in 0..lanes {
                jobs.push(scope.spawn(move || {
                    (lane..count).step_by(lanes).rev().map(|i| (i, f(i))).collect::<Vec<_>>()
                }));
            }
            let mut slots: Vec<_> = (0..count).map(|_| None).collect();
            for job in jobs {
                let Ok(chunk) = job.join() else { panic!("chunk worker panicked") };
                for (i, value) in chunk {
                    slots[i] = Some(value);
                }
            }
            let Some(chunks) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                panic!("missing chunk");
            };
            chunks
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Action {
    Enter(SyntaxKind),
    Exit,
    Token(SyntaxKind, usize, usize),
    Lazy(SyntaxKind, usize, usize),
    Error(Message, usize),
}

impl TreeSink for Vec<Action> {
    fn start_node(&mut self, kind: SyntaxKind) {
        self.push(Action::Enter(kind));
    }

    fn finish_node(&mut self) {
        self.push(Action::Exit);
    }

    fn token(&mut self, kind: SyntaxKind, offset: usize, len: usize) {
        self.push(Action::Token(kind, offset, len));
    }

    fn lazy(&mut self, kind: SyntaxKind, offset: usize, len: usize) {
        self.push(Action::Lazy(kind, offset, len));
    }

    fn error(&mut self, msg: Message, pos: usize) {
        self.push(Action::Error(msg, pos));
    }
}

fn compare(lexed: &LexedStr<'_>, outline: bool, threaded: &StdScopedChunkPar) {
    let input = lexed.to_input(Edition::CURRENT);
    // Invoke the grammar directly so the oracle stays serial above the automatic threshold.
    let mut parser = if outline { Parser::new_outline(&input) } else { Parser::new(&input) };
    grammar::entry::top::source_file(&mut parser);
    let (events, errors) = parser.finish();
    let expected = event::process(events, errors);
    let mut tree = Vec::new();
    assert!(lexed.intersperse_output_into(&expected, &mut tree));

    let default = if outline { SourceFile.parse_outline(&input) } else { SourceFile.parse(&input) };
    assert!(expected.steps().eq(default.steps()));
    let mut direct = Vec::new();
    assert!(SourceFile.parse_into_tree(&input, lexed, outline, &mut direct));
    assert_eq!(tree, direct);

    fn check(
        input: &crate::Input,
        lexed: &LexedStr<'_>,
        outline: bool,
        expected: &crate::Output,
        tree: &[Action],
        par: &impl ChunkPar,
    ) {
        for target in [1, 48, 64, 511] {
            let output = if outline {
                SourceFile.parse_with(input.into(), true, target, Some(par))
            } else {
                SourceFile.parse_chunked(input, target, par)
            };
            assert!(expected.steps().eq(output.steps()), "output at target {target}");
            let mut actual = Vec::new();
            assert!(SourceFile.parse_into_tree_chunked(
                input, lexed, outline, &mut actual, target, par,
            ));
            assert_eq!(tree, actual.as_slice(), "tree at target {target}, outline {outline}");
        }
    }

    check(&input, lexed, outline, &expected, &tree, &SerialChunkPar);
    check(&input, lexed, outline, &expected, &tree, threaded);
}

#[test]
fn candidate_cuts_preserve_every_step_and_trivia_position() {
    let threaded = StdScopedChunkPar::default();
    for text in [
        "",
        "  // no items\n",
        "#!/usr/bin/env cargo\n---\n[dependencies]\n---\n#![no_std]\n",
        "\u{feff}#!/usr/bin/env cargo\n---cargo\n[dependencies]\n---\nfn α() {} struct β;",
        "# /* c */ ![cfg(x)] fn f() {} # /* c */ [test] fn g() {}",
        "type F = for<'a> fn(&'a mut T); r#match! { $x @ α } struct Δ;",
        "struct A; const S: &str = \"unterminated; fn fake() {}",
        "struct A; /* /* */ unclosed; fn fake() {}",
        "use a::{b, c}; type T = Array<{ N + 1 }>; const X: usize = { 1 } + 2; fn f() -> m!{} { 1 }",
        "struct A; } ; fn () {} pub ; fn x() { let = ; } struct B; /* trailing */",
        "fn x() {} mod broken { fn a() {} fn b() { if true { fn c() {}",
        "use a::{b, c} fn next() {} type X = ; /// doc\nstruct Last;",
        "fn a() {} fn b() { x.0.1 + x.1.foo() } // tail\n\n/// next\n#[cfg(x)] struct S;",
        r##"#!/usr/bin/env cargo
---
[dependencies]
---
#![no_std]
/* outer /* } fn fake() {} */ */
/// doc
#[cfg(any())] #[inline]
pub fn f<'a>(s: &'a str) -> &'static str { r#"fn fake() {}"# }
const RAW: &[u8] = br#"}; fn fake() {"#;
fn next() { let _ = ('}', '\'', cr#"{}"#); } // end
"##,
        // At target 48, eight six-token items form each 64-byte batch.
        &"fn a(){}".repeat(16),
    ] {
        let lexed = LexedStr::new(Edition::CURRENT, text);
        compare(&lexed, false, &threaded);
        compare(&lexed, true, &threaded);
    }
    assert!(threaded.largest_batch.get() > 1);
}

#[test]
fn large_file_matches_the_unpartitioned_grammar() {
    let text = "/// doc\nfn f() { let x = (1, 2); x.0 }\nstruct S;\n".repeat(4096);
    let threaded = StdScopedChunkPar::default();
    compare(&LexedStr::new(Edition::CURRENT, &text), false, &threaded);
    compare(&LexedStr::new_outline(Edition::CURRENT, &text), true, &threaded);
    assert!(threaded.largest_batch.get() > 4);
}

#[test]
fn empty_nodes_retain_the_last_emitted_kind() {
    let input = crate::Input::with_capacity(0);
    let mut sink = EventSink::for_tokens(1);
    let mut output = crate::Output::default();
    sink.token(SyntaxKind::ASYNC_KW, 1);
    sink.flush(&mut output);
    for expected in [SyntaxKind::ASYNC_KW, SyntaxKind::R_CURLY] {
        let mark = sink.start(0);
        let done = sink.complete(mark, SyntaxKind::ERROR, 0);
        assert_eq!(sink.last_token(done.end, (&input).into()), Some(expected));
        sink.lazy(SyntaxKind::BLOCK_EXPR, 1, 0);
        sink.flush(&mut output);
    }
}

#[test]
fn recovery_matches_stack_pairing_on_broken_braces_and_lazy_bodies() {
    use crate::{Tokens, word};
    // All length-seven sequences of open, close and already-balanced body.
    for mut code in 0..3usize.pow(7) {
        let mut words = [Tokens::EOF_WORD; 7 + Tokens::PAD];
        let mut stack = Vec::new();
        let mut expected = 0u64;
        for (at, slot) in words[..7].iter_mut().enumerate() {
            let (kind, context) = match code % 3 {
                0 => {
                    stack.push(at);
                    (SyntaxKind::L_CURLY, SyntaxKind::EOF)
                }
                1 => {
                    if let Some(open) = stack.pop() {
                        expected |= 1u64 << open;
                    }
                    (SyntaxKind::R_CURLY, SyntaxKind::EOF)
                }
                _ => {
                    expected |= 1u64 << at;
                    (SyntaxKind::L_CURLY, SyntaxKind::LAZY_BODY)
                }
            };
            code /= 3;
            *slot = word(kind, context, Edition::CURRENT);
        }
        assert_eq!(super::closed_curlies(Tokens::new(&words, false)), [expected]);
    }
}
