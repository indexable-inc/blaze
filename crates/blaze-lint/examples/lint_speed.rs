//! Lints every item of one file from its ZIR (`Units::plan_zir`, then `Units::lint_all_zir`), N
//! times with every rule on, and prints the bytes per second beside the lexer alone over the same
//! bytes (the floor) and their ratio.
//!
//! `lint_speed crates/blaze-lint/src/engine.rs 200` (the example `lint_speed` of blaze-lint,
//! built in release; the file is beneath the folder it starts in, granted read only as `src`).
//!
//! Prints, for example:
//! `engine.rs: 98765 bytes, 214 units, 15 rules, 200 times`
//! `lex (floor)  412.3 MB/s`
//! `lint         131.0 MB/s  ratio 3.15  findings 57`

#![forbid(unsafe_code)]
#![feature(allocator_api, macro_attr)]

use core::hint::black_box;

use blaze_lint::{Findings, Rule, RuleSet, Scope, TestBits, Units, lex_floor, lint_file_imports};
use blaze_own::{DropWith, LinearGuard, cap::Vec, format_in};
use blaze_zir::{Edition, detect_blaze_extensions, lower_file};
use bstd::{
    Cx,
    args::Args,
    clock::{Clock, Instant},
    entry::Error,
    fs::{Dir, ReadOnly},
    mem::Heap,
    out::Out,
    path::Path,
};

/// Seconds from `from` to now on the monotonic clock.
fn seconds_since(clock: &Clock, from: Instant) -> Result<f64, Error> {
    let elapsed = clock.now().since(from).ok_or_else(|| Error::new("monotonic clock moved backwards"))?;
    Ok(elapsed.as_secs_f64())
}

#[bstd::main(src = dir("."))]
fn main(cx: &Cx, out: Out, args: Args, clock: Clock, heap: Heap, src: Dir<ReadOnly>) -> Result<(), Error> {
    run(cx, out, args, clock, heap, src)
}

fn run(cx: &Cx, out: Out, args: Args, clock: Clock, heap: Heap, src: Dir<ReadOnly>) -> Result<(), Error> {
    let Some(path) = args.get(1) else {
        return Err(Error::new("lint_speed: give a .rs file, and how many times to lint it (default 100)"));
    };
    let times: u32 = match args.get(2).map(|n| n.parse::<u32>()) {
        None => 100,
        Some(Ok(n)) if n > 0 => n,
        Some(_) => return Err(Error::new("lint_speed: the count must be a whole number above 0")),
    };
    let mut held = cx.bytes();
    src.read_all(cx, &Path::new(path)?, &mut held)?;
    let text = core::str::from_utf8(held.as_slice())?;
    // The entry hands the heap down: everything below takes `alloc`.
    let alloc = heap.alloc();
    let zir = match with alloc = alloc { lower_file(text.as_bytes(), Edition::Edition2024, detect_blaze_extensions(text)) } {
        Ok(zir) => LinearGuard::new(zir, move |zir| zir.drop_with(alloc)),
        Err(error) => return Err(Error::new(format_in!(cx.frame(), "lint_speed: {path}: {error:?}").as_str())),
    };
    let view = zir.view();
    let units = match Units::plan_zir(view, alloc) {
        Ok(units) => units,
        Err(error) => return Err(Error::new(format_in!(cx.frame(), "lint_speed: {path}: {error:?}").as_str())),
    };
    let file = Scope::file(TestBits::NONE, false, false);
    let mut found = Findings::new_in(alloc);
    let mut scopes = LinearGuard::new(Vec::new(), move |scopes: Vec<Scope>| with alloc = alloc { scopes.free() });

    // Bounded: `times` turns.
    let start = clock.now();
    let mut tokens = 0usize;
    for _ in 0..times {
        tokens = black_box(lex_floor(black_box(text)));
    }
    let lex = seconds_since(&clock, start)?;

    let mut findings = 0usize;
    let start = clock.now();
    // Bounded: `times` turns, each one pass per unit.
    for _ in 0..times {
        found.clear();
        if let Err(error) = units.lint_all_zir(&RuleSet::ALL, black_box(view), file, alloc, &mut found, &mut scopes, |_| {}) {
            return Err(Error::new(format_in!(cx.frame(), "lint_speed: {path}: {error:?}").as_str()));
        }
        if let Err(error) = lint_file_imports(text, file, alloc, &mut found) {
            return Err(Error::new(format_in!(cx.frame(), "lint_speed: {path}: imports: {error:?}").as_str()));
        }
        findings = found.list.len();
    }
    let lint = seconds_since(&clock, start)?;

    if lex == 0.0 || lint == 0.0 {
        return Err(Error::new("lint_speed: elapsed time below clock resolution, increase the count"));
    }
    let bytes = f64::from(view.source_len) * f64::from(times);
    let name = path.rsplit('/').next().unwrap_or(path);
    out.line(cx, format_args!("{name}: {} bytes, {} units, {} rules, {times} times", text.len(), units.list.len(), Rule::ALL.len()))?;
    out.line(cx, format_args!("lex (floor)  {:.1} MB/s  tokens {}", bytes / lex / 1e6, tokens))?;
    out.line(cx, format_args!("lint         {:.1} MB/s  ratio {:.2}  findings {findings}", bytes / lint / 1e6, lint / lex))?;
    Ok(())
}
