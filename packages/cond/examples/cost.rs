//! What presence conditions cost on real crate roots, against the floor in the crate doc (one
//! cache probe and one unique-table probe per `ite` step: 10 to 20 ns past L2, ~3 ns in L1).
//!
//! `cost <file.rs>...` (the example `cost` of blaze-cond, built in release): each file is
//! beneath the folder it starts in, granted read only as `src`.
//!
//! (a) For each file: a plain text scan for `#[cfg(..)]`, `#![cfg(..)]` and `cfg_attr(..)`; each
//! is one entry's condition. The space is a dozen real targets (their atoms), every feature the
//! file names (one package, no implications) and every other atom it names as a switch. Prints
//! the variables, entries, distinct conditions, nodes, the portable form's bytes, the ns per
//! operation, and the scope record's read list (the union of the supports): what the fork
//! design would have multiplied by.
//!
//! (b) Operations a second on random conditions over 32 variables (each an `or` of four
//! random three-literal cubes).

#![forbid(unsafe_code)]
#![feature(macro_attr)]

use core::{hint::black_box, time::Duration};

use blaze_cond::{
    Atom, Bdd, Cond, Limits, Space, SpaceBuilder, Var, VarKey,
    cfg::{self, Expr, Op},
    isop::Cover,
    portable::{export, import},
};
use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::{Alloc, Arena, DropWith, LinearGuard};
use bstd::{
    Cx,
    args::Args,
    clock::{Clock, Instant},
    entry::Error,
    fs::{Dir, ReadOnly},
    mem::Mem,
    out::Out,
    path::Path,
};

/// The most one measurement's arena hands out: two diagrams of up to 2^23 nodes, their unique
/// tables and caches, and the blocks their growth left behind.
const ARENA_BYTES: usize = 1 << 30;

/// A target and its atoms: (name, `unix`/`windows`/"", family, os, arch, pointer width, env,
/// vendor, 64-bit atomics, panic).
type Row = (&'static str, &'static str, &'static str, &'static str, &'static str, &'static str, &'static str, &'static str, bool, &'static str);

const TARGETS: &[Row] = &[
    ("x86_64-unknown-linux-gnu", "unix", "unix", "linux", "x86_64", "64", "gnu", "unknown", true, "unwind"),
    ("aarch64-unknown-linux-gnu", "unix", "unix", "linux", "aarch64", "64", "gnu", "unknown", true, "unwind"),
    ("x86_64-unknown-linux-musl", "unix", "unix", "linux", "x86_64", "64", "musl", "unknown", true, "unwind"),
    ("riscv64gc-unknown-linux-gnu", "unix", "unix", "linux", "riscv64", "64", "gnu", "unknown", true, "unwind"),
    ("aarch64-apple-darwin", "unix", "unix", "macos", "aarch64", "64", "", "apple", true, "unwind"),
    ("x86_64-apple-darwin", "unix", "unix", "macos", "x86_64", "64", "", "apple", true, "unwind"),
    ("aarch64-apple-ios", "unix", "unix", "ios", "aarch64", "64", "", "apple", true, "unwind"),
    ("aarch64-linux-android", "unix", "unix", "android", "aarch64", "64", "", "unknown", true, "unwind"),
    ("x86_64-unknown-freebsd", "unix", "unix", "freebsd", "x86_64", "64", "", "unknown", true, "unwind"),
    ("x86_64-pc-windows-msvc", "windows", "windows", "windows", "x86_64", "64", "msvc", "pc", true, "unwind"),
    ("i686-pc-windows-msvc", "windows", "windows", "windows", "x86", "32", "msvc", "pc", true, "unwind"),
    ("wasm32-unknown-unknown", "", "wasm", "unknown", "wasm32", "32", "", "unknown", true, "abort"),
    ("wasm32-wasip1", "", "wasm", "wasi", "wasm32", "32", "p1", "unknown", true, "abort"),
];

const TARGET_ATOMS: &[&str] = &[
    "unix",
    "windows",
    "target_family",
    "target_os",
    "target_arch",
    "target_pointer_width",
    "target_env",
    "target_vendor",
    "target_endian",
    "target_has_atomic",
    "panic",
    "target_feature",
    "target_abi",
];

fn guarded<'a, T: DropWith<Alloc<'a>>>(#[blaze::consumes] value: T) -> LinearGuard<T, impl FnOnce(T)>
using alloc: Alloc<'a>
{
    LinearGuard::new(value, move |v: T| v.drop_with(alloc))
}

struct Writer<'s, 'a>(&'s mut CompactString, Alloc<'a>);

impl core::fmt::Write for Writer<'_, '_> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        with alloc = self.1 { self.0.push_str(text) };
        Ok(())
    }
}

fn sort_unique<T: Copy + Ord>(values: &mut CompactVec<T>) {
    values.sort_unstable();
    let mut kept = 0;
    for i in 0..values.len() {
        let value = values[i];
        if kept == 0 || values[kept - 1] != value {
            values[kept] = value;
            kept += 1;
        }
    }
    values.truncate(kept);
}

fn atoms_of(row: &Row, atoms: &mut CompactVec<Atom<'static>>) using alloc: Alloc<'_> {
    let (_, flag, family, os, arch, width, env, vendor, atomic64, panic) = *row;
    atoms.clear();
    atoms.extend_from_slice(&[
        Atom::pair("target_family", family),
        Atom::pair("target_os", os),
        Atom::pair("target_arch", arch),
        Atom::pair("target_pointer_width", width),
        Atom::pair("target_env", env),
        Atom::pair("target_vendor", vendor),
        Atom::pair("target_endian", "little"),
        Atom::pair("panic", panic),
        Atom::pair("target_has_atomic", "8"),
        Atom::pair("target_has_atomic", "16"),
        Atom::pair("target_has_atomic", "32"),
        Atom::pair("target_has_atomic", "ptr"),
    ]);
    if !flag.is_empty() {
        atoms.push(Atom::flag(flag));
    }
    if atomic64 {
        atoms.push(Atom::pair("target_has_atomic", "64"));
    }
}

/// The byte after the `)` matching the `(` at `open`, skipping string literals.
fn matching(text: &[u8], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = open;
    while i < text.len() {
        match text[i] {
            b'"' => {
                i += 1;
                while i < text.len() && text[i] != b'"' {
                    i += if text[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Every cfg predicate's text in the file: `#[cfg(..)]`, `#![cfg(..)]`, and `cfg_attr`'s first
/// argument.
fn predicates<'t>(text: &'t str, out: &mut CompactVec<(&'t str, bool)>) using alloc: Alloc<'_> {
    let bytes = text.as_bytes();
    for (needle, attr) in [("#[cfg(", false), ("#![cfg(", false), ("cfg_attr(", true)] {
        let mut from = 0;
        while let Some(at) = text[from..].find(needle) {
            let open = from + at + needle.len() - 1;
            from = open + 1;
            if let Some(close) = matching(bytes, open) {
                out.push((&text[open + 1..close], attr));
            }
        }
    }
}

/// The time from `from` to now on the monotonic clock.
fn since(clock: &Clock, from: Instant) -> Result<Duration, Error> {
    clock.now().since(from).ok_or_else(|| Error::new("monotonic clock moved backwards"))
}

/// Converts a `u64` count to `f64` without numeric `as` casts.
fn u64_f64(value: u64) -> f64 {
    let hi = u32::try_from(value >> 32).unwrap_or(u32::MAX);
    let lo = u32::try_from(value & u64::from(u32::MAX)).unwrap_or(u32::MAX);
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

/// Converts a `usize` count to `f64` without numeric `as` casts.
fn usize_f64(value: usize) -> f64 {
    u64_f64(u64::try_from(value).unwrap_or(u64::MAX))
}

/// Elapsed nanoseconds as `f64` without numeric `as` casts.
fn duration_ns(duration: Duration) -> f64 {
    duration.as_secs_f64() * 1e9
}

/// Nanoseconds from `start` to now, a `n`th each.
fn ns(clock: &Clock, start: Instant, n: usize) -> Result<f64, Error> {
    Ok(duration_ns(since(clock, start)?) / usize_f64(n.max(1)))
}

fn measure(cx: &Cx, out: &Out, clock: &Clock, src: &Dir<ReadOnly>, path: &str, mem: &Mem) -> Result<(), Error> {
    // One arena per file: the expressions, the space, both diagrams and every list die with it.
    let file = mem.arena("blaze-cond cost: one file", ARENA_BYTES)?;
    let arena = file.as_arena();
    let mut held = cx.bytes();
    src.read_all(cx, &Path::new(path)?, &mut held)?;
    let text = core::str::from_utf8(held.as_slice())?;
    with alloc = arena.alloc() { measure_in(cx, out, clock, path, text, arena) }
}

fn measure_in(cx: &Cx, out: &Out, clock: &Clock, path: &str, text: &str, arena: Arena<'_>) -> Result<(), Error>
using alloc: Alloc<'_>
{
    let short = path.rsplit("/src/").nth(1).map_or(path, |p| p.rsplit('/').next().unwrap_or(p));
    let mut exprs = guarded(CompactVec::<Expr<'_, '_>>::new());
    let mut preds = guarded(CompactVec::<(&str, bool)>::new());
    predicates(text, &mut preds);
    let mut unparsed = 0usize;
    for &(pred, attr) in preds.iter() {
        let parsed = if attr { cfg::parse_prefix(arena, pred).map(|(e, _)| e) } else { cfg::parse(arena, pred) };
        match parsed {
            Ok(e) => exprs.push(e),
            Err(_) => unparsed += 1,
        }
    }
    // The space: the targets, the file's features and its other atoms as switches.
    let mut b = SpaceBuilder::new();
    let mut atoms = guarded(CompactVec::<Atom<'static>>::with_capacity(14));
    for row in TARGETS {
        atoms_of(row, &mut atoms);
        b.target(arena, row.0, atoms.as_slice())?;
    }
    let mut features = guarded(CompactVec::<&str>::new());
    let mut switches = guarded(CompactVec::<(&str, Option<&str>)>::new());
    let mut target_named = guarded(CompactVec::<(&str, Option<&str>)>::new());
    for e in exprs.iter() {
        for op in e.ops.iter() {
            if let Op::Atom(a) = *op {
                if a.name == "feature" {
                    features.push(a.value.unwrap_or(""));
                } else if TARGET_ATOMS.contains(&a.name) {
                    target_named.push((a.name, a.value));
                } else {
                    switches.push((a.name, a.value));
                }
            }
        }
    }
    sort_unique(&mut features);
    sort_unique(&mut switches);
    sort_unique(&mut target_named);
    for f in features.iter() {
        b.feature(arena, "krate", f)?;
    }
    for &(name, value) in switches.iter() {
        b.switch(arena, Atom { name, value })?;
    }
    let space: Space<'_> = b.build(arena)?;
    let mut bdd = Bdd::new_in(arena, space.len(), Limits { nodes: 1 << 22, cache_bits: 16 })?;
    let valid = space.valid_in(arena, &mut bdd)?;
    let valid_nodes = bdd.nodes();
    let before = bdd.stats();

    // Lowering: every entry's condition.
    let mut absent = guarded(CompactVec::<VarKey>::new());
    let start = clock.now();
    let mut conds = guarded(CompactVec::<Cond>::with_capacity(exprs.len()));
    for e in exprs.iter() {
        let c = cfg::lower(arena, e, &space, "krate", &mut bdd, &mut absent)?;
        conds.push(c);
    }
    let lower_ns = ns(clock, start, exprs.len())?;
    let after = bdd.stats();
    let steps = after.steps - before.steps;
    let hits = after.hits - before.hits;
    let step_ns = duration_ns(since(clock, start)?) / u64_f64((steps + hits).max(1));

    let mut distinct = conds;
    sort_unique(&mut distinct);
    // The scope record's read list: the union of its entries' supports.
    let mut support = guarded(CompactVec::<Var>::new());
    let mut read = guarded(CompactVec::<u16>::new());
    for &c in distinct.iter() {
        bdd.support(arena, c, &mut support)?;
        read.extend_from_iter(support.iter().map(|v| v.index()));
    }
    sort_unique(&mut read);

    // Portable form.
    let mut bytes = guarded(CompactVec::<u8>::new());
    let mut total = 0usize;
    let mut most = 0usize;
    let mut blobs = guarded(CompactVec::<&[u8]>::new());
    let start = clock.now();
    for &c in distinct.iter() {
        export(arena, &mut bdd, &space, c, &mut bytes)?;
        total += bytes.len();
        most = most.max(bytes.len());
        let blob: &[u8] = arena.put_slice(bytes.as_slice());
        blobs.push(blob);
    }
    let export_ns = ns(clock, start, distinct.len())?;
    let mut fresh = Bdd::new_in(arena, space.len(), Limits { nodes: 1 << 22, cache_bits: 16 })?;
    let start = clock.now();
    for &blob in blobs.iter() {
        black_box(import(arena, &mut fresh, &space, blob)?);
    }
    let import_ns = ns(clock, start, blobs.len())?;

    // Keep every source, rotating a bounded window over destinations. Up to
    // 256 conditions this still measures every ordered pair, including self.
    let width = distinct.len().min(256);
    let pairs = distinct.len().checked_mul(width).ok_or_else(|| Error::new("too many condition pairs"))?;
    let start = clock.now();
    let mut implied = 0usize;
    for (i, &a) in distinct.iter().enumerate() {
        for &b in distinct[i..].iter().chain(&distinct[..i]).take(width) {
            implied += usize::from(bdd.implies(arena, a, b)?);
        }
    }
    let implies_ns = ns(clock, start, pairs)?;
    let start = clock.now();
    let mut possible = 0usize;
    for &c in distinct.iter() {
        possible += usize::from(!bdd.disjoint(arena, c, valid)?);
    }
    let feasible_ns = ns(clock, start, distinct.len())?;

    // The longest condition, printed within valid.
    let mut cover = Cover::new();
    let mut widest = guarded(CompactString::new());
    let mut printed = guarded(CompactString::new());
    let mut print_ns = 0f64;
    let start = clock.now();
    for &c in distinct.iter() {
        let lo = bdd.and(arena, c, valid)?;
        let hi = bdd.or(arena, c, valid.not())?;
        cover.compute(arena, &mut bdd, lo, hi, 1 << 20)?;
        printed.truncate(0);
        cover.write_cfg(&space, "krate", &mut Writer(&mut printed, alloc))?;
        if printed.len() > widest.len() {
            blaze_own::swap_linear(&mut widest, &mut printed);
        }
    }
    print_ns += ns(clock, start, distinct.len())?;

    out.line(cx, format_args!("{short} ({path})"))?;
    out.line(
        cx,
        format_args!(
            "  variables: {} in the space ({} target atoms of {} targets, {} features, {} switches); the file names {} features, {} target atoms, {} other switches",
            space.len(),
            space.len() - features.len() - switches.len(),
            space.targets(),
            features.len(),
            switches.len(),
            features.len(),
            target_named.len(),
            switches.len()
        ),
    )?;
    out.line(
        cx,
        format_args!(
            "  entries: {} ({} predicates not parsed), distinct conditions: {}, impossible within valid: {}, atoms absent from the space: {}",
            exprs.len(),
            unparsed,
            distinct.len(),
            distinct.len() - possible,
            absent.len()
        ),
    )?;
    out.line(
        cx,
        format_args!(
            "  scope record: read list {} variables (the fork design: up to 2^{} records); one record of {} entries here",
            read.len(),
            read.len(),
            exprs.len()
        ),
    )?;
    out.line(
        cx,
        format_args!(
            "  arena: {} nodes ({} for valid), {} KB; portable form {:.1} bytes a distinct condition on average, {} at most",
            bdd.nodes(),
            valid_nodes,
            bdd.bytes() / 1024,
            usize_f64(total) / usize_f64(distinct.len().max(1)),
            most
        ),
    )?;
    out.line(
        cx,
        format_args!(
            "  ns: lower {lower_ns:.0}/entry (atom lookups, {steps} ite steps, {hits} cache hits: {step_ns:.0} ns per step with the lookups), export {export_ns:.0}, import {import_ns:.0}, implies {implies_ns:.1} ({implied} of {pairs} tested pairs hold, {width} per source), feasible-within-valid {feasible_ns:.0}, print within valid {print_ns:.0}"
        ),
    )?;
    out.line(cx, format_args!("  widest printed within valid: {}", widest.as_str()))?;
    Ok(())
}

/// SplitMix64: the random conditions of (b), seeded, so a rerun draws the same.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

fn random(cx: &Cx, out: &Out, clock: &Clock, mem: &Mem) -> Result<(), Error> {
    let room = mem.arena("blaze-cond cost: random", ARENA_BYTES)?;
    let arena = room.as_arena();
    with alloc = arena.alloc() { random_in(cx, out, clock, arena) }
}

fn random_in(cx: &Cx, out: &Out, clock: &Clock, arena: Arena<'_>) -> Result<(), Error>
using alloc: Alloc<'_>
{
    const VARS: u16 = 32;
    let mut bdd = Bdd::new_in(arena, usize::from(VARS), Limits { nodes: 1 << 23, cache_bits: 18 })?;
    let mut rng = Rng(0x5eed);
    let mut pool = guarded(CompactVec::<Cond>::with_capacity(1000));
    for _ in 0..1000 {
        let mut f = Cond::FALSE;
        for _ in 0..4 {
            let mut cube = Cond::TRUE;
            for _ in 0..3 {
                let v = bdd.var(arena, Var::new(u16::try_from(rng.next() % u64::from(VARS))?))?;
                let lit = if rng.next() & 1 == 1 { v } else { v.not() };
                cube = bdd.and(arena, cube, lit)?;
            }
            f = bdd.or(arena, f, cube)?;
        }
        pool.push(f);
    }
    let nodes = bdd.nodes();
    let before = bdd.stats();
    // The arena keeps every node it made (a task's arena dies with the task): 50,000 binary
    // operations on these grow it by a few million nodes.
    let ops = 50_000;
    let start = clock.now();
    for i in 0..ops {
        let a = pool[usize::try_from(rng.next() % 1000)?];
        let b = pool[usize::try_from(rng.next() % 1000)?];
        black_box(if i % 2 == 0 { bdd.and(arena, a, b) } else { bdd.or(arena, a, b) }?);
    }
    let el = since(clock, start)?;
    let after = bdd.stats();
    let steps = after.steps - before.steps;
    let hits = after.hits - before.hits;
    let start = clock.now();
    let mut held = 0;
    for _ in 0..ops {
        let a = pool[usize::try_from(rng.next() % 1000)?];
        let b = pool[usize::try_from(rng.next() % 1000)?];
        held += usize::from(bdd.implies(arena, a, b)?);
    }
    let imp = since(clock, start)?;
    let start = clock.now();
    for i in 0..ops {
        black_box(bdd.restrict(arena, pool[i % 1000], Var::new(u16::try_from(i % usize::from(VARS))?), i & 1 == 1)?);
    }
    let res = since(clock, start)?;
    out.line(cx, format_args!("random over {VARS} variables: 1000 conditions in {nodes} nodes"))?;
    out.line(
        cx,
        format_args!(
            "  and/or: {:.2} M ops/s, {:.0} ns/op, {:.1} ite steps + {:.1} hits an op, {:.1} ns per step (a step that missed the cache, the hits' time in it); arena now {} nodes, {} MB",
            usize_f64(ops) / el.as_secs_f64().max(1e-9) / 1e6,
            duration_ns(el) / usize_f64(ops),
            u64_f64(steps) / usize_f64(ops),
            u64_f64(hits) / usize_f64(ops),
            duration_ns(el) / u64_f64(steps.max(1)),
            bdd.nodes(),
            bdd.bytes() >> 20
        ),
    )?;
    out.line(
        cx,
        format_args!(
            "  implies: {:.2} M ops/s ({held} of {ops} held); restrict: {:.2} M ops/s",
            usize_f64(ops) / imp.as_secs_f64().max(1e-9) / 1e6,
            usize_f64(ops) / res.as_secs_f64().max(1e-9) / 1e6
        ),
    )?;
    Ok(())
}

#[bstd::main(src = dir("."))]
fn main(cx: &Cx, out: Out, args: Args, clock: Clock, mem: Mem, src: Dir<ReadOnly>) -> Result<(), Error> {
    // Each measurement opens an arena of its own from `mem` and drops it when done.
    for path in args.each().skip(1) {
        measure(cx, &out, &clock, &src, path, &mem)?;
    }
    random(cx, &out, &clock, &mem)
}
