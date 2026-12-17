//! An inline `const { .. }` block is borrow-checked as a body of its own (blaze-borrow
//! const_block.rs `lower_const_block`, front2 borrows_nested.rs `FlowOf::ConstBlock`), its value
//! a constant of the owner's flow. Before, a block was taken only when an allow-list found
//! nothing in it that could make a finding, and refused `ConstBlockUnchecked` otherwise: nine
//! bodies of blaze's own tree (check-17: blaze-blake3 lanes.rs `columns`, `message_columns`,
//! `rows_of`: `const { assert!(S.is_power_of_two() && S <= 16) }`; blaze-int `from_masked`,
//! blaze-own pow2_table.rs `new`, `splat`; blaze-format-core `field`, `enum_byte`, `index_of`)
//! and two `thread_local!`s of blaze-shell layout.rs (`Closure/InConstBlock`), which kept every
//! test reaching them from running.
//!
//! Rows (each body named; rustc's verdict the oracle):
//! - `pow2`: `const { assert!(N.is_power_of_two() && N <= 16) }` in a const-generic fn (a method
//!   call on a const parameter, a short-circuit, `panic!`'s `format_args!`): CLEAN.
//! - `nonzero`: `const { assert!(N > 0, "N must be positive") }`: CLEAN.
//! - `locals`: a `let`, a reference to it, a read through it and a method call inside: CLEAN.
//! - `promoted`: `const { &7 }` returned as `&'static u32` (the tail's temporary extended to
//!   `'static`, the result laid `'static`): CLEAN.
//! - `closure_inside`: `const { |x| x + 1 }` coerced to `fn(u32) -> u32`: CLEAN.
//! - `pick`: `thread_local!`'s shape, `const { if needs_drop::<T>() { |x| x } else { |x| ..
//!   } }`: CLEAN. `LOCAL_CACHE`: a lazy `thread_local!` itself: CLEAN.
//! - `atomics`: `[const { AtomicUsize::new(0) }; 4]`: CLEAN.
//! - FINDINGS (rule 23: the block really is checked; under the allow-list the first was refused,
//!   under "a constant, nothing inside lowered" all three were silently accepted):
//!   `moved_twice`, `const { let s = S; eat(s); eat(s); }`: E0382 in the block;
//!   `closure_moves_twice`, the same inside a closure inside the block: E0382 in the closure;
//!   `dangles`, `const { let a = 5; &a }` as `&'static u32`: a finding (rustc E0597: a local
//!   is no temporary, so not extended; the result is `'static`).
//!
//! Needs the installed toolchain under `$HOME/.blaze/toolchain`. NOT RUN by the writer (a
//! write-only lane, 2026-11-28).


use crate::test_assert::Must;
use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::BorrowVerdict;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const MAIN: &str = "use std::cell::RefCell;
use std::sync::atomic::AtomicUsize;

fn main() {}

pub struct S;

pub const fn eat(_: S) {}

pub const fn twice(x: u32) -> u32 {
    x * 2
}

thread_local! {
    static LOCAL_CACHE: RefCell<Vec<&'static str>> = RefCell::new(Vec::new());
}

pub fn pow2<const N: usize>() -> usize {
    const { assert!(N.is_power_of_two() && N <= 16) };
    N
}

pub fn nonzero<const N: usize>() -> usize {
    const { assert!(N > 0, \"N must be positive\") };
    N
}

pub fn locals() -> u32 {
    const {
        let a = twice(3);
        let r = &a;
        *r + a.count_ones()
    }
}

pub fn promoted() -> &'static u32 {
    const { &7 }
}

pub fn closure_inside() -> fn(u32) -> u32 {
    const { |x| x + 1 }
}

pub fn pick<T>() -> fn(u8) -> u8 {
    const { if std::mem::needs_drop::<T>() { |x| x } else { |x| x.wrapping_add(1) } }
}

pub fn atomics() -> [AtomicUsize; 4] {
    [const { AtomicUsize::new(0) }; 4]
}

pub fn moved_twice() {
    const {
        let s = S;
        eat(s);
        eat(s);
    }
}

pub fn closure_moves_twice() -> fn() {
    const {
        || {
            let s = S;
            eat(s);
            eat(s);
        }
    }
}

pub fn dangles() -> &'static u32 {
    const {
        let a = 5;
        &a
    }
}
";

fn shown(item: &str, v: &BorrowVerdict<'_>) -> String {
    let found: Vec<String> = v.findings.iter().map(|d| format!("{} at {:?}: {}", d.code, item.get(usize::try_from(d.start).must("source offset")..usize::try_from(d.end).must("source offset")).unwrap_or("<out of range>"), d.text)).collect();
    format!("{found:?} refused {:?} within {:?}", v.refused, v.within)
}

#[test]
fn inline_const_blocks_are_checked_as_their_own_bodies() {
    let heap = blaze_own::testing::heap();
    let home = std::env::var("HOME").must("HOME is set");
    let shelf = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = Toolchain::open(&mut DirShelf::new(shelf.clone())).unwrap_or_else(|e| panic!("the toolchain at {shelf}: {e}"));
    let files = [("/consts/src/main.rs".to_string(), MAIN.to_string())];
    let edition = edition::PackageEdition::of_manifest("2024").must("Rust 2024");
    let user = UserCrate { name: "consts", dir: "/consts/", root: "/consts/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("the crates: {e}"));
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve_crates: {e}"));

    let sources = [SourceFile { path: "src/main.rs", text: MAIN }];
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).must("the command's frame");
    let mut world = ProjectWorld::new(&names, &frame, &sources, heap.alloc()).unwrap_or_else(|e| panic!("front2: {e}"));
    let bodies = world.bodies(heap.alloc());
    let name_of = |b: &BodyRef<'_>| -> String {
        match b {
            BodyRef::Free(k) => names.item_text(*k).and_then(|t| t.name).unwrap_or("?").to_string(),
            BodyRef::Member { name, .. } => name.to_string(),
        }
    };
    let find = |n: &str| bodies.iter().find(|(b, _)| name_of(b) == n).map(|(b, _)| *b).unwrap_or_else(|| panic!("`{n}` listed"));
    let text_of = |b: BodyRef<'_>| {
        let k = match b {
            BodyRef::Free(k) => k,
            BodyRef::Member { container, .. } => container,
        };
        names.item_text(k).must("the body's item text").text
    };

    let clean = ["pow2", "nonzero", "locals", "promoted", "closure_inside", "pick", "atomics", "LOCAL_CACHE"];
    let finding = [("moved_twice", Some("E0382")), ("closure_moves_twice", Some("E0382")), ("dangles", None)];
    // Print every verdict first, so one run shows them all, whichever assertion fails.
    let mut verdicts = Vec::new();
    for n in clean.iter().copied().chain(finding.iter().map(|f| f.0)) {
        let b = find(n);
        let (types, v) = world.check_borrows(b, heap.alloc());
        let line = shown(text_of(b), &v);
        println!("borrows {n}: types clean {} {line}", types.is_clean());
        let codes: Vec<&'static str> = v.findings.iter().map(|d| d.code).collect();
        verdicts.push((n, types.is_clean(), v.refused.is_none(), codes, line));
    }
    let of = |n: &str| verdicts.iter().find(|row| row.0 == n).must("checked above");

    for n in clean {
        let (_, types, checked, codes, line) = of(n);
        assert!(*types, "`{n}`: its types are not clean: {line}");
        assert!(*checked, "`{n}` not borrow-checked (refused): {line}");
        assert!(codes.is_empty(), "ORACLE `{n}`: rustc accepts it: {line}");
    }
    for (n, code) in finding {
        let (_, types, checked, codes, line) = of(n);
        assert!(*types, "CONTROL `{n}`: its types are not clean: {line}");
        assert!(*checked, "CONTROL `{n}` not borrow-checked (refused): {line}");
        match code {
            Some(c) => assert!(codes.contains(&c), "CONTROL `{n}`: rustc says {c}, the check found {codes:?}: {line}"),
            None => assert!(!codes.is_empty(), "CONTROL `{n}`: rustc refuses it, yet it checked clean: {line}"),
        }
    }
}
