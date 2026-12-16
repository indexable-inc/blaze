---
status: plan
summary: "Identity, not spelling (class 5): a name is decided by what it resolves to, the program's facts by the Machine it is built for, a capability by a name nothing rebinds; built: blaze-lint's module-rule hook, the lints path_by_spelling, host_target_fact, capability_shadowed and core_assert_eq with file marks as named escapes and per-crate ratchets, bstd::test's reflection asserts, std-not-bstd's below-bstd tier; planned: the Machine threaded into the builders and the keys."
date: 2026-11-27
---
# Identity, not spelling

## What and why

Class 5 of the 2026-11-27 cleanup is a decision made by how a thing is spelled instead of
what it is. `name == "format_args"` decides a built-in by a spelling that a user's
`macro_rules! format_args` also has. `matches!(krate, "core" | "std")` decides a crate by a
name that `extern crate x as core` changes. `cfg!(target_os = "macos")` in a code generator
gives every program the HOST's rule. A loop that binds `a` hides the allocator `a`. Each one
is right on the cases the author tried and wrong on the rest, and no key holds what decided it.
Rules 21 (keys-cover-every-input), 55 (own-the-language) and 75 (nothing-ambient).

## Built (uncompiled at this writing)

- **Hook.** `crates/blaze-lint/src/rules.rs`. A rule in a file of its own is one `Module`
  row: rule, template (= 1000 + id), names, version, test exemption, kinds with messages, and
  `check(&View, &mut Sink)` over one unit's tokens. Registering it takes one line each in
  `Rule`, `Template` and `MODULES`.
  - A file mark (`FILE_MARKS`) is a counted escape, read by `RootMarks` from the file's own
    top (never the crate root's) into `Scope::marks` and so into every unit's key.
  - The rule bitsets and the marks keys are u128 (99 rules).
- **`blaze::path_by_spelling`** (`rules/path_by_spelling.rs`). It reports:
  - `==` / `!=`;
  - a `matches!` or `match` arm literal;
  - `starts_with` / `ends_with` / `contains` / `strip_*` with an identifier-like literal on a
    name-like operand;
  - a `const` / `static` table of such literals.

  The escape is `#![blaze::spelling_table = "<why>"]`, and the reason is required.
- **`blaze::host_target_fact`** (`rules/host_target_fact.rs`). It reports `cfg!` and
  `#[cfg]` / `#![cfg]` / `cfg_attr` whose predicate names `target_*`, `unix` or `windows`.
  The escape is `#![blaze::host_glue]`, for a file that selects blaze's own system calls.
- **`blaze::capability_shadowed`** (`rules/capability_shadowed.rs`).
  - A capability is a parameter typed `Alloc`, `Cx`, `Heap`, `Frame`, `Fs`, `Dir`, `Clock`,
    `Env`, `Net`, `Rng` or `Out`, or a generic bounded by `Allocator`. So is a `let` typed so
    or made by `.alloc()` / `.frame()`.
  - It reports a `let`, `for`, closure parameter or match arm that rebinds one, except
    `let x = x..`. Test code is read.
- **`blaze::core_assert_eq`** (`rules/core_assert_eq.rs`) reports a bare, `core::` or
  `std::` `assert_eq!` / `assert_ne!`, test code included.
  - `bstd::test::assert_eq!` / `assert_ne!` (`crates/blaze-std/src/test_asserts.rs`) print
    both sides by reflection with no `Debug` bound. `expect_err` / `expect_ok` replace
    `unwrap_err` / `unwrap`.
  - `crates/harness/harness-learn` is ported, and its test-only `Debug` derives are gone.
- **Ratchets & hard-zero gates.** `host-target-fact` is held at hard zero (no ratchet file); the
  remaining per-crate lists live in `tools/ratchets/` (`path-by-spelling.txt`,
  `capability-shadowed.txt`, `core-assert-eq.txt`). They only fall,
  and a crate with no row is held to 0.
  - The script spelling.rs (in scripts' bin) counts the findings. The first two lists cover
    the compiler crates outside tests (and blaze-cli's `engine*.rs` for host facts). The last
    two cover every member (or every one on bstd), tests too.
- **std-not-bstd** (`crates/blaze-cli/src/units.rs`). A Rust-edition library in bstd's own
  dependency closure meets `std = "bstd"` without `std-allow-rust` when its root has
  `#![no_std]` and denies `blaze::std_use`. The lint stage then refuses any std or alloc path
  in every file of it.

## Counts (rg approximation, before the lint has run on the tree)

| lint | sites by crate |
|---|---|
| path_by_spelling (922; 721 tables, most language-defined) | ladder 244, scope 125, body 109 (text format), solve 102 (test DSL), proc-macro 98, lint 78, expand 67, lower 39, export 20, lir 18, build 13, typeck 5, emit 2, body-build 2; the rest 0 |
| host_target_fact (406, `cfg!` + `#[cfg]`) | emit 206, proc-macro 94, ladder 59, scope 31, build 9, cli engine 4, solve 2, lir 1 |
| capability_shadowed | raw upper bounds only, 964 (ladder) to 1 (body-drops): the lint's `write` gives the count |

Forty path_by_spelling sites sampled: 5 real identity bugs, 17 language-defined spellings, 3
diagnostic wording, 15 other. The bugs: `23cbee8a30^:crates/blaze-lower/src/machine.rs:4200` and `:4273` (`format_args_nl`, now in `crates/blaze-zir/src/body/machine.rs`);
`blaze-scope/src/resolve.rs:3381` and `:4289`, ladder `body_host.rs:305` (`"std"`);
`blaze-scope/src/task/lower.rs:1082`, `blaze-expand/src/attr_value.rs:225` (`"core" | "std"`);
`blaze-expand/src/derive.rs:112`. Most host_target_fact sites are tests or host glue; the
program facts are emit `opt/mod.rs:193` (the tail-call rule), lir `simplify/memssa.rs:2465`
(endian) and cli `engine_export.rs:3378` (Mach-O re-signing).

## Host facts: threading the `Machine`

What the program is built for is blaze-tier's `Machine { arch, os, features }` (`regs.rs`).
The pieces that read the host instead:

1. **Pointer size.** `PTR_BYTES` (blaze-build `layout.rs:117`) and `PTR_BITS` (build
   `walk.rs:73`, body-build `lib.rs:70`, ladder `run/special.rs:83`) are host constants.
   - `Layouts::new_in` (`layout.rs:1089`) hardcodes 8, beside an unused `with_ptr_bytes_in`.
   - Fix: add `Machine::ptr_bytes()` and an endian to `Machine`.
   - Replace `new_in` with `Layouts::new_in(machine, alloc)` (a whole port, every caller in
     one batch).
   - The builders (blaze-build, blaze-body-build, blaze-lir's builder) take the `Machine`
     where they take the layouts, and the three `PTR_BITS` read `layouts.ptr_bits()`.
2. **The OS.** blaze-emit `x86_64.rs:868` passes `Os::Linux` to `detect_tail_calls`.
   - Fix: pass `machine.os`, since `Tier::emit` already holds the `Machine`.
   - `emit_a64_with_ipra` (`opt/mod.rs:185`) takes `features: u64`. Fix: hand it the
     `Machine`, so that `:193` becomes `machine.os == Os::MacOs`.
3. **Endian.** memssa's `cfg!(target_endian)` becomes `machine.endian`.
4. **Mach-O re-signing.** `resign_macho_after_patch` follows the output's object format. It
   stays host glue only for the act of running the patched file here.

**The key tension (no key changed here).** Today no body, layout or code record's key holds
the target, because the target is the host. Correct is the `Machine` in every key whose value
reads it. There are two ways to get there:

- **Whole `Machine` in the build's root key.**
  - It is simple and over-keys: every record of a cross build is new, and every record is
    missed once when the root key's format changes (no migrations: a fresh generation).
- **Per item, only the `Machine` facts its body read** (pointer size, endian, OS).
  - It is exact, so most bodies are target-independent and shared across targets.
  - But it needs read-tracing of the `Machine` (the read-addressed design), and a missed read
    is a key bug (`TwoValues`).

Incremental-first prefers the second. The first is safe now. The pick is open: decide it
before any cross-target build is offered.

## Escapes and what the lints cannot see

- Both file marks are counted by `rg 'blaze::spelling_table|blaze::host_glue'`. A reason
  that says nothing marks nothing.
- They are token rules: no types and no resolution. path_by_spelling keys on the operand's
  name: a `path` holding a file path is reported, and an unnamed name is missed.
  capability_shadowed sees no capability reached through `self` and no type alias.
  core_assert_eq cannot see a `use`, so only a qualified `test::assert_eq!` is accepted.
- Each rule's module doc lists its misses. The typed forms are later work: a lang-item or
  def-id check in blaze-typeck, and the `Machine` as a key input.

## Next

1. Register the four lints in blaze-lint-defs, and the two marks in blaze-surface's
   tool attributes.
2. Run the ratchet's `write`, then deny the lints in the zero-row crates.
3. Fix the five identity bugs, mark the language tables, port the `Machine` (above), and
   port the crates on bstd to `bstd::test` asserts.
