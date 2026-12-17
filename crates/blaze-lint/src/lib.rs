//! blaze's lints, rebuilt for the item layer (docs/plan/design/lints-stage.md).
//!
//! A rule is a pure function of one item: the item's own bytes (its text, with its child items'
//! ranges left out as holes) and the [`Scope`] its parent's text gives it. Every enabled rule
//! runs in one pass over the item's tokens ([`lint`], [`Units::lint_all_zir`]). A pass can lex its
//! bytes or read ZIR's existing tokens. Each token goes to the rules registered for its kind
//! (a word to the rules that read that word, a `[` to the index rule, a line comment to the hatch rule).
//!
//! A [`Finding`] holds what rule 81 asks of a record and nothing else: its template (which names
//! its [`Rule`], a stable small number with a name and a version), an item-relative byte range
//! (never `file:line:col`, rule 71), its message as integer arguments (a range of the item, or a
//! row of the rule set's tables), and zero or more [`Fix`]es, each a list of [`Edit`]s. It has
//! no level: whether it is an error, advice or off is decided when it is printed, from the
//! [`Levels`] the configuration gives ([`Levels::of`]).
//!
//! What the results are a function of is a [`RuleSet`]'s identity ([`RuleSet::id`], a digest of
//! the rules' ids, versions and tables), the item's text and holes, and the scope's
//! [`Scope::key`]: the three go into the record's key (rule 65, computed before the work).
//!
//! # The floor (rule 67)
//!
//! A lint pass must read every byte of the item's own text once: the floor is one lex of those
//! bytes, plus one table probe per identifier. Each identifier gets its word number while it is
//! lexed, one probe of a perfect hash fixed at compile time (`sequences::WORDS`); a word no rule
//! reads costs nothing more. Every rule that looks for a token sequence (`todo !`, `. await`,
//! `Vec :: new (`) shares one trie built at compile time (`matcher`): per token, one load for
//! the root and one per live state (at most the longest sequence's length, usually none), the
//! same for one sequence rule or fifty. The other rules keep their dispatch on the word, with
//! short forward scans at a handful of words (`fn`, `type`, `[`, a test attribute, `loop {`). The example (`examples/run.rs`) prints the lex
//! of the same bytes beside the lint, and their ratio. Measured 2026-11-16 on the integration
//! tree's `crates/` (4,767 files, 89 MB, 290,858 units, one thread): lint 492 ms, lex 161 ms, a
//! ratio of 3.05; with no rule enabled 379 ms. So the distance to the floor is per unit (scratch
//! allocated per unit, a lexer start per run between holes), not the rules; scratch reused
//! across units is the next step.
//!
//! # What a typed rule will take
//!
//! Every rule here reads text and tokens only. A rule that needs types (a clone of a type that is
//! `Copy`, a receiver's real type for a rename) is the second kind: it takes the item's typed
//! body record as well as its text, and its key adds that record's key. [`Input`] names the two
//! kinds; only [`Input::Text`] is built.

#![no_std]
#![forbid(unsafe_code)]
#![expect(internal_features, reason = "read repr integer tags with the safe discriminant_value intrinsic")]
#![feature(core_intrinsics)]
#![feature(allocator_api, variant_count, register_tool, custom_inner_attributes)]
// `#![blaze::spelling_table = ".."]` on rules/path_by_spelling.rs: the module rules' file marks.
#![register_tool(blaze)]
#![deny(blaze::std_use)]

mod allowed;
mod autofix;
pub mod complexity_lint;
pub mod dup;
mod engine;
mod fix;
mod large_result;
mod linear_in_loop;
mod loop_tokens;
mod marks;
mod message;
pub mod pgo;
mod redundant_auto_derive;
mod rules;
pub mod scan;
mod sequences;
mod units;
mod variants;

mod wave1;
mod wave2;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod wave1_tests;
#[cfg(test)]
mod wave2_tests;

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

pub use allowed::{
    ALLOWED_STATICS, Allowed, AllowedStatic, is_fmt_impl_path, is_format_core_path,
    is_hermetic_path, statics_of_path,
};
pub use complexity_lint::{
    CORE_COMPILER_CRATES, ComplexityClass, ComplexityConfig, ComplexityFinding,
    ComplexityLintKind, analyze_complexity, analyze_complexity_with,
    is_core_compiler_crate_path, parse_max_complexity_attr,
};
pub use engine::Scratch;
pub use fix::{FixError, apply, apply_all};
pub use marks::{CrateMarks, LevelSet, LintLevels, MarksKey, OwnHeads, RootMarks};
pub use message::show_message;
pub use rules::prefer_bstd_battery::{ModuleBindings, module_bindings, module_bindings_zir, top_level_battery_bound};
pub use rules::{FileMarks, TEMPLATE_BASE, kind_of};
pub use units::{ChildHoles, HOLE_MARK, HOLE_MARK_LEN, OwnUnit, UnitLinted, UnitPlan, Units, holes_in, own_place, own_text, real_place, real_range};
pub use variants::{Geometry, Variants, VariantsView};
pub use wave1::{ActiveLintMask, SyntaxFinding, Wave1Options, lint_with_wave1};

/// A byte range of an item's text, relative to the item's first byte (rule 71).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    #[inline]
    pub const fn new(start: u32, end: u32) -> Span {
        Span { start, end }
    }

    /// The selected text, empty for reversed, out-of-bounds or non-UTF-8 boundaries.
    #[inline]
    pub fn of<'t>(self, text: &'t str) -> &'t str {
        text.get(index(self.start)..index(self.end)).unwrap_or("")
    }

    #[inline]
    pub const fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }
}

/// A run of entries of one of [`Findings`]' columns, from `from` up to `to`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct Run {
    pub from: u32,
    pub to: u32,
}

// Zero-extend little-endian fields in const contexts without const trait conversions.
#[inline]
const fn zero_extend<const N: usize, const M: usize>(bytes: [u8; N]) -> [u8; M] {
    const { assert!(N <= M) };
    let mut out = [0; M];
    out.split_at_mut(N).0.copy_from_slice(&bytes);
    out
}

// Source offsets fit every supported target's pointer width. Keep the
// reverse operation explicit for the low word of a wire-format length.
#[inline]
const fn index(offset: u32) -> usize {
    usize::from_le_bytes(zero_extend(offset.to_le_bytes()))
}

#[inline]
const fn low_u32(value: usize) -> u32 {
    let [a, b, c, d, ..] = value.to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

impl Run {
    #[inline]
    pub const fn len(self) -> usize {
        index(self.to.saturating_sub(self.from))
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.from >= self.to
    }

    #[inline]
    fn range(self) -> core::ops::Range<usize> {
        index(self.from)..index(self.to)
    }
}

/// A lint rule: its number is its stable id (cited by records and configuration), its name the
/// one people write.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
pub enum Rule {
    /// A bare `as` cast to a primitive integer type (casts.rs).
    Casts = 1,
    /// A `.clone()` or `Clone::clone(..)` call, by what it duplicates (clones.rs).
    Clones = 2,
    /// What is left of the global heap: `Global`, a signature that fixes its caller's allocator,
    /// an `// alloc:` hatch, an expected `blaze::implicit_allocator` (allocs.rs).
    Allocs = 3,
    /// A function signature or alias whose error is untyped (untyped.rs).
    Untyped = 4,
    /// A function that calls itself directly (recursion.rs).
    Recursion = 5,
    /// A place a library can stop the program (stops.rs).
    Stops = 6,
    /// A path from `std` or `alloc` (ambient.rs).
    Ambient = 7,
    /// An `unsafe` block or impl with no comment stating its assumption above it.
    UnsafeComment = 8,
    /// A formatting macro (`format!`, `write!`, `println!` and family) outside test code.
    FormatMacro = 9,
    /// A name that moved: an old method name of blaze-own's collections.
    Renamed = 10,
    /// A heap reached for instead of handed down: the process's allocator (`Alloc::global()`,
    /// `Heap::process()`), or std's heap with no allocator named (`Vec::new()`, `format!`,
    /// `.to_string()`).
    AmbientHeap = 11,
    /// `async` code: blaze's own code is explicit state machines (`async fn`, `async {`,
    /// `.await`).
    NoAsync = 12,
    /// A read of process state not passed in (rule 75): the clock, the environment, randomness,
    /// a hash seed, the process itself.
    AmbientRead = 13,
    /// Work left undone: `todo!`, `unimplemented!`, `dbg!`, and `unreachable!()` with no message.
    LeftUndone = 14,
    /// A wait with no deadline (rule 18): `.recv()`, `.join()`, `.wait()`, `.lock()` with no
    /// argument, and a `loop` with no `break`, `return` or `?`.
    UnboundedWait = 15,
    /// A hash table whose hasher is not written at the use (decision D125): std's or hashbrown's
    /// tables and hashers (`std::collections::HashMap`, `hash_map::RandomState`,
    /// `DefaultHasher`), and the constructors that build the hasher from `Default`
    /// (`HashMap::new_in(`, `IndexSet::with_capacity_in(`).
    AmbientHasher = 16,
    /// An integer literal equal to the number of variants of an enum of its file, where a count
    /// is meant (a `const`'s whole value, an array's length, a range's end): written
    /// `core::mem::variant_count::<E>()` it cannot go stale (variants.rs). The one rule that
    /// reads its file, through [`Variants`].
    VariantCount = 17,
    /// An options struct (`#[blaze::args]`, rule 83, D126) written other than as a literal
    /// directly in the call that takes it: a TYPED rule, decided by the body check (blaze-typeck
    /// rules/args_inline.rs), never by this crate's token pass ([`Rule::typed`]). On from
    /// [`Step::Edition`] (advice), an error in [`Step::Strict`] ([`Step::levels`]).
    ArgsInline = 18,
    /// An operation only `unsafe` code may do, written in an `unsafe fn`'s body of edition 2024
    /// outside any `unsafe` block: rustc's `unsafe_op_in_unsafe_fn`, warn by default in 2024 (the
    /// Edition Guide, "unsafe_op_in_unsafe_fn warning"). A TYPED rule (blaze-typeck
    /// rules/unsafety.rs), filed only for 2024 bodies; advice at every step, as rustc warns.
    UnsafeOpInUnsafeFn = 19,
    /// State the process keeps with no owner (D170 C3): `thread_local!`, `static mut`, and a
    /// `static` whose type holds interior state (a cell, a lock, an atomic, a once or lazy
    /// value). C3's three (the foreign heap, the profile ring, the signal handler) are not
    /// reported in their crates, by name ([`ALLOWED_STATICS`], D173); a `#[global_allocator]`
    /// attribute alone allows nothing. The lint `blaze::process_static` ([`Rule::lint`]).
    ProcessStatic = 20,
    /// In a sans-IO core (a crate or module whose root says `#![blaze::sans_io]`, which its
    /// [`Scope::sans_io`] carries): a path to the file system, the network, a process, the OS,
    /// the environment or a thread, a print, a blocking wait, or a wall-clock read. A core
    /// returns what to do as its machine's output; its driver (`#![blaze::driver]`) does it. The
    /// lint `blaze::sans_io_core`.
    SansIoCore = 21,
    /// A lock constructed in shipped code with no reason (D179): `Lock::new`, `Lock::unrecorded`,
    /// `Lock::probed`, `ReadLock::new`, `ReadLock::unrecorded` (blaze-core's lock.rs), bstd's
    /// `Lock::new`, `RwLock::new` and `RankedLock::new`, and `SharedMap::new_in`, where no
    /// `#[blaze::lock_exception(tried = "..", why = "..")]` is on the statement, field,
    /// `static`, `const` or item that holds the call ([`Scope::lock_reason`] for one on an
    /// ancestor item). State shared between workers is published, gathered or claimed; a lock
    /// is the named exception, and says which shape it could not be. The lint
    /// `blaze::lock_without_reason`.
    LockWithoutReason = 22,
    /// `unsafe` code (`unsafe {`, `unsafe fn`, `unsafe impl`, `unsafe trait`, `unsafe extern`,
    /// `#[unsafe(..)]`) in a crate whose root does not carry `#![blaze::trust(unsafe, reason = "..")]`.
    /// The lint `blaze::workspace_unsafe`.
    WorkspaceUnsafe = 23,
    /// `Ordering::SeqCst` without a `// seqcst: <why>` comment explaining why one total order is
    /// needed. The lint `blaze::seqcst_unexplained`.
    SeqCstUnexplained = 24,
    /// Raw synchronization primitives (`sync::{Mutex, RwLock, Condvar, Barrier}`,
    /// `parking_lot::{Mutex, RwLock, Condvar}`, `dashmap::DashMap`, `mpsc::{channel, sync_channel}`).
    /// The lint `blaze::raw_sync`.
    RawSync = 25,
    /// Blocking or OS-thread operations on a pool (`thread::{sleep, spawn, scope, yield_now, park,
    /// available_parallelism}`, `hint::spin_loop`). The lint `blaze::blocking_on_pool`.
    BlockingOnPool = 26,
    /// `mem::transmute` or `mem::transmute_copy` (direct call or turbofish). The lint
    /// `blaze::transmute`.
    Transmute = 27,
    /// A bare `bool` parameter on a public function where a two-variant enum or `#[blaze::args]`
    /// options struct should name the choice. The lint `blaze::bool_param`.
    BoolParam = 28,
    /// Two adjacent parameters of the same primitive or string type on a public function that can
    /// be silently transposed at call sites. The lint `blaze::swappable_parameters`.
    SwappableParameters = 29,
    /// A bare numeric parameter on a public function whose name encodes a unit or entity identity
    /// (`_ns`, `_ms`, `_bytes`, `_id`, `timeout`, `port`, ...) and should be a zero-cost newtype.
    /// The lint `blaze::primitive_meaning`.
    PrimitiveMeaning = 30,
    /// A function returning an anonymous tuple carrying unnamed state (e.g. `(Option<T>, bool)`,
    /// `(T, bool)`, `Option<(A, B, C)>`) where a named struct should name each field.
    /// The lint `blaze::anon_tuple_return`.
    AnonTupleReturn = 31,
    /// A large `match` (`>= 8` arms) hand-mapping enum variants to sequential integer tags where
    /// `#[repr(..)]`, `core::mem::discriminant`, `bstd::reflect::EnumMeta`, or `bstd::comptime`
    /// derive belongs. The lint `blaze::hand_written_derivable`.
    HandWrittenDerivable = 32,
    /// A procedural macro definition (`#[proc_macro]`, `#[proc_macro_derive]`,
    /// `#[proc_macro_attribute]`) where Blaze's `comptime` reflection should be used instead.
    /// The lint `blaze::proc_macro_derive`.
    ProcMacroDef = 33,
    /// Double heap indirection via `Arc<Vec<...>>` or `Arc<String>` in type syntax where
    /// `bstd::cap::ThinArcSlice` / `bstd::cap::ThinStr` gives a single thin pointer and a single
    /// allocation. The lint `blaze::double_indirection_arc`.
    DoubleIndirectionArc = 34,
    /// Raw `"sandbox-exec"` or `"/usr/bin/sandbox-exec"` process spawn outside
    /// `bstd::procs::hermetic`, where `bstd::procs::hermetic::Hermetic` provides cross-platform
    /// macOS Seatbelt + Linux Landlock/seccomp from one sans-IO `Plan`.
    /// The lint `blaze::raw_sandbox_exec`.
    RawSandboxExec = 35,
    /// Deprecated `&mut` / `ref mut` unique reference spelling (`docs/plan/design/edition.md`,
        /// change 10): Blaze spells unique references `&uniq` and `ref uniq`, with mechanical auto-fix.
    /// Does not flag `let mut`, `*mut`, `&raw mut`, or `mut x` bindings.
    /// The lint `blaze::mut_ref`.
    MutRef = 36,
    /// Hardcoded magic slice range length (`bytes.get(0..3) == Some(..)`, `bytes.get(at..at + 2)`,
    /// `&s[..7] == b".."`, or `starts_with` followed by a hardcoded advance) where the length should
    /// be derived via `strip_prefix`, `starts_with`, `.len()`, `size_of::<T>()`, or a named `const`.
    /// The lint `blaze::magic_slice_len`.
    MagicSliceLen = 37,
    /// Boolean-to-integer `as` cast (`(a == b) as u32`, `x.is_some() as usize`) that should use
    /// infallible `T::from(..)` (with mechanical auto-fix). The lint `blaze::bool_as_int`.
    BoolAsInt = 38,
    /// Manual slice length/index idioms (`x.len() == 0` / `x.len() > 0` -> `is_empty()`,
    /// `for i in 0..xs.len()` indexing `xs[i]`, `.find(..)` followed by manual slicing instead of
    /// `split_once`). The lint `blaze::manual_slice_idioms`.
    ManualSliceIdioms = 39,
    /// Test-code ambient leaks (`Alloc::global()` in tests and `#[cfg(test)] extern crate std;`)
    /// that trip Blaze's `alloc_global_tests` and `std-alloc-tests` ratchets.
    /// The lint `blaze::test_ambient_leak`.
    TestAmbientLeak = 40,
    /// `let mut x = ..;` where `x` is never rebound (`x = ..`) and only borrowed uniquely
    /// (`&uniq x` / `&mut x`); under Blaze's edition `let x` permits `&uniq x` directly and
    /// `mut` is reserved for local rebinding. The lint `blaze::mut_for_uniq_borrow`.
    MutForUniqBorrow = 41,
    /// Borrowed `&Io` / `&mut Io` / `&bstd::io::Io` capability bundle outside `blaze-std` and
    /// tests: functions and structs should take only the narrow capabilities they actually use
    /// (`&Out`, `&Fs`, `&Clock`, `&Host`, `&Args`, `CxSpawn`, ...).
    /// The lint `blaze::io_ref`.
    IoRef = 42,
    /// Unused private `use` bindings or redundant braces (`use a::{X, Y};` -> `use a::Y;`,
    /// `use a::{X};` -> `use a::X;`), with a mechanical fix minimizing imports.
    /// The lint `blaze::unused_import`.
    UnusedImport = 43,
    /// Unnecessary `mut` on a `let mut x = ...;` binding or `fn` parameter that is never mutated,
    /// with a mechanical fix removing `mut `.
    /// The lint `blaze::unused_mut`.
    UnusedMut = 44,
    /// Calling `.leak()` / `Box::leak` / `Vec::leak` outside process-root initialization: bump
    /// arenas should use `DropWith<Alloc<'_>>` or `frame.alloc_str()`, and long-lived arena allocations can use
    /// `blaze_own::ArenaBase`/`Ref32` or `const`.
    /// The lint `blaze::heap_leak`.
    HeapLeak = 45,
    /// Three or more adjacent `Vec`/`StdVec` local declarations or struct fields where a
    /// single-allocation `blaze_own::cap::Soa<Cols>`
    /// shares one length, capacity, and backing block. The lint `blaze::parallel_vecs`.
    ParallelVecs = 46,
    /// Violation of an opt-in `#[blaze::cost(...)]` complexity contract (time, space, or sync):
    /// a TYPED rule, decided by the body check (blaze-typeck rules/cost.rs), never by this
    /// crate's token pass ([`Rule::typed`]). Error at every step ([`Step::levels`]) because the
    /// user explicitly opted in with `#[blaze::cost(..)]`. The lint `blaze::cost_contract`.
    CostContract = 47,
    /// A `#[blaze::capability]` type stored (directly or transitively) as a field inside a type
    /// defined in a `#![blaze::sans_io]` crate or module: a TYPED rule, decided by
    /// `blaze-typeck` (`rules/capability.rs`), never by this crate's token pass
    /// ([`Rule::typed`]). Error at every step ([`Step::levels`]). The lint
    /// `blaze::capability_in_sans_io`.
    CapabilityInSansIo = 48,
    // ---- module rules (rules.rs): each one line here, one in `Template`, its row and file
    // there. The ids go on without a gap.
    /// An error dropped where nothing says so (`.ok()`, `let _ =`, `Err(_) =>`, ...):
    /// `blaze::discarded_error`, rules/discarded_error.rs.
    DiscardedError = 49,
    /// A name's spelling compared to a literal to decide what it is: `blaze::path_by_spelling`,
    /// rules/path_by_spelling.rs.
    PathBySpelling = 50,
    /// `cfg!(target_*)` / `#[cfg(target_*)]` deciding a fact of the program by the host:
    /// `blaze::host_target_fact`, rules/host_target_fact.rs.
    HostTargetFact = 51,
    /// A binding that hides a capability parameter of its function:
    /// `blaze::capability_shadowed`, rules/capability_shadowed.rs.
    CapabilityShadowed = 52,
    /// core's `assert_eq!`/`assert_ne!` where bstd's print by reflection:
    /// `blaze::core_assert_eq`, rules/core_assert_eq.rs.
    CoreAssertEq = 53,
    /// A fact of a `#[blaze::query]` trait answered as `Option` or `bool`:
    /// `blaze::query_option`, rules/query_option.rs.
    QueryOption = 54,
    /// A cache or slot behind a thread-bound cell in a struct field:
    /// `blaze::thread_bound_cache`, rules/thread_bound_cache.rs.
    ThreadBoundCache = 55,
    /// A memory or time bound that is no share of a parent's: `blaze::freestanding_bound`,
    /// rules/freestanding_bound.rs.
    FreestandingBound = 56,
    /// A key digest fed raw bytes or an integer's `MAX` by hand: `blaze::raw_key_bytes`,
    /// rules/raw_key_bytes.rs.
    RawKeyBytes = 57,
    // ---- typed rules added after the module rules took 49..57: built-in rules ([`Rule::BUILT_IN`])
    // decided by blaze-typeck, numbered on from the last module rule.
    /// A reference to a function's own local variable held live across a `.do` suspension point:
    /// a TYPED rule, decided by `blaze-typeck` (`rules/do_expr.rs`), never by this crate's token
    /// pass ([`Rule::typed`]). Error at every step ([`Step::levels`]). The lint
    /// `blaze::local_borrow_across_do`.
    LocalBorrowAcrossDo = 58,
    /// A `.do` suspension point inside a `#![blaze::sans_io]` body: a TYPED rule, decided by
    /// `blaze-typeck` (`rules/capability.rs`), never by this crate's token pass ([`Rule::typed`]).
    /// Error at every step ([`Step::levels`]). The lint `blaze::suspend_in_sans_io`.
    SuspendInSansIo = 59,
    /// An `O(N)` collection shift or linear scan (`insert_shift`, `remove_shift`, `insert(0, ..)`,
    /// `remove(0)`, `.iter().{any,find,position,rposition}(..)`, `.iter().rev().find(..)`,
    /// `.scan_for(..)`, or `.contains(..)` on a `Vec`/slice) inside a `for`/`while`/`loop` body,
    /// creating hidden `O(N²)` complexity. Default-on from [`Step::Suggest`] up.
    /// The lint `blaze::linear_in_loop`.
    LinearInLoop = 60,
    /// A `#[blaze::coarse_key]` ADT passed (directly or transitively) as a parameter to a
    /// `#[blaze::item_query]` function: a TYPED rule, decided by `blaze-typeck`
    /// (`rules/capability.rs`), never by this crate's token pass ([`Rule::typed`]). Error at
    /// every step ([`Step::levels`]). The lint `blaze::coarse_key_in_item_query`.
    CoarseKeyInItemQuery = 61,
    /// `unsafe` code (`unsafe {`, `unsafe fn`, `unsafe impl`, `unsafe trait`, `unsafe extern`,
    /// `#[unsafe(..)]`) disallowed when `--allow-unsafe` is not enabled. Error when enabled
    /// ([`Step::levels`]). The lint `blaze::unsafe_disallowed`.
    UnsafeDisallowed = 62,
    /// Hand-rolled hex lookup table, JSON control-character escape, or byte-size/duration unit
    /// formatter where `blaze-hex` / `blaze-text` already provides it: `blaze::fmt_idiom`,
    /// rules/fmt_idiom.rs.
    FmtIdiom = 63,
    /// `match <expr> { ... }` with `>= 5` string-literal arms (`string_arms * 4 >= total_arms * 3`)
    /// where `bstd::reflect::{EnumMeta, FromKebabStr, FromSnakeStr}` or `bstd::vocab!` belongs:
    /// `blaze::string_dispatch`, rules/string_dispatch.rs.
    StringDispatch = 64,
    /// Non-test struct or `fn` parameter list holding/taking `>= 3` map/set fields/params
    /// (`Map`, `Set`, `BTreeMap`, `HashMap`, `HashSet`) sharing the exact same normalized key type:
    /// `blaze::parallel_same_key_maps`,
    /// rules/parallel_maps.rs.
    ParallelSameKeyMaps = 65,
    /// Non-test struct holding `>= 3` vector fields (`Vec`, `SVec`) with the exact same
    /// normalized element type: `blaze::parallel_buckets`,
    /// rules/parallel_buckets.rs.
    ParallelBuckets = 66,
    /// `#[expect(clippy::too_many_arguments)]` / `#[allow(clippy::too_many_arguments)]` /
    /// `#[expect(too_many_arguments)]` / `#[allow(too_many_arguments)]` in non-test code:
    /// `blaze::no_expect_too_many_args`, rules/no_expect_many_args.rs.
    NoExpectTooManyArgs = 67,
    /// Compiler-verified `#[blaze::pod]` invariant violation (`#[repr(C)]`/`#[repr(transparent)]`,
    /// zero padding holes, all bit patterns valid, no pointers/refs/Drop/UnsafeCell): a TYPED rule,
    /// decided by `blaze-typeck` (`rules/pod_check.rs`). Error at every step ([`Step::levels`]).
    /// The lint `blaze::pod_invariant`.
    PodInvariant = 68,
    /// Compiler-verified `#[blaze::zeroable]` invariant violation (all-zero bit pattern invalid for
    /// a field, e.g. `&T`, `NonZero*`, `NonNull`, enum without 0 discriminant): a TYPED rule,
    /// decided by `blaze-typeck` (`rules/pod_check.rs`). Error at every step ([`Step::levels`]).
    /// The lint `blaze::zeroable_invariant`.
    ZeroableInvariant = 69,
    /// Shared mutable lock (`Mutex`, `RwLock`) in non-test code where share-nothing actors
    /// (`bstd::actors`), per-core state, or lock-free atomics/SPSC rings belong:
    /// `blaze::shared_lock`, rules/shared_lock.rs.
    SharedLock = 70,
    /// Fresh heap allocation (`Vec::new`, `String::new`, `HashMap::new`, `BTreeMap::new`,
    /// `format!`, `.to_string()`, `.to_owned()`) inside `for`/`while`/`loop` bodies:
    /// `blaze::alloc_in_loop`, rules/alloc_in_loop.rs.
    AllocInLoop = 71,
    /// Cache-hostile pointer-chasing collection (`LinkedList`, `Vec<Box<dyn ...>>`):
    /// `blaze::pointer_chasing_collection`, rules/pointer_chasing_collection.rs.
    PointerChasingCollection = 72,
    /// `.clone()` / `Clone::clone(..)` inside `for`/`while`/`loop` bodies:
    /// `blaze::clone_in_loop`, rules/clone_in_loop.rs.
    CloneInLoop = 73,
    /// In a constant-time scope (`#![blaze::constant_time]` or `#[blaze::constant_time]`, carried
    /// by [`Scope::constant_time`]): variable-latency division/remainder operators (`/`, `/=`,
    /// `%`, `%=`) that cause KyberSlash-class timing leaks unless explicitly annotated with
    /// `#[expect(blaze::constant_time, reason = "..")]`. The lint `blaze::constant_time`.
    ConstantTime = 74,
    /// Manual indexed slice scans (`for i in 0..xs.len()` / `while i < xs.len()`) indexing slices
    /// by `i`: `blaze::indexed_slice_loop`, rules/indexed_slice_loop.rs.
    IndexedSliceLoop = 75,
    /// Truncating `.zip(...)` chained on `.iter()` / `.iter_mut()` / slices where
    /// `bstd::iter::zip_exact` / `try_zip_exact` eliminates silent truncation and per-element min
    /// checks: `blaze::zip_truncating`, rules/zip_truncating.rs.
    ZipTruncating = 76,
    /// Pattern/automaton compilation (`Pattern::new`, `Pattern::new_in`, `Regex::new`,
    /// `RegexSet::new`, `Glob::new`, `Finder::new`, `AhoCorasick::new`) inside `for`/`while`/`loop`
    /// bodies: `blaze::compile_in_loop`, rules/compile_in_loop.rs.
    CompileInLoop = 77,
    /// Temporary `.collect()` immediately followed by `.into_iter()` / `.iter()` / `.iter_mut()`:
    /// `blaze::collect_then_iter`, rules/collect_then_iter.rs.
    CollectThenIter = 78,
    /// Third-party crates.io imports and qualified paths covered by audited first-party `bstd`
    /// batteries (`blaze_lint_defs::batteries`): `blaze::prefer_bstd_battery`,
    /// rules/prefer_bstd_battery.rs.
    PreferBstdBattery = 79,
    /// Sequential float accumulation (`let mut acc = 0.0; for/while { acc += ...; }`) that
    /// serializes IEEE-754 addition and blocks SIMD/GPU tree reductions:
    /// `blaze::sequential_float_accum`, rules/sequential_float_accum.rs.
    SequentialFloatAccum = 80,
    /// Leading function-entry guard `assert!(param > 0)` / `!= 0` / `< bound` / `<= bound` where a
    /// refinement/pattern type or `where const { ... }` moves the check to compile time:
    /// `blaze::assert_instead_of_refinement`, rules/assert_instead_of_refinement.rs.
    AssertInsteadOfRefinement = 81,
    /// Raw GPU thread-index stride arithmetic (`global().x * ... + ...`, `thread_id * ...`) or raw
    /// `workgroup_barrier()` inside `#[gpu::kernel]` / `Thread`-taking functions:
    /// `blaze::raw_thread_math`, rules/raw_thread_math.rs.
    RawThreadMath = 82,
    /// Unbounded/data-dependent `while` or `loop` inside `#[gpu::kernel]` / `#[gpu::fragment]`
    /// causing warp/wavefront divergence: `blaze::branch_divergent_inner_loop`,
    /// rules/branch_divergent_inner_loop.rs.
    BranchDivergentInnerLoop = 83,
    /// Dynamic dispatch (`&dyn`, `&mut dyn`, `&uniq dyn`, `Box<dyn>`) used/called inside a runtime
    /// loop or GPU shader (`#[gpu::kernel]`/`#[gpu::fragment]`/`#[gpu::vertex]`):
    /// `blaze::dyn_dispatch_in_hot_loop`, rules/dyn_dispatch_in_hot_loop.rs.
    DynDispatchInHotLoop = 84,
    /// Single-field Array-of-Structs traversal (`for item in slice.iter()` / `&slice` touching only
    /// 1 distinct `.field`) where `bstd::soa` / `bstd::rows` columnar storage improves cache density
    /// and GPU coalescing: `blaze::aos_hot_traversal`, rules/aos_hot_traversal.rs.
    AosHotTraversal = 85,
    /// An `unsafe { ... }` block relying only on an unverified prose `// SAFETY:` comment rather
    /// than a machine-checkable `#[blaze::proof(..)]` obligation, an enclosing refinement contract
    /// (`requires`/`ensures`/`where`), or a local `#[blaze::trust(unsafe, reason = "..")]`
    /// hardware/FFI boundary. The lint `blaze::unproven_unsafe`.
    UnprovenUnsafe = 86,
    /// Rule-74 `#[blaze::verified_by(verifier_fn)]` proof-token enforcement (deny-by-default):
    /// refuses malformed attributes, `pub` fields on proof structs, and direct `Verified*`
    /// construction outside verifier functions: `blaze::verified_by_construction`,
    /// rules/verified_by_construction.rs.
    VerifiedByConstruction = 87,
    /// Hand-rolled `u16/u32/u64/u128::from_le_bytes` / `from_be_bytes` wire-header parsers
    /// outside `blaze-format-core` (deny-by-default), pointing to `#[repr(wire(v1))]` +
    /// `Verified<T>`: `blaze::manual_wire_codec`, rules/manual_wire_codec.rs.
    ManualWireCodec = 88,
    /// Hand-rolled `enum *State` + `match (self.state, ...)` protocol loops in `#![blaze::sans_io]`
    /// crates (deny-by-default), pointing to `machine` + `terminal state`:
    /// `blaze::manual_state_machine`, rules/manual_state_machine.rs.
    ManualStateMachine = 89,
    /// Threading `alloc: &A` / `clock: &C` parameters through `#![blaze::sans_io]` functions when
    /// Blaze `using (...)` lexical capabilities apply (deny-by-default):
    /// `blaze::manual_cap_threading`, rules/manual_cap_threading.rs.
    ManualCapThreading = 90,
    /// Raw transfer/stream/connection handle structs declared without `#[blaze::linear]`
    /// (deny-by-default): `blaze::non_linear_transfer`, rules/non_linear_transfer.rs.
    NonLinearTransfer = 91,
    /// Imperative search/predicate flag loops (`let mut found = false; for ... { if ... { found = true; break; } }`
    /// or `let mut res = None; ...`) where `.iter().any(...)` / `.all(...)` / `.find(...)` belongs:
    /// `blaze::manual_any_all_find`, rules/manual_any_all_find.rs.
    ManualAnyAllFind = 92,
    /// Imperative map/filter-push loops (`let mut out = Vec::new(); for x in xs { ... out.push(...); }`)
    /// where `out.extend_from_iter(iter.filter_map(...))` under `using alloc: Alloc<'_>` belongs:
    /// `blaze::manual_map_filter_push`, rules/manual_map_filter_push.rs.
    ManualMapFilterPush = 93,
    /// Imperative scalar/monoid accumulator loops (excluding floats handled by `sequential_float_accum`)
    /// where `.sum()`, associative `reduce` or an ordered `fold` belongs. Saturating arithmetic
    /// uses `fold` because saturation on signed values can depend on grouping.
    /// `blaze::manual_fold_reduce`, rules/manual_fold_reduce.rs.
    ManualFoldReduce = 94,
    /// Temporary `Vec` populated in one `for` loop and immediately consumed linearly
    /// in the next `for` loop without later use, where fusing into a lazy iterator pipeline avoids
    /// intermediate allocation: `blaze::temp_vec_between_loops`, rules/temp_vec_between_loops.rs.
    TempVecBetweenLoops = 95,
    /// Closure inside a functional combinator (`.map`, `.filter`, `.filter_map`, `.any`, `.all`,
    /// `.find`) mutating an outer `let mut` local, breaking purity, fusion, and vectorization:
    /// `blaze::impure_combinator_capture`, rules/impure_combinator_capture.rs.
    ImpureCombinatorCapture = 96,
    /// Trivial 2-arm `match` on `Option` or `Result` re-wrapping `Some`/`None` or `Ok`/`Err`
    /// with single-expression bodies and no early exits, where `.map(...)` / `.and_then(...)` belongs:
    /// `blaze::manual_option_result_combinator`, rules/manual_option_result_combinator.rs.
    ManualOptionResultCombinator = 97,
    /// `#[allow(...)]` / `#![allow(...)]` and `#[expect(...)]` missing `reason = "..."` in
    /// first-party code (deny-by-default): `blaze::prefer_expect_over_allow`,
    /// rules/prefer_expect_over_allow.rs.
    PreferExpectOverAllow = 98,
    /// Catch-all arms in matches on enums that can be exhaustively named, checked by typeck.
    WildcardEnumMatch = 99,
    /// Error conversions that discard the cause: `blaze::swallowed_error_cause`,
    /// rules/swallowed_error_cause.rs.
    SwallowedErrorCause = 100,
    BlazeEditionForget = 101,
    BlazeEditionProcMacro = 102,
    BlazeEditionMacroRules = 103,
    BlazeEditionDerefImpl = 104,
    BlazeEditionManualFuture = 105,
    /// Silent numeric and raw-pointer `as` casts on Blaze editions: `blaze::blaze_edition_as_cast`,
    /// rules/blaze_edition_as_cast.rs.
    BlazeEditionAsCast = 106,
    /// Legacy duplicate containers and transitional aliases: `blaze::duplicate_container`.
    DuplicateContainer = 107,
    /// Chained `if`/`else if` string tests replaceable by `match s { re"..." => ... }`:
    /// `blaze::chained_str_match`, rules/chained_str_match.rs.
    ChainedStrMatch = 108,
    /// Loop pushing into `>= 2` distinct collections backed by the same bump `Frame`/`Arena`
    /// without dominating `with_capacity` / `reserve` (deny-by-default on core compiler crates):
    /// `blaze::interleaved_bump_vec_push`, complexity_lint.rs.
    InterleavedBumpVecPush = 109,
    /// `O(N)` collection shift/scan (`insert_shift`, `remove(0)`, `.contains(..)`, `.position(..)`,
    /// `.iter().find(..)`) nested inside a non-constant loop (deny-by-default on core compiler
    /// crates): `blaze::quadratic_loop_op`, complexity_lint.rs.
    QuadraticLoopOp = 110,
    /// Compile-time enforcement of `#[blaze::max_complexity(O(1) | O(N) | O(N log N))]` loop
    /// nesting depth and callee complexity contracts (deny-by-default on core compiler crates):
    /// `blaze::max_complexity_attr`, complexity_lint.rs.
    MaxComplexityAttr = 111,
    /// Redundant `#[derive(Debug, PartialEq, Eq, Hash, Clone, Copy)]` on all-`pub`-field structs
    /// in Blaze editions (machine-applicable autofix): `blaze::redundant_auto_derive`,
    /// redundant_auto_derive.rs.
    RedundantAutoDerive = 112,
    /// A store failure discarded or silently treated as a cache miss.
    SilentStoreErrorDrop = 113,
    /// Rest pattern hides fields from a cache-key digest.
    IncompleteKeyHashDestructure = 114,
    /// The existing function-like procedural macro lint, distinct from derive.
    ProcMacroFnLike = 115,
    /// An eager error constructor passed to `Option::ok_or`.
    EagerOkOrConstruct = 116,
    /// A large payload, multiple inline errors, or an inline cause of unknown size.
    LargeResultErr = 117,
    /// A budget check breaks out of a search that then reports success.
    FailOpenBudgetBreak = 118,
    /// A fallible operation can bypass restoration of a boolean field.
    BoolStateAcrossTry = 119,
    /// A digest computation can silently omit directory entries.
    LossyIoInDigest = 120,
    /// A loop performs a linear search via UFCS or a visible helper.
    NestedLinearScan = 121,
    /// Alignment rounding can overflow before the low bits are cleared.
    UncheckedAlignRound = 122,
    /// A caller constructs a brand outside the generative scope.
    BrandedAllocNew = 123,
    /// Reinterpreting bytes as a slice needs more than a Copy bound.
    UncheckedSliceCopyCast = 124,
    /// Removing a symbol prefix without checking the object format.
    UncheckedSymbolUnderscoreStrip = 125,
    /// A transmute gives borrowed storage a static lifetime.
    TransmuteLifetimeExtend = 126,
    /// A sort comparator assumes partial comparisons always succeed.
    UncheckedNanPartialCmpSort = 127,
    /// Unbounded allocation from a decoded count.
    UnboundedWithCapacity = 128,
    /// Calls unavailable in the Stage-0 standard library.
    Stage0UnsupportedStd = 129,
    /// Code generation depends on hash table iteration order.
    UnorderedMapIterInCodegen = 130,
    /// Calls to `unwrap`, `expect`, `unwrap_err` or `expect_err` in Blaze editions, including tests.
    UnwrapExpectInProd = 131,
    /// A production index or slice without a bounds proof in a Blaze edition.
    UncheckedIndexInProd = 132,
    /// An unsafe block or declaration without an explicit opt-in in a Blaze edition.
    ForbidUnsafeByDefault = 133,
    /// Declarative or procedural macro definition in a Blaze edition that denies macros.
    NoMacrosInBlazeEdition = 134,
    /// Discarded pattern or unused binding in a production error conversion,
    /// except for wildcard conversions to a unit `AllocFailure` path.
    LossyMapErr = 135,
    /// A wildcard binding discards a fallible operation in production.
    IgnoredFallibleResult = 136,
    /// A standalone, syntactically non-unit value in Blaze production code.
    UnusedNonUnitReturn = 137,
    /// A legacy blaze-own container referenced outside its defining crate in a Blaze edition.
    LegacyVecInBlazeEdition = 138,
    /// A wildcard import hides which names enter scope.
    GlobImport = 139,
    /// An effect attribute or bang clause predating slash effect rows.
    LegacyEffectAttr = 140,
    /// Inferred variants, Elvis expressions and prefixed format strings.
    ReversedSyntaxSugar = 141,
    /// Positional arguments for adjacent parameters of the same type.
    AmbiguousPositionalArgs = 142,
    /// Potentially overflowing arithmetic on size and offset values in production.
    UncheckedIntArith = 143,
    /// Legacy container wrappers. Track 1B still needs explicit `LinearGuard` cleanup.
    LegacyContainerWrapper = 144,
    /// Rust async syntax in a Blaze edition.
    AsyncAwaitInEdition = 145,
    /// A law declaration or a specification function using legacy proof syntax.
    LegacyProofSyntax = 146,
    /// A constructor or type name encoding compile-time evaluation or safety.
    AdHocConstOrSafePrefix = 147,
}

impl Rule {
    /// Language restrictions that apply to every Blaze edition, independent of lint settings.
    pub const BLAZE_EDITION: [Rule; 5] = [
        Rule::BlazeEditionForget,
        Rule::BlazeEditionProcMacro,
        Rule::BlazeEditionMacroRules,
        Rule::BlazeEditionDerefImpl,
        Rule::BlazeEditionManualFuture,
    ];

    /// Compile-time complexity & bump-arena leak rules enforced as deny-by-default errors across
    /// Blaze's core compiler crates and `Step::Edition` / `Step::Strict`.
    pub const COMPLEXITY_DENY: [Rule; 3] = [
        Rule::InterleavedBumpVecPush,
        Rule::QuadraticLoopOp,
        Rule::MaxComplexityAttr,
    ];

    pub const fn is_blaze_edition_gate(self) -> bool {
        RuleSet::BLAZE_EDITION_MASK.contains(self)
    }

    /// How many rules there are: the largest id.
    pub const COUNT: usize = core::mem::variant_count::<Rule>();

    /// Every rule, by id: the built-in rules and the module rules (rules.rs `MODULES`), each at
    /// `id - 1` (the module rules hold 49..57; the built-in rules added after them go on at 58).
    pub const ALL: [Rule; Rule::COUNT] = {
        assert!(Rule::COUNT < RuleMask::BITS, "rule ids must fit in RuleSet, with bit zero reserved");
        let mut all = [Rule::Casts; Rule::COUNT];
        let mut filled = [false; Rule::COUNT];
        let mut b = 0;
        // Bounded: one turn per built-in rule.
        while b < Rule::BUILT_IN.len() {
            let r = Rule::BUILT_IN[b];
            assert!(!filled[r.index() - 1], "a built-in rule's id is taken once");
            all[r.index() - 1] = r;
            filled[r.index() - 1] = true;
            b += 1;
        }
        let mut m = 0;
        // Bounded: one turn per module rule; an id past the count is an index out of bounds,
        // a compile error.
        while m < rules::MODULES.len() {
            let r = rules::MODULES[m].rule;
            assert!(!filled[r.index() - 1], "a module rule's id is taken once");
            assert!(rules::MODULES[m].template.rule().id() == r.id(), "module template routes to its own rule");
            all[r.index() - 1] = r;
            filled[r.index() - 1] = true;
            m += 1;
        }
        assert!(
            Rule::BUILT_IN.len() + rules::MODULES.len() == Rule::COUNT,
            "every rule is a built-in rule or a rules.rs row"
        );
        let mut check = 0;
        // Bounded: one turn per rule. `Levels` and `Cost` index by `id - 1`.
        while check < Rule::COUNT {
            assert!(filled[check] && all[check].index() == check + 1, "Rule::ALL is in id order without a gap");
            assert!(!all[check].name().is_empty(), "every rule has a name");
            check += 1;
        }
        all
    };

    /// The rules defined in this file, by id.
    const BUILT_IN: [Rule; 63] = [
        Rule::Casts,
        Rule::Clones,
        Rule::Allocs,
        Rule::Untyped,
        Rule::Recursion,
        Rule::Stops,
        Rule::Ambient,
        Rule::UnsafeComment,
        Rule::FormatMacro,
        Rule::Renamed,
        Rule::AmbientHeap,
        Rule::NoAsync,
        Rule::AmbientRead,
        Rule::LeftUndone,
        Rule::UnboundedWait,
        Rule::AmbientHasher,
        Rule::VariantCount,
        Rule::ArgsInline,
        Rule::UnsafeOpInUnsafeFn,
        Rule::ProcessStatic,
        Rule::SansIoCore,
        Rule::LockWithoutReason,
        Rule::WorkspaceUnsafe,
        Rule::SeqCstUnexplained,
        Rule::RawSync,
        Rule::BlockingOnPool,
        Rule::Transmute,
        Rule::BoolParam,
        Rule::SwappableParameters,
        Rule::PrimitiveMeaning,
        Rule::AnonTupleReturn,
        Rule::HandWrittenDerivable,
        Rule::ProcMacroDef,
        Rule::DoubleIndirectionArc,
        Rule::RawSandboxExec,
        Rule::MutRef,
        Rule::MagicSliceLen,
        Rule::BoolAsInt,
        Rule::ManualSliceIdioms,
        Rule::TestAmbientLeak,
        Rule::MutForUniqBorrow,
        Rule::IoRef,
        Rule::UnusedImport,
        Rule::UnusedMut,
        Rule::HeapLeak,
        Rule::ParallelVecs,
        Rule::CostContract,
        Rule::CapabilityInSansIo,
        Rule::LocalBorrowAcrossDo,
        Rule::SuspendInSansIo,
        Rule::LinearInLoop,
        Rule::CoarseKeyInItemQuery,
        Rule::UnsafeDisallowed,
        Rule::PodInvariant,
        Rule::ZeroableInvariant,
        Rule::ConstantTime,
        Rule::UnprovenUnsafe,
        Rule::WildcardEnumMatch,
        Rule::InterleavedBumpVecPush,
        Rule::QuadraticLoopOp,
        Rule::MaxComplexityAttr,
        Rule::EagerOkOrConstruct,
        Rule::LargeResultErr,
    ];

    /// The ten rules ported from blaze's scripts: what [`Step::Strict`] runs. The rules after
    /// them run only where a workspace names them ([`Rule::from_name`], [`RuleSet::with`]).
    pub const HOUSE: [Rule; 10] = [
        Rule::Casts,
        Rule::Clones,
        Rule::Allocs,
        Rule::Untyped,
        Rule::Recursion,
        Rule::Stops,
        Rule::Ambient,
        Rule::UnsafeComment,
        Rule::FormatMacro,
        Rule::Renamed,
    ];

    #[inline]
    pub const fn id(self) -> u16 {
        core::intrinsics::discriminant_value(&self)
    }

    /// The one-based rule id widened for indexing masks and tables.
    const fn index(self) -> usize {
        usize::from_le_bytes(zero_extend(self.id().to_le_bytes()))
    }

    pub const fn name(self) -> &'static str {
        self.metadata().0
    }

    /// Attribute spelling without the `blaze::` prefix, when the rule has one.
    pub const fn lint(self) -> Option<&'static str> {
        self.metadata().1
    }

    /// Keep the name, attribute, cache version and test exemptions together.
    /// A new rule must choose all four or identify itself as a module rule.
    const fn metadata(self) -> (&'static str, Option<&'static str>, u16, TestBits) {
        match self {
            Rule::Casts => ("casts", Some("as_cast"), 1, TestBits::ANY),
            Rule::Clones => ("clones", None, 3, TestBits::ANY),
            Rule::Allocs => ("allocs", None, 3, TestBits::CFG),
            Rule::Untyped => ("untyped", Some("untyped_error"), 3, TestBits::ANY),
            Rule::Recursion => ("recursion", None, 3, TestBits::ANY),
            Rule::Stops => ("stops", None, 12, TestBits::ANY),
            Rule::Ambient => ("ambient", Some("std_use"), 1, TestBits::ANY),
            Rule::UnsafeComment => ("unsafe-comment", None, 1, TestBits::NONE),
            Rule::FormatMacro => ("format-macro", None, 1, TestBits::ANY),
            Rule::Renamed => ("renamed", None, 4, TestBits::ANY),
            Rule::AmbientHeap => ("ambient-heap", Some("implicit_allocator"), 4, TestBits::ANY),
            Rule::NoAsync => ("no-async", Some("async_fn"), 2, TestBits::ANY),
            Rule::AmbientRead => ("ambient-read", None, 2, TestBits::ANY),
            Rule::LeftUndone => ("left-undone", None, 1, TestBits::ANY),
            Rule::UnboundedWait => ("unbounded-wait", Some("unbounded_wait"), 1, TestBits::ANY),
            Rule::AmbientHasher => ("ambient-hasher", Some("default_hasher"), 3, TestBits::ANY),
            Rule::VariantCount => ("variant-count", None, 4, TestBits::NONE),
            Rule::ArgsInline => ("args-inline", None, 1, TestBits::ANY),
            Rule::UnsafeOpInUnsafeFn => ("unsafe-op-in-unsafe-fn", None, 1, TestBits::ANY),
            Rule::ProcessStatic => ("process-static", Some("process_static"), 1, TestBits::ANY),
            Rule::SansIoCore => ("sans-io-core", Some("sans_io_core"), 2, TestBits::ANY),
            Rule::LockWithoutReason => ("lock-without-reason", Some("lock_without_reason"), 2, TestBits::ANY),
            Rule::WorkspaceUnsafe => ("workspace-unsafe", Some("workspace_unsafe"), 1, TestBits::ANY),
            Rule::SeqCstUnexplained => ("seqcst-unexplained", Some("seqcst_unexplained"), 1, TestBits::ANY),
            Rule::RawSync => ("raw-sync", Some("raw_sync"), 2, TestBits::ANY),
            Rule::BlockingOnPool => ("blocking-on-pool", Some("blocking_on_pool"), 2, TestBits::ANY),
            Rule::Transmute => ("transmute", Some("transmute"), 1, TestBits::ANY),
            Rule::BoolParam => ("bool-param", Some("bool_param"), 3, TestBits::ANY),
            Rule::SwappableParameters => ("swappable-parameters", Some("swappable_parameters"), 3, TestBits::ANY),
            Rule::PrimitiveMeaning => ("primitive-meaning", Some("primitive_meaning"), 3, TestBits::ANY),
            Rule::AnonTupleReturn => ("anon-tuple-return", Some("anon_tuple_return"), 3, TestBits::ANY),
            Rule::HandWrittenDerivable => ("hand-written-derivable", Some("hand_written_derivable"), 1, TestBits::ANY),
            Rule::ProcMacroDef => ("proc-macro-def", Some("proc_macro_derive"), 10, TestBits::ANY),
            Rule::DoubleIndirectionArc => ("double-indirection-arc", Some("double_indirection_arc"), 1, TestBits::ANY),
            Rule::RawSandboxExec => ("raw-sandbox-exec", Some("raw_sandbox_exec"), 1, TestBits::ANY),
            Rule::MutRef => ("mut-ref", Some("mut_ref"), 1, TestBits::NONE),
            Rule::MagicSliceLen => ("magic-slice-len", Some("magic_slice_len"), 1, TestBits::ANY),
            Rule::BoolAsInt => ("bool-as-int", Some("bool_as_int"), 2, TestBits::ANY),
            Rule::ManualSliceIdioms => ("manual-slice-idioms", Some("manual_slice_idioms"), 3, TestBits::ANY),
            Rule::TestAmbientLeak => ("test-ambient-leak", Some("test_ambient_leak"), 1, TestBits::NONE),
            Rule::MutForUniqBorrow => ("mut-for-uniq-borrow", Some("mut_for_uniq_borrow"), 1, TestBits::NONE),
            Rule::IoRef => ("io-ref", Some("io_ref"), 1, TestBits::ANY),
            Rule::UnusedImport => ("unused-import", Some("unused_import"), 4, TestBits::NONE),
            Rule::UnusedMut => ("unused-mut", Some("unused_mut"), 5, TestBits::NONE),
            Rule::HeapLeak => ("heap-leak", Some("heap_leak"), 3, TestBits::ANY),
            Rule::ParallelVecs => ("parallel-vecs", Some("parallel_vecs"), 3, TestBits::ANY),
            Rule::CostContract => ("cost-contract", Some("cost_contract"), 1, TestBits::ANY),
            Rule::CapabilityInSansIo => ("capability-in-sans-io", Some("capability_in_sans_io"), 1, TestBits::ANY),
            Rule::LocalBorrowAcrossDo => ("local-borrow-across-do", Some("local_borrow_across_do"), 1, TestBits::ANY),
            Rule::SuspendInSansIo => ("suspend-in-sans-io", Some("suspend_in_sans_io"), 1, TestBits::ANY),
            Rule::LinearInLoop => ("linear-in-loop", Some("linear_in_loop"), 6, TestBits::ANY),
            Rule::CoarseKeyInItemQuery => ("coarse-key-in-item-query", Some("coarse_key_in_item_query"), 1, TestBits::ANY),
            Rule::UnsafeDisallowed => ("unsafe-disallowed", Some("unsafe_disallowed"), 1, TestBits::NONE),
            Rule::PodInvariant => ("pod-invariant", Some("pod_invariant"), 1, TestBits::ANY),
            Rule::ZeroableInvariant => ("zeroable-invariant", Some("zeroable_invariant"), 1, TestBits::ANY),
            Rule::ConstantTime => ("constant-time", Some("constant_time"), 2, TestBits::ANY),
            Rule::UnprovenUnsafe => ("unproven-unsafe", Some("unproven_unsafe"), 4, TestBits::ANY),
            Rule::WildcardEnumMatch => ("wildcard-enum-match", Some("wildcard_enum_match"), 3, TestBits::NONE),
            Rule::InterleavedBumpVecPush => ("interleaved-bump-vec-push", Some("interleaved_bump_vec_push"), 7, TestBits::ANY),
            Rule::QuadraticLoopOp => ("quadratic-loop-op", Some("quadratic_loop_op"), 7, TestBits::ANY),
            Rule::MaxComplexityAttr => ("max-complexity-attr", Some("max_complexity_attr"), 8, TestBits::ANY),
            Rule::EagerOkOrConstruct => ("eager-ok-or-construct", Some("eager_ok_or_construct"), 2, TestBits::ANY),
            Rule::LargeResultErr => ("large-result-err", Some("large_result_err"), 3, TestBits::ANY),
            Rule::DiscardedError | Rule::PathBySpelling | Rule::HostTargetFact | Rule::CapabilityShadowed
            | Rule::CoreAssertEq | Rule::QueryOption | Rule::ThreadBoundCache | Rule::FreestandingBound
            | Rule::RawKeyBytes | Rule::FmtIdiom | Rule::StringDispatch | Rule::ParallelSameKeyMaps
            | Rule::ParallelBuckets | Rule::NoExpectTooManyArgs | Rule::SharedLock | Rule::AllocInLoop
            | Rule::PointerChasingCollection | Rule::CloneInLoop | Rule::IndexedSliceLoop | Rule::ZipTruncating
            | Rule::CompileInLoop | Rule::CollectThenIter | Rule::PreferBstdBattery | Rule::SequentialFloatAccum
            | Rule::AssertInsteadOfRefinement | Rule::RawThreadMath | Rule::BranchDivergentInnerLoop
            | Rule::DynDispatchInHotLoop | Rule::AosHotTraversal | Rule::VerifiedByConstruction | Rule::ManualWireCodec
            | Rule::ManualStateMachine | Rule::ManualCapThreading | Rule::NonLinearTransfer | Rule::ManualAnyAllFind
            | Rule::ManualMapFilterPush | Rule::ManualFoldReduce | Rule::TempVecBetweenLoops
            | Rule::ImpureCombinatorCapture | Rule::ManualOptionResultCombinator | Rule::PreferExpectOverAllow
            | Rule::SwallowedErrorCause | Rule::BlazeEditionForget | Rule::BlazeEditionProcMacro
            | Rule::BlazeEditionMacroRules | Rule::BlazeEditionDerefImpl | Rule::BlazeEditionManualFuture
            | Rule::BlazeEditionAsCast | Rule::DuplicateContainer | Rule::ChainedStrMatch | Rule::RedundantAutoDerive
            | Rule::SilentStoreErrorDrop | Rule::IncompleteKeyHashDestructure | Rule::LossyMapErr
            | Rule::FailOpenBudgetBreak | Rule::BoolStateAcrossTry | Rule::LossyIoInDigest | Rule::NestedLinearScan
            | Rule::UncheckedAlignRound | Rule::BrandedAllocNew | Rule::UncheckedSliceCopyCast
            | Rule::UncheckedSymbolUnderscoreStrip | Rule::TransmuteLifetimeExtend | Rule::UncheckedNanPartialCmpSort
            | Rule::UnboundedWithCapacity | Rule::Stage0UnsupportedStd | Rule::UnorderedMapIterInCodegen
            | Rule::UnwrapExpectInProd | Rule::UncheckedIndexInProd | Rule::ForbidUnsafeByDefault
            | Rule::ProcMacroFnLike | Rule::NoMacrosInBlazeEdition | Rule::IgnoredFallibleResult
            | Rule::UnusedNonUnitReturn | Rule::LegacyVecInBlazeEdition
            | Rule::GlobImport | Rule::LegacyEffectAttr | Rule::ReversedSyntaxSugar
            | Rule::AmbiguousPositionalArgs | Rule::UncheckedIntArith | Rule::LegacyContainerWrapper
            | Rule::AsyncAwaitInEdition | Rule::LegacyProofSyntax | Rule::AdHocConstOrSafePrefix => {
                let Some(module) = rules::module(self) else { panic!("module rule missing from MODULES") };
                (module.name, Some(module.lint), module.version, module.exempt)
            }
        }
    }

    /// The rule the tool lint `name` is ([`Rule::lint`]'s spelling, without `blaze::`), if any.
    pub fn from_lint(name: &str) -> Option<Rule> {
        // Resolve module metadata once, including for lookups of every member of a group.
        const NAMES: [Option<&str>; Rule::COUNT] = {
            let mut names = [None; Rule::COUNT];
            let mut at = 0;
            while at < Rule::COUNT {
                names[at] = Rule::ALL[at].lint();
                at += 1;
            }
            names
        };
        NAMES.iter().position(|&lint| lint == Some(name)).map(|at| Rule::ALL[at])
    }

    /// Project a qualified Blaze lint, alias or group onto this pass's rule ids.
    fn lint_bits(name: &str) -> RuleMask {
        let mut bits = RuleMask::EMPTY;
        for lint in blaze_lint_defs::Store::default().lints_named(Some(blaze_lint_defs::BLAZE_TOOL), name) {
            if let Some(rule) = lint.name.strip_prefix("blaze::").and_then(Rule::from_lint) {
                bits = bits.union(rule.bit());
            }
        }
        bits
    }

    /// Whether the rule is typed: decided by the body check from types (its findings are the
    /// `BodyCheck` task's records, filed whatever the step, rule 81), never by the token pass.
    /// A typed rule is in no [`RuleSet`] a step makes, so a token record's key never moves with
    /// it; the step turns it on through its level alone ([`Step::levels`]).
    pub const fn typed(self) -> bool {
        matches!(
            self,
            Rule::ArgsInline
                | Rule::UnsafeOpInUnsafeFn
                | Rule::CostContract
                | Rule::CapabilityInSansIo
                | Rule::LocalBorrowAcrossDo
                | Rule::SuspendInSansIo
                | Rule::CoarseKeyInItemQuery
                | Rule::PodInvariant
                | Rule::ZeroableInvariant
                | Rule::WildcardEnumMatch
        )
    }

    /// The rule configuration names `name` ([`Rule::name`]'s spelling), if any.
    pub fn from_name(name: &str) -> Option<Rule> {
        Rule::ALL.into_iter().find(|rule| rule.name() == name)
    }

    /// The rule's version: raised whenever what it finds changes, so a record of the old one is
    /// not read as the new one's (the version joins [`RuleSet::id`]).
    pub const fn version(self) -> u16 {
        self.metadata().2
    }

    /// The rule's bit in a [`RuleSet`] and in `LintLevels`' masks. Bit zero is reserved.
    #[inline]
    pub const fn bit(self) -> RuleMask {
        RuleMask::bit(self.id().to_le_bytes()[0])
    }

    /// The test code a site in exempts it from this rule: allocs.rs reads only `#[cfg(test)]`
    /// (and test files), every other rule test functions (`#[test]`, `#[x::test]`) too; an
    /// `unsafe` needs its comment in tests as anywhere, and a count goes stale in a test as
    /// anywhere.
    #[inline]
    pub const fn exempt(self) -> TestBits {
        self.metadata().3
    }
}

/// What a finding's message says: one variant per kind of finding, each of one [`Rule`]. Its
/// arguments are integers ([`Arg`]); the words are the template's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
pub enum Template {
    /// `x as u32`; argument: the type's range.
    CastToInt = 1,
    /// A clone whose comment, or whose receiver's declaration, says it is a refcount's.
    CloneHandle = 2,
    /// A clone whose comment says it is on the error path.
    CloneErrorPath = 3,
    /// A clone whose comment says it copies an allocation.
    CloneDeep = 4,
    /// A clone nothing says the kind of.
    CloneUnknown = 5,
    /// The word `Global` outside a `use`.
    AllocGlobal = 10,
    /// A signature that fixes its caller's allocator; argument: the type's range.
    AllocSignature = 11,
    /// An `// alloc: <reason>` hatch.
    AllocComment = 12,
    /// `#[allow(..)]` or `#[expect(..)]` of `blaze::implicit_allocator`.
    AllocExpect = 13,
    /// `Result<_, String>` in a signature; argument: the error type's range.
    UntypedString = 20,
    /// `Result<_, &str>`; argument: the error type's range.
    UntypedStr = 21,
    /// `Result<_, Box<dyn Error>>`; argument: the error type's range.
    UntypedBoxed = 22,
    /// `anyhow::Error` or `anyhow::Result<T>`; argument: its range.
    UntypedAnyhow = 23,
    /// A `type` alias of such a `Result`; argument: the aliased type's range.
    UntypedAlias = 24,
    /// A function whose body calls it; argument: the call's range.
    Recursion = 30,
    StopUnwrap = 40,
    StopExpect = 41,
    StopPanic = 42,
    StopUnreachable = 43,
    StopTodo = 44,
    StopUnimplemented = 45,
    /// An index that can be out of bounds.
    StopIndex = 46,
    /// A path from `std`; argument: the segment after `std::`, when there is one.
    AmbientStd = 50,
    /// A path from `alloc`; argument: the segment after `alloc::`, when there is one.
    AmbientAlloc = 51,
    /// A collection named through `std::` or `alloc::`; argument: the path's first segment.
    AmbientCollection = 52,
    /// An `unsafe` block or impl with no `// SAFETY:` comment above it.
    UnsafeNoComment = 60,
    /// A formatting macro; argument: its name's range.
    FormatMacro = 70,
    /// An old name whose receiver is known to be blaze-own's, with its fix; argument: the
    /// row of [`RuleSet::renames`].
    RenamedFixed = 80,
    /// An old name only blaze-own has, on a receiver of unknown type: for a person; argument:
    /// the row.
    RenamedReport = 81,
    /// The process's heap reached for (`Alloc::global(`, `Heap::process(`); argument: the row of
    /// the sequence table, whose words say what to take instead.
    HeapReach = 90,
    /// A possibly global constructor (`Vec::new(`) without a known capability binding.
    HeapConstructor = 91,
    /// An allocating macro (`vec!`, `format!`); argument: the row.
    HeapMacro = 92,
    /// An allocating method (`.to_string(`, `.to_owned(`, `.to_vec(`); argument: the row.
    HeapMethod = 93,
    /// `async` before `fn`, `unsafe`, `move`, `{` or `|`.
    Async = 100,
    /// `.await`.
    Await = 101,
    /// The clock read (`Instant::now(`); argument: the row.
    ReadClock = 110,
    /// The environment read (`env::var(`); argument: the row.
    ReadEnv = 111,
    /// Randomness read (`thread_rng(`); argument: the row.
    ReadRandom = 112,
    /// A hash seed drawn from the process (`HashMap::new(`); argument: the row.
    ReadHashSeed = 113,
    /// The process's own state (`process::exit(`, `process::id(`); argument: the row.
    ReadProcess = 114,
    UndoneTodo = 120,
    UndoneUnimplemented = 121,
    /// `dbg!`; fixed, by taking the macro away, where its argument is a value (a call, a
    /// literal), so the program keeps the value and loses only the print.
    UndoneDbg = 122,
    /// `unreachable!()` with no message.
    UndoneUnreachable = 123,
    /// A wait call with no argument (`.recv()`, `.join()`, `.wait()`, `.lock()`); argument: the
    /// row.
    WaitCall = 130,
    /// A `loop` whose braces hold no `break`, `return` or `?`.
    WaitLoop = 131,
    /// A std or hashbrown table or hasher named by its path (`collections::HashMap`,
    /// `hash_map::RandomState`, `hashbrown::HashSet`); argument: the row.
    HasherStd = 140,
    /// A constructor that builds its table's hasher from `Default` (`HashMap::new_in(`);
    /// argument: the row, whose words are the explicit form.
    HasherDefault = 141,
    /// A literal that is the variant count of one enum of the file; arguments: why it is not
    /// fixed (`variants::FIXED` when it is) and the enum's name. Fixed to
    /// `core::mem::variant_count::<E>()` where the bare name reaches it and the type is `usize`.
    VariantCount = 150,
    /// A literal that is the variant count of two or more enums of the file: which it counts is
    /// for a person; arguments: a placeholder, then each enum's name.
    VariantCountMany = 151,
    /// `thread_local!`.
    StaticThreadLocal = 160,
    /// `static mut`.
    StaticMut = 161,
    /// A `static` whose type holds interior state; argument: the stateful type's range.
    StaticState = 162,
    /// In a sans-IO core, a path to IO (`fs::`, `std::net`, `File::open`, `libc::`); the range
    /// is the word that names it.
    SansIoPath = 170,
    /// In a sans-IO core, a blocking wait (`.recv()`, `.join()`, `.lock()`, `.wait(`,
    /// `block_on(`).
    SansIoBlocking = 171,
    /// In a sans-IO core, the wall clock read (`Instant::now`, `SystemTime::now`).
    SansIoClock = 172,
    /// In a sans-IO core, a print to the process's streams (`println!`, `dbg!`).
    SansIoPrint = 173,
    /// A lock's constructor called where no `#[blaze::lock_exception(..)]` holds it; the range
    /// is the constructor's path (`Lock::new`); argument, when its first argument is a string
    /// literal: the lock's name, the text between the quotes.
    LockNoReason = 180,
    /// A `#[blaze::lock_exception(..)]` whose `tried` is not `"published"`, `"gathered"` or
    /// `"claimed"`, whose `why` is missing or empty, or which says anything else; the range is
    /// the attribute.
    LockBadReason = 181,
    /// `unsafe` code in a crate without `#![blaze::trust(unsafe, reason = "..")]`.
    WorkspaceUnsafe = 190,
    /// `Ordering::SeqCst` without a `// seqcst: <why>` comment above or beside it.
    SeqCstUnexplained = 200,
    /// A raw synchronization primitive (`sync::Mutex`, `parking_lot::RwLock`, `dashmap::DashMap`,
    /// `mpsc::channel(`, etc.); argument: the row of the sequence table.
    RawSync = 210,
    /// A blocking or OS-thread call on a pool (`thread::sleep(`, `thread::spawn(`,
    /// `hint::spin_loop(`, etc.); argument: the row of the sequence table.
    BlockingOnPool = 220,
    /// `mem::transmute` or `mem::transmute_copy`; argument: the row of the sequence table.
    Transmute = 230,
    /// A bare `bool` parameter on a public function; argument: the parameter's name span.
    BoolParam = 240,
    /// Two adjacent parameters of the same primitive/string type; argument: the shared type span.
    SwappableParameters = 250,
    /// A bare numeric parameter whose name carries a unit or entity identity; argument: the type span.
    PrimitiveMeaning = 260,
    /// A function returning an anonymous tuple carrying unnamed state; argument: the tuple span.
    AnonTupleReturn = 270,
    /// A large `match` hand-mapping enum variants to integer tags; argument: arm count.
    HandWrittenDiscriminant = 280,
    /// A `#[proc_macro*]` attribute where Blaze `comptime` reflection belongs.
    ProcMacroDef = 290,
    /// `Arc<Vec<...>>` or `Arc<String>` in type syntax; argument: the inner type (`Vec` or `String`).
    DoubleIndirectionArc = 300,
    /// Literal `"sandbox-exec"` or `"/usr/bin/sandbox-exec"` outside `bstd::procs::hermetic`.
    RawSandboxExec = 310,
    /// Deprecated `&mut` (or `&'a mut`) unique reference; fixed mechanically to `&uniq` (`&'a uniq`).
    MutRef = 320,
    /// Deprecated `ref mut` binding mode; fixed mechanically to `ref uniq`.
    RefMut = 321,
    /// Hardcoded slice range compared to a prefix (`bytes.get(0..3) == Some(rhs)`,
    /// `bytes.get(at..at + 2) == Some(rhs)`, `&s[..7] == rhs`); argument: `rhs` span.
    /// Fixed mechanically to `.starts_with(..)` when the range starts at 0 and uses `== Some(..)`.
    MagicSlicePrefix = 330,
    /// Hardcoded slice range whose literal length does NOT match the compared literal prefix (bug!);
    /// argument: `rhs` span.
    MagicSlicePrefixMismatch = 331,
    /// `x.starts_with(lit)` followed immediately by a hardcoded advance (`+= N`, `= N`, or `[N..]`);
    /// argument: `lit` span.
    MagicSliceAdvance = 332,
    /// Hardcoded byte-width slice `.get(0..N)` / `.get(at..at + N)` feeding `.try_into()` or a
    /// fixed-width integer decode (`2`, `4`, `8`, `16` bytes).
    MagicSliceBytes = 333,
    /// Standalone hardcoded magic slice range `.get(0..N)` / `.get(..N)` / `.get(at..at + N)`
    /// where `N` is a bare integer literal instead of a derived length or named `const`.
    MagicSliceRange = 334,
    /// Boolean-to-integer `as` cast (`(a == b) as u32`, `x.is_some() as usize`); argument: target
    /// integer type span. Fixed mechanically to `T::from(..)`.
    BoolAsInt = 340,
    /// `x.len() == 0` / `x.len() > 0` / `x.len() != 0` / `x.len() >= 1`; fixed mechanically to
    /// `x.is_empty()` / `!x.is_empty()`.
    LenZeroCheck = 350,
    /// `for i in 0..xs.len()` indexing `xs[i]` in its body; argument: indexed slice span.
    IndexLoop = 351,
    /// `.find(pat)` followed by manual slice splitting `[..pos]` / `[pos + 1..]`; argument: `pat`.
    ManualFindSplit = 352,
    /// `Alloc::global()` inside test code (trips `alloc_global_tests`).
    TestGlobalAlloc = 360,
    /// `#[cfg(test)] extern crate std;` (trips `std-alloc-tests`).
    TestExternStd = 361,
    /// `let mut x = ..;` when `x` is never rebound and only uniquely borrowed (`&uniq x`/`&mut x`);
    /// fixed mechanically by removing `mut`.
    MutForUniqBorrow = 370,
    /// Borrowed `&Io` / `&mut Io` / `&bstd::io::Io` capability bundle outside `blaze-std` and tests.
    IoRef = 380,
    /// Unused private `use` binding or redundant single-item braced import; argument: name span.
    UnusedImport = 390,
    /// Unnecessary `mut` on a `let mut` binding or `fn` parameter; argument: binding name span.
    UnusedMut = 400,
    /// `.leak()` / `Box::leak` / `Vec::leak` call outside `Root::leak` and tests.
    HeapLeak = 410,
    /// 3+ adjacent `Vec`/`StdVec` local bindings or struct fields; argument: count.
    ParallelVecs = 420,
    /// An `O(N)` collection shift (`insert_shift`, `remove_shift`, `insert(0, ..)`, `remove(0)`)
    /// inside a loop body (`O(N²)` total).
    LinearShiftInLoop = 430,
    /// An `O(N)` linear scan (`.iter().{any,find,position,rposition}(..)`, `.iter().rev().find(..)`,
    /// `.scan_for(..)`, or `.contains(..)` on a `Vec`/slice) inside a loop body (`O(N²)` total).
    LinearScanInLoop = 431,
    /// `unsafe` code disallowed when `--allow-unsafe` is not enabled.
    UnsafeDisallowed = 440,
    /// Variable-latency `/` or `%` operator inside a `constant_time` scope (KyberSlash hazard).
    ConstantTimeDiv = 450,
    /// An `unsafe { ... }` block with no machine-checked proof obligation (`#[blaze::proof(..)]`,
    /// enclosing refinement contract, or local `#[blaze::trust(unsafe, reason = "..")]`).
    UnprovenUnsafe = 460,
    /// Loop pushing into `>= 2` un-preallocated collections backed by the same bump arena.
    InterleavedBumpVecPush = 470,
    /// `O(N)` collection operation nested inside a non-constant loop (`O(N²)` total).
    QuadraticLoopOp = 471,
    /// `#[blaze::max_complexity(...)]` loop nesting depth exceeds declared Big-O bound.
    MaxComplexityDepth = 472,
    /// `#[blaze::max_complexity(...)]` calls a callee whose complexity exceeds the contract.
    MaxComplexityCall = 473,
    /// Malformed `#[blaze::max_complexity(...)]` attribute payload.
    MaxComplexityMalformed = 474,
    EagerOkOrConstruct = 475,
    LargeResultErr = 476,
    // ---- module rules (rules.rs): one template each, numbered `TEMPLATE_BASE` + the rule's
    // id; the kind is the finding's first argument.
    DiscardedError = 1049,
    PathBySpelling = 1050,
    HostTargetFact = 1051,
    CapabilityShadowed = 1052,
    CoreAssertEq = 1053,
    QueryOption = 1054,
    ThreadBoundCache = 1055,
    FreestandingBound = 1056,
    RawKeyBytes = 1057,
    FmtIdiom = 1063,
    StringDispatch = 1064,
    ParallelSameKeyMaps = 1065,
    ParallelBuckets = 1066,
    NoExpectTooManyArgs = 1067,
    SharedLock = 1070,
    AllocInLoop = 1071,
    PointerChasingCollection = 1072,
    CloneInLoop = 1073,
    IndexedSliceLoop = 1075,
    ZipTruncating = 1076,
    CompileInLoop = 1077,
    CollectThenIter = 1078,
    PreferBstdBattery = 1079,
    SequentialFloatAccum = 1080,
    AssertInsteadOfRefinement = 1081,
    RawThreadMath = 1082,
    BranchDivergentInnerLoop = 1083,
    DynDispatchInHotLoop = 1084,
    AosHotTraversal = 1085,
    VerifiedByConstruction = 1087,
    ManualWireCodec = 1088,
    ManualStateMachine = 1089,
    ManualCapThreading = 1090,
    NonLinearTransfer = 1091,
    ManualAnyAllFind = 1092,
    ManualMapFilterPush = 1093,
    ManualFoldReduce = 1094,
    TempVecBetweenLoops = 1095,
    ImpureCombinatorCapture = 1096,
    ManualOptionResultCombinator = 1097,
    PreferExpectOverAllow = 1098,
    SwallowedErrorCause = 1100,
    BlazeEditionForget = 1101,
    BlazeEditionProcMacro = 1102,
    BlazeEditionMacroRules = 1103,
    BlazeEditionDerefImpl = 1104,
    BlazeEditionManualFuture = 1105,
    BlazeEditionAsCast = 1106,
    DuplicateContainer = 1107,
    ChainedStrMatch = 1108,
    RedundantAutoDerive = 1112,
    /// A discarded store result or an error converted to a cache miss.
    SilentStoreErrorDrop = 1113,
    /// The `..` that omits fields from a cache-key input pattern.
    IncompleteKeyHashDestructure = 1114,
    ProcMacroFnLike = 1115,
    FailOpenBudgetBreak = 1118,
    BoolStateAcrossTry = 1119,
    LossyIoInDigest = 1120,
    NestedLinearScan = 1121,
    UncheckedAlignRound = 1122,
    BrandedAllocNew = 1123,
    UncheckedSliceCopyCast = 1124,
    UncheckedSymbolUnderscoreStrip = 1125,
    TransmuteLifetimeExtend = 1126,
    UncheckedNanPartialCmpSort = 1127,
    UnboundedWithCapacity = 1128,
    Stage0UnsupportedStd = 1129,
    UnorderedMapIterInCodegen = 1130,
    UnwrapExpectInProd = 1131,
    UncheckedIndexInProd = 1132,
    ForbidUnsafeByDefault = 1133,
    NoMacrosInBlazeEdition = 1134,
    LossyMapErr = 1135,
    IgnoredFallibleResult = 1136,
    UnusedNonUnitReturn = 1137,
    LegacyVecInBlazeEdition = 1138,
    GlobImport = 1139,
    LegacyEffectAttr = 1140,
    ReversedSyntaxSugar = 1141,
    AmbiguousPositionalArgs = 1142,
    UncheckedIntArith = 1143,
    LegacyContainerWrapper = 1144,
    AsyncAwaitInEdition = 1145,
    LegacyProofSyntax = 1146,
    AdHocConstOrSafePrefix = 1147,
}

impl Template {
    /// The stable diagnostic tag encoded in finding records.
    pub const fn id(self) -> u16 {
        core::intrinsics::discriminant_value(&self)
    }

    pub const fn rule(self) -> Rule {
        self.metadata().0
    }

    /// The kind's name, as the scripts name their kinds (`blaze-findings/1`'s `kind`).
    pub const fn kind(self) -> &'static str {
        self.metadata().1
    }

    /// Stable wire numbers do not decide which lint level or exemption a finding uses.
    const fn metadata(self) -> (Rule, &'static str) {
        match self {
            Template::CastToInt => (Rule::Casts, "cast"),
            Template::CloneHandle => (Rule::Clones, "handle"),
            Template::CloneErrorPath => (Rule::Clones, "error-path"),
            Template::CloneDeep => (Rule::Clones, "deep"),
            Template::CloneUnknown => (Rule::Clones, "unknown"),
            Template::AllocGlobal => (Rule::Allocs, "global"),
            Template::AllocSignature => (Rule::Allocs, "signature"),
            Template::AllocComment => (Rule::Allocs, "comment"),
            Template::AllocExpect => (Rule::Allocs, "expect"),
            Template::UntypedString => (Rule::Untyped, "string"),
            Template::UntypedStr => (Rule::Untyped, "str"),
            Template::UntypedBoxed => (Rule::Untyped, "boxed"),
            Template::UntypedAnyhow => (Rule::Untyped, "anyhow"),
            Template::UntypedAlias => (Rule::Untyped, "alias"),
            Template::Recursion => (Rule::Recursion, "recursion"),
            Template::StopUnwrap => (Rule::Stops, "unwrap"),
            Template::StopExpect => (Rule::Stops, "expect"),
            Template::StopPanic => (Rule::Stops, "panic"),
            Template::StopUnreachable => (Rule::Stops, "unreachable"),
            Template::StopTodo => (Rule::Stops, "todo"),
            Template::StopUnimplemented => (Rule::Stops, "unimplemented"),
            Template::StopIndex => (Rule::Stops, "index"),
            Template::AmbientStd => (Rule::Ambient, "std"),
            Template::AmbientAlloc => (Rule::Ambient, "alloc"),
            Template::AmbientCollection => (Rule::Ambient, "vec_box"),
            Template::UnsafeNoComment => (Rule::UnsafeComment, "no-safety-comment"),
            Template::FormatMacro => (Rule::FormatMacro, "format"),
            Template::RenamedFixed => (Rule::Renamed, "fixed"),
            Template::RenamedReport => (Rule::Renamed, "for-a-person"),
            Template::HeapReach => (Rule::AmbientHeap, "reach"),
            Template::HeapConstructor => (Rule::AmbientHeap, "constructor"),
            Template::HeapMacro => (Rule::AmbientHeap, "macro"),
            Template::HeapMethod => (Rule::AmbientHeap, "method"),
            Template::Async => (Rule::NoAsync, "async"),
            Template::Await => (Rule::NoAsync, "await"),
            Template::ReadClock => (Rule::AmbientRead, "clock"),
            Template::ReadEnv => (Rule::AmbientRead, "env"),
            Template::ReadRandom => (Rule::AmbientRead, "random"),
            Template::ReadHashSeed => (Rule::AmbientRead, "hash-seed"),
            Template::ReadProcess => (Rule::AmbientRead, "process"),
            Template::UndoneTodo => (Rule::LeftUndone, "todo"),
            Template::UndoneUnimplemented => (Rule::LeftUndone, "unimplemented"),
            Template::UndoneDbg => (Rule::LeftUndone, "dbg"),
            Template::UndoneUnreachable => (Rule::LeftUndone, "unreachable-no-message"),
            Template::WaitCall => (Rule::UnboundedWait, "call"),
            Template::WaitLoop => (Rule::UnboundedWait, "loop"),
            Template::HasherStd => (Rule::AmbientHasher, "std-table"),
            Template::HasherDefault => (Rule::AmbientHasher, "default-hasher"),
            Template::VariantCount => (Rule::VariantCount, "count"),
            Template::VariantCountMany => (Rule::VariantCount, "count-many"),
            Template::StaticThreadLocal => (Rule::ProcessStatic, "thread-local"),
            Template::StaticMut => (Rule::ProcessStatic, "static-mut"),
            Template::StaticState => (Rule::ProcessStatic, "static-state"),
            Template::SansIoPath => (Rule::SansIoCore, "io"),
            Template::SansIoBlocking => (Rule::SansIoCore, "blocking"),
            Template::SansIoClock => (Rule::SansIoCore, "clock"),
            Template::SansIoPrint => (Rule::SansIoCore, "print"),
            Template::LockNoReason => (Rule::LockWithoutReason, "no-reason"),
            Template::LockBadReason => (Rule::LockWithoutReason, "bad-reason"),
            Template::WorkspaceUnsafe => (Rule::WorkspaceUnsafe, "workspace-unsafe"),
            Template::SeqCstUnexplained => (Rule::SeqCstUnexplained, "seqcst-unexplained"),
            Template::RawSync => (Rule::RawSync, "raw-sync"),
            Template::BlockingOnPool => (Rule::BlockingOnPool, "blocking-on-pool"),
            Template::Transmute => (Rule::Transmute, "transmute"),
            Template::BoolParam => (Rule::BoolParam, "bool-param"),
            Template::SwappableParameters => (Rule::SwappableParameters, "swappable-parameters"),
            Template::PrimitiveMeaning => (Rule::PrimitiveMeaning, "primitive-meaning"),
            Template::AnonTupleReturn => (Rule::AnonTupleReturn, "anon-tuple-return"),
            Template::HandWrittenDiscriminant => (Rule::HandWrittenDerivable, "hand-written-discriminant"),
            Template::ProcMacroDef => (Rule::ProcMacroDef, "proc-macro-def"),
            Template::DoubleIndirectionArc => (Rule::DoubleIndirectionArc, "double-indirection-arc"),
            Template::RawSandboxExec => (Rule::RawSandboxExec, "raw-sandbox-exec"),
            Template::MutRef => (Rule::MutRef, "mut-ref"),
            Template::RefMut => (Rule::MutRef, "ref-mut"),
            Template::MagicSlicePrefix => (Rule::MagicSliceLen, "magic-slice-prefix"),
            Template::MagicSlicePrefixMismatch => (Rule::MagicSliceLen, "magic-slice-prefix-mismatch"),
            Template::MagicSliceAdvance => (Rule::MagicSliceLen, "magic-slice-advance"),
            Template::MagicSliceBytes => (Rule::MagicSliceLen, "magic-slice-bytes"),
            Template::MagicSliceRange => (Rule::MagicSliceLen, "magic-slice-range"),
            Template::BoolAsInt => (Rule::BoolAsInt, "bool-as-int"),
            Template::LenZeroCheck => (Rule::ManualSliceIdioms, "len-zero-check"),
            Template::IndexLoop => (Rule::ManualSliceIdioms, "index-loop"),
            Template::ManualFindSplit => (Rule::ManualSliceIdioms, "manual-find-split"),
            Template::TestGlobalAlloc => (Rule::TestAmbientLeak, "test-global-alloc"),
            Template::TestExternStd => (Rule::TestAmbientLeak, "test-extern-std"),
            Template::MutForUniqBorrow => (Rule::MutForUniqBorrow, "mut-for-uniq-borrow"),
            Template::IoRef => (Rule::IoRef, "io-ref"),
            Template::UnusedImport => (Rule::UnusedImport, "unused-import"),
            Template::UnusedMut => (Rule::UnusedMut, "unused-mut"),
            Template::HeapLeak => (Rule::HeapLeak, "heap-leak"),
            Template::ParallelVecs => (Rule::ParallelVecs, "parallel-vecs"),
            Template::LinearShiftInLoop => (Rule::LinearInLoop, "linear-shift-in-loop"),
            Template::LinearScanInLoop => (Rule::LinearInLoop, "linear-scan-in-loop"),
            Template::UnsafeDisallowed => (Rule::UnsafeDisallowed, "unsafe-disallowed"),
            Template::ConstantTimeDiv => (Rule::ConstantTime, "constant-time-div"),
            Template::UnprovenUnsafe => (Rule::UnprovenUnsafe, "unproven-unsafe"),
            Template::InterleavedBumpVecPush => (Rule::InterleavedBumpVecPush, "interleaved-bump-vec-push"),
            Template::QuadraticLoopOp => (Rule::QuadraticLoopOp, "quadratic-loop-op"),
            Template::MaxComplexityDepth => (Rule::MaxComplexityAttr, "max-complexity-loop-depth"),
            Template::MaxComplexityCall => (Rule::MaxComplexityAttr, "max-complexity-callee"),
            Template::MaxComplexityMalformed => (Rule::MaxComplexityAttr, "max-complexity-malformed"),
            Template::EagerOkOrConstruct => (Rule::EagerOkOrConstruct, "eager-ok-or-construct"),
            Template::LargeResultErr => (Rule::LargeResultErr, "large-result-err"),
            Template::DiscardedError | Template::PathBySpelling | Template::HostTargetFact | Template::CapabilityShadowed
            | Template::CoreAssertEq | Template::QueryOption | Template::ThreadBoundCache | Template::FreestandingBound
            | Template::RawKeyBytes | Template::FmtIdiom | Template::StringDispatch | Template::ParallelSameKeyMaps
            | Template::ParallelBuckets | Template::NoExpectTooManyArgs | Template::SharedLock | Template::AllocInLoop
            | Template::PointerChasingCollection | Template::CloneInLoop | Template::IndexedSliceLoop | Template::ZipTruncating
            | Template::CompileInLoop | Template::CollectThenIter | Template::PreferBstdBattery | Template::SequentialFloatAccum
            | Template::AssertInsteadOfRefinement | Template::RawThreadMath | Template::BranchDivergentInnerLoop
            | Template::DynDispatchInHotLoop | Template::AosHotTraversal | Template::VerifiedByConstruction
            | Template::ManualWireCodec | Template::ManualStateMachine | Template::ManualCapThreading
            | Template::NonLinearTransfer | Template::ManualAnyAllFind | Template::ManualMapFilterPush
            | Template::ManualFoldReduce | Template::TempVecBetweenLoops | Template::ImpureCombinatorCapture
            | Template::ManualOptionResultCombinator | Template::PreferExpectOverAllow | Template::SwallowedErrorCause
            | Template::BlazeEditionForget | Template::BlazeEditionProcMacro | Template::BlazeEditionMacroRules
            | Template::BlazeEditionDerefImpl | Template::BlazeEditionManualFuture | Template::BlazeEditionAsCast
            | Template::DuplicateContainer | Template::ChainedStrMatch | Template::RedundantAutoDerive
            | Template::SilentStoreErrorDrop | Template::IncompleteKeyHashDestructure | Template::LossyMapErr
            | Template::FailOpenBudgetBreak | Template::BoolStateAcrossTry | Template::LossyIoInDigest
            | Template::NestedLinearScan
            | Template::UncheckedAlignRound | Template::BrandedAllocNew | Template::UncheckedSliceCopyCast
            | Template::UncheckedSymbolUnderscoreStrip | Template::TransmuteLifetimeExtend | Template::UncheckedNanPartialCmpSort
            | Template::UnboundedWithCapacity | Template::Stage0UnsupportedStd | Template::UnorderedMapIterInCodegen
            | Template::UnwrapExpectInProd | Template::UncheckedIndexInProd | Template::ForbidUnsafeByDefault
            | Template::ProcMacroFnLike | Template::NoMacrosInBlazeEdition | Template::IgnoredFallibleResult
            | Template::UnusedNonUnitReturn | Template::LegacyVecInBlazeEdition
            | Template::GlobImport | Template::LegacyEffectAttr | Template::ReversedSyntaxSugar
            | Template::AmbiguousPositionalArgs | Template::UncheckedIntArith | Template::LegacyContainerWrapper
            | Template::AsyncAwaitInEdition | Template::LegacyProofSyntax | Template::AdHocConstOrSafePrefix => {
                let Some(module) = rules::by_template(self) else { panic!("template missing from MODULES") };
                (module.rule, module.name)
            }
        }
    }
}

/// One argument of a message: a range of the item's text, an integer (a table row), or text
/// from outside the item (a name the file declares elsewhere), a run of [`FindingColumns::text`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Arg {
    Span(Span),
    Int(u32),
    Text(Run),
}

/// One finding of one rule in one item (rule 81): no level, an item-relative range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Finding {
    pub template: Template,
    pub range: Span,
    /// Its message's arguments, in [`FindingColumns::args`].
    pub args: Run,
    /// Its fixes, in [`FindingColumns::fixes`]; empty when no mechanical fix is correct.
    pub fixes: Run,
}

impl Finding {
    #[inline]
    pub const fn rule(&self) -> Rule {
        self.template.rule()
    }
}

/// One way to fix a finding: its edits, in [`FindingColumns::edits`], applied together.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fix {
    pub edits: Run,
}

/// One edit: the item-relative `range` replaced by the bytes `text` names in [`FindingColumns::text`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Edit {
    pub range: Span,
    pub text: Run,
}

/// The findings of one or more items, as columns in the caller's allocator: what a finding
/// record holds.
pub type Findings<'a> = LintOutput<'a, FindingColumns>;

/// Read-only access to a result whose buffers share one teardown capability.
/// Only the producer may grow the buffers, using the same allocator that releases them.
pub struct LintOutput<'a, T>(LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>);

impl<'a, T> LintOutput<'a, T> {
    fn keep(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Self
    where
        T: for<'b> DropWith<Alloc<'b>>,
    {
        fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
            value.drop_with(alloc);
        }
        let release: for<'b> fn((T, Alloc<'b>)) = release::<T>;
        Self(LinearGuard::new((value, alloc), release))
    }

    fn columns_mut(#[blaze::consumes] &mut self) -> &mut T {
        &mut self.0.0
    }

    fn allocator(&self) -> Alloc<'a> {
        self.0.1
    }
}

impl<T> core::ops::Deref for LintOutput<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0.0
    }
}

#[blaze::linear]
pub struct FindingColumns {
    pub list: Vec<Finding>,
    pub args: Vec<Arg>,
    pub fixes: Vec<Fix>,
    pub edits: Vec<Edit>,
    pub text: Vec<u8>,
}

impl<'a> DropWith<Alloc<'a>> for FindingColumns {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { list, args, fixes, edits, text } = self;
        list.drop_with(alloc);
        args.drop_with(alloc);
        fixes.drop_with(alloc);
        edits.drop_with(alloc);
        text.drop_with(alloc);
    }
}

impl<'a> Findings<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Findings<'a> {
        Self::keep(FindingColumns {
            list: Vec::new(),
            args: Vec::new(),
            fixes: Vec::new(),
            edits: Vec::new(),
            text: Vec::new(),
        }, alloc)
    }

    /// Empties every column, keeping their memory.
    pub fn clear(&mut self) {
        let columns = self.columns_mut();
        columns.list.clear();
        columns.args.clear();
        columns.fixes.clear();
        columns.edits.clear();
        columns.text.clear();
    }

    /// As with text runs, invalid column ranges select no entries.
    pub fn args_of(&self, finding: &Finding) -> &[Arg] {
        self.args.get(finding.args.range()).unwrap_or(&[])
    }

    pub fn fixes_of(&self, finding: &Finding) -> &[Fix] {
        self.fixes.get(finding.fixes.range()).unwrap_or(&[])
    }

    pub fn edits_of(&self, fix: &Fix) -> &[Edit] {
        self.edits.get(fix.edits.range()).unwrap_or(&[])
    }

    /// The replacement text of `edit`.
    pub fn text_of(&self, edit: &Edit) -> &str {
        self.text_in(edit.text)
    }

    /// The run `run` of the text column: an edit's replacement or an [`Arg::Text`].
    pub fn text_in(&self, run: Run) -> &str {
        // The text column holds only whole `&str`s pushed by the rules (`push_edit`,
        // variants.rs's names, copied from the file's text at token bounds).
        match self.text.get(run.range()).map(core::str::from_utf8) {
            Some(Ok(text)) => text,
            Some(Err(_)) | None => unreachable_text(),
        }
    }
}

impl FindingColumns {
    fn push_edit(&mut self, range: Span, text: &str) -> Result<(), LintError> using alloc: Alloc<'_> {
        let from = count(self.text.len())?;
        self.text.try_extend_from_slice(text.as_bytes())?;
        let to = count(self.text.len())?;
        self.edits.try_push(Edit { range, text: Run { from, to } })?;
        Ok(())
    }
}

#[cold]
fn unreachable_text() -> &'static str {
    ""
}

pub use test_bits::TestBits;

// Keep raw construction private even to the scanners. ScopeKey packs Block at bit 2.
mod test_bits {
    /// Which test code a site is in: `#[cfg(test)]` code (and test files), test functions.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
    pub struct TestBits(u8);

    impl TestBits {
        pub const NONE: Self = Self::masked(0);
        /// `#[cfg(test)]`, `#[cfg(all(test, ..))]`, `#![cfg(test)]`, a test file.
        pub const CFG: Self = Self::masked(1);
        /// `#[test]`, `#[x::test]`.
        pub const ATTR: Self = Self::masked(2);
        pub const ANY: Self = Self::CFG.union(Self::ATTR);

        const fn masked(bits: u8) -> Self {
            Self(bits & 0b11)
        }

        pub(super) const fn bits(self) -> u8 {
            self.0
        }

        #[inline]
        pub const fn union(self, other: TestBits) -> TestBits {
            Self::masked(self.0 | other.0)
        }

        #[inline]
        pub const fn meets(self, other: TestBits) -> bool {
            self.0 & other.0 != 0
        }
    }

    #[cfg(test)]
    #[test]
    fn test_bits_cannot_spill_into_block() {
        for raw in u8::MIN..=u8::MAX {
            let test = TestBits::masked(raw);
            let scope = super::Scope::file(test, false, false);
            assert_eq!(scope.key().base_bits() & 0b1_1111, u128::from(raw & 0b11));
        }
    }
}

/// The kind of the innermost `{` block a site is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
#[repr(u8)]
pub enum Block {
    /// Directly in the file.
    #[default]
    File = 0,
    /// An inline `mod m { .. }`.
    Module = 1,
    /// `impl Type { .. }`.
    Impl = 2,
    /// `impl Trait for Type { .. }`: its methods' signatures are the trait's.
    TraitImpl = 3,
    /// `trait T { .. }`.
    Trait = 4,
    /// A function's body.
    Fn = 5,
    /// Any other block.
    Other = 6,
}

impl Block {
    /// An `impl` or `trait` block: a function directly in it is associated.
    #[inline]
    pub const fn container(self) -> bool {
        matches!(self, Block::Impl | Block::TraitImpl | Block::Trait)
    }
}

/// The comment marks a site's rule looks for above it: what the first line that decides is,
/// counting lines up from a reference line.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct Walk {
    /// How many lines above the reference line the deciding line is (1: the line just above);
    /// 0 when no line decides within the look-up.
    pub dist: u8,
    pub mark: Mark,
}

impl Walk {
    pub const NONE: Walk = Walk { dist: 0, mark: Mark::Stop };
}

/// What a deciding line says.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
#[repr(u8)]
pub enum Mark {
    /// The line ends the look: no mark is this site's.
    #[default]
    Stop = 0,
    /// `// clone:` saying a refcount (handle words).
    Handle = 1,
    /// `// clone:` saying the error path.
    ErrorPath = 2,
    /// `// clone:` saying a deep copy.
    Deep = 3,
    /// `// clone:` saying none of the three.
    Unsorted = 4,
    /// A `// SAFETY:` comment.
    Safety = 5,
    /// A `// seqcst: <why>` comment.
    SeqCst = 6,
}

/// What the parent's text around a child item says that the child's rules read: the comments
/// above it and after it on its last line. Computed by the parent's pass ([`Linted::children`]),
/// part of the child's [`Scope::key`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct Context {
    /// The `// clone:` walk from the line above the item's first line.
    pub clone_above: Walk,
    /// A `// clone:` mark after the item on its last line.
    pub clone_after: Option<Mark>,
    /// The `// SAFETY:` walk from the line above the item's first line.
    pub safety_above: Walk,
    /// A `// SAFETY:` mark after the item on its last line.
    pub safety_after: bool,
    /// The `// seqcst: <why>` walk from the line above the item's first line.
    pub seqcst_above: Walk,
    /// A `// seqcst: <why>` mark after the item on its last line.
    pub seqcst_after: bool,
    /// How many lines above the item's first line the nearest `// recursion: calls another
    /// impl` mark is, within three; 0 for none.
    pub recursion_above: u8,
}

/// What a site's rules read from outside its item: the file's facts, and what the parent items'
/// text says of where the item is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct Scope {
    /// The test code the item is in (its file's, or an attribute of an ancestor's).
    pub test: TestBits,
    /// The innermost block the item is directly in.
    pub block: Block,
    /// The nearest enclosing function body or container is a container (`impl`, `trait`).
    pub assoc: bool,
    /// Some ancestor is an inline `mod`.
    pub in_module: bool,
    /// The file is a binary's crate root (`src/main.rs`, `src/bin/*.rs`, `examples/*.rs`).
    pub bin_root: bool,
    /// The file is a build script (`build.rs` outside `src`).
    pub build_script: bool,
    /// The package edition or source root explicitly opts into Blaze.
    pub blaze_edition: bool,
    /// The file is in a sans-IO core: its crate's root, or the file's own top, says
    /// `#![blaze::sans_io]` ([`RootMarks`]). What `sans-io-core` reads.
    pub sans_io: bool,
    /// The IO module names the file makes its own ([`OwnHeads`]): a bare head of one (`io::x`)
    /// is the crate's module there, which `sans-io-core` does not report.
    pub own_heads: OwnHeads,
    /// Bits 0..7 select [`ALLOWED_STATICS`], bits 7..14 carry inherited symbol context and lint exemptions,
    /// and bit 14 identifies the implementation of branded allocation.
    pub statics: u16,
    /// An ancestor item carries `#[blaze::lock_exception(..)]` (D179): the locks the item
    /// constructs have their reason, which `lock-without-reason` reads.
    pub lock_reason: bool,
    /// The item is a fn directly in a trait whose attributes say `#[blaze::query]`
    /// (rules/query_option.rs `marks_query`, read by the engine's `hole`): what `query-option`
    /// reads. An item-level mark, so not one of the file marks.
    pub query: bool,
    /// The crate root carries a valid `#![blaze::trust(unsafe, reason = "..")]` grant
    /// ([`RootMarks::trust_unsafe`]): what `workspace-unsafe` reads.
    pub trust_unsafe: bool,
    /// The file belongs to `bstd::procs::hermetic` ([`is_hermetic_path`]), which is allowed to
    /// invoke the OS's `sandbox-exec` binary directly: what `raw-sandbox-exec` reads.
    pub in_hermetic: bool,
    /// The file belongs to `crates/blaze-text/**` or `crates/blaze-hex/**`
    /// ([`is_fmt_impl_path`]), the canonical formatting/hex crates exempt from `fmt-idiom`.
    pub in_fmt_impl: bool,
    /// The file marks (rules.rs `FILE_MARKS`: `#![blaze::host_glue]`, ..) the file's own top
    /// carries ([`RootMarks::scope`]): the module rules' named escapes.
    pub marks: FileMarks,
    /// The item is in a constant-time scope: its crate/module root says `#![blaze::constant_time]`
    /// ([`RootMarks::constant_time`]), or an ancestor item carries `#[blaze::constant_time]`.
    /// What `constant-time` reads.
    pub constant_time: bool,
    /// An ancestor item carries a local `#[blaze::proof(..)]` or
    /// `#[blaze::trust(unsafe, reason = "..")]` boundary (never crate-wide `#![blaze::trust(..)]`):
    /// what `unproven-unsafe` reads.
    pub unsafe_proven: bool,
    /// Battery crate names shadowed in enclosing scope by a local `mod <name>` or `use`/`extern
    /// crate` declaration ([`module_bindings`], [`top_level_battery_bound`]): one bit per
    /// index in `blaze_lint_defs::batteries::BATTERY_REPLACEMENTS`. What `prefer-bstd-battery`
    /// reads so item-grain passes never false-positive on `use bstd::url; fn f() { url::... }`.
    pub battery_bound: u128,
    /// Constructor names bound to capability collections in the current lexical scope.
    pub(crate) cap_types: u16,
    /// The enclosing file or module imports a digest API.
    pub(crate) has_digest_context: bool,
    /// Enclosing impl parameters A..=Z with Copy but no byte-validity proof.
    pub(crate) impl_copy_params: u32,
    pub context: Context,
}

/// [`Scope::key`]: every fact of a [`Scope`] as canonical bytes, for a record's key. Two scopes
/// with one key are equal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ScopeKey(pub [u8; ScopeKey::BYTES]);

impl ScopeKey {
    /// Packed base (16 bytes), `battery_bound` (16 bytes), then the upper two bytes of file marks.
    pub const BYTES: usize = 34;

    /// The canonical little-endian bytes of this scope key.
    #[inline]
    pub const fn to_le_bytes(self) -> [u8; ScopeKey::BYTES] {
        self.0
    }

    /// The packed base, including the low 16 bits of the file marks.
    #[inline]
    pub const fn base_bits(self) -> u128 {
        let mut lo = [0u8; 16];
        let mut i = 0;
        // Bounded: 16 bytes.
        while i < 16 {
            lo[i] = self.0[i];
            i += 1;
        }
        u128::from_le_bytes(lo)
    }

    /// Bytes 16..32 (`Scope::battery_bound`).
    #[inline]
    pub const fn battery_bound(self) -> u128 {
        let mut hi = [0u8; 16];
        let mut i = 0;
        // Bounded: 16 bytes.
        while i < 16 {
            hi[i] = self.0[16 + i];
            i += 1;
        }
        u128::from_le_bytes(hi)
    }
}

impl Scope {
    /// A file's root scope, from its facts; not in a sans-IO core ([`Scope::in_core`]).
    pub const fn file(test: TestBits, bin_root: bool, build_script: bool) -> Scope {
        Scope {
            test,
            block: Block::File,
            assoc: false,
            in_module: false,
            bin_root,
            build_script,
            blaze_edition: false,
            sans_io: false,
            own_heads: OwnHeads::NONE,
            statics: 0,
            lock_reason: false,
            query: false,
            trust_unsafe: false,
            in_hermetic: false,
            in_fmt_impl: false,
            marks: FileMarks::NONE,
            constant_time: false,
            unsafe_proven: false,
            battery_bound: 0,
            cap_types: 0,
            has_digest_context: false,
            impl_copy_params: 0,
            context: Context {
                clone_above: Walk::NONE,
                clone_after: None,
                safety_above: Walk::NONE,
                safety_after: false,
                seqcst_above: Walk::NONE,
                seqcst_after: false,
                recursion_above: 0,
            },
        }
    }

    /// The same scope in a sans-IO core: what a driver gives a file whose crate root or own top
    /// says `#![blaze::sans_io]` ([`RootMarks::scope`]).
    pub const fn in_core(self) -> Scope {
        Scope { sans_io: true, ..self }
    }

    /// The same scope with the Blaze edition language gates enabled.
    pub const fn in_blaze_edition(self) -> Scope {
        Scope { blaze_edition: true, ..self }
    }

    /// The same scope with a valid `#![blaze::trust(unsafe, reason = "..")]` grant
    /// ([`RootMarks::scope`]).
    pub const fn with_trust_unsafe(self) -> Scope {
        Scope { trust_unsafe: true, ..self }
    }

    /// The same scope inside `bstd::procs::hermetic`, where invoking `sandbox-exec` directly is
    /// permitted ([`is_hermetic_path`]).
    pub const fn in_hermetic(self) -> Scope {
        Scope { in_hermetic: true, ..self }
    }

    /// The same scope inside `crates/blaze-text/**` or `crates/blaze-hex/**`, exempt from
    /// `Rule::FmtIdiom` ([`is_fmt_impl_path`]).
    pub const fn in_fmt_impl(self) -> Scope {
        Scope { in_fmt_impl: true, ..self }
    }

    /// The same scope inside a constant-time region (`#![blaze::constant_time]` or
    /// `#[blaze::constant_time]`, [`RootMarks::scope`]).
    pub const fn in_constant_time(self) -> Scope {
        Scope { constant_time: true, ..self }
    }

    /// The same scope in a file with these facts of its own text and crate: the IO module
    /// names it makes its own ([`OwnHeads::read`] of the file) and its crate's allowed statics
    /// ([`statics_of_path`] of its path). What a driver gives every file.
    pub const fn with_file_facts(self, own_heads: OwnHeads, statics: u16) -> Scope {
        Scope { own_heads, statics, ..self }
    }

    /// Whether a pass of `rules` in this scope (or a scope it gives a child: a child's
    /// `sans_io` is its parent's) reads [`Scope::own_heads`]: only `sans-io-core` does, in a
    /// core (engine.rs `sans_io_word`). A driver that would lex a whole file for
    /// [`OwnHeads::read`] only to fill a fact no rule reads skips it (rule 77); the one reader
    /// is named here, beside the fact, so a second one is added here too.
    pub const fn reads_own_heads(&self, rules: &RuleSet) -> bool {
        self.sans_io && rules.runs(Rule::SansIoCore)
    }

    /// The same scope in a file carrying `marks` ([`RootMarks::scope`]).
    pub const fn with_marks(self, marks: FileMarks) -> Scope {
        Scope { marks, ..self }
    }

    /// The same scope with `battery_bound`: battery crate names shadowed by enclosing local
    /// `mod <name>` or `use`/`extern crate` declarations ([`module_bindings`],
    /// [`top_level_battery_bound`]).
    pub const fn with_battery_bound(self, battery_bound: u128) -> Scope {
        Scope { battery_bound, ..self }
    }

    /// Everything in the scope as canonical bytes ([`ScopeKey`]), for the record's key: two
    /// scopes with one key are equal. Bytes `0..16` hold the packed flags/context/marks (`u128`
    /// little-endian), bytes `16..32` hold `battery_bound` and bytes `32..34` hold the high marks.
    pub const fn key(&self) -> ScopeKey {
        const fn byte(value: u8) -> u128 {
            u128::from_le_bytes(zero_extend([value]))
        }
        const fn flag(value: bool) -> u128 {
            if value { 1 } else { 0 }
        }

        let c = &self.context;
        let clone_above = if c.clone_above.dist == 0 {
            0u128
        } else {
            let d = byte(if c.clone_above.dist > 8 { 8 } else { c.clone_above.dist });
            let m = byte(core::intrinsics::discriminant_value(&c.clone_above.mark));
            let m = if m > 4 { 4 } else { m };
            1 + (d - 1) * 5 + m
        };
        let clone_after = match c.clone_after {
            None => 0u128,
            Some(mark) => {
                let m = byte(core::intrinsics::discriminant_value(&mark));
                1 + if m > 4 { 4 } else { m }
            }
        };
        // 41 * 6 = 246 < 256 (fits in 8 bits: bits 9..17).
        let clone_bits = clone_above * 6 + clone_after;
        let safety_above = if c.safety_above.dist == 0 {
            0u128
        } else {
            let d = byte(if c.safety_above.dist > 8 { 8 } else { c.safety_above.dist });
            let hit = flag(matches!(c.safety_above.mark, Mark::Safety));
            1 + (d - 1) * 2 + hit
        };
        // 17 * 2 = 34 < 64 (fits in 6 bits: bits 17..23).
        let safety_bits = safety_above * 2 + flag(c.safety_after);
        let seqcst_above = if c.seqcst_above.dist == 0 {
            0u128
        } else {
            let d = byte(if c.seqcst_above.dist > 8 { 8 } else { c.seqcst_above.dist });
            let hit = flag(matches!(c.seqcst_above.mark, Mark::SeqCst));
            1 + (d - 1) * 2 + hit
        };
        // 17 * 2 = 34 < 64 (6 bits: low 4 in bits 23..27, high 2 in bits 62..64).
        let seqcst_bits = seqcst_above * 2 + flag(c.seqcst_after);
        let low = byte(self.test.bits())
            | byte(core::intrinsics::discriminant_value(&self.block)) << 2
            | flag(self.assoc) << 5
            | flag(self.in_module) << 6
            | flag(self.bin_root) << 7
            | flag(self.build_script) << 8
            | clone_bits << 9
            | safety_bits << 17
            | (seqcst_bits & 0xF) << 23
            | byte(c.recursion_above) << 27
            | flag(self.sans_io) << 35
            | byte(self.own_heads.0 & 0x7F) << 36
            | flag(self.constant_time) << 43
            | u128::from_le_bytes(zero_extend((self.statics & 0x7FFF).to_le_bytes())) << 44
            | flag(self.in_hermetic) << 59
            | flag(self.lock_reason) << 60
            | flag(self.trust_unsafe) << 61
            | (seqcst_bits >> 4) << 62;
        let [m0, m1, m2, m3] = self.marks.0.to_le_bytes();
        let base = low
            | u128::from_le_bytes(zero_extend([m0, m1])) << 64
            | flag(self.query) << 80
            | flag(self.in_fmt_impl) << 81
            | flag(self.unsafe_proven) << 82
            | flag(self.blaze_edition) << 83
            | u128::from_le_bytes(zero_extend(self.cap_types.to_le_bytes())) << 84
            | flag(self.has_digest_context) << 100
            | u128::from_le_bytes(zero_extend((self.impl_copy_params & 0x03FF_FFFF).to_le_bytes())) << 101;
        let lo = base.to_le_bytes();
        let hi = self.battery_bound.to_le_bytes();
        let mut out = [0u8; ScopeKey::BYTES];
        let mut i = 0;
        // Bounded: 16 bytes for each half.
        while i < 16 {
            out[i] = lo[i];
            out[16 + i] = hi[i];
            i += 1;
        }
        out[32] = m2;
        out[33] = m3;
        ScopeKey(out)
    }
}

/// The two kinds of input a rule can take. Only [`Input::Text`] is built: every rule of this
/// crate is one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    /// The item's own text and tokens, and its [`Scope`].
    Text,
    /// The item's typed body record too, keyed by its own key (not built).
    Typed,
}

/// The receiver types an old name of [`RuleSet::renames`] is blaze-own's on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Owner {
    /// `blaze_own::cap::Vec`.
    Vec = 0,
    /// `blaze_own::VecDeque`.
    Deque = 1,
    /// `blaze_own::FixedVec`.
    Fixed = 2,
    /// `blaze_own::Soa`, `blaze_own::cap::Soa`.
    Soa = 3,
}

/// One row of the rename table: on `owner`, the method `old` is now `new`, with `suffix` put
/// after the call's `)` (`contains(x)` is `scan_for(x).is_some()`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rename {
    pub owner: Owner,
    pub old: &'static str,
    pub new: &'static str,
    pub suffix: &'static str,
}

const fn row(owner: Owner, old: &'static str, new: &'static str, suffix: &'static str) -> Rename {
    Rename { owner, old, new, suffix }
}

/// The table seeded from blaze-own's `#[deprecated]` methods: each old name forwards to its new
/// one, so the rename keeps the program's meaning.
pub const RENAMES: [Rename; 15] = [
    row(Owner::Vec, "insert", "insert_shift", ""),
    row(Owner::Vec, "remove", "remove_shift", ""),
    row(Owner::Vec, "swap_remove", "remove_swap", ""),
    row(Owner::Vec, "insert_many", "insert_slice_shift", ""),
    row(Owner::Vec, "try_insert_many", "try_insert_slice_shift", ""),
    row(Owner::Vec, "contains", "scan_for", ".is_some()"),
    row(Owner::Vec, "position", "scan_for", ""),
    row(Owner::Fixed, "insert", "insert_shift", ""),
    row(Owner::Fixed, "remove", "remove_shift", ""),
    row(Owner::Fixed, "swap_remove", "remove_swap", ""),
    row(Owner::Deque, "insert", "insert_shift", ""),
    row(Owner::Deque, "remove", "remove_shift", ""),
    row(Owner::Soa, "swap_remove", "remove_swap", ""),
    row(Owner::Soa, "insert", "insert_shift", ""),
    row(Owner::Soa, "remove", "remove_shift", ""),
];

/// The old names no collection but blaze-own's `Vec` has: a call of one on a receiver of
/// unknown type is reported for a person (its `Vec` row), not fixed.
const ONLY_OWN: [&str; 2] = ["insert_many", "try_insert_many"];

/// A bit per stable rule id. The registry checks the id range before narrowing to u8.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct RuleMask([u64; 4]);

impl RuleMask {
    const EMPTY: Self = Self([0; 4]);
    const BITS: usize = 256;

    #[inline]
    const fn bit(id: u8) -> Self {
        let mut mask = Self::EMPTY;
        mask.0[usize::from_le_bytes(zero_extend([id / 64]))] = 1u64 << (id % 64);
        mask
    }

    #[inline]
    const fn contains(self, rule: Rule) -> bool {
        let id = rule.index();
        self.0[id / 64] & (1u64 << (id % 64)) != 0
    }

    const fn union(mut self, other: Self) -> Self {
        let mut i = 0;
        while i < self.0.len() {
            self.0[i] |= other.0[i];
            i += 1;
        }
        self
    }

    const fn intersect(mut self, other: Self) -> Self {
        let mut i = 0;
        while i < self.0.len() {
            self.0[i] &= other.0[i];
            i += 1;
        }
        self
    }

    const fn without(mut self, other: Self) -> Self {
        let mut i = 0;
        while i < self.0.len() {
            self.0[i] &= !other.0[i];
            i += 1;
        }
        self
    }

    #[inline]
    const fn is_empty(self) -> bool {
        self.0[0] | self.0[1] | self.0[2] | self.0[3] == 0
    }

    fn pop_first(&mut self) -> Option<u8> {
        for (index, word) in self.0.iter_mut().enumerate() {
            if *word != 0 {
                let id = index * 64 + crate::index(word.trailing_zeros());
                *word &= *word - 1;
                return Some(id.to_le_bytes()[0]);
            }
        }
        None
    }
}

/// Which rules run, with their tables: what [`RuleSet::id`] digests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuleSet {
    enabled: RuleMask,
    renames: &'static [Rename],
}

impl RuleSet {
    pub(crate) const BLAZE_EDITION_MASK: RuleMask = RuleSet::only(&Rule::BLAZE_EDITION).enabled;
    /// Blaze-only safety defaults whose levels can be overridden by attributes.
    pub(crate) const SAFETY_MASK: RuleMask = RuleSet::only(&[
        Rule::BlazeEditionAsCast,
        Rule::UnwrapExpectInProd,
        Rule::UncheckedIndexInProd,
        Rule::ForbidUnsafeByDefault,
        Rule::NoMacrosInBlazeEdition,
        Rule::UnusedNonUnitReturn,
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
    /// Defaults enabled even at the Rust step for safe Blaze packages.
    /// Error handling rules can also run in Rust packages at Edition and Strict.
    pub(crate) const DEFAULT_DENY_MASK: RuleMask = Self::SAFETY_MASK
        .union(Rule::PreferExpectOverAllow.bit())
        .union(Rule::LossyMapErr.bit())
        .union(Rule::IgnoredFallibleResult.bit());

    /// Rules and levels must agree even if the macro and general safety defaults diverge.
    const EDITION_DEFAULTS: RuleMask = {
        let macros = Rule::NoMacrosInBlazeEdition.bit();
        let safety = if edition::BlazeEdition::LATEST.is_blaze_safe_by_default() {
            Self::DEFAULT_DENY_MASK.without(macros)
        } else {
            RuleMask::EMPTY
        };
        if edition::BlazeEdition::LATEST.denies_macros() { safety.union(macros) } else { safety }
    };

    /// Every rule that applies exclusively on Blaze editions (`.bl` / `blaze-2026.11` /
    /// `blaze-2027`, complete no-op on Rust 2015–2024): the mandatory unsuppressible gates in
    /// [`Self::BLAZE_EDITION_MASK`], [`Self::SAFETY_MASK`], and
    /// [`Rule::RedundantAutoDerive`].
    pub(crate) const BLAZE_EDITION_ONLY_MASK: RuleMask =
        Self::BLAZE_EDITION_MASK.union(Self::SAFETY_MASK).union(Rule::RedundantAutoDerive.bit());
    /// Bitmask of [`Rule::COMPLEXITY_DENY`].
    pub(crate) const COMPLEXITY_DENY_MASK: RuleMask = RuleSet::only(&Rule::COMPLEXITY_DENY).enabled;

    /// Every rule, with [`RENAMES`].
    pub const ALL: RuleSet = RuleSet::only(&Rule::ALL);

    /// No rule runs: a driver makes no lint task for it.
    pub const fn is_empty(&self) -> bool {
        self.enabled.is_empty()
    }

    /// Only `rules`.
    pub const fn only(rules: &[Rule]) -> RuleSet {
        let mut enabled = RuleMask::EMPTY;
        let mut at = 0;
        // Bounded: one turn per rule given.
        while at < rules.len() {
            enabled = enabled.union(rules[at].bit());
            at += 1;
        }
        RuleSet { enabled, renames: &RENAMES }
    }

    /// `self` and `rule`: how a workspace adds a rule its step does not run.
    pub const fn with(self, rule: Rule) -> RuleSet {
        RuleSet { enabled: self.enabled.union(rule.bit()), renames: self.renames }
    }

    /// `self` with all deny-by-default complexity & bump-arena leak rules enabled
    /// ([`Rule::COMPLEXITY_DENY`]).
    pub const fn with_complexity_deny(self) -> RuleSet {
        RuleSet { enabled: self.enabled.union(Self::COMPLEXITY_DENY_MASK), renames: self.renames }
    }

    /// The same set with its Blaze edition gates made consistent with the active edition.
    pub(crate) const fn with_edition(self, blaze_edition: bool) -> RuleSet {
        let enabled = if blaze_edition {
            self.enabled.union(Self::BLAZE_EDITION_MASK).union(Self::EDITION_DEFAULTS)
        } else {
            self.enabled.without(Self::BLAZE_EDITION_ONLY_MASK)
        };
        RuleSet { enabled, ..self }
    }

    #[inline]
    pub const fn runs(&self, rule: Rule) -> bool {
        self.enabled.contains(rule)
    }

    /// Only an active definition policy can take over from the legacy macro checks.
    pub(crate) const fn macro_policy(&self, blaze_edition: bool) -> bool {
        blaze_edition && edition::BlazeEdition::LATEST.denies_macros()
            && self.runs(Rule::NoMacrosInBlazeEdition)
    }

    /// Whether direct use items must supply name bindings to sibling lint units.
    pub const fn reads_module_bindings(&self) -> bool {
        self.runs(Rule::PreferBstdBattery)
            || self.runs(Rule::LossyIoInDigest)
            || self.runs(Rule::AmbientHeap)
            || self.runs(Rule::AmbientRead)
            || self.runs(Rule::AmbientHasher)
            || self.runs(Rule::Allocs)
            || self.runs(Rule::AllocInLoop)
            || self.runs(Rule::Clones)
    }

    #[inline]
    pub(crate) const fn runs_any(&self, mask: RuleMask) -> bool {
        !self.enabled.intersect(mask).is_empty()
    }

    #[inline]
    pub(crate) const fn enabled_bits(&self) -> RuleMask {
        self.enabled
    }

    pub const fn renames(&self) -> &'static [Rename] {
        self.renames
    }

    /// The rule set's identity: a digest of the format, the number of rules this build has
    /// ([`Rule::COUNT`]), each enabled rule's id and version, and the rename table, in order. It
    /// joins every finding record's key. The count is in it because a record's layout follows
    /// it (a unit record's cost is one word per rule, blaze-cli lints.rs `COST_BYTES`): a build
    /// with another count keys every record apart, so an older record is a miss, never read with
    /// the wrong width (rule 21).
    pub fn id(&self) -> [u8; 32] {
        // Shared token and suppression semantics affect partial rule sets too.
        let mut hasher = blaze_blake3::Hasher::new_derive_key("blaze-lint rule set 56");
        hasher.update(&low_u32(Rule::COUNT).to_le_bytes());
        for rule in Rule::ALL {
            if self.runs(rule) {
                hasher.update(&rule.id().to_le_bytes());
                hasher.update(&rule.version().to_le_bytes());
            }
        }
        for rename in self.renames {
            hasher.update(&[core::intrinsics::discriminant_value(&rename.owner)]);
            for part in [rename.old, rename.new, rename.suffix] {
                hasher.update(&low_u32(part.len()).to_le_bytes());
                hasher.update(part.as_bytes());
            }
        }
        hasher.finalize()
    }
}

/// What a finding is when printed: decided only then, from configuration, never stored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    /// Printed before the answer, and the command fails.
    Error,
    /// Printed after the answer.
    Advice,
    Off,
}

/// A level per rule: the configuration's, read at print time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Levels(pub [Level; Rule::COUNT]);

impl Levels {
    /// Everything advice: the scripts' ratchets are counts that go down, not errors yet.
    pub const ADVICE: Levels = Levels([Level::Advice; Rule::COUNT]);

    pub const fn of(&self, rule: Rule) -> Level {
        self.0[rule.index() - 1]
    }

    pub const fn with(mut self, rule: Rule, level: Level) -> Levels {
        self.0[rule.index() - 1] = level;
        self
    }
}

/// The step of AGENTS.md's adoption ladder a project is on: which of these rules it gets, and at
/// which level (docs/plan/design/lints-stage.md, "Which rules a project gets"). A project that names
/// none is on [`Step::Rust`]: every rule here is one of blaze's house rules, which a plain Rust
/// project did not choose.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Step {
    /// None of these rules: only what Rust itself refuses.
    Rust,
    /// Advice for what is a defect class in any Rust: an `unsafe` with no stated assumption, an
    /// untyped error, a function that calls itself.
    Suggest,
    /// And what the blaze edition makes an error later: stops, casts, clones; still advice.
    Edition,
    /// The ten house rules ([`Rule::HOUSE`]), at blaze's own levels, and `variant-count`, which
    /// every step from [`Step::Suggest`] runs. The other rules after them (`ambient-heap`,
    /// `no-async`, `ambient-read`, `left-undone`, `unbounded-wait`, `ambient-hasher`,
    /// `process-static`, `sans-io-core`) are on only where a workspace names them, or a crate
    /// denies their lint ([`RootMarks::rules`]): a step adds them with [`RuleSet::with`].
    Strict,
}

impl Step {
    /// The rules of [`Step::Suggest`]. `variant-count`, `linear-in-loop`, and the high-performance
    /// lints (`shared-lock`, `alloc-in-loop`, `pointer-chasing-collection`, `clone-in-loop`,
    /// `indexed-slice-loop`, `zip-truncating`, `compile-in-loop`, `collect-then-iter`) are defect
    /// classes in any Rust.
    pub const SUGGEST: [Rule; 20] = [
        Rule::UnsafeComment,
        Rule::Untyped,
        Rule::Recursion,
        Rule::VariantCount,
        Rule::LinearInLoop,
        Rule::SharedLock,
        Rule::AllocInLoop,
        Rule::PointerChasingCollection,
        Rule::CloneInLoop,
        Rule::IndexedSliceLoop,
        Rule::ZipTruncating,
        Rule::CompileInLoop,
        Rule::CollectThenIter,
        Rule::PreferBstdBattery,
        Rule::ManualAnyAllFind,
        Rule::ManualMapFilterPush,
        Rule::ManualFoldReduce,
        Rule::TempVecBetweenLoops,
        Rule::ImpureCombinatorCapture,
        Rule::ManualOptionResultCombinator,
    ];
    /// The rules of [`Step::Edition`].
    pub const EDITION: [Rule; 76] = [
        Rule::UnsafeComment,
        Rule::Untyped,
        Rule::Recursion,
        Rule::VariantCount,
        Rule::LinearInLoop,
        Rule::SharedLock,
        Rule::AllocInLoop,
        Rule::PointerChasingCollection,
        Rule::CloneInLoop,
        Rule::IndexedSliceLoop,
        Rule::ZipTruncating,
        Rule::CompileInLoop,
        Rule::CollectThenIter,
        Rule::PreferBstdBattery,
        Rule::ManualAnyAllFind,
        Rule::ManualMapFilterPush,
        Rule::ManualFoldReduce,
        Rule::TempVecBetweenLoops,
        Rule::ImpureCombinatorCapture,
        Rule::ManualOptionResultCombinator,
        Rule::Stops,
        Rule::Casts,
        Rule::Clones,
        Rule::MutRef,
        Rule::MagicSliceLen,
        Rule::BoolAsInt,
        Rule::ManualSliceIdioms,
        Rule::TestAmbientLeak,
        Rule::MutForUniqBorrow,
        Rule::UnprovenUnsafe,
        Rule::VerifiedByConstruction,
        Rule::ManualWireCodec,
        Rule::ManualStateMachine,
        Rule::ManualCapThreading,
        Rule::NonLinearTransfer,
        Rule::PreferExpectOverAllow,
        Rule::SwallowedErrorCause,
        Rule::LossyMapErr,
        Rule::IgnoredFallibleResult,
        Rule::EagerOkOrConstruct,
        Rule::LargeResultErr,
        Rule::SilentStoreErrorDrop,
        Rule::IncompleteKeyHashDestructure,
        Rule::BlazeEditionAsCast,
        Rule::InterleavedBumpVecPush,
        Rule::QuadraticLoopOp,
        Rule::MaxComplexityAttr,
        Rule::RedundantAutoDerive,
        Rule::FailOpenBudgetBreak,
        Rule::BoolStateAcrossTry,
        Rule::LossyIoInDigest,
        Rule::NestedLinearScan,
        Rule::UncheckedAlignRound,
        Rule::BrandedAllocNew,
        Rule::UncheckedSliceCopyCast,
        Rule::UncheckedSymbolUnderscoreStrip,
        Rule::TransmuteLifetimeExtend,
        Rule::UncheckedNanPartialCmpSort,
        Rule::UnboundedWithCapacity,
        Rule::Stage0UnsupportedStd,
        Rule::UnorderedMapIterInCodegen,
        Rule::UnwrapExpectInProd,
        Rule::UncheckedIndexInProd,
        Rule::ForbidUnsafeByDefault,
        Rule::NoMacrosInBlazeEdition,
        Rule::UnusedNonUnitReturn,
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
    ];

    /// The step as configuration writes it (`rust`, `suggest`, `edition`, `strict`).
    pub fn from_name(name: &str) -> Option<Step> {
        match name {
            "rust" => Some(Step::Rust),
            "suggest" => Some(Step::Suggest),
            "edition" => Some(Step::Edition),
            "strict" => Some(Step::Strict),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Step::Rust => "rust",
            Step::Suggest => "suggest",
            Step::Edition => "edition",
            Step::Strict => "strict",
        }
    }

    /// The rules this step runs. [`Step::Rust`] runs none, so a driver makes no lint task.
    pub const fn rules(self) -> RuleSet {
        match self {
            Step::Rust => RuleSet::only(&[]),
            Step::Suggest => RuleSet::only(&Step::SUGGEST),
            Step::Edition => RuleSet::only(&Step::EDITION),
            Step::Strict => RuleSet::only(&Rule::HOUSE)
                .with(Rule::VariantCount)
                .with(Rule::LinearInLoop)
                .with(Rule::SharedLock)
                .with(Rule::AllocInLoop)
                .with(Rule::PointerChasingCollection)
                .with(Rule::CloneInLoop)
                .with(Rule::IndexedSliceLoop)
                .with(Rule::ZipTruncating)
                .with(Rule::CompileInLoop)
                .with(Rule::CollectThenIter)
                .with(Rule::PreferBstdBattery)
                .with(Rule::VerifiedByConstruction)
                .with(Rule::ManualWireCodec)
                .with(Rule::ManualStateMachine)
                .with(Rule::ManualCapThreading)
                .with(Rule::NonLinearTransfer)
                .with(Rule::ManualAnyAllFind)
                .with(Rule::ManualMapFilterPush)
                .with(Rule::ManualFoldReduce)
                .with(Rule::TempVecBetweenLoops)
                .with(Rule::ImpureCombinatorCapture)
                .with(Rule::ManualOptionResultCombinator)
                .with(Rule::PreferExpectOverAllow)
                .with(Rule::SwallowedErrorCause)
                .with(Rule::LossyMapErr)
                .with(Rule::EagerOkOrConstruct)
                .with(Rule::LargeResultErr)
                .with(Rule::SilentStoreErrorDrop)
                .with(Rule::IncompleteKeyHashDestructure)
                .with(Rule::BlazeEditionAsCast)
                .with(Rule::ChainedStrMatch)
                .with(Rule::InterleavedBumpVecPush)
                .with(Rule::QuadraticLoopOp)
                .with(Rule::MaxComplexityAttr)
                .with(Rule::RedundantAutoDerive)
                .with(Rule::FailOpenBudgetBreak)
                .with(Rule::BoolStateAcrossTry)
                .with(Rule::LossyIoInDigest)
                .with(Rule::NestedLinearScan)
                .with(Rule::UncheckedAlignRound)
                .with(Rule::BrandedAllocNew)
                .with(Rule::UncheckedSliceCopyCast)
                .with(Rule::UncheckedSymbolUnderscoreStrip)
                .with(Rule::TransmuteLifetimeExtend)
                .with(Rule::UncheckedNanPartialCmpSort)
                .with(Rule::UnboundedWithCapacity)
                .with(Rule::Stage0UnsupportedStd)
                .with(Rule::UnorderedMapIterInCodegen)
                .with(Rule::UnwrapExpectInProd)
                .with(Rule::UncheckedIndexInProd)
                .with(Rule::ForbidUnsafeByDefault)
                .with(Rule::NoMacrosInBlazeEdition)
                .with(Rule::IgnoredFallibleResult)
                .with(Rule::UnusedNonUnitReturn)
                .with(Rule::LegacyVecInBlazeEdition)
                .with(Rule::GlobImport)
                .with(Rule::LegacyEffectAttr)
                .with(Rule::ReversedSyntaxSugar)
                .with(Rule::AmbiguousPositionalArgs)
                .with(Rule::UncheckedIntArith)
                .with(Rule::LegacyContainerWrapper)
                .with(Rule::AsyncAwaitInEdition)
                .with(Rule::LegacyProofSyntax)
                .with(Rule::AdHocConstOrSafePrefix),
        }
    }

    /// Token rules default to advice unless overridden below. A token rule a step does
    /// not run makes no finding. A typed rule ([`Rule::typed`]) files its findings at
    /// every step, so its level is what turns it on: `args-inline` is off below
    /// [`Step::Edition`] (a blaze-edition API rule), advice there, an error in [`Step::Strict`];
    /// `unsafe-op-in-unsafe-fn` is Rust's own warning, advice at every step (the levels start
    /// as advice).
    pub const fn levels(self) -> Levels {
        let args_inline = match self {
            Step::Rust | Step::Suggest => Level::Off,
            Step::Edition => Level::Advice,
            Step::Strict => Level::Error,
        };
        let edition_error = match self {
            Step::Rust | Step::Suggest => Level::Off,
            Step::Edition | Step::Strict => Level::Error,
        };
        Levels::ADVICE
            .with(Rule::ArgsInline, args_inline)
            .with(Rule::WildcardEnumMatch, edition_error)
            .with(Rule::FailOpenBudgetBreak, edition_error)
            .with(Rule::BoolStateAcrossTry, edition_error)
            .with(Rule::LossyIoInDigest, edition_error)
            .with(Rule::NestedLinearScan, edition_error)
            .with(Rule::UncheckedAlignRound, edition_error)
            .with(Rule::BrandedAllocNew, edition_error)
            .with(Rule::UncheckedSliceCopyCast, edition_error)
            .with(Rule::UncheckedSymbolUnderscoreStrip, edition_error)
            .with(Rule::TransmuteLifetimeExtend, edition_error)
            .with(Rule::UncheckedNanPartialCmpSort, edition_error)
            .with(Rule::UnboundedWithCapacity, edition_error)
            .with(Rule::Stage0UnsupportedStd, edition_error)
            .with(Rule::UnorderedMapIterInCodegen, edition_error)
            .with(Rule::UnwrapExpectInProd, edition_error)
            .with(Rule::UncheckedIndexInProd, edition_error)
            .with(Rule::ForbidUnsafeByDefault, edition_error)
            .with(Rule::NoMacrosInBlazeEdition, edition_error)
            .with(Rule::LossyMapErr, edition_error)
            .with(Rule::IgnoredFallibleResult, edition_error)
            .with(Rule::UnusedNonUnitReturn, edition_error)
            .with(Rule::LegacyVecInBlazeEdition, edition_error)
            .with(Rule::GlobImport, edition_error)
            .with(Rule::LegacyEffectAttr, edition_error)
            .with(Rule::ReversedSyntaxSugar, edition_error)
            .with(Rule::AmbiguousPositionalArgs, edition_error)
            .with(Rule::UncheckedIntArith, edition_error)
            .with(Rule::LegacyContainerWrapper, edition_error)
            .with(Rule::AsyncAwaitInEdition, edition_error)
            .with(Rule::LegacyProofSyntax, edition_error)
            .with(Rule::AdHocConstOrSafePrefix, edition_error)
            .with(Rule::CostContract, Level::Error)
            .with(Rule::CapabilityInSansIo, Level::Error)
            .with(Rule::LocalBorrowAcrossDo, Level::Error)
            .with(Rule::SuspendInSansIo, Level::Error)
            .with(Rule::CoarseKeyInItemQuery, Level::Error)
            .with(Rule::UnsafeDisallowed, Level::Error)
            .with(Rule::PodInvariant, Level::Error)
            .with(Rule::ZeroableInvariant, Level::Error)
            .with(Rule::VerifiedByConstruction, Level::Error)
            .with(Rule::ManualWireCodec, Level::Error)
            .with(Rule::ManualStateMachine, Level::Error)
            .with(Rule::ManualCapThreading, Level::Error)
            .with(Rule::NonLinearTransfer, Level::Error)
            .with(Rule::PreferExpectOverAllow, Level::Error)
            .with(Rule::SwallowedErrorCause, Level::Error)
            .with(Rule::IncompleteKeyHashDestructure, Level::Error)
            .with(Rule::BlazeEditionAsCast, Level::Error)
            .with(Rule::InterleavedBumpVecPush, Level::Error)
            .with(Rule::QuadraticLoopOp, Level::Error)
            .with(Rule::MaxComplexityAttr, Level::Error)
    }
}

/// One item to lint: its whole text (its range of the file, its children's text included), its
/// children's ranges (item-relative, in order, apart), and its scope.
#[derive(Clone, Copy, Debug)]
pub struct Unit<'t> {
    pub text: &'t str,
    pub holes: &'t [Span],
    pub scope: Scope,
}

/// What a pass did for each rule, by [`Rule`] id: how many sites it tried for that rule (one
/// entry into the rule's matcher: a word dispatched to it, a `[` to the index rule, a line
/// comment to the hatch rule, a sequence of the shared trie that ended under it, a probe of the
/// file's `variant-count` fact). Deterministic (a count of the bytes' tokens, never a time), so
/// it is a record's and a profile's alike: what a rule costs is printed beside what it found
/// (D135: one linter's rules cost 72% of a check's CPU, so each rule's share is said).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Cost(pub [u32; Rule::COUNT]);

impl Cost {
    /// Nothing tried.
    pub const NONE: Cost = Cost([0; Rule::COUNT]);

    /// The sites tried for `rule`.
    #[inline]
    pub const fn of(&self, rule: Rule) -> u32 {
        self.0[rule.index() - 1]
    }

    /// One more site tried for `rule`.
    #[inline]
    pub(crate) fn add(&mut self, rule: Rule) {
        let at = rule.index() - 1;
        self.0[at] = self.0[at].saturating_add(1);
    }

    /// `other`'s sites added to these, rule by rule: a file's or a request's cost from its units'.
    pub fn add_all(&mut self, other: &Cost) {
        for (mine, theirs) in self.0.iter_mut().zip(other.0.iter()) {
            *mine = mine.saturating_add(*theirs);
        }
    }
}

/// What a pass gives besides its findings.
pub struct Linted<'a> {
    /// The findings it pushed, in [`FindingColumns::list`].
    pub findings: Run,
    /// Each hole's scope, in order: the scope its child item is linted in.
    pub children: LintOutput<'a, Vec<Scope>>,
    /// The test code the item's last byte is in (an out-of-line `mod m;` declared in test
    /// code makes `m`'s file test code).
    pub test_at_end: TestBits,
    /// The sites each rule tried in this pass ([`Cost`]).
    pub cost: Cost,
    /// The tokens of the item's own bytes the one lex made: the cost every rule shares (the
    /// floor, rule 67), counted once whatever the number of rules.
    pub tokens: u32,
}

/// Why a unit could not be linted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LintError {
    /// The allocator refused a lint buffer or its requested capacity.
    Refused(blaze_own::AllocFailure),
    /// The text is longer than a `u32` counts.
    TooLong { len: usize },
    /// A hole is out of order, overlaps the one before, ends past the text, or splits a
    /// character.
    BadHole { index: usize, hole: Span },
    /// A ZIR unit has invalid source bytes or ranges, or a plan has no matching ZIR unit.
    BadZirUnit { unit: usize },
    /// Invalid source bytes in the innermost owning unit, with a file-relative offset.
    BadZirUtf8 { unit: usize, cause: core::str::Utf8Error },
    /// A column would hold more entries than a `u32` counts.
    TooMany,
    /// A replacement references bytes outside the pass's fix buffer.
    BadFixRange { text: Run, len: usize },
    /// The replacement bytes are malformed. The error offset is relative to `text.from`.
    BadFixUtf8 { text: Run, cause: core::str::Utf8Error },
    /// A file's table would pass its cap (rule 18): what it counts, and the cap.
    Capped { what: &'static str, cap: u32 },
    /// A rule runs that reads a fact of the whole file its driver did not gather (the driver
    /// gathers it exactly when the rule runs: [`lint_own_in`]).
    NoFact { rule: Rule },
}

impl From<blaze_own::AllocFailure> for LintError {
    fn from(why: blaze_own::AllocFailure) -> Self {
        Self::Refused(why)
    }
}

impl<T> From<blaze_own::Refused<T>> for LintError {
    fn from(refused: blaze_own::Refused<T>) -> Self {
        Self::Refused(refused.why)
    }
}

#[inline]
fn count(n: usize) -> Result<u32, LintError> {
    if n > index(u32::MAX) {
        return Err(LintError::TooMany);
    }
    Ok(low_u32(n))
}

/// Lints one item that is its whole file (a test's text, a one-item file): [`lint_in`] with the
/// file's [`Variants`] gathered from `unit.text` itself, when `variant-count` runs. A driver
/// linting the units of a larger file calls [`lint_in`] with the file's fact, gathered once.
pub fn lint<'a>(rules: &RuleSet, unit: &Unit<'_>, alloc: Alloc<'a>, out: &mut Findings<'a>) -> Result<Linted<'a>, LintError> {
    let variants = match rules.runs(Rule::VariantCount) {
        true => Variants::gather(unit.text, alloc)?,
        false => Variants::new_in(alloc),
    };
    lint_in(rules, unit, &variants, 0, alloc, out)
}

/// Lints one item of a file using reusable [`Scratch`] buffers, leaving child scopes in
/// `scratch.children()` without copying them.
pub(crate) fn lint_in_scratch<'a>(
    rules: &RuleSet,
    unit: &Unit<'_>,
    variants: &Variants<'_>,
    base: u32,
    scratch: &mut Scratch<'a>,
    out: &mut Findings<'a>,
) -> Result<engine::PassDone, LintError> {
    let alloc = scratch.alloc;
    let mut done = with alloc = alloc {
        engine::run_with(rules, unit, scratch, out)?
    };
    finish_scratch(rules, unit, variants, base, out, &mut done)?;
    Ok(done)
}

pub(crate) fn lint_in_scratch_with_wave1<'a>(
    rules: &RuleSet,
    unit: &Unit<'_>,
    variants: &Variants<'_>,
    base: u32,
    scratch: &mut Scratch<'a>,
    out: &mut Findings<'a>,
    wave1: &mut wave1::Stream<'_, '_>,
) -> Result<engine::PassDone, LintError> {
    let alloc = scratch.alloc;
    let mut done = with alloc = alloc {
        engine::run_with_wave1(rules, unit, scratch, out, wave1)?
    };
    finish_scratch(rules, unit, variants, base, out, &mut done)?;
    Ok(done)
}

fn finish_scratch(
    rules: &RuleSet,
    unit: &Unit<'_>,
    variants: &Variants<'_>,
    base: u32,
    out: &mut Findings<'_>,
    done: &mut engine::PassDone,
) -> Result<(), LintError> {
    if rules.runs(Rule::VariantCount) {
        // One probe of the file's fact a unit.
        done.cost.add(Rule::VariantCount);
        variants.find(unit, base, out)?;
        done.findings.to = count(out.list.len())?;
    }
    Ok(())
}

fn copy_children<'a>(scratch: &Scratch<'a>) -> Result<LintOutput<'a, Vec<Scope>>, LintError> {
    with alloc = scratch.alloc {
        Ok(LintOutput::keep(Vec::try_from_slice(scratch.children())?, scratch.alloc))
    }
}

/// Lints one item of a file reusing `scratch`'s work buffers across calls: every rule of `rules`
/// in one pass over the tokens of `unit`'s own bytes, findings pushed onto `out`.
pub fn lint_in_with<'a>(
    rules: &RuleSet,
    unit: &Unit<'_>,
    variants: &Variants<'_>,
    base: u32,
    scratch: &mut Scratch<'a>,
    out: &mut Findings<'a>,
) -> Result<Linted<'a>, LintError> {
    let done = lint_in_scratch(rules, unit, variants, base, scratch, out)?;
    let children = copy_children(scratch)?;
    Ok(Linted { findings: done.findings, children, test_at_end: done.test_at_end, cost: done.cost, tokens: done.tokens })
}

/// Lints one item of a file: every rule of `rules` in one pass over the tokens of `unit`'s own
/// bytes, findings pushed onto `out`, scratch in `alloc` (freed on return); no recursion, no
/// allocation per token. `variant-count` reads `variants`, the fact of the file `unit` is the
/// range from `base` of ([`Variants::gather`]); its findings follow the pass's.
pub fn lint_in<'a>(
    rules: &RuleSet,
    unit: &Unit<'_>,
    variants: &Variants<'_>,
    base: u32,
    alloc: Alloc<'a>,
    out: &mut Findings<'a>,
) -> Result<Linted<'a>, LintError> {
    let mut scratch = Scratch::new_in(alloc);
    lint_in_with(rules, unit, variants, base, &mut scratch, out)
}

/// Lints one unit of a file as its OWN text ([`Units::own`]) reusing `scratch`'s work buffers
/// across calls.
pub fn lint_own_with<'a>(
    rules: &RuleSet,
    own: &OwnUnit<'_>,
    scope: Scope,
    at: Geometry<'_>,
    variants: Option<VariantsView<'_>>,
    scratch: &mut Scratch<'a>,
    out: &mut Findings<'a>,
) -> Result<Linted<'a>, LintError> {
    let alloc = scratch.alloc;
    let mut done = with alloc = alloc {
        engine::run_with(rules, &own.unit(scope), scratch, out)?
    };
    if rules.runs(Rule::VariantCount) {
        let variants = variants.ok_or(LintError::NoFact { rule: Rule::VariantCount })?;
        // One probe of the file's fact a unit.
        done.cost.add(Rule::VariantCount);
        variants.find_own(at, out)?;
        done.findings.to = count(out.list.len())?;
    }
    let children = copy_children(scratch)?;
    Ok(Linted { findings: done.findings, children, test_at_end: done.test_at_end, cost: done.cost, tokens: done.tokens })
}

/// Lints one unit of a file as its OWN text ([`Units::own`]: each child one [`HOLE_MARK`]):
/// [`lint_in`]'s one pass over `own` in `scope`, then `variant-count` from the file's fact by the
/// unit's place `at` in its file. Every finding and fix is placed in the own text, so no child's
/// length is in any of them (rule 71); a printer gives them back ([`real_range`]). `variants` is
/// the file's fact, which a driver gathers (a whole-file lex) only when `variant-count` runs: a
/// set that runs it with none given is refused ([`LintError::NoFact`]), never linted without.
pub fn lint_own_in<'a>(
    rules: &RuleSet,
    own: &OwnUnit<'_>,
    scope: Scope,
    at: Geometry<'_>,
    variants: Option<VariantsView<'_>>,
    alloc: Alloc<'a>,
    out: &mut Findings<'a>,
) -> Result<Linted<'a>, LintError> {
    let mut scratch = Scratch::new_in(alloc);
    lint_own_with(rules, own, scope, at, variants, &mut scratch, out)
}

/// Runs [`Rule::UnusedImport`] over top-level `use` statements in `full_text` (a whole file),
/// pushing findings and mechanical fixes into `out`. Separate from [`lint`] because top-level
/// `use` statements are their own outline items whose references live in sibling items.
pub fn lint_file_imports<'a>(
    full_text: &str,
    scope: Scope,
    alloc: Alloc<'a>,
    out: &mut Findings<'a>,
) -> Result<Run, LintError> {
    let mut scratch = Scratch::new_in(alloc);
    let done = with alloc = alloc {
        engine::run_file_imports(full_text, scope, &mut scratch, out)?
    };
    Ok(done.findings)
}

/// Runs [`Rule::UnusedImport`] over top-level `use` statements in `full_text` and appends those
/// whose range lies inside `base..end` (a leaf `use` unit with no holes) into `out`, subtracting
/// `base` so every finding/arg span is unit-relative.
pub fn unused_imports_for_range<'a>(
    full_text: &str,
    scope: Scope,
    base: u32,
    end: u32,
    alloc: Alloc<'a>,
    out: &mut Findings<'a>,
    linted: &mut Linted<'a>,
) -> Result<(), LintError> {
    let mut scratch = Scratch::new_in(alloc);
    let mut temp = Findings::new_in(alloc);
    let done = with alloc = alloc {
        engine::run_file_imports(full_text, scope, &mut scratch, &mut temp)?
    };
    linted.cost.add_all(&done.cost);
    let map_span = |s: Span| -> Option<Span> {
        if s.start < base || s.end < s.start || s.end > end {
            return None;
        }
        Some(Span::new(s.start - base, s.end - base))
    };
    with alloc = out.allocator() {
        let out = out.columns_mut();
        for finding in temp.list.iter() {
            let Some(range) = map_span(finding.range) else { continue };
            let args_from = count(out.args.len())?;
            for arg in temp.args_of(finding) {
                match *arg {
                    Arg::Span(span) => {
                        if let Some(mapped) = map_span(span) {
                            out.args.try_push(Arg::Span(mapped))?;
                        }
                    }
                    Arg::Int(v) => out.args.try_push(Arg::Int(v))?,
                    Arg::Text(run) => {
                        let from = count(out.text.len())?;
                        out.text.try_extend_from_slice(temp.text_in(run).as_bytes())?;
                        let to = count(out.text.len())?;
                        out.args.try_push(Arg::Text(Run { from, to }))?;
                    }
                }
            }
            let args = Run { from: args_from, to: count(out.args.len())? };
            let fixes_from = count(out.fixes.len())?;
            for fix in temp.fixes_of(finding) {
                let edits_from = count(out.edits.len())?;
                let mut ok = true;
                for edit in temp.edits_of(fix) {
                    // Clamp line-delete trailing newline to unit end in unit-local storage;
                    // file-level `--fix` reconstructs the full-file edit directly.
                    let clamped = Span::new(edit.range.start.max(base), edit.range.end.min(end));
                    match map_span(clamped) {
                        Some(mapped) => out.push_edit(mapped, temp.text_of(edit))?,
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    out.fixes.try_push(Fix { edits: Run { from: edits_from, to: count(out.edits.len())? } })?;
                }
            }
            let fixes = Run { from: fixes_from, to: count(out.fixes.len())? };
            out.list.try_push(Finding { template: finding.template, range, args, fixes })?;
        }
    }
    linted.findings.to = count(out.list.len())?;
    Ok(())
}

/// The tokens of a whole text, counted: what the floor of a lint pass over it is (one lex). The
/// example times it beside [`lint`].
pub fn lex_floor(text: &str) -> usize {
    blaze_lex::tokenize(text, blaze_lex::FrontmatterAllowed::No, blaze_lex::Cpu::BASELINE).count()
}
