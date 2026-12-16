---
status: plan
summary: "Contextual teardown (`DropWith<C>`) on `#[blaze::linear]` types resolved by unique invariant-branded scope bindings, comptime composite derivation, hardware-floor 16-byte unmanaged `FrameVec`/`UnmanagedVec` parameterized by `I: LenIdx = u32` (`u16`/`u32`/`usize`), generalization to GPU/slab/IO handles, and the `#[blaze::capability]` firewall for `#![blaze::sans_io]` data."
date: 2026-11-27
---
# Contextual teardown: `DropWith<C>` and branded unmanaged containers

## Why

Explicit-allocator containers (`Vec<T, A>`) remove the ambient global heap, but storing the
allocator handle inside every container bloats every `AVec<'a, T>` to 32 bytes (four words) and
repeats the same pointer in every nested collection of an AST, HIR, or CFG. Storing no allocator
inside the container drops the header to **16 bytes** (`ptr: NonNull<T>, len: u32, cap: u32` — two
AAPCS64 registers, four vectors per 64-byte cache line, `Option<Vec>` still 16 bytes via the
`NonNull` niche), or **12 bytes** with `u16` indices so `(tag: u32, items: SmallFrameVec<'id, T>)`
packs into a single 16-byte word pair.

Unmanaged containers (`zig`'s `ArrayListUnmanaged`) normally pay for that layout in ergonomics and
safety: every early return, `?`, and panic path needs manual `deinit(alloc)`, and passing the wrong
allocator is UB. Combining blaze's existing `#[blaze::linear]` check ([linear.md](linear.md)),
invariant lifetime brands (`Brand<'id>`), and `DropWith<C>` eliminates both costs at compile time
with zero bytes of runtime overhead.

## 1. `trait DropWith<C>` and unique-binding resolution

```rust
pub trait DropWith<C>: Sized {
    #[blaze::consumes]
    fn drop_with(self, cx: C);
}
```

When a `#[blaze::linear]` type implements `DropWith<C>`, every implicit drop point in built MIR —
scope exit, `return`, `?`, `break`, `continue`, overwrite (`v = ..`), and panic unwind landing
pads — resolves teardown against the live lexical environment before falling back to a linearity
error:

1. **Uniqueness search.** At a drop of a live `#[blaze::linear]` place of type `T: DropWith<C>`,
   the front end (the linear check + MIR drop elaboration) searches all live, initialized, unborrowed
   bindings in enclosing lexical scopes for a binding that can produce `C` (either by copy/reborrow
   `&*b` when `C = &X`, or by exclusive reborrow `&uniq *b` when `C = &uniq X`).
2. **Exact match succeeds.** If **exactly one** candidate binding matches `C`, the compiler
   elaborates the drop into `DropWith::drop_with(place, cx)`. Because invariant lifetime brands
   (`BrandedAlloc<'id, A>`, `GpuDevice<'dev>`, `Slab<'s>`) give each scope or resource a distinct,
   ununifiable type `C`, uniqueness holds automatically even when multiple allocators or devices
   are alive in the same function.
3. **Zero or ambiguous match is a compile error.** If 0 bindings match `C`, or 2+ bindings match
   `C`, or the sole candidate is moved or mutably borrowed at the drop point, compilation stops
   with a `#[blaze::linear]` error naming the value, the required context type `C`, and every
   conflicting candidate binding (or the active borrow blocking it). There is never a fallback or
   tie-breaker heuristic (rule `no-fallback`).
4. **Drop order and borrowck.** Elaborated `drop_with` calls run in standard reverse declaration
   order, strictly before the binding providing `C` is dropped or invalidated. Because `drop_with`
   borrows `C` in MIR before borrowck runs, the borrow checker rejects any program where a
   `DropWith<C>` value outlives its `C` binding.
5. **Unwinding and `?`.** Unlike `linear.md`'s rule 6 (which requires a zero-argument `Drop` impl
   for abandonment on `?` or panic), a `DropWith<C>` value is torn down cleanly on both `?` exits
   and unwind landing pads using the in-scope `C` binding — without storing `C` inside the value.
   A panic inside `drop_with` during unwinding aborts, matching `Drop`.
6. **Explicit consumption.** Moving the value into a `#[blaze::consumes]` method (`v.free(&alloc)`)
   or returning it to the caller moves the place out, so drop elaboration emits nothing.

```rust
with_brand(|brand| -> Result<usize, AllocFailure> {
    let alloc = BrandedAlloc::new(heap, brand);
    let mut xs = UnmanagedVec::new(); // 16 bytes, #[blaze::linear]
    xs.try_push(&alloc, 10)?;
    xs.try_push(&alloc, 20)?;         // on Err(?), compiler inserts xs.drop_with(&alloc)
    Ok(xs.len())
    // scope exit: compiler inserts xs.drop_with(&alloc) before `alloc` drops
})
```

## 2. Composite derivation via comptime reflection

Under `#![feature(blaze_comptime)]` ([comptime.md](comptime.md)), structs, enums, and tuples that
hold `DropWith<C>` fields need no hand-written boilerplate:

```rust
// Structural blanket via comptime reflection (planned in core::reflect):
impl<T: Struct, C: Copy> DropWith<C> for T
where
    for<F: Field<T>> F::Type: DropWithOrDrop<C>,
{
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        // Destructure fields; tear down each field in declaration order with DropGuard
        // panic safety so every remaining linear field still runs drop_with on unwind.
        inline for f in fields_of::<T>() {
            DropWithOrDrop::teardown(self.[f], cx);
        }
    }
}
```

- **Shared contexts (`C: Copy`, e.g., `&BrandedAlloc<'id, A>`):** every `DropWith<C>` field receives
  a copy of `cx`; ordinary non-linear fields run their normal `Drop`.
- **Exclusive contexts (`C = &uniq S`, e.g., `&uniq Slab<'s>`):** reflection reborrows `&uniq *cx`
  sequentially for each field in declaration order; panic safety runs via MIR unwind edges.
- **Enums and std wrappers:** `inline for v in variants_of::<T>()` dispatches on the active variant
  and tears down only its payload fields. Until full comptime derivation lands in the front end,
  `crates/blaze-own/src/brand.rs` ships explicit `DropWith<C>` impls for `Option<T>`, `Result<T, E>`
  (when `E` is non-linear), and panic-safe `(T, U)` (for `C: Copy`).

## 3. Explicit binding syntax (`with(cx)` / `defer`) vs branded-scope resolution

Two explicit surface alternatives exist alongside branded-scope resolution:

| mechanism | ergonomics | cross-helper safety | hidden storage | role |
|---|---|---|---|---|
| **Branded-scope `DropWith<C>`** | zero syntax at use site | compile-time proof via `'id` | 0 B | **primary** (default for all branded handles) |
| **Explicit creation `let v = T::new() with(cx);`** | names `cx` once at binding | local to one binding | 0 B (MIR-only) | opt-in disambiguator when two unbranded `C`s coexist |
| **`defer { v.free(cx); }`** | manual per binding | none unless paired with brand | 0 B | explicit fallback for non-`DropWith` cleanup |

Branded-scope resolution is the primary design because `Brand<'id>` is already needed to prevent
cross-allocator `push`/`reserve`/`free` UB across helper calls; once `'id` is in the type, the
binding of `&BrandedAlloc<'id, A>` is already unique in scope with zero extra syntax.

Where a caller intentionally holds two unbranded contexts of identical type `C` in one scope,
`let v = expr with(cx);` (planned sugar) binds `v`'s MIR drop elaboration directly to `cx` without
storing `cx` in `v` (still 16 bytes; borrowck still enforces `cx` outlives `v`). If neither a
unique branded binding nor an explicit `with(cx)` clause is present, the linear checker refuses the
drop outright.

## 4. Hardware-floor unmanaged containers (`I: LenIdx = u32`) and compressed 32-bit pointers

The branded vector and string are now `FrameVecIdx` in `crates/blaze-own/src/indexed_vec.rs`
and `FrameStringIdx` in `crates/blaze-own/src/indexed_string.rs`. Related implementations live in
`crates/blaze-own/src/{brand.rs,frame_deque.rs,frame_box.rs,frame_sorted.rs,frame_flat.rs,arena_ptr.rs}`,
`crates/blaze-hash/src/frame_map.rs` and `crates/blaze-text/src/put.rs`. The November 27 plan
used the following names for the proposed `bstd::arena` API (uncompiled at the time).

- `Arena<'a>` (`BrandedBump<'a, Bump<'a>>`, one Copy word: `put`, `put_slice`, `put_slice_clone`,
  `put_str`, `put_iter`, each refusing a `T` that needs drop at compile time), handed as the first
  argument to every call that grows.
- `FrameVec<'a, T>` (Vec's surface, the arena first: `push(&arena, x)`, `try_push` refusing with
  `Refused<T>`, `extend`, `extend_from_slice`, `insert`, `resize`, `append`, `split_off`,
  `replace_range`, `clone_in`, `from_iter_in`, `from_slice_in`, `from_elem_in`; `into_slice` for a
  `T` that needs no drop; `into_boxed_slice` for one that does).
- `FrameBox<'a, T: ?Sized>` (8 B, 16 B for `[T]` and `dyn`): `Box` whose drop runs the destructor
  and frees nothing.
- `FrameString`/`FrameSink` (`sink(&arena)` is its `fmt::Write` and blaze-text `Put`), with
  `frame_format!(arena, ..)` and blaze-text's one-call `text_in_arena`, `frame_text_in` and
  `text_exact_in_arena`.
- `FrameDeque`.
- `blaze_hash::FrameMap`/`FrameSet` (one table core with `RawTable`, `with_capacity_in`, and
  `entry(&arena, k)`).
- `FrameSortedMap`/`FrameSortedSet` (one sorted `FrameVec`, sharing `SortedMap`'s search).
- `FrameTexts`/`FrameLists` (the twins of `Texts`/`Lists`).

A container that is its arena's newest block grows in place (`ExtendTop`, answered by `Inline`,
blaze-mem's `Frame` and `ArenaLocal`, and `TestArena`).

Where the arena comes from:
- `blaze_mem::Frame::arena`, `SharedBump::arena` and `ArenaLocal::as_arena`;
- bstd's `Mem::arena(name, limit)?.as_arena()`;
- `blaze_own::testing::arena()`, a `'static` test arena that never frees;
- `testing::with_arena(|arena| ..)` and the resettable `TestArena` (bstd's `test::with_arena`), for
  each case of a simulation test.

No route leads from an `Alloc` back to an `Arena`: the bridge `Alloc::arena()`/`expect_arena()`
is deleted (owner, 17:04; [unmanaged-conversion.md](unmanaged-conversion.md)). Code that needs an
arena takes one; `arena.alloc()` downgrades it for a general callee.

The first ports are `blaze-tokens`' builder, `blaze-expand`'s token record and `blaze-cond` (every
column a `FrameVec`; its cfg readers allocate nothing). The lane contract is `UNMANAGED-RULES-v3`
(a scratchpad file), and the rest of the tree is [Converting the tree](#converting-the-tree).

- **Invariant generativity (`brand.rs`):** `Brand<'id>` (`PhantomData<fn(&'id ()) -> &'id ()>`,
  0 bytes, invariant in `'id`) is created only inside `with_brand(|brand| ...)`. Two `with_brand`
  scopes can never unify `'id1` and `'id2`.
- **Single generic index parameter (`I: LenIdx = u32`):** a sealed trait `LenIdx` implemented for
  `u16`, `u32`, and `usize` keeps one implementation for all three widths (rule
  `one-concept-one-home`, zero duplication):

| type / alias | `I` | size (64-bit) | `Option<Self>` | max elements / span | use case |
|---|---|---|---|---|---|
| `Ref32<'id, T>` | — | **4 B** (align 4) | **4 B** (`NonZeroU32`) | 32 GiB (`off << 3`) | single ARM64 `add` deref into `ArenaBase` |
| `ArenaVec<'id, T>` | `u16` (default) | **8 B** (align 4) | 12 B | `65,535` (32 GiB slab) | fits in **1 register**, 4× smaller than `AVec` |
| `ArenaVec<'id, T, u32>` | `u32` | **12 B** (align 4) | 16 B | `4,294,967,295` | large compressed vectors inside `ArenaBase` |
| `SmallFrameVec<'id, T>` / `SmallUnmanagedVec<'id, T>` | `u16` | **12 B** (align 4) | **12 B** (`NonNull`) | `65,535` | packs `(tag: u32, SmallFrameVec)` into **16 B total** (AST/HIR/CFG nodes) |
| `FrameVec<'id, T>` / `UnmanagedVec<'id, T>` | `u32` (default) | **16 B** (align 8) | **16 B** (`NonNull`) | `4,294,967,295` | default everywhere; 2 ARM64 regs (`x0, x1`), 4/cache line |
| `LargeFrameVec<'id, T>` / `LargeUnmanagedVec<'id, T>` | `usize` | **24 B** (align 8) | **24 B** (`NonNull`) | `isize::MAX / size_of::<T>()` | rare > 4 GiB raw byte buffers |

`Small*` uses a 4-byte-aligned non-null pointer wrapper (`#[repr(C, packed(4))]` over `NonNull<T>`)
so its size is 12 bytes without tail padding, while `u32` and `usize` store plain `NonNull<T>` at
natural 8-byte alignment. Overflow past `I::MAX` always returns `Err(AllocFailure::CapacityOverflow)`
(or panics in infallible methods) — never silent truncation (rule `no-fallback`). Zero-sized types
never allocate and report capacity `I::MAX`.

Three container tiers share the `Brand<'id>` foundation:

- **`ArenaBase<'id, A>` + `Ref32<'id, T>` + `ArenaVec<'id, T, I = u16>`** (compressed-pointer slab):
  a 64-byte-aligned contiguous bump slab reserving slot 0 (first 8 bytes) so every allocation has a
  `NonZeroU32` 8-byte slot offset (`base + (off << 3)`, one ARM64 `add x0, base, w_off, uxtw #3`,
  32 GiB span). `Ref32` is 4 bytes (`Option<Ref32>` = 4 bytes) with shared `get(&self)` and
  exclusive `get_mut(&mut self)`. `ArenaVec` is 8 bytes (one 64-bit register) and implements
  `DropWith<&ArenaBase<'id, A>>` to run element destructors in place. `ArenaBase` has no
  same-brand `reset`, guaranteeing no `Ref32` or `ArenaVec` can dangle or alias across resets.
- **`FrameVec<'id, T, I = u32>`** (bump/frame arena): allocates through `&BrandedBump<'id, A>`
  (constructible only from `A: BumpAlloc` — `&Frame`, `&Inline<N>`, `Bump<'a>`, `ArenaLocal`).
  Growth allocates a fresh slice and copies elements without calling `dealloc` on the old bump
  slice. `Drop` runs `ptr::drop_in_place` on `0..len` (compiled away for non-`Drop` types) with
  **zero `dealloc` calls**, because the arena reclaims all backing memory in O(1) on reset. Not
  linear.
- **`#[blaze::linear] UnmanagedVec<'id, T, I = u32>`** (general heap): allocates, grows, shrinks,
  and frees through `&BrandedAlloc<'id, A>`. Implements `DropWith<&BrandedAlloc<'id, A>>` by
  delegating to `#[blaze::consumes] fn free(self, alloc: &BrandedAlloc<'id, A>)`. Has no `Drop`
  impl: dropping without `free` or `DropWith` resolution is a compile error under blaze's linear
  checker.

## 5. Generalization beyond `Alloc`

`Brand<'id>` + `DropWith<C>` applies to any resource whose handles should remain compact,
POD-sized values tied to a scoped owner:

```rust
#[blaze::linear]
pub struct GpuBuffer<'dev> { handle: u64, size: u32, _brand: Brand<'dev> } // 16 B
impl<'dev> DropWith<&GpuDevice<'dev>> for GpuBuffer<'dev> { .. }

#[blaze::linear]
pub struct SlabBox<T, 's> { slot: u32, _brand: Brand<'s>, _owns: PhantomData<T> } // 4 B
impl<'s, T> DropWith<&uniq Slab<'s>> for SlabBox<T, 's> { .. }

#[blaze::linear]
pub struct Fd<'io> { raw: i32, _brand: Brand<'io> } // 4 B
impl<'io> DropWith<&Io<'io>> for Fd<'io> { .. }
```

In every case:
- Handles carry **zero** back-pointers to the device, slab, or IO driver.
- Invariant brands statically prevent freeing a `GpuBuffer<'dev1>` on `GpuDevice<'dev2>`, returning
  a `SlabBox<T, 's1>` to `Slab<'s2>`, or closing an `Fd<'io1>` on `Io<'io2>`.
- Unique-binding resolution tears handles down cleanly across `?`, early returns, and unwinds.

## 6. `#[blaze::capability]` firewall for `#![blaze::sans_io]`

`bstd::own::Capability` and the reflection-derived `NoCapability` walk ([ownership.md](ownership.md))
already check whether a type transitively owns or borrows a capability. `#[blaze::capability]`
promotes that check into a compiler-enforced boundary for sans-IO data:

1. **Two-tier split — executing capabilities vs inert handles:**
   - **`#[blaze::capability]`** (executing/ambient authority): `Alloc`, `SharedAlloc`, `Bump`,
     `BrandedAlloc`, `BrandedBump`, `Io`, `Cx`, `Fs`, `Net`, `Clock`, `Rng`, `Env`, `GpuDevice`,
     and `Mutex` / `RankedLock` carry `#[blaze::capability]` (and implement `bstd::own::Capability`).
     They cannot be stored in `#![blaze::sans_io]` ADTs.
   - **`#[blaze::handle]`** (inert generational request-builder tokens,
     [sans-io-machines.md](sans-io-machines.md)): `Handle<'io, K>`, `File<'io, Mode>`,
     `Dir<'io, Mode>`, `Conn<'io>`, `Child<'io>`, `Lock<'io>`, etc. carry `#[blaze::handle]`. They
     hold only an 8-byte `(slot, NonZeroU32 gen)` plus phantom brand/typestate and can only build
     inert `Request` values with zero executing authority. They **are** allowed inside
     `#![blaze::sans_io]` state structs, while `#[blaze::handle]` definitions themselves are
     checked to store zero `#[blaze::capability]` fields.
2. **Non-storable in `#![blaze::sans_io]`:** any `struct` or `enum` defined inside a
   `#![blaze::sans_io]` crate/module (or marked `#[blaze::sans_io]`), as well as any
   `#[blaze::handle]` definition, is checked by the front end's ownership walk to satisfy
   `NoCapability`: no field may transitively own or borrow a `#[blaze::capability]` type.
   Violations are compile errors naming the exact field path (e.g.,
   `ParserState.scratch: BrandedAlloc<'id, Frame>`).
3. **Why this pairs with `FrameVec` / `UnmanagedVec`:** pure sans-IO state machines cannot smuggle
   an allocator, filesystem, clock, or lock inside their data structs. Instead, their structs store
   compact 12/16-byte `FrameVec<'id, T, I>` / `UnmanagedVec<'id, T, I>` fields (which contain only
   `NonNull<T>`, `len`, `cap`, and 0-byte `Brand<'id>` — **zero** capability fields) and accept
   `&BrandedBump<'id, A>` or `&BrandedAlloc<'id, A>` purely as method arguments during state
   transitions.

## Converting the tree

Counts are `rg -o` matches over `crates/**/*.rs` on `dedup-1127` (2026-11-27), and positions are
`ast-grep` node counts (`field_declaration`, `parameter`, a `function_item`'s `return_type`).
A method count is an upper bound: it counts every call of that name in the 2,144 files that name
an `Alloc` form, whatever the receiver. **MECHANICAL** is a rewrite by syntax alone (an
`ast-grep` rule or an edit tool) after which the compiler names what is left. **JUDGEMENT** needs
a decision about lifetime or ownership that the text does not carry.

The one question under every MECHANICAL row is where the allocator came from. Rewriting a
function's `alloc: Alloc<'a>` to `arena: Arena<'a>` (first) is syntax; each caller that hands a
heap then fails to compile, and that caller is a JUDGEMENT row below (the roots). So the order is
roots first, then the mechanical sweep outward from them, one crate batch at a time.

### Types (14,169 mentions of the four core forms; 103 crates)

| form | count | unmanaged form | kind |
|---|---:|---|---|
| `AVec<'a, T>` | 7,482 | `FrameVec<'a, T>` | MECHANICAL (by position, below) |
| `Vec<T, Alloc<'a>>` | 3,377 | `FrameVec<'a, T>` | MECHANICAL (by position) |
| `AString<'a>` | 3,084 | `FrameString<'a>` | MECHANICAL (by position) |
| `String<Alloc<'a>>` | 254 | `FrameString<'a>` | MECHANICAL (by position) |
| `ADeque` / `VecDeque<T, Alloc>` | 7 + 23 | `FrameDeque<'a, T>` | MECHANICAL |
| `HashMap`/`HashSet`/`RawTable<.., Alloc>` | 246 | `FrameMap` / `FrameSet` | MECHANICAL, except `.entry(` (below) |
| `ABox<'a, T>` / `Box<T, Alloc>` | 26 + 55 | `FrameBox<'a, T>` (drops; unsizes to `dyn`, 25 of them) | MECHANICAL |
| `ABTreeMap` / `ABTreeSet` | 157 | `FrameSortedMap`/`FrameSortedSet` up to about 512 entries or when built in key order; a larger map with random inserts between reads stays `BTreeMap<K, V, Alloc>` (no arena B-tree) | JUDGEMENT |
| `ASortedMap` / `ASortedSet` | 16 | `FrameSortedMap` / `FrameSortedSet` | MECHANICAL |
| `AArc` / `ARc` / `AThin*` | 99 + 27 | none (shared ownership has no arena form): `&'a T` from `arena.put`, or a `FrameBox` with one owner; `ptr_eq` (3) is `core::ptr::eq` | JUDGEMENT for `make_mut` (15) and `into_inner` (1) |
| `ATexts` / `ALists` | 4 | `FrameTexts` / `FrameLists` | MECHANICAL |
| `ASoa` / `APaths` | 9 | none: a `FrameVec` per column / `FrameTexts` of path bytes | JUDGEMENT |

By position (all forms; ast-grep):

| position | count | becomes | kind |
|---|---:|---|---|
| struct or enum field of a collection type | 4,512 | the `Frame*` type, the stored allocator deleted, every growing method taking the arena first (UNMANAGED-RULES §3) | JUDGEMENT |
| field that is `Alloc<'a>` itself | 474 | deleted | JUDGEMENT (same decision as the line above) |
| parameter of a collection type (mostly `&mut AVec<'a, T>` out-lists) | 2,290 | `&mut FrameVec<'a, T>`, the function's `alloc` becoming `arena` | MECHANICAL |
| parameter `alloc: Alloc<'a>` | 4,403 | `arena: Arena<'a>`, moved first | MECHANICAL when every caller hands a bump |
| return type naming a collection | 1,956 | the `Frame*` type in the arena handed in | MECHANICAL |
| the rest (locals, turbofish, generics, aliases) | about 5,400 | the `Frame*` type | MECHANICAL |

### Constructors and their allocator

| shape | count | unmanaged form | kind |
|---|---:|---|---|
| `AVec::new_in(a)` / `Vec::new_in(a)` | 2,160 / 9,434 | `FrameVec::new()` (const, no arena) | MECHANICAL |
| `AVec::with_capacity_in(n, a)` / `Vec::with_capacity_in(n, a)` | 673 / 3,965 | `FrameVec::with_capacity_in(&arena, n)` (arena first) | MECHANICAL |
| `vec_in![a; ..]` | 99 | `FrameVec::from_iter_in(&arena, [..])` | MECHANICAL |
| `collect_in(a)` / `AVec::from_iter_in` and kin | 180 / 136 | `FrameVec::from_iter_in(&arena, it)` | MECHANICAL |
| `String::new_in(a)` | 720 | `FrameString::new()` | MECHANICAL |
| `String::from_str_in(s, a)` | 1,317 | `FrameString::from_str_in(&arena, s)`, or `arena.put_str(s)` when it never grows | MECHANICAL |
| `String::with_capacity_in(n, a)` | 59 | `FrameString::with_capacity_in(&arena, n)` | MECHANICAL |
| `format_in!(a, ..)` / `format_into!` | 1,202 / 121 | `frame_format!(arena, ..)` / `format_into!(&mut s.sink(&arena), ..)` | MECHANICAL |
| `Box::new_in(v, a)` | 272 | `FrameBox::new_in(&arena, v)`; `arena.put(v)` under `Box::into_bump_ref` | MECHANICAL |
| `VecDeque::new_in` / `with_capacity_in` | 82 | `FrameDeque::new()` / `with_capacity_in` | MECHANICAL |
| map `new_in` / `with_capacity_in` / `with_hasher_in` | 322 | `FrameMap::new()` / `with_capacity_in(&arena, n)` / `with_hasher` | MECHANICAL |
| `BTreeMap`/`BTreeSet::new_in` | 290 | `FrameSortedMap::new()` under the type row's threshold | JUDGEMENT |
| `SortedMap`/`SortedSet::new_in` | 28 | `FrameSortedMap::new()` / `FrameSortedSet::new()` | MECHANICAL |

The allocator argument of those constructors (first-argument tally, all shapes):

| argument | count | kind |
|---|---:|---|
| `alloc`, `*alloc`, `alloc.clone()`, `a`, `s`, `g`, `out_alloc`, `fn_alloc`, `opts.alloc` (a parameter) | about 13,300 | MECHANICAL (becomes `&arena`, or nothing for `new()`) |
| `frame`, `scratch`, `bump`, `cx.frame()`, `root` (already a bump) | about 1,130 | MECHANICAL |
| `self.alloc`, `self.alloc.clone()`, `o.alloc`, `cx.alloc` (a stored allocator) | 2,123 | JUDGEMENT (the field rows) |
| `Global`, `Alloc::global()` | 978 | JUDGEMENT: ambient (rule 75); a named arena from the caller, or a heap that stays an `UnmanagedVec` |
| `heap.alloc()`, `heap`, `heap()` (production roots) | about 330 | JUDGEMENT: the root picks an arena and its lifetime (`mem.arena(name, limit)`), or keeps a heap and `UnmanagedVec` with `free` |
| `testing::heap().alloc()`, `a()`, `TestHeap`, `alloc()` (tests) | about 740 | MECHANICAL: `blaze_own::testing::arena()` |
| the same inside a `blaze_sim::check` body (364 files, 828 `testing::heap()`) | 828 | MECHANICAL: `testing::with_arena(\|arena\| ..)` per case, which frees on return (the `'static` test arena never frees and thousands of cases add up) |

All 915 `heap.alloc()` and 3,267 `testing::heap()` sites, as roots, decide how far the sweep from
them reaches.

### Method calls (upper bounds)

| call | count | unmanaged form | kind |
|---|---:|---|---|
| `.push(x)` / `.try_push(x)` | 29,419 / 819 | `.push(&arena, x)` / `.try_push(&arena, x)` (refusal `Refused<T>`, `.why` the failure) | MECHANICAL |
| `.extend(it)` / `.extend_from_slice(s)` | 1,893 / 5,802 | `.extend(&arena, it)` / `.extend_from_slice(&arena, s)` | MECHANICAL |
| `.insert(i, x)` (vec, map, set) | 3,084 | `.insert(&arena, ..)` | MECHANICAL |
| `.reserve(n)` / `.try_reserve(n)` / `.try_reserve_exact(n)` | 241 / 395 | `(&arena, n)` | MECHANICAL |
| `.resize(n, v)` / `.append(&mut o)` / `.split_off(i)` | 772 / 117 / 42 | the arena first | MECHANICAL |
| `.push_str(s)` | 2,665 | `.push_str(&arena, s)` | MECHANICAL |
| `.push_back` / `.push_front` | 269 | the arena first (`FrameDeque`) | MECHANICAL |
| `write!(s, ..)` / `writeln!` into a string | 6,346 / 1,074 | `write!(s.sink(&arena), ..)` | MECHANICAL (most of these count write into `Out`, not a string) |
| `.clone()` of a collection | 3,430 | `.clone_in(&arena)` | MECHANICAL for a binding; a `#[derive(Clone)]` on a struct holding one is a field-row JUDGEMENT |
| `.clone_in(a)` / `.to_vec_in(a)` | 311 / 24 | `.clone_in(&arena)` / `FrameVec::from_iter_in(&arena, s.iter().cloned())` | MECHANICAL |
| `.into_boxed_slice()` / `.leak()` | 91 / 17 | `.into_boxed_slice()` (a `FrameBox<[T]>`, drops) / `.into_slice()` for a `T` that needs no drop | MECHANICAL (a `leak` of a `T` that needs drop is refused at compile time: JUDGEMENT) |
| `.entry(k)` on a map | 502 | `.entry(&arena, k)`, std's entry API | MECHANICAL |
| `.allocator()` | 289 | none: the arena is passed, not asked for | JUDGEMENT |
| `.shrink_to_fit()` / `.shrink_to(n)` | 38 | none: an arena gives nothing back; delete, or copy into an exact table | JUDGEMENT |
| `.pop`, `.truncate`, `.clear`, `.retain`, `.drain`, `.dedup`, `.sort*`, `.iter`, `.as_slice` and every other read | unchanged | same name, no arena | MECHANICAL (no edit) |

### Totals

Of the 14,169 type mentions, about 9,650 (68%) are MECHANICAL by position and about 4,500 (32%)
are JUDGEMENT, nearly all of those struct fields. Every constructor and growing call inside a
MECHANICAL position is MECHANICAL too. The JUDGEMENT work is concentrated:

- about 5,000 fields, in the structs that hold them;
- about 4,300 allocator roots: 978 `Global`, about 330 production heaps, 2,123 stored
  `self.alloc` uses, 828 simulation-test sites;
- about 600 calls with no mechanical arena form (upper bound): the B-tree constructors past
  the threshold, `.allocator()`, `shrink`, and `leak` of data that needs drop, plus 126
  `Arc`/`Rc`/`Thin*` types. Since the first count, `Box::new_in`, `.entry`, `into_boxed_slice`,
  the sorted maps, `format_in!` and the simulation-test roots have arena forms (`FrameBox`,
  `FrameMap::entry`, `FrameSortedMap`, `frame_format!`, `testing::with_arena`).

A port is MECHANICAL inside a crate once its roots and structs are decided. `blaze-cond` (above)
took one decision per struct (`Bdd`, `SpaceBuilder`, `Cover`: no stored allocator, every
operation takes the arena) and one per root (a `Frame` per simulated case, `Mem::arena` per
measured file); the rest was syntax.

## Implementation status

- **Built (`crates/blaze-own` — arena family):**
  - `Arena<'a>` and `FrameVec`'s Vec surface with the arena first;
  - `FrameBox`, `FrameString`/`FrameSink`, `frame_format!`, `FrameDeque`,
    `FrameSortedMap`/`FrameSortedSet` and `FrameTexts`/`FrameLists`;
  - in-place growth of the arena's newest block (`ExtendTop`);
  - `testing::arena`, `testing::with_arena` and `TestArena`;
  - `blaze_hash::FrameMap`/`FrameSet` with `entry` and `with_capacity_in`;
  - blaze-text's one-call arena text forms;
  - bstd's `arena` module and `test::with_arena`;
  - ports of `blaze-tokens`, `blaze-expand`'s token record and `blaze-cond`;
  - `FrameVec<u8>::sink(&arena)`, a `FrameBytes` with its `blaze_format::cursor::Put` impl;
  - `ToValue` for `FrameVec`, `FrameString`, `FrameBox`, `FrameSortedMap` and `FrameSortedSet`.

  `Alloc::arena`/`expect_arena` are deleted (owner, 17:04).
- **Not built:** an arena B-tree (decided against: see the type row), arena forms of `Soa` and
  `Paths`, and `ToValue` for `FrameMap` / `FrameSet` (their hash order would reach the value).
- **Built (`crates/blaze-own` — branded & unmanaged tier):**
  - `Brand<'id>`, `with_brand`, `#[blaze::capability] BrandedAlloc<'id, A>`,
    `#[blaze::capability] BrandedBump<'id, A>`, and `#[blaze::capability] ArenaBase<'id, A>`.
    (`Alloc` and `SharedAlloc` are intentionally **not** marked `#[blaze::capability]` yet
    because 342 legacy `#![blaze::sans_io]` files still store `AVec` until migrated to
    `FrameVec` / `UnmanagedVec`; marking them happens once that migration finishes.)
  - `DropWith<C>` (marked `#[blaze::drop_with]`, with impls for `Option<T>`, `Result<T, E>`,
    `(T, U)`), sealed `LenIdx` (`u16`, `u32`, `usize`).
  - `FrameVec<'id, T, I = u32>`, `#[blaze::linear] UnmanagedVec<'id, T, I = u32>` (including
    `try_clone_in`/`clone_in`, `try_from_slice_in`/`from_slice_in`, `try_resize`/`resize`,
    `try_extend_from_iter`/`extend_from_iter`, `Ord`/`PartialOrd`, and panic-safe reverse-order
    `free_elements_with` for nested `DropWith` elements), plus `Small*` / `Large*` aliases.
  - `FrameString<'id, I = u32>` and `#[blaze::linear] UnmanagedString<'id, I = u32>` (`16 B`
    default, `12 B` `SmallFrameString`/`SmallUnmanagedString`, `24 B` `Large*`, zero stored
    allocator, `DropWith<&BrandedAlloc<'id, A>>`).
  - Compressed-pointer tier (`ArenaBase<'id, A>`, 4-byte `Ref32<'id, T>`, 8-byte
    `ArenaVec<'id, T, I = u16>`).
- **Built (front end & MIR):**
  - The `#[blaze::capability]` check on `#![blaze::sans_io]` ADTs and `#[blaze::handle]` types,
    including generic capability-parameter checks (`crates/blaze-typeck/src/rules/capability.rs`,
    lint `blaze::capability_in_sans_io`).
  - Linearity check (D233, `linear.md` "Status") + unique-binding lexical scope resolver for
    `DropWith<C>` (`crates/blaze-typeck/src/rules/drop_with.rs`) and `DropWith<C>` drop
    elaboration (`crates/blaze-build`).
- **Planned (front end):** comptime reflection `DropWith` derivation over `fields_of` /
  `variants_of`, migrating legacy `#![blaze::sans_io]` `AVec` fields so `Alloc` / `SharedAlloc`
  can be marked `#[blaze::capability]`, and the optional `let v = .. with(cx);` disambiguator.
