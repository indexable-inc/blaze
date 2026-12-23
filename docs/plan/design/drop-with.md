---
status: plan
summary: "Contextual teardown with DropWith<C>, unique providers, composite destruction and the sans-IO capability boundary."
date: 2026-11-27
---
# Contextual teardown

In `blaze-2027` this becomes one part of [how a value ends](end-of-a-value.md).

[`blaze_own::DropWith`](../../../crates/blaze-own/src/brand.rs) consumes a value with
an external context. For [canonical vectors](using-alloc-unification.md), growth and
destruction must use the allocator that owns the block. The rules below specify automatic
elaboration. Where the linear checker requires explicit consumption, call `drop_with`
before leaving the scope.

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

For `cap::Vec<T>`, `DropWith<Alloc<'_>>` calls `free()` with the supplied allocator.
`DropWith<Bump<'_>>` and `DropWith<Arena<'_>>` call `drop_in_bump()` and skip individual
frees. Only these two paths guarantee zero instructions when `!needs_drop::<T>()`.
For `cap::BrandedVec<'id, T>` the context is `&BrandedAlloc<'id, A>`.
Nested owners may require their own contextual destruction.
Ordinary element drop glue alone cannot discharge that obligation.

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
storing `cx` in `v`. If neither a
unique branded binding nor an explicit `with(cx)` clause is present, the linear checker refuses the
drop outright.

## 4. Generalization beyond `Alloc`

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

## 5. `#[blaze::capability]` firewall for `#![blaze::sans_io]`

`bstd::own::Capability` and the reflection-derived `NoCapability` walk ([ownership.md](ownership.md))
already check whether a type transitively owns or borrows a capability. `#[blaze::capability]`
promotes that check into a compiler-enforced boundary for sans-IO data:

1. **Two-tier split — executing capabilities vs inert handles:**
   - **`#[blaze::capability]`** (executing/ambient authority): `Alloc`, `SharedAlloc`, `Bump`,
     `BrandedAlloc`, `BrandedBump`, `Io`, `Cx`, `Fs`, `Net`, `Clock`, `Rng`, `Env`, `GpuDevice`,
     and `Mutex` / `RankedLock` should carry `#[blaze::capability]` and implement
     `bstd::own::Capability` so that sans-IO ADTs cannot store them. `Alloc` and `SharedAlloc`
     do not yet carry `#[blaze::capability]`. Enforcement for both is pending migration.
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
3. **Containers.** A `cap::Vec<T>` header carries no allocator. The element type must
   also satisfy the capability boundary. Pass allocation authority only to transitions
   that need it.

## Converting the tree

Follow the [vector migration procedure](unmanaged-conversion.md). The former split by
allocator kind is retired.
