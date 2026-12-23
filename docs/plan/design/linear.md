---
status: plan
summary: "#[blaze::linear]: a type whose values may not be dropped implicitly, checked with the borrow check; built (2026-11-27/28, uncompiled): rules 1-3, 5 (an awaited result made at the resumption), 8 (closure bodies and nested async blocks as their own flows) and 9 (`Copy` refused at the impl's head), rule 4's interim library-callee list (per method and argument), proved-`None` places behind a reference written without an overwrite, a dump of the marked and holding types, on the new layer's flow (front2 borrow_linear.rs over `crates/blaze-borrow/src/lower/linear.rs`); not built: rule 4's generic admission, rule 6's abandonment, rule 7's impl exemption, async closures (refused by kind). Generic code is to admit one only through a `#[blaze::linear]` type parameter, `Option` and `Result` do, and an error exit abandons a value through its type's `Drop`."
date: 2026-11-02
phase: partial
built: [crates/blaze-surface/src/tool_attrs.rs, crates/blaze-typeck/src/borrow_air, crates/blaze-ladder/src/front2/borrow_linear.rs, library/core/src/option.rs, library/core/src/result.rs]
---
# Lane linear: `#[blaze::linear]`

The native compiler has this, with `#[blaze::drop_with]` for an end that needs something handed in:
[forms and tests](../../../compiler/src/rust/extensions.md). The text below was written for the older compiler.

This serves the first half of [the goal](../../philosophy.md#the-goal), fewer tokens until correct: a
forgotten commit or close is a compile error that names the value and the path, not a bug to find by
running. The cost is that every path must finish the value, and generic code must opt in to hold one.

## What it is

```rust
#![feature(register_tool)]
#![register_tool(blaze)]

#[blaze::linear]
pub struct Txn { id: u32 }

impl Txn {
    #[blaze::consumes]
    pub fn commit(self) { /* .. */ }
}

#[blaze::consumes]
pub fn consume<#[blaze::linear] T>(_: T) {}
```

A value of a `#[blaze::linear]` struct or enum may not be dropped implicitly. Every path out of
the code that holds one must consume it, in one of three ways:

- move it into a function that takes it by value (which must consume it in turn);
- destructure it (`let Txn { id } = t;`);
- give it to a function marked `#[blaze::consumes]`. Its by-value parameters are not linear in
  its body, so the function may drop them. `consume` above is the explicit drop.

A drop the program may run on a path that does not unwind is an error. Its message names the
value (`t`, `p.b`, `(x as Some).0`), its type, and the path:

- the end of its scope;
- an overwrite (`t = ..`);
- an early exit: `return`, `?`, `break`, `continue` or `become`;
- a branch that does not move it.

The error is reported at that line, with a label at the declaration, and a note naming what
consumes the value: the `#[blaze::consumes]` functions of its type's inherent impls, read off
the impls (for an `OwedPuts`: "consumed by `OwedPuts::hand_on` or `OwedPuts::discard`"). A linear
value given to `mem::drop` or `mem::forget` is refused with its own message (it drops or leaks
the value on purpose); `let _ = x` moves nothing, so `x` is the error where its scope ends.

Two things make this usable with fallible code. `Option` and `Result` hold a linear value and
hand it on (rule 4), and an exit that returns a failure abandons a live value through its
type's `Drop`, as a panic does (rule 6):

```rust
#[blaze::linear]
struct File { .. }
impl Drop for File { fn drop(&mut self) { /* what abandoning one does */ } }

fn save() -> Result<(), Error> {
    let file = open()?; // a `Result<File, Error>` through `?`
    file.write()?;      // leaves with `file` live: its `Drop` runs
    file.close()?;      // consumed (`close` is `#[blaze::consumes]`)
    Ok(())
}
```

Under rustc the attributes are inert tool attributes (`register_tool(blaze)`). A program with no
mark gets no error and no change: the check writes no MIR, and every type it asks about holds no
linear value. The test `unmarked_code_gets_no_error` pins this. Rules 4 and 6 keep it: the
marks in library/core are inert attributes on impls that are only split in place, a callee's
parameters are looked at only for a type argument that reaches a linear value, and the error
exits of a body are looked for only once one of its locals holds one.

## Today

- **Built:** attribute registration (`crates/blaze-surface/src/tool_attrs.rs`), core `Option` and
  `Result` marks (`library/core/src/option.rs`, `library/core/src/result.rs`), the flow-level
  linear checker (`crates/blaze-typeck/src/borrow_air` and
  `crates/blaze-ladder/src/front2/borrow_linear.rs` covering rules 1–3, 5, 8, 9, and rule 4's
  interim library-callee list).
- **Not built:** rule 4's generic `#[blaze::linear] T` admission, rule 6's fallible-exit
  abandonment through `Drop`, rule 7's impl exemption, and async closures.

## Where it lives

`crates/blaze-surface/src/tool_attrs.rs` knows the names (`linear`, `consumes`, `holds`),
`library/core/src/option.rs` and `library/core/src/result.rs` carry the marks of rule 4, and
the initial flow check lives in `crates/blaze-typeck/src/borrow_air` and
`crates/blaze-ladder/src/front2/borrow_linear.rs`. The check belongs with the borrow check
(rule 26, semantics in the front end): it runs on each checked body (the owner's, closures,
coroutines and inline consts), a linear error refuses the item exactly as a borrow error does,
and its reads are in the body's read list.

## The rules

1. **Which types are linear.** These types are linear in themselves:
   - an ADT marked `#[blaze::linear]`;
   - a type parameter or a trait (its `Self`) marked so;
   - an associated type marked so;
   - a projection of an associated type marked so, or of any associated type of a type
     parameter marked so (`<T as Try>::Output` of a `#[blaze::linear] T`: see the binding
     rule 4 admits);
   - a `dyn` of a marked trait.

   A type *holds* a linear value when a part of it does. The parts are:
   - fields (substituted);
   - variants;
   - tuple and array elements, where an array has a length other than 0;
   - slices;
   - `Box` contents;
   - captures of a closure, a coroutine-closure or a coroutine;
   - the hidden type of an opaque type;
   - the inner type of an unsafe binder.

   References, raw pointers, `ManuallyDrop`, `PhantomData` and unions hold none. So an
   `Option<Txn>` or a `Result<Txn, E>` is linear by its variant, with no mark of its own: it
   is consumed by a `match` (or `if let`, `let .. else`) that moves the payload out, and on the
   arm of the other variant it holds nothing (the analysis knows which variant an arm is in).
2. **Drops.** The check reads built MIR, where every place that may be dropped has a `Drop`.
   - A path whose type is linear itself is consumed when one of its children is moved out on
     every path to the drop (it was destructured, in part or in full). Otherwise it is an error if
     it may be initialised there.
   - A part that no move path reaches is dropped with its parent, so it is an error if it holds a
     linear value.
   - A place that is not tracked (behind a reference, or a field of a type with a `Drop` impl) is
     an error if its type holds one. `*r = new` through `&mut Txn` is this case: rustc drops the
     old value.
3. **Unwinding is allowed.** Cleanup drops are not checked. Every call may unwind, so a rule over
   unwind edges would leave no call legal (Niko's post below reaches the same conclusion). A
   panic runs the type's `Drop` impl, if it has one, as its abandonment path (a rollback), or else
   its fields' glue. With `panic=abort` nothing runs. The error text says this.
4. **Generic code.** A type argument that holds a linear value, or a function, closure or `dyn`
   that gives one back, is refused for a type parameter not marked `#[blaze::linear]`. What a
   callable takes does not count: generic code can call it only with a value it holds, and it
   holds a linear one only through a parameter that admits it. The check covers every function a
   body names (each `FnDef` operand), with these resolutions:
   - A trait method is checked as the impl method it resolves to (`lookup_impl_method`).
   - A call of a closure, function item, function pointer or type parameter through `Fn*` /
     `AsyncFn*` goes into a body that is checked on its own. (For a parameter `F`, that is
     whatever `F` is given. std's own `Fn*` impls for `&F`, `&mut F` and `Box<F>` only hand
     the arguments on.)
   - A constructor of a type with no `Drop` impl only builds the value.
   - Builtin derive methods drop nothing.

   A marked parameter is checked once, in the generic body, where it is linear. Admission is
   therefore per impl or per function, never per call: a method admits a linear argument for an
   impl's parameter when the impl marks it, and every method of that impl is then checked to
   consume each value of it.

   An impl that binds an associated type to a linear type is refused when the trait's associated
   type is not marked. One binding is admitted without the mark: to the impl's own marked
   parameter, when the impl's self type holds a value of it (`type Output = T` of
   `impl<#[blaze::linear] T> Try for Option<T>`). The self type is then linear wherever the
   binding is, so code generic over the trait is given it only for a marked parameter of its
   own, where the projection is linear (rule 1). Marking `Try::Output` instead would make every
   value of that type linear in all of core's code generic over `Try`.

   **`Option` and `Result`.** library/core marks the parameters of the impls whose methods hand
   the payload on or panic, by writing each type's inherent impl as several (`library/UPSTREAM`
   has the list; `library/DIGEST` covers it):
   - `Option<T>`, `T` marked: `is_some`, `is_none`, `as_ref`, `as_mut`, `expect`, `unwrap`,
     `map`, `ok_or`, `ok_or_else`, `and_then`.
   - `Result<T, E>`, both marked: `is_ok`, `is_err`, `as_ref`, `as_mut`, `map`, `map_err`,
     `and_then`, `or_else`, `unwrap_or_else`. `T` marked: `ok`, `expect`, `unwrap` (they drop or
     print the `Err`).
   - `Try` and `FromResidual` for both, `T` marked: what `?` calls. `from_residual` only
     converts the error, so no `T` exists in it.

   Every other item stays in an impl with no mark and is refused for a linear payload, with
   the item named: `unwrap_or`, `unwrap_or_default`, `or`, `and`, `xor`, `filter`, `zip`,
   `is_some_and`, `inspect`, `map_or`, `err`, `unwrap_err`, iteration, `Clone`, `PartialEq`
   and the rest drop a payload or have not been checked; `take`, `replace` and `insert` go
   through `mem::replace`, which is not marked. A closure given to `map` or `and_then` may
   take the linear payload but not give a linear value back (use `match`). An error type that
   is linear cannot go through `?` (`E` is not marked in `FromResidual`: `From::from` is not).
   The rule for moving a method into a marked impl: its body, checked with the parameter
   linear, reports nothing.
5. **Async.** A linear value live at an `.await` of a coroutine body (an `async fn` or `async`
   block) is refused. The future can be dropped at any `.await`, and no code of the body runs to
   consume it. The cancel edge (the future dropped there) is not the body's drop of a
   must-handle error: it is followed holding nothing, as an unwind is.

   Precisely: a linear value is refused at a suspension only when a local or temporary holds it
   ACROSS that suspension, made before the `.await` and ended after it. The awaited call's own
   result is made at the resumption: the poll's result is `Poll::Pending` on the edge that
   suspends, which holds nothing, so `let r = op().await; r` and `op().await` as an `async
   fn`'s tail hold nothing at the suspension (`crates/blaze-borrow/src/lower/linear.rs` `EdgeFact::Pending`,
   on the `Pending` edge of each `.await`'s poll switch, coroutine.rs `await_done`). After the
   resumption the result is tracked as any call's: `let _ = op().await;` drops it.

6. **An error exit abandons.** In a body that returns a `Result` or an `Option`, the exit
   that returns the failure abandons the live values that have an abandonment path: they are
   dropped there as a panic drops them, and that is no error. The exit is recognised on built
   MIR as the write of the failure to the return place:
   - `Err(..)` or `None` built into it: `return Err(e)`, `return None`, and either as the value
     the body ends with (`if bad { Err(e) } else { .. }`);
   - the value of `FromResidual::from_residual` called into it, which is what `?` returns.

   After that write a body only drops what is in scope and returns, so every way on from it
   is the error exit. The init analysis takes each abandoned local as moved out at the write.
   That keeps the check exact where exits share a drop (lowering shares one drop of a local
   among every `return` and `?` that leaves it): a `return Ok(..)` that gets to the same drop
   with the value live is still reported, and named.

   A value has an abandonment path when every linear value it holds is of a marked type with
   a `Drop` impl its author wrote for it: the type's own, or for a struct that of a field
   whose type the same crate defines. The second form is the guard a type keeps in a field
   (`Scope { live: Live, .. }` with `impl Drop for Live`) so that its finishing call can still
   take its other fields out, which a `Drop` impl on the type itself forbids (E0509). A marked
   type with neither has none (`Txn { id: u32 }`, a marked type parameter, a marked enum with
   no `Drop`), and a live value of it at a `?` is the error it was, now saying so: "give its
   linear type an abandonment `Drop` or finish it before the `?`". A local is abandoned whole
   or not at all: `(File, Txn)` is not.

   Everything else is as before. Falling off the end, `return Ok(..)`, `return Some(..)`,
   `break` and `continue` must have consumed the value. A body that returns any other type
   has no error exit, so nothing changes in it (`Poll<Result<..>>` and `ControlFlow` among
   them). A `?` inside a `try` block leaves the block, not the body, and abandons nothing.
   With contracts on the function (`ensures`), `?` writes the return place through the
   contract's check and is not recognised. Returning `None` counts as the failure even where
   a function means nothing bad by it.

   This is Niko's "`?` is the hard part" answered the way unwinding already is: the type
   author says once what abandonment does, and both a panic and an error return run it.

7. **A holder.** `#[blaze::holds]` on a struct or enum says a value of it holds a value of
   each of its type arguments although no field does: a counted handle, a container over a raw
   pointer (bstd's `Shared`, `LocalShared`, `Shares`). Two things follow:
   - its type arguments are parts of it (rule 1), so `Shared<Txn>` holds a linear value and a
     handle left in a scope is the error of rule 2;
   - in the bodies of the impls of it written in the crate that defines it (closures in them
     included), its type arguments are linear nowhere. Those bodies move the held values in and
     out by code the check cannot follow (`Arc::into_inner`, a pointer read), as a
     `#[blaze::consumes]` body ends a value; what they return is linear again in the caller.
     This is a trusted boundary, like `unsafe`: the author owes that every value put in comes
     back out by value (`release`, `whole`).

   **Admission conditional on a property** needs nothing more: admission is per impl (rule 4),
   so the impl that marks its parameter also bounds it,
   `impl<#[blaze::linear] T: Acyclic> Shared<T> { fn holding(value: T) -> Shared<T> .. }`, and
   a linear type without the property is refused by the bound, with the bound's own reason
   (for `Acyclic`, the field path: [ownership](ownership.md)). The impls with no mark
   (`new`, `Clone`) keep refusing a linear type, naming the parameter.

8. **Closures.** A closure body is its own flow, as it is for the borrow check (Rust's rules
   for moves are the spec: the Reference, "Closure types", "Capture modes", "Call traits and
   coercions"). Each part is decided in one body, with no whole-program analysis:
   - **Parameters.** A closure's parameters of a holding type are live on entry and must be
     consumed on every exit of its body, exactly as a fn's: moved into the return value
     (`|e| CliError::Store(e)`, `|why| Wrap { why }`), into a consuming call, matched by
     variant, or `?`-propagated. `|_| Other` drops the error at the closure's exit (a `_`
     pattern moves nothing, as `let _ =`), and `|e| { log(&e); Other }` drops it there: each is
     a finding at the closure. A body that diverges after reading the value by reference
     (`|e| panic!("{e}")`) never exits: the panic unwinds (rule 3). A path given where a closure
     is expected (`.map_err(CliError::Peer)`, a tuple-struct constructor or a fn item) is no
     closure: the owner moves the value into the call, and the fn's own body is checked.
   - **Captures by reference** (`&`/`&mut` uses only) change nothing: the closure holds a
     reference, which holds no linear value, and the body reaches the place through it.
   - **Captures by value into an `FnOnce` closure.** The owner's place is moved into the closure
     value where the closure expression is (the aggregate of its captures), so in the owner the
     closure value holds what its by-value captures hold (rule 1, "captures of a closure"): a
     closure type of the body holds them. Calling it moves it (consumed); giving it to a call
     moves it (consumed; the rule 4 hole: `Option::map` may never call it); dropping it
     uncalled, or storing it and letting its scope end, is the finding of rule 2. In the
     closure's flow the capture is an owned argument, live on entry, and must be consumed on
     every exit.
   - **Captures by value into an `Fn` or `FnMut` closure.** The body reaches the capture through
     `&self` / `&mut self` and cannot move it (E0507), so the closure value's drop is the only
     way it ends: a finding at the closure (`HeldByFnClosure`), whatever the owner does with the
     value.
   - **Returns.** A closure returning a holding type hands it to its caller: a call of a
     closure value (or of any `Fn*` callee) is a call, and its result holds what its type holds
     in the caller (rule 2).
   - `Result::unwrap_or_else` and `Result::map_or_else` hand the `Err` to argument 1: given a
     closure expression, whose body is checked, they hand the error on; given anything else
     (a path, a local), they are refused as discards (errors-must-be-handled.md).
   - **Async blocks** (2026-11-28 round 4, A1, uncompiled). An `async` block nested in the body
     is a closure in the owner (an aggregate of its captures, blaze-borrow’s lowering `closure_value`)
     and a coroutine of its own: it is lowered again as its own flow (blaze-borrow’s lowering
     coroutine.rs `lower_async_linear` given the block's `ExprId`) and checked like a closure,
     its captures live on entry (`Of::AsyncBlock`), rule 5 inside it; its future type
     (`PNode::Future` or `PNode::Coroutine` of this owner, by ordinal) holds what its by-value
     captures hold, so a future holding a linear capture dropped unrun is a finding. Still
     refused by kind (`InAsyncBlock`): a marked value named in an `async` closure, whose body
     the closure lowering does not lower as a coroutine yet.
   - **Inline const blocks** (2026-11-28 round 5, uncompiled). Each `const { .. }` naming a
     marked value is lowered again as its own flow (`crates/blaze-borrow/src/lower/const_block.rs`
     `lower_const_block_linear`; `Of::ConstBlock`, no arguments: it names none of the owner's
     locals) and checked like any body. Its value is a constant of the owner (an anonymous
     `const`), a new value at each evaluation, so a block whose type holds a marked value is
     `FromConst`, as a `const` item's read is. A `super let` in its own statements is
     `'static`, in no scope (super_let.rs, as a constant initializer's extended temporary).

9. **Copy.** A `#[blaze::linear]` or `#[blaze::must_handle]` type must not be `Copy`. A copy is a
   second value made where nothing moves (`return Err(E::A)` leaves the temporary it copied
   from), so "ended exactly once" has no meaning for it. The type is refused, not its copies
   tracked: tracking would make every read of the value a new obligation, which is no rule a
   reader can follow. Built (2026-11-28, uncompiled) at the definition: a positive `Copy` impl
   (written or derived) whose self type is a marked ADT is refused at the impl's head (front2
   heads.rs `impl_`, `Why::Program`), once. The body check's `CopyMarked` (the first
   expression or pattern of such a type in a checked body) stays as the backstop for an impl
   whose self type's head was not made before it. No marked type in blaze's tree is `Copy`
   today (blaze-cas `ImageError` lost its `Copy` on 2026-11-28).

## Design choice and prior art

Admission is opt-in per parameter (`<#[blaze::linear] T>`), the `?Drop` / `~Copyable` shape. Every
existing generic item keeps its meaning, which is what makes linearity an extension that changes
nothing for unmarked code. A `T: Linear` bound would be backwards: linear types are the larger
set, so the bound has to relax a default rather than add one.

- Niko Matsakis, "Must move types" (2023). Proposes `?Drop` as a relaxing bound, destructuring
  as a move, `Option<T: ?Drop>`-style conditional linearity, and `?` and panics as the hard parts:
  https://smallcultfollowing.com/babysteps/blog/2023/03/16/must-move-types/
  Our rules 1 to 3 follow it. Unwinding runs drops, as it proposes.
- Gankra, "The Pain Of Real Linear Types in Rust" (2017). Explains why every generic std API and
  every panic path is affected, which is why std generics stay refused here (below).
- Yosh Wuyts, "Linearity and Control" and "Linear Types One-Pager" (2023), and withoutboats,
  "Asynchronous clean-up" (2024). These separate *unforgettable* (`Leak`) from *undroppable*
  types. Ours are undroppable. The async refusal is boats' point that a future can be dropped
  mid-await.
- rust-lang/rfcs#776 "Add linear type facility". Its review argues for the `?Drop` direction over
  a `Linear` trait.
- Swift SE-0390 (noncopyable types, `~Copyable` as the relaxing generic constraint), SE-0366
  (`consume` operator) and SE-0427 (noncopyable generics). Swift relaxes copy, not drop, but the
  generic opt-in is the same shape as ours. `blaze::consume` plays the role of `consume x` +
  `discard`.
- Austral: linear types are checked per path through every branch and loop, and are consumed
  only by destructuring or a consuming call. That is our rule 2.
- Vale, "Higher RAII": a type may forbid implicit destruction, so the destructor is an explicit
  call that takes arguments. That is the `Pending::finish(db)` use below.
- Existing Rust crates:
  - `Manishearth/humpty_dumpty`: a rustc lint plugin for implicit-drop protection. It is the
    nearest thing in Rust and is unmaintained.
  - `matklad/drop_bomb` and `ray-kast/dispose`: runtime-checked versions, which panic in `Drop`.
  - `#[must_use]`: only warns, and only for an unused expression, not for a value dropped later.

### When one field needs another

[matklad](https://matklad.github.io/2020/09/20/why-not-rust.html) points out the cost of choosing
storage for every field. Choose by how long the dependency lives.

- **One call.** Pass the closure when reading a lazy field. An interner can store indices and
  borrow its string table during lookup. The owner stays movable and can mutate the table
  between lookups. [Call Site Dependency Injection](https://matklad.github.io/2020/12/28/csdi.html)
- **One allocation.** If two grants could free the buffer, bind the right one in a guard.
  Test early return after the first allocation.
- **Across moves.** Keep validated byte ranges into immutable text and borrow through the owner.
  For graphs use [typed indices](https://matklad.github.io/2018/06/04/newtype-index-pattern.html).
  [ArenaBase](../../../crates/blaze-own/src/arena_ptr.rs) brands handles per slab.
  [ECS](../../../crates/blaze-ecs/src/world.rs) checks generations because slots are reused.
  Test a handle after deletion and reinsertion.
- **Fixed address.** [Coroutines](coroutines.md) can retain a borrow across suspension.
  General [self-borrowing types](https://blog.yoshuawuyts.com/self-referential-types/) would
  need construction in final storage, no move, replacement or conflicting access while borrowed,
  and dependent-first cleanup on cancellation and partial initialization. Pinning the outer
  struct alone cannot prevent an inner vector from reallocating.

## Applied in blaze

Owed values, a value that must be handed over (the bug class of a store put dropped on an early
return, after which every build reading that session failed), are marked `#[blaze::linear]` in
blaze's crates, and will be checked by this check, not by a lint: a linear type is semantics,
enforced where the borrow check is, with no `#[expect]` to silence it.

## Status (2026-11-27, D233; written, not compiled)

Where: `crates/blaze-typeck/src/borrow_air` (the pass, over the owner's AIR flow lowered
with type hooks) and `crates/blaze-ladder/src/front2/borrow_linear.rs` (the facts from head
records, one `BorrowAdt` read per reached ADT with detail 18, findings filed as `linear` and
`must_handle` beside the borrow check's). Test: `crates/blaze-ladder/tests/front2_borrowck/front2_linear.rs`.

- **Gate.** A body whose expression and pattern types reach no marked ADT through owned
  positions (fields, variants, tuple and array elements, `Box`) is not lowered again: cost one
  type walk plus one `ensure_fact` per reached ADT. Past the gate, the ADTs reached only behind
  a reference or a pointer are made too where they can be (a `Copy` value copied out of `*r`
  into an owned temporary asks its type; one that cannot be made has no answer and refuses
  only when asked, as `LinearUngathered`; 2026-11-28).
- **Built.** A forward may-hold dataflow over place rows (own bits and a "rest" for unrowed
  parts): scope end, temporaries, overwrite (`Overwritten`), partial-move remains, `?` and every
  other early exit are drop points (rule 1); a move consumes (rule 2); `mem::forget`,
  `mem::drop`, `ManuallyDrop::new`, `Box::leak` and reads of a `const`/`static` are refused
  (rule 3); writes behind a reference to a holding place are refused; an `async fn`'s root block
  is lowered as the borrow check lowers it and checked like any body, a linear value live at a
  `Suspend` refused and the cancel edge followed holding nothing (rule 5; 2026-11-28); a switch
  edge narrows by its whole pattern (nested variants, or-patterns, tuples, `x @ P`; a failed
  unguarded arm rules its variant out at the element row of a tuple too, and inside a variant:
  a failed `V(.., p, ..)` whose other subpatterns are irrefutable proves, under `V`, that the
  field is not `p`, so a fall-through `_` after `Ok(A{..})` and `Ok(B(c))` holds only the
  other variants' parts (2026-11-28). A must-handle error reaching `_` is still a finding: a
  ruled-out variant clears that variant's rows, never the error itself); an or-pattern that
  binds switches once more, one edge an alternative, so a linear field moved out of each
  alternative leaves nothing (front2_linear `or_moves_two`, `or_moves_three`). What a `{ .. }`
  leaves in the scrutinee is found where the scrutinee's scope ends (a function body's `{`),
  not at the arm: bgit machine.rs `on_cancel`'s finding at its body's `{`, read as the
  or-pattern arm, is `State::ClosingFileOnCancel { .. } => CancelAction::Abandon` leaving its
  `Lock` (2026-11-28; naming the arm that left it is a follow-up); `#[blaze::consumes]`
  on the owner leaves its parameters untracked;
  `#[blaze::holds]` types hold every argument.
- **Not built, stricter.** Rule 6 abandonment: `?` with a live value is an error (bstd `Task`,
  `ReadWrite`, and every guarded type alike). Rule 7: a linear type's own non-consuming methods
  that move out of `self` are checked like any body. `async` closures naming a marked value
  are refused by kind (`InAsyncBlock`); nested `async` blocks are their own flows (rule 8). A
  bound past its limit refuses the body by name.
- **Proved-empty places behind a reference (P4; 2026-11-28 round 4, uncompiled).** A place
  behind a reference (`self.err`, `*p`) has no row bits; it carries one OPEN byte per row in a
  second half of the state (linear.rs `Pass::run`, width `2m`, joined by OR): set at entry, on
  a cancel edge, after every call, `Drop`, `Suspend` and write through a reference, and under
  a written tracked place; cleared by a proof. A write to a deref place whose OPEN byte is
  clear is no `Overwritten`. Proofs: a switch edge whose pattern is an empty variant of the
  place's own enum (`None`, a payload-free variant; `if let None = &self.x`, a tuple scrutinee
  `(&due, ..)` through `Pass::refs`, a shared borrow or a tuple field of a once-written local),
  and the `is_none()`/`is_some()` callees (`Callee::Discriminates`) whose result the switch
  tests in the same block with nothing writing the place between (`Pass::tested`). So
  `if self.x.is_none() { self.x = Some(e) }` and test_run.rs 875's `if let (None, ..) = (&due,
  ..) { due = Some(e) }` are clean; `Some(_)` proved, or a write between, stays `Overwritten`.
  The reference stays sound because borrowck forbids writes and moves while the shared loan
  lives. Not proved: a test whose temporaries `Drop` between the call and the switch.
  Round 6 (P5, uncompiled): a call or `Drop` re-opens only the rows its code may reach
  (`Pass::reopen_reached`). A row whose every `Deref` is through a `&mut` (`Pass::unique`) is
  reached only by code given a way to its root local: the locals the call is given, closed
  over a flow-insensitive "may take a way to" relation (`a = b`, `a = &b.f`, `(*a).f = b`, an
  aggregate, a call's result from its operands, and any two operands of one call;
  `Pass::find_reach`, bounded by `MOST_TOUCHED`, past which every row re-opens). A row through
  a `&`, a raw pointer or an overloaded deref is re-opened by any call. The `Drop` an
  assignment runs on its left side first leaves that place holding nothing. So `match
  self.fault { None => self.fault = Some(CliError::from(e)), Some(_) => ignored(e, ..) }` is
  clean, a field nested in fields and a captured `Option` in an `FnMut` closure too. An
  indexed place (`self.slots[i]`, `Proj::Index` standing for every element: `Pass::exact`) is
  never proved; a call given `self` between the test and the write re-opens it.
- **Dump of marks (2026-11-28 round 4).** `check_borrows_shown` also writes, per body past the
  gate, each reached ADT that is marked or holds a marked value, with the fields that hold
  (borrow_linear.rs `show_marked`; test `front2_linear.rs`
  `the_marks_dump_names_marked_and_holding_types`).
- **Closures (rule 8; 2026-11-28, uncompiled).** Each closure whose range names a marked value
  (an expression or a parameter pattern of a holding type) is lowered again as its own flow
  (`crates/blaze-borrow/src/lower/closure.rs` `lower_closure_linear`, its settled kind) and checked with its
  arguments live on entry; a closure type of the body holds its by-value captures in the owner;
  an `Fn`/`FnMut` closure's by-value marked capture is `HeldByFnClosure` at the closure. A
  closure lowering that refuses refuses the body (`NotChecked::Lowering`), never a pass. The
  rows a pass saw are dumped per statement through the borrow check's `check_borrows_shown`
  sink (linear.rs `Pass::show_rows`; test `front2_closure_linear.rs`
  `the_rows_dump_shows_each_statement`).
- **Library callees (rule 4's interim list; 2026-11-28, uncompiled).** A callee's body is not
  followed, so what it does with a marked value given by value comes from one list
  (borrow_linear.rs `callee_kind`):
  - `Forgets` (`Forgotten`): `core::mem::forget`, `core::mem::drop`, `ManuallyDrop::new`,
    `Box::leak`.
  - `MayDrop { recv, args }` (`Discarded`), per method and per argument (2026-11-28 round 4;
    borrow_linear.rs `OPTION_MAY_DROP`, `RESULT_MAY_DROP`): only the parts a method may drop
    by the variant it meets are named; what it hands on (returns, or gives to a callable whose
    body is checked) is not a finding.

    | method | receiver part dropped | arguments dropped |
    |---|---|---|
    | `Option::get_or_insert(v)`, `get_or_insert_with(f)` | (a reference) | `v`/`f` |
    | `Option::ok_or(e)`, `unwrap_or(d)`, `or(o)` | none | the argument |
    | `Option::map_or(d, f)`, `map_or_else(d, f)` | none (the payload goes to `f`) | `d`, `f` |
    | `Option::and(o)`, `xor(o)`, `zip(o)` | the payload | `o` |
    | `Option::filter(p)` | the payload | none |
    | `Result::ok()`, `unwrap_or_default()` | the `Err` | none |
    | `Result::err()` | the `Ok` payload | none |
    | `Result::unwrap_or(d)`, `or(o)` | the `Err` | the argument |
    | `Result::map_or(d, f)` | the `Err` | `d`, `f` |
    | `Result::and(o)` | the `Ok` payload | `o` |

    So `open.take().map_or(Ok(()), |conn| conn.finish(cx))` with a linear `conn` is clean: the
    payload goes to the closure, whose body is checked (rule 8). A callable argument is dropped
    uncalled by one variant, so a closure capturing a marked value there is a finding.
  - `ErrorToClosure`: `Result`'s `unwrap_or_else`/`map_or_else` hand the `Err` to argument 1; a
    closure expression there is `Plain` (its body is checked), anything else drops the `Err`.
  - `DropsHeld` (`Discarded`): `Option::insert` (the old value), and any inherent `truncate` or
    `clear`, of any type: when the receiver's ELEMENT type holds a marked value. The elements are
    the pointee ADT's type arguments (what a collection holds); the ADT's own mark and its other
    fields (an allocator, a length, a linear index type) are not dropped by the method, so
    `UnmanagedVecIdx::<'_, u64, u32>::truncate` is clean though `UnmanagedVecIdx` is linear
    (`crates/blaze-own/src/indexed_vec.rs`). The same rule applies to an unknown inherent
    `truncate` or `clear` because all observed receivers collect their type arguments.
    For a slice or array, the checker considers the whole pointee type.
  - Everything else (an unknown library callee, a trait method, a callee of this crate) is
    `Plain`: what it is given by value is consumed. `replace`, `take`, `push`, `pop` are fine
    under it (they return or keep the value). This is the hole.

  A container: a marked value given by value to a call that is also lent `&mut q` (an autoref
  `q.push(e)`, `put(&mut q, e)`) makes `q` hold what its type can, so `q`'s drop is the finding
  (linear.rs `Pass::lends`). A container made by a call (`Vec::new()`) already holds what its
  type can; one made by `None` holds nothing until such a call. Not followed: a `&mut` held in a
  local (`let r = &mut q; r.push(e)` lends through a `Deref`, untracked). A marked value passed
  as a constant operand (a unit variant `E::A` written as the argument) gives no content to the
  call, so a `MayDrop` call of one is not found (follow-up). The end design is the pinned
  library's own marks (rule 4's per-impl admission): `get_or_insert` is then in no marked impl
  and refused for a marked payload, and the list goes.
- **Not built, lenient (the one hole).** Rule 4: a marked value moved into any other call is
  taken as consumed, a generic callee included (`keep<T>`): the ZIR lowering drops attributes on
  generic parameters, so `#[blaze::linear] T` cannot be read. Associated-type fields hold
  nothing. A coarse flow (`Lowered::coarse`) turns a body with a linearity finding into a
  `Stricter` refusal (never a pass).

  The generic sink (2026-11-28, decided: not enabled). `harness(e: impl Display)`,
  `words_of(e)`, `fn told<E: Display>(what, e: E)`: a must-handle error moved into a parameter
  whose declared type is a bare type parameter (an `impl Trait` argument is one) ends there
  unhandled, and the call counts the move as consumed. Count on this tree: 35 `impl
  Display`/`impl Debug` value parameters and 28 `<T: Display|Debug>` ones, about 314 direct
  `harness(..)`/`words_of(..)` calls; the marked error types today are blaze-cas's five
  (`BottomError`, `ImageError`, `LentError`, `PutError`, `SnapshotError`), so the rule would find
  about a dozen calls now (blaze-cas `bottom_tests.rs` `broke`, `tests.rs`), and hundreds once
  the CLI's errors (`CliError`, `TakeError`: NOT marked yet) are. A call-site rule with an allow
  table (`Box::new_in`, `Vec::push`, `identity`, `From::from`, `mem::replace`, every std
  container's insert) is a second hand-kept list in both directions, so it is not built. The
  design: (1) inferred admission (above): a generic parameter admits a marked value when the
  callee's body consumes every value of it; a body that only formats it (`harness`) does not,
  and the call is the finding, "handed to a generic callee that does not consume it; pass it to
  `bstd::error::ignored(e, why)` first"; (2) the declared form for a callee with no body to read
  (an extern, a trait method): `#[blaze::consumes]` on a value parameter, read into the fn's
  head (front2 heads.rs, one bit a parameter beside `FnQualifiers::consumes`), which the ZIR lowering
  must keep (it drops parameter attributes today); tool_attrs.rs's `consumes` row then names
  both places (a method's `self`, a value parameter). Test helpers take the reason by value
  through a `bstd::test` sink that calls `ignored`.
- **`DropWith`.** The implicit elaboration is not built: a linear value at its scope's end is
  refused with "needs an explicit `free`/`drop_with` call: implicit `DropWith` is not built"
  whatever contexts are in scope. The trait carries `#[blaze::drop_with]` for the elaboration to
  find. Specified elaboration (drop-with.md section 3): at each drop point of a linear `x: T`
  where `T: DropWith<C>` and exactly one live, unborrowed binding `cx: C` (or `&C` reachable as
  a `Copy` value) is in scope, the builder inserts `DropWith::drop_with(x, cx)` before the
  `StorageDead`, chosen once per drop point and recorded on the flow (rule 74); zero or two
  candidates refuse by name.

## Not checked yet (follow-ups)

- **Std generics.** `Vec<Txn>`, `Box::new(t)`, `format!("{t:?}")` (`Argument::new_debug<T>`),
  `mem::forget`, `mem::replace` (so `Option::take`) and every `Option` and `Result` item
  rule 4 does not list are refused, because their parameters are not marked. The fix is
  inferred admission: a parameter admits linear types when its body consumes every value of
  it, computed as a query over the callee's MIR. That would let `identity` pass without a
  mark, and replace the hand-kept list in library/core.
- **A callable that gives a linear value** to a parameter whose bound names the output
  (`F: FnOnce(T) -> U` with `U` marked) could be admitted: the callee's body sees the output
  as `U`. Today the callable is refused, so `map` cannot turn one linear value into another.
- **bstd.** `Task` and `ReadWrite` (so `File<ReadWrite>`) have no abandonment path, so a `?`
  with one live is still refused. `Scope`, `Pending`, `Listener` and `Conn` have one (a guard
  field).
- An impl that only binds associated types, with no fn, is not checked. The impl-binding check
  runs at the impl's first fn body.
- No published `blaze::consume` crate yet. Define the two-line `consume` above.
