# The blaze edition

## Today

See `compiler/src/rust/extensions.md`.

The edition is the language part of [the goal](/packages/site-web/philosophy/philosophy.md#the-goal). It drops what a program
only repeats, and it keeps ownership, effects and ranges as facts that the checker and the optimizer
can use. That today's models have read much Rust is no reason to keep a form. A wrong guess is an error with a fix
that rewrites it, so it costs one edit once.

## Design criteria

Three tests decide what goes in:

1. **Write what informs.** A mark stays only if it tells the reader something the checker could
   not tell them more cheaply.
2. **Infer everywhere, and show it when asked.** Effects, views and contexts may be left out of
   any function. One command, `blaze sig PATH`, prints the full signature.
3. **Each addition deletes something**: a pattern, a crate or a tool in use today.

## Safe by default

Require explicit capabilities at compile time as well as at run time.
An expansion that can read a file, the clock or the environment without a
recorded input makes its result unsafe to reuse.

## Dual canonical projection

The design gives one content-addressed semantic graph two deterministic exports.

- The GitHub `.rs` mirror renders normalized source for review. Repeated export of the
  same graph must produce identical bytes, independent of checkout paths and traversal order.
- The compact `.cdb` snapshot encodes items and their references as lossless S-expressions.
  Import must reconstruct the graph and reproduce every semantic `ItemId` bit for bit.
  Reject a mismatched identity. Re-export must reproduce the snapshot bytes.

A local item index cannot identify an item across snapshots. Check import and
export against renames and changes in traversal order.

## Omitted types

Leave out a name when the surrounding type determines it uniquely. Guessing
from similarly spelled items would let a new dependency change old code.
Even a public signature can omit a fact if callers can ask for it and the
compiler can track which callers depend on its value.

## Pipes and postfix match

Evaluate the input once before each stage. Bind it to a fresh temporary
if substitution could reorder effects or change a local read.

- `x |> f` calls `f(x)`. `x |> f(a)` calls `f(x, a)` and `x |> obj.m(a)` calls `obj.m(x, a)`.
- `x |> f(a, _)` calls `f(a, x)`. Reject nested and repeated placeholders.
- Postfix match binds tighter than a pipe. Match the whole result with
  `(x |> f(a, _)).match { ... }`.

## The changes

The [2027 ownership rules](look-change-keep.md) make the caller's intent visible.
A capability parameter keeps its name in the signature even when the call
can use a provider in scope.

### Selected language rules

**1. Handles.**
- `Handle` is a marker trait with `Clone` as its supertrait; implementing it promises the clone
  is cheap, cannot fail and yields the same object. `Vec`, `String` and maps are never handles:
  their clones allocate and make a different value, and stay written.
- A use of a handle that would move it, when the handle is used again on some later path, is a
  copy. The last use on every path is a move, so nothing is counted twice needlessly. A closure
  that must own its captures takes a copy of each handle it names.
- No mark at the use (upstream's experiment writes `cfg.use`): it tells the reader nothing. Where
  the cost matters, `#[blaze::norefcount]` on a function, an effect beside `noalloc`, makes each
  implied copy an error naming the line.
- Observable difference: a value lives until its last copy drops, and `Arc::strong_count`,
  `get_mut` and `try_unwrap` can see copies. So it is edition-only, never on ordinary Rust.


**2. Union delegation.**
- **Unions are not only for errors.** `type AnySpec = OsSpec | VmSpec | WasmSpec;` is the closed
  family "one of these", with no wrapper enum to declare and no `From` impls to keep in step.
- **A union implements a trait when every member does, by delegation**: calling a method calls
  the held member's. An associated type of the union is the union of the members' (`Spec::Sandbox`
  of `AnySpec` is `OsSandbox | Vm | WasmSandbox`), so one call maps a family onto another. A
  trait whose methods take a second `Self` by value or reference (`PartialEq`, `Add`) is not
  delegated, since the two values might hold different members; `Debug`, `Display`, `Error`,
  `Clone` and `Hash` are.
- **One arm can handle every member**: `match x { each v => f(v) }` checks `f(v)` once per
  member type and is the delegation rule written by hand, for when no trait fits.

**3. Views.**
- The compiler works out, for each method, which fields it looks at, which it changes, and which of
  them a borrow that it returns points into. Two uses whose fields are disjoint do not conflict:

      for item in &self.items { self.count_one(item); }   // count_one changes only `count`
      let a = world.positions_mut(); let b = world.velocities_mut();

- It follows calls: a method has its own fields and those of the methods it calls. Recursion is
  settled together. A method that hands the whole of `self` to code without a body has all fields.
- A view is written only where no body can say it: a method of a trait, a function pointer, foreign
  code. There it is a promise that each implementation is checked against. Without one it means all.
- `blaze sig` prints it. A caller is checked again when the view changes, not when only the body does.
  An error that follows from a new field names the line in the method that uses the field.
- It works on fields, not on elements: `cells[i]` and `cells[j]` still need `split_at_mut` or a check
  that `i != j`.
- For the optimizer it is a fact: a call cannot have changed the fields outside its view, so they stay
  in registers across it. In return, no write may be widened over a field outside the view, since
  another thread may own it.
- Layout and ABI are unchanged: the method still receives the whole pointer.

**4. Pattern types cover enum variants.**
- `T is PAT` is `T` restricted to the values that match `PAT`. A range is one case
  (`usize is 1..`); a variant is another: `Provider is Provider::Host(_)`,
  `Option<T> is Some(_)`, `Conn is Conn::Open { .. } | Conn::Draining { .. }`. There is no
  separate "variant type" feature.
- **Same bytes.** A narrowed value has the enum's layout, so `T is PAT` to `T`, and
  `&(T is PAT)` to `&T`, are free and implicit. The other direction needs proof.
- **A constructor has the enum's type** (`Some(x)` is an `Option`), as today. Narrowing happens
  in two places only: where the type is written, and where control flow proves it. In a `match`
  arm or after `if let`/`let else`, the scrutinee, when it is a local that is not reassigned, has
  the type narrowed to that arm's pattern, and can be passed to a function that asks for it.
- **A `match` on a narrowed type needs only its variants**, and a field of the variant can be
  read directly (`conn.socket` on a `Conn is Conn::Open { .. }`): no `unreachable!()`, no second
  match.
- **A unique reference cannot change the variant.** Through `&mut (T is PAT)` the fields may be
  written, but the whole value may not be assigned or swapped, since that could store a value
  outside `PAT`.
- With error unions: handling one member in a `match` leaves the rest narrowed
  (`E is not io::Error` is written as the union of the remaining members).

## What the edition removes

- **Build scripts.** A `blaze-2027` package cannot contain `build.rs` or `build.bl`.
  Parse included files in a `const fn`, select target facts with `cfg` or `if const`,
  read `env!("BLAZE_COMPILER_ABI")` for compiler identity and mark imports with
  `#[link]`. Rust dependencies keep their sandboxed scripts.

Replace lossy casts with named conversions, ambient access with capabilities,
global state with owned values and explicit suspension syntax with an inferred
effect. These changes affect the meaning of existing programs and therefore
belong behind an edition boundary.
