# Function contracts

Write a Boolean condition over the parameters and a Boolean condition
over the borrowed result. A parameter condition restricts legal calls.
A result condition applies to every successful return, including an early
return. A return from a nested closure belongs to that closure.

```rust
#[blaze::requires(x < 100)]
#[blaze::ensures(|out| *out > x)]
fn next(x: u32) -> u32 { x + 1 }
```

In `.bl` files the same two conditions are [clauses of the signature](/compiler/design/signature.md#conditions), where `result` is the answer:

```rust
fn next(x: u32) -> u32
    requires x < 100
    ensures result > x
{ x + 1 }
```

The result is evaluated once. A predicate such as
`#[blaze::ensures(|out| out.is_sorted())]` can use ordinary methods.
In a clause, [`before(e)`](/compiler/design/signature.md#conditions) is the value of `e` on entry.
Use pure expressions. Checking purity transitively remains open. Rust's nightly contract attributes
retain their own capture and evaluation rules.

## Evidence

A condition on the result is proved in one of two ways, tried in this order.

1. [The proof of subscripts](/compiler/src/rust/flow/range/prove.zig) walks the flow graph with every
   condition in it. A condition is proved when no way through the body reaches its failure. The walk
   follows casts, loops, calls to `len` and the order between two values, so
   `#[blaze::ensures(|out| *out <= text.len())]` holds for a loop that stops at the end of `text`.
   A condition that can stop the program in another way, writes to something outside itself or calls
   anything but `len` is not proved, because it would no longer run.
2. [The checker](/compiler/src/rust/flow/contracts.zig) translates a subset of typed expressions into the
   same integer terms, assumes the requirements and asks whether the condition follows.

Arithmetic must fit its machine type. The trusted steps are name resolution, typing,
translation and the range solver. This does not prove generated machine code.

Otherwise the checker interprets typed primitive expressions and one level of direct scalar helpers from the same crate, never arbitrary
host code. It enumerates domains of at most 256 assignments. A proof by
enumeration needs every assignment either excluded by the requirements or
checked successfully. A missing operation, panic or exhausted evaluation
budget leaves a gap. Larger domains use a deterministic sample. A successful
sample always leaves `not proved, N inputs tried`. N counts completed cases.

The generator flattens up to eight scalar fields of simple public records,
tuples and fixed arrays. It tries small values, extremes, literal neighbors
and mutations of inputs that opened branches. It refuses records with
attributes rather than inventing values for constrained types.
A slice of scalars that is only read is tried empty, with one element and with two, and every combination of edge
values comes before the sample. Longer slices are never tried, so this proves nothing. The interpreter follows
assignment to locals, `while`, `loop`, `for` over a range or such a slice, `len`, subscripts and casts. A failure
is reduced by changing one argument at a time while preserving the same
failed clause. The diagnostic includes a call and can propose a test for
a free function. Checked bodies retain their findings. An unchanged body
can reuse the same evidence.

### Who checks what, and what may be believed

[The function itself](/compiler/src/rust/flow/build/mod.zig) checks each `requires` when it is entered,
whoever calls it: a direct call, a function pointer, a trait object or foreign code. So the body may rely
on it, and `#[blaze::requires(i < xs.len())]` is all that `xs[i]` needs. No caller is trusted, and no
build leaves the check out. A caller that breaks a requirement compiles, and the program stops there.

A proved `ensures` has no check. Any other is checked before the parameters are dropped. So `blaze run` and
`blaze build` start a program with an open condition, and `blaze check` reports it and ends with 2. A condition
with a counterexample stops all of them.

A caller believes a proved `ensures` and nothing else. "Not proved, N inputs tried" is evidence for a
person: it removes no check here or in a caller, and neither does running out of fuel. What a caller
learns are comparisons of the returned integer with a literal, with an integer parameter or with the
length of a slice parameter, and each part of a condition joined by `&&`. The callee is a function or an
inherent method of the same crate. A method of a trait gives nothing, since the implementation at the call
may be another one.

```rust
#[blaze::ensures(|out| *out < 16)]
fn low(x: u64) -> usize { (x & 15) as usize }
fn hex(digits: &[u8; 16], x: u64) -> u8 { digits[low(x)] }   // no guard, no check
```

Without the `ensures`, or with `x & 31`, `digits[low(x)]` is refused.

## Remaining work

- Evaluate arbitrary pure calls in the sandbox. Reflect nested values, a list that a
  function changes, and slices of records. Construct only
  values admitted by the type's invariant.
- Charge deterministic steps against a project allowance. Persist the
  frontier, visited inputs and coverage so a later check can extend a search.
  Include the clauses, reachable bodies, target and overflow policy in its key.
- Skip the entry check at a call that proves the requirements. Give facts about
  fields and about the payload of an `Option`, and across crates. Invalidate
  facts about mutable places on aliasing writes.

## Libraries

| Library operation | Primitive it needs |
|---|---|
| Theorem | Reflect a typed predicate and its dependencies, then check evidence against that exact statement. |
| Lemma | Instantiate a proved implication with typed arguments and check its premises. |
| `decreases` | Reflect recursive edges and compare the measure before and after each call in a well-founded order. |
| `recommends` | Evaluate an advisory predicate and attach a diagnostic without introducing an assumption. |
| Automatic differentiation | Traverse typed pure operations and control flow, compose derivative rules and construct a typed function. |

For example, reflecting the fields of `Pair { x: u8, y: u8 }` is enough
to inspect them. Generating a valid pair with `x <= y` also needs a way
to ask the type which constructions it admits. The same operation serves
decoders, migrations and test generators. Existing theorem and test markers
remain compatible. The resource obligation of `holds` is independent.

## Laws

A law asks the condition search to falsify the Boolean returned by a function.
Ordinary calls still return the Boolean, so a regression test can assert it.

```rust
#[blaze::law]
fn merge_any_order(a: u64, b: u64, c: u64) -> bool {
    merge(a, merge(b, c)) == merge(merge(c, a), b)
}
fn merge(x: u64, y: u64) -> u64 { x | y }
```

`project/bodies.zig` exposes `law(worker, definition)`. It returns proven,
tested with an input count, or broken with a reduced call. No evidence means
the search could not evaluate a case or the definition has no law. A proof
can come from complete enumeration, range reasoning, or equal multisets of
arguments combined by the same primitive operation. The last proof accepts
bit operations and direct integer selectors implemented with comparisons.
It rejects overloaded operators and mixed operations.

The vectorizer independently identifies the operation on SSA words after
inlining. It uses the same unordered operation facts, requires an unobserved
accumulator and keeps floating addition ordered. A proof about a Boolean
function alone cannot authorize reordering an unrelated call.

To inventory hand-written round-trip properties with the standard name, run
`rg -U --no-heading -g '*.bl' -g '*.rs' '#\[test\]\s*fn property_\w*round_?trip\w*\(' packages | rg 'fn ' | cut -d/ -f2 | sort | uniq -c`.
This counts top-level package directories and misses properties with other names.
Keep a test when its generator, coverage or independent oracle exceeds what
the condition interpreter can check.

A default trait method can be a law. The checker uses its original body for
every positive impl. For example, the following implementation fails at 7.

```rust
trait Check: Sized {
    fn valid(x: Self) -> bool;
    #[blaze::law]
    fn accepts(x: Self) -> bool { Self::valid(x) }
}
impl Check for u8 { fn valid(x: Self) -> bool { x != 7 } }
```

The interpreter can specialize Self and direct calls to a concrete
implementation. A parameter that is lent, such as `x: Self`, stands for the
value it leads to, and one marked `mut` is left out. It cannot yet follow a
generic method, a method with a receiver, or a derived equality comparison on a record. An unsupported
obligation is incomplete. The optimizer does not consume these samples.
