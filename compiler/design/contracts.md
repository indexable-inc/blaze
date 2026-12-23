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

The result is evaluated once. A predicate such as
`#[blaze::ensures(|out| out.is_sorted())]` can use ordinary methods.
Use pure expressions. Checking purity transitively and snapshotting entry
values across mutation remain open. Rust's nightly contract attributes
retain their own capture and evaluation rules.

## Evidence

[The checker](/compiler/src/rust/body/contracts.zig) translates a subset
of typed expressions into the optimizer's integer terms. It assumes the
requirements and asks whether the result predicate follows. Arithmetic
must fit its machine type. The trusted steps are name resolution, typing,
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
attributes rather than inventing values for constrained types. A failure
is reduced by changing one argument at a time while preserving the same
failed clause. The diagnostic includes a call and can propose a test for
a free function. Checked bodies retain their findings. An unchanged body
can reuse the same evidence.

[Flow](/compiler/src/rust/flow/build/mod.zig) checks requirements at entry
and remaining postconditions before dropping the parameters. Discharged
postconditions need no runtime branch. A direct call in the same crate can use a proved comparison of a scalar result with an integer literal to remove arithmetic and bounds checks. Neither passing a sample nor running
out of fuel authorizes an assumption in a caller.

## Remaining work

- Evaluate arbitrary pure calls in the sandbox. Reflect nested and variable
  length values, starting with empty and repeated elements. Construct only
  values admitted by the type's invariant.
- Charge deterministic steps against a project allowance. Persist the
  frontier, visited inputs and coverage so a later check can extend a search.
  Include the clauses, reachable bodies, target and overflow policy in its key.
- Discharge requirements at checked calls. Export proved facts with their
  dependencies and retain guards at unchecked boundaries. Invalidate facts
  about mutable places on aliasing writes.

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
