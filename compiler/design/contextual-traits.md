# One implementation by default

## What exists

[Below the syntax](/compiler/design/syntax-without-habits.md#below-the-syntax)
asks for a choice per call. Keep the witness we already have. Paths below
start at `compiler/src/rust/`.

- `tests/witness.zig:3–35` declares `impl W:Ord for S`. A plain impl is the
  default. `S via W` selects W, including its associated types. Slices can
  change views, sets cannot. `items/index.zig:158` indexes W separately.
- `items/witness.zig:28–48` checks supertraits and uses of Self. Keep one
  coherent family per name. Require matching equality for an order. Derive
  it from comparison only when that derivation is declared by the trait.
- `items/coherence.zig:58,451` exempts named impls from orphan checks and
  checks overlap within each group. Ordinary candidates use a crate view.
- `tests/body/given.zig:9–19` exercises contextual value arguments.
  `mono/mod.zig:538,897,981` refuses witness objects, erases witnesses for
  representation and retains them for method selection.

## Proposed calls and types

```
impl Reversed: Ord for Score { … }
impl Reversed: Eq for Score { … }
fn sort<T>(xs: &mut [T]) using by: T: Ord { … }
sort(xs)
sort(xs, by: Reversed)

struct Map<K, V, hash: K: Key> { … }
let m: Map<Score, Count, hash: Fast> = Map::new()
m.insert(s, n)
m.get(s)
```

A bound `T: Ord` on a function introduces a static using parameter named
`ord` (lowercase initial of the trait). Write the expanded form above to
give it a role such as `by`. Require explicit roles for collisions. Share
argument binding and forwarding with capabilities. A witness resolves at
compile time. A capability is a value, with loans, lifetimes and thread
checks even when paired with a receiver for a Rust call. No ambient
`with` block or import can change an implementation.

Infer ordinary inputs first. Match an explicit witness by path against
the full goal, otherwise forward the enclosing bound for that same goal,
otherwise use the unique unnamed impl. Require a label at the call if
two enclosing roles fit. Reject an inapplicable explicit choice even if
a default exists. Defer open goals, report missing inputs at the call.
Normalize `T::Out` under the selected bound (`by::Out` to disambiguate).
An expected output checks that result and never selects a different impl.

A parameter on a type persists. A parameter on a function lasts for the
call. Lower the former to a witness in the type arguments, as today for
`Map<K via Fast, V>`. Omission in a written type means default. Infer a
constructor's choice from its expected type. A method binds the receiver's
choice rigidly before matching arguments. Reject `m.get(s, hash: Slow)`,
assignment to `Map<Score, Count>` and merging unlike maps. Reinsert to
change policy. Keep a seed in the map. Key supplies hash and equality
together, including consistency with borrowed lookup.

Check generic bodies with abstract, distinct witnesses. Applying a call
choice to T gives the existing `T via W` view. If building a container
under W, its type retains W even on return, through aliases and behind
references. Reject erasing W at that boundary. A factory returning a
default map must build with the default. No inference from method names
or inspection of storage. Permit view changes only through elements of
slices, arrays, tuples and their references, or a checked per-parameter
conversion proof. Equal layout proves too little for a sorted tree.

For independent bounds on T, generalize the single witness to a canonical
mapping from trait goals to families. Reject disagreement on shared
supertraits. For `dyn`, select the vtable before erasure, check associated
type bindings and retain the choice inside the object. Never reselect on
a call or upcast. Keep today's refusal until that works.

## One repository

Adopt the [domain view](/compiler/src/rust/types/solve/sealed-orphan.md#workspace-coherence-domain)
for repository Blaze packages together. Drop package ownership inside
that domain only after all members see the same impl index. Recheck
negative reasoning, blanket overlap, derived impls and specialization
across siblings too. Include membership and consulted buckets in reuse
keys for solving, projections, methods, code generation and vtables.
Keep Rust and external boundaries, fixed traits and safety checks intact.
Two overlapping defaults produce one E0119 with both source locations.
Name one alternative. Dependency order never breaks a tie.

## What to borrow

- [Scala](https://docs.scala-lang.org/scala3/reference/contextual/using-clauses.html)
  lets a caller supply a given explicitly. Keep that escape from search.
- [Lean](https://lean-lang.org/doc/reference/latest/Type-Classes/Instance-Synthesis/)
  separates inputs from outputs. Avoid priorities between competing defaults.
- [OCaml modules](https://ocaml.org/u/b793442f55db947028ecc69d5ab55120/base/v0.15.2/doc/base/Base/Comparator/index.html)
  provide comparator witnesses. Use that identity without a module per call.
- [Haskell reflection](https://hackage-content.haskell.org/package/reflection-2.1.7/docs/Data-Reflection.html)
  tags a runtime value with a scoped type. Static choices need no reification.
- [Zig maps](https://github.com/ziglang/zig/blob/master/lib/std/hash_map.zig)
  couple hash and equality in a context. Bind state to the receiver too.
- [Rust named impl proposals](https://internals.rust-lang.org/t/looking-for-rfc-coauthors-on-named-impls/6275)
  raise the same map hazard. Keep the name in the type across calls.

In packages, at least 16 production single-field adapters could go.
Four keys are FacetKey (bfind/src/format.bl:1344), NameKey (cad/src/lib.bl:616),
Unicode (commonmark/src/unicase/mod.bl:8) and InternedName
(cert/src/lean_kernel.bl:453). Eight Show adapters run from Hex to Quoted
(text/src/show.bl:246–325). Four more in harness are Spoken, Named, Lossy
and Words (video). Screen 56 candidates with the query below, then exclude
tests, domain types, storage and Rust formatting bridges.

    rg -UPo 'struct (\w+)(?:<[^;{}]*>)?\((?:[^,;()<>]|<[^;{}()]*>)+\);(?=(?s:.*?)impl[^\n]*\b(?:Ord|Hash|Show) for \1\b)' packages -g '*.{bl,rs}'

## Landing order

Report both overlap sites first. Then bind one explicit role through
named arguments, test slice sort and rejected map reads, then generalize
families, vtables and finally the domain. Keep contextual syntax out of
Rust macro matching. Canonicalize default choices away before instance
lookup. Expected identical default machine code. Compare emitted bodies
and instance counts for omitted and explicit defaults before shipping.
