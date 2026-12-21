# rust/: the front end

Rust source to typed bodies. Goal: every one of the top 5,000 crates compiles, fast. Replaces
`sema/` and `front/macro/`; when a rung here covers what they do, delete theirs in the same change.

Law
- No type, trait, function, macro or crate is known by name. std is an ordinary crate read from the
  pinned source (`~/.blaze/library/<digest>/library`). The language is known through `#[lang]`,
  `#[rustc_builtin_macro]`, `#[rustc_intrinsic]` and `#[rustc_*]` attributes only.
- Never guess. A construct without support returns a named `Gap`. A program error returns a coded
  error. An empty answer, a default type or a skipped token is a bug.
- Every corpus crate compiles with rustc, so an error on it is ours. `ui/` cases say what to refuse.
- Dense ids, columns, arenas. No per-node heap object, no pointer in a stored table, no global lock
  on a hot path. A stage's output is immutable once the next stage starts.
- Work is per item. Outlines are parsed for every crate; a body only when something needs it.
- One pass owns each fact. Later stages read the fact, never the tokens.

Stages, each one a rung of `zig build ladder`

| rung | input to output | home |
|---|---|---|
| graph | manifests, index, features, target to packages in build order | `package/` |
| syntax | tokens to tree | `syntax/` |
| names | trees to expanded trees, definitions, scopes, resolved paths | `names/` |
| items | definitions to generics, bounds, types, signatures, impls | `items/` |
| bodies | trees to types, adjustments and callees per expression | `body/` |
| flow | typed bodies to a control-flow graph; moves and borrows | `flow/` |
| code | reachable instances to SSA in `ir/` | `mono/` |
| run | tests pass; output equals rustc's | `ladder/` |

Contracts: `ids.zig`, `syntax/tokens.zig`, `syntax/tree.zig`, `types/ty.zig`, `items/query.zig`.
Change a contract in its own commit, with every user ported.

Test bottom-up: a construct alone, then std `core`, then leaf crates by downloads, then the rest.
