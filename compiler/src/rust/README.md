# rust/: the front end

Rust source to typed bodies. Goal: every one of the top 5,000 crates compiles, fast.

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
| world | a crate to records of its definitions and inferred facts: `blaze world DIR`, one for each member where that is a workspace, `--features A,B`, `--all-features`, `--tests` for the crates of its tests; its checked bodies: `blaze world --graphs DIR` | `world/` |

Order, lowest first; a part imports itself and the parts before it, and `zig build check` refuses the rest:
base files, `syntax`, `package`, `names`, `types`, `layout`, `items`, `body`, `flow`, `code`, `mono`, `host`,
`session.zig` with `check.zig`, `world`, `mod.zig`, `tests`. `items` asks for closures and constants through `Database.Above`, which `mono` fills in.
A test that needs a higher part goes to `tests/`.
Blaze extensions: [states and tests](extensions.md).

Contracts: `ids.zig`, `syntax/tokens.zig`, `syntax/tree.zig`, `types/ty.zig`, `types/query.zig`.
Change a contract in its own commit, with every user ported.

Test bottom-up: a construct alone, then std `core`, then leaf crates by downloads, then the rest.
