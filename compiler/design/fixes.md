# Fixes

A model spends most of its turns on changes that the compiler could have made. So a
diagnostic, a lint, a move to a newer Blaze and a hint for speed are one thing: a row with
fixes. The session shows them, chooses among them and writes them.

[Preview and write fixes](/packages/site-web/guides/repl.md#preview-and-write-fixes) says what works today.

## Five answers to a row

| Kind | When | In a session |
|---|---|---|
| `sure` | The program means the same | `project.check().fix()` takes them all |
| `choice` | Several meanings are possible. Each has a label and what it leads to | `.choose("truncate")` |
| `rule` | The same question in a thousand places, and the answer follows from facts | `.choose(fn(f) if f.range.max <= 255 { "fits" } else { "checked" })` |
| `fill` | Only a person or a model knows it: a name, a limit, the reason for an `unsafe` | `.fill("the caller holds the lock")` |
| `allow` | The code stays as it is | `.allow("measured, 3x faster")` |

- **`f` has what the compiler knows**: types, ranges, effects, callers, the definition behind
  each name. A rule asks for facts and never searches text.
- **`allow` is written in the source**, at the smallest place, with its reason. `or_allow()` at the
  end of a chain allows all that is left. So a new lint can start on a big project at once. The
  number that remains is known, and a check can refuse that it grows.
- **Never offered:** what only silences, such as a clone, an unwrap or a weaker check.

## Rules are ordinary functions

A lint is a function over the typed program, in any package. One that is needed once is written in a cell:

```blaze
project.rewrite(fn(x: u32) x as u64, fn(x) x)
```

The first function is the pattern, the second what replaces it. The parameters are holes with
types, so a match is a match in meaning. Names stay bound to what they meant. Comments and the
rest of the line stay.

A change of the language brings such rules, and `project.upgrade()` runs them. There is no other machinery for it.

## Fast enough to use on every edit

- The session holds the checked program. A fix is an edit in memory, and only the bodies that it reaches are checked again.
- **Fixes are tried together.** Take all that do not overlap, check once, and split only the part that fails. Ten thousand fixes cost a few checks, not ten thousand.
- `sure` needs no trial of its own where the rule itself is proven: the typed program before and after is compared.
- Writing is all or nothing. A file that changed since is refused.

The answer counts: how many were fixed, how many need a choice grouped by question, how many need a
text. It shows one example of each and not every row.

## Speed is a fix too

The optimizer says what stopped it, in the same rows: a check that stays, two slices that may overlap, a
call it cannot see into, a layout that wastes the cache. The fix names the fact that is missing, such as
`n is ..=1024`, and what it gains: "the loop becomes a vector loop".
