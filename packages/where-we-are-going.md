# Where the packages are going

The rules are in [AGENTS.md](/packages/AGENTS.md#small-packages). This page says what is not true yet. Delete an entry in the change that makes it true, and add one when you decide something that takes more than one change.

## The end

Many small packages, each one idea, all our own. They find each other by name through one index. A package says nothing that is true for all: licence, release and limits stand once, at the root. There is one Blaze, no macro, no build script, no `Cargo.toml`.

## Open

- **Big packages become small.** On 2026-12-23 there were 295 packages with 2.1 million lines. Half have less than 2,100 lines. The largest are `lir` 207,000, `core` 113,000, `runtime` 108,000, `sys` 66,000, `shell` 60,000, `harness-native` 55,000, `syntax` 52,000, `fmt` 51,000, `own` and `gpu` 49,000. Take out each part that somebody can use alone. Move whole files, so that work in progress merges.
- **`lir`, `cert` and `solve`** (292,000 lines) are used only by `gpu` and `gpu-emit`. What the GPU needs becomes a small package. The owner decides about the rest.
- **One query engine.** `rows`, the evaluator of `astlog`, the incremental index of `solve` and the helpers in `ecs/reactive` do one job. `delta` replaces the engines: a query runs once or stays up to date, and recursion gives Datalog. `rows` stays as the way to write a query.
- **`bstd` goes.** Its code is in real packages. Callers move to them, then the package is deleted. Add nothing to it.
- **One home for each helper.** 57 function bodies stood in two or more packages on 2026-12-23.
- **`Cargo.toml` goes.** `project.bl` at the root, `package.bl` where a package has something to say. [How](/compiler/src/rust/package/project-file.md)
- **The latest Blaze everywhere**, moved by the compiler's own rewrite. Then the edition names go. [How](/compiler/design/one-blaze.md)
- **No macros of our own.** 169 `macro_rules!` in 76 files on 2026-12-23. [What replaces them](/compiler/design/without-macros.md)
- **Less to write.** An allocator that is clear from the code is not written. A promise such as `nopanic` is said once for a package or module. A value ends in one way, `End`. [How](/compiler/design/end-of-a-value.md)
- **Each package in the form of the newest language.** The change that builds a feature also moves the packages to it. In work: options as named arguments with defaults, no builder that only collects them and no bare `true` in a call; methods that borrow only the fields they use, so no `mem::take` or clone to please the checker; a condition where one line says what is right, such as `decode(encode(x)) == x`; one recorder for every capability in place of hand-written fakes. When these are in, each package is read once as a whole and written the way it would be written new.
- **Nothing from outside.** What is left is listed in [DEPENDENCIES.md](/packages/harness/DEPENDENCIES.md).
