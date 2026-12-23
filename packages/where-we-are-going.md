# Where the packages are going

The rules are in [AGENTS.md](/packages/AGENTS.md#small-packages). This page says what is not true yet. Delete an entry in the change that makes it true, and add one when you decide something that takes more than one change.

## The end

Many small packages, each one idea, all our own. They find each other by name through one index. A package says nothing that is true for all: licence, release and limits stand once, at the root. There is one Blaze, no macro, no build script, no `Cargo.toml`.

## Open

- **Big packages become small.** On 2026-12-23 there were 295 packages with 2.1 million lines. Half have less than 2,100 lines. The largest are `lir` 207,000, `core` 113,000, `sys` 66,000, `shell` 60,000, `harness-native` 55,000, `entry` 54,000, `syntax` 52,000, `fmt` 51,000, `own` and `gpu` 49,000, and `runtime` 32,000. Take out each part that somebody can use alone. Move whole files, so that work in progress merges.
- **`lir`, `cert` and `solve`** (292,000 lines) are used only by `gpu` and `gpu-emit`. What the GPU needs becomes a small package. The owner decides about the rest.
- **Areas.** Packages get one level of folders above them. [Below](#areas).
- **One query engine.** `rows`, the evaluator of `astlog`, the incremental index of `solve` and the helpers in `ecs/reactive` do one job. `delta` replaces the engines: a query runs once or stays up to date, and recursion gives Datalog. `rows` stays as the way to write a query.
- **One home for each helper.** 57 function bodies stood in two or more packages on 2026-12-23.
- **`Cargo.toml` goes.** `project.bl` at the root, `package.bl` where a package has something to say. [How](/compiler/src/rust/package/project-file.md)
- **The latest Blaze everywhere**, moved by the compiler's own rewrite. Then the edition names go. [How](/compiler/design/one-blaze.md)
- **No macros of our own.** 169 `macro_rules!` in 76 files on 2026-12-23. [What replaces them](/compiler/design/without-macros.md)
- **Less to write.** An allocator that is clear from the code is not written. A promise such as `nopanic` is said once for a package or module. A value ends in one way, `End`. [How](/compiler/design/end-of-a-value.md)
- **An error needs no hand-written path.** `.map_err(..)` stands 10,400 times in our packages, 1,200 times only to put a word in front of a text. `?` widens the error by itself and records where it passed. Words are added only where they say what the reader cannot see.
- **A test says what it uses.** `test "reads back" using fs: Fs` and not `Fs::need(&io).map_err(..)?` (290 times). The runner gives a simulated one.
- **[Every diagnostic brings its fix](/compiler/design/fixes.md)**, and a move to a newer Blaze is a set of fixes.
- **Words that say nothing go.** Counted in our packages on 2026-12-23, to be removed from Blaze and from the code by `project.upgrade`, one after the other, the most frequent first:
  - `pub` (73,000): everything can be used. `sealed` protects an invariant.
  - `use` lines (19,000) and `mod` lines (2,600): a bare name comes from the own package or the core, everything else is written `http::Server` at each use, and a file is a module. The session fills in the package when a bare name fits one item. So a file is exact, and nothing that another package adds can change what a name means.
  - `#[inline]` (13,000): the optimizer decides from what a call gains and from counts of real runs. Remove it only after measuring.
  - `#[derive]` (10,000): comparing, printing and hashing follow from the fields. A type says only where it differs.
  - Declared lifetimes (8,400) where the body shows them.
  - `#[must_use]` (2,400): an unused result is an error for every function, and `_ =` says that it is meant.
  - `async`, `await` and `Pin` (300): every function can wait, and that is an effect.
  - `as` between numbers (800), `ref` in patterns (740), `static mut` (16): each has one clear replacement.
- **Each package in the form of the newest language.** The change that builds a feature also moves the packages to it. In work: options as named arguments with defaults, no builder that only collects them and no bare `true` in a call; methods that borrow only the fields they use, so no `mem::take` or clone to please the checker; a condition where one line says what is right, such as `decode(encode(x)) == x`; one recorder for every capability in place of hand-written fakes. When these are in, each package is read once as a whole and written the way it would be written new.
- **Nothing from outside.** What is left is listed in [DEPENDENCIES.md](/packages/harness/DEPENDENCIES.md).

- **Programs and machines are values.** No recipes and no installed versions: `compile(main, for: here)`. `store`, `machine` and code as a value are missing. See [a program is a value](/compiler/design/builds.md).

## Areas

There are about 300 packages now and there will be thousands. A flat list of them costs a model thousands of tokens and says nothing about what belongs together.

- **`packages/AREA/NAME`, one level, no deeper.** About a dozen areas, by what a package is about: `core`, `data`, `text`, `codec`, `crypto`, `net`, `store`, `system`, `graphics`, `cad`, `code` (tools for programs), `app`. Two levels would make everybody guess the path.
- **The area is not part of the name.** The index finds a package wherever it stands. So a wrong area is only untidy, and moving a package changes no caller. nixpkgs learned this in the other order: callers spelled the category, so nothing could move, until it gave the categories up for a list by name.
- **Names stay unique, short and flat.** Two packages that want one name are one idea, or one of them is not named well yet. A family repeats a word only if it is part of the idea: `cad-mesh`, but not `harness-native-ui-layout-api`.
- **An area has an `AGENTS.md`** with the rules that hold there and a line on what does not belong. It has no list of its packages: that is a question to the index, `project.packages().where(.area == "net")`.
- **An area is made when ten packages need it**, and split when it passes about a hundred.
- **An area is not a wall.** It gives no rights and no visibility. Which package may use which is said by capabilities.

Pages and code link to a package by its name too, so that a move breaks no link.
