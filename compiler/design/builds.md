# A build is a function

Blaze should build software and set up a machine without Nix, and without a second language.

Nix, Bazel and Buck2 each have a language for recipes because Python, C++ and Rust cannot promise that a
function reads only its inputs. Blaze can: a pure function has no capability, so its inputs are its
arguments. The compiler has a digest for the code of a function. A step is then an ordinary function, and
its answer is kept under the digest of its code and its inputs.

```
fn ripgrep(source: Tree, tools: Tools) -> Tree {
    tools.run("cargo", ["build", "--release"], in: source)?.at("target/release/rg")
}
```

This is no analysis of the program's IR, as differentiation is. Differentiation makes new code from code.
A build runs code and remembers what it answered. It needs two facts from the compiler: what a function may
touch, and the digest of its code with all that it calls.

## What it does

- **Ask for a value and only what it needs runs.** A step can look at an answer before it decides what to ask next.
  A graph that must be known in advance is the reason for Buck2's `dynamic_output`.
- **Stop early.** When a step runs again and gives the same bytes, nothing above it runs.
- **Keep content, not recipes.** The name of a tree is the digest of its bytes. Nix by default names it by its recipe,
  so a comment in a low package builds everything above it again.
- **Outside programs are confined.** `run` shows a program its inputs and one folder to write. Reading anything else
  fails. The answer says what was read.
- **Share.** A digest that another machine already has is fetched and not made. A signature says who made it.
- **A machine is a value too.** `machine(...) -> Tree` gives the programs, files and services. Switching to it is one step
  with a write grant, and the last ones are kept to go back to.
- **It answers questions.** `why(tree)`, `what_changed(a, b)`, `who_needs(tree)` are rows in the session.

## What exists

`memo` (questions with recorded reads), `roots` and the confined runner (what a run may see), `digest`, `blake3`,
`sha256`, `ed25519`, `zstd`, `tar`, `http`, `tls`, `git-fetch`, `glob`.

## What is missing

1. `store`: trees named by their digest, written once, with roots, collection of what nothing needs, and equal files
   kept once.
2. `memo` on disk and between machines. Its fingerprints hold only within one program today.
3. `run`: an outside program as a step, over the confined runner. On macOS also what the linker and Xcode read.
4. `nar`: Nix's archive format. It is small.
5. `machine`: programs on the path, files at home, services, settings, and the switch.

## The way there

Do not write nixpkgs again. It is more than 100,000 recipes and the work of many people for twenty years.

1. **Use its results.** Its cache serves a signed list of references and a zstd archive for each package. Read those
   without Nix. A lock names each path. Programs still find their libraries under `/nix/store`, so that folder stays
   while the Nix program goes.
2. **Build our own code** with functions as above. No outside recipes are needed.
3. **Set up one machine**, beside what is there: compare the tree with the present one until nothing differs, then switch.
4. **Replace programs** where ours is better, one at a time.

What stays hard: outside C and C++ projects each have their own build. Take them prebuilt for as long as that works.
