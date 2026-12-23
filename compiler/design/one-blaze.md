# One Blaze, without editions

Decided. Not built. Today there are `blaze-2026.11` and `blaze-2027`. Both names go when every package here has moved.

Rust has editions because nobody can rewrite the code of everybody. We can: the compiler knows what each name means, so it can move a program to the next form. So there is one Blaze, the one that this compiler reads. A model has one language to know, and the compiler has no old branches.

## Rules

1. **The ending says the language.** `.rs` is Rust, with the Rust edition that its package names. `.bl` is Blaze.
2. **A project names a release, once, at its root.** `blaze: "20261222.2"` in `project.bl`: a date and a counter. It fixes the compiler, the language and all our packages together. No package repeats it. This repository has no such line, because its compiler stands beside its code.
3. **A change that breaks code brings its rewrite.** It is in the same commit as the change, with a test that takes the old form to the new one. A change without a rewrite is not merged.
4. **`project.upgrade(release)` runs the rewrites in between, in order.** The result is an ordinary diff. The program is checked before and after.
5. **A rewrite never guesses.** Where the meaning could differ, it writes the form that keeps the old meaning. If there is none, it stops at that place and asks, with the possible answers as rows.
6. **The same spelling never gets a new meaning in one step.** First the old form is refused, with a rewrite. A later release may give the spelling its new meaning. So old code never runs with another meaning in silence.
7. **Code of others is rewritten when it is fetched.** The result is kept by the digest of the source and the release. If a rewrite needs an answer, the build says which package and which place. The old release can still build that package alone.

## What it costs

A fix of the compiler cannot be taken without the changes of the language since then. That is fair only while upgrades are cheap, so the number of places where an upgrade had to ask is a number that we watch.

A rewrite is kept as long as a release from before it can be upgraded from. Releases older than a year may need two steps, through a release in between.

## Order

1. Move every package here to `blaze-2027`. No package names an edition. `older` at the end of `project.bl` lists
   those that are not moved, one name a line. The upgrade tool takes the name of a package out of that list in the
   same commit as it changes the code, and never writes a `package.bl`. The list only shrinks. When it is empty,
   delete the field from the compiler. Delete `blaze-2026.11` from the compiler.
2. The rewrites and `project.upgrade`. The move from `blaze-2027` to no name is the first one.
3. Remove the name: `.bl` is Blaze, and each `isBlaze` or `== .blaze2027` in the compiler becomes one question, "Rust or Blaze".
4. The release line, and rule 7.
