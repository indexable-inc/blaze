---
status: plan
summary: "Loaded code as an owned value: Code<F> holds machine code that was built apart and can be replaced while the program runs. What makes unloading safe, what the compiler supplies, and how hot reload is an ordinary library on top."
date: 2026-12-23
phase: unstarted
---
# Code that is loaded, called and replaced

```rust
// game/src/lib.rs: the part that changes
#[blaze::module]
pub fn step(world: &mut World, input: Input) / {alloc, panic} { .. }

// the program that stays
let mut game = Live::<fn(&mut World, Input)>::open("game", "step")?;
loop {
    game.refresh();                       // between frames
    game.call((&mut world, read_input()))?;  // Err when it panicked
}
```

## The one new thing

`Code<F>` is an owned value: machine code with the type `F`, a function type with its row of effects. A call borrows it.
To replace or drop it needs `&mut` or the value itself, so the borrow checker already proves that nobody runs it then.
When to reload, what to keep and how to go back are decisions of a library. `Live<F>` is one such library, and a small one.

## Why unloading is safe

A plugin in a shared library breaks because something still points into it after it is gone. Each way is closed by a rule
that the compiler checks when it builds the module or the program that loads it.

| What could still point into the module | Rule |
|---|---|
| a `&'static str`, a function pointer, a vtable, a closure in the data that both share | a type in `F` may not hold, at any depth, a `'static` borrow, a function pointer, a `dyn` or a raw pointer. The error names the field. `Vec`, `String` and `Box` of plain data are fine: both sides use the same allocator |
| a thread, a callback of the system, a destructor of a thread local | the row of a module function may not have `io` or `state` unless the caller hands in the capability, and no capability for threads can be handed in |
| a panic that crosses the border | the module's entry stops it and gives it back as an error. The old code stays usable |
| a borrow of an argument that the function kept | the ordinary rules for `F`: its signature says so, or it did not keep it |

These rules hold for safe code. A module with `unsafe` can break them, so `Code` is protection against mistakes. Code from
someone you do not trust runs in WebAssembly or behind the [sandbox verifier](formal-verification.md).

## What loading checks

The module carries a description of its entry: the function type, its row, and for each type in it the name, size, alignment
and fields with their offsets, at every depth; and the version of the compiler and its library. The program compares it
with its own before any call. A difference is an error that shows both sides (`World.speed: f32 at 8, the program has f64`),
never a call.

## State that outlives its type

A module may keep its own state in a value that the program holds without looking inside. On reload the new module
gets the old bytes with the old description, and copies fields by name. A new field takes the value that its declaration
gives (`lives: u32 = 3`). A new field without one, or a field whose type changed, is an error that names it, and the old
code goes on running.

## Where the bytes come from

First version: `blaze build` writes a module as a shared library and the program opens it under a fresh name. The system
then supplies unwinding, debugging and unloading. Later the compiler hands over code from memory, as its tests do today
(`compiler/src/codegen/jit.zig`), with the same `Code<F>`. A release build can seal a module: the same source is linked in,
`Code<F>` is a direct call, and the optimizer inlines it.

## Cost

One indirect call for each call of `F`. So give a module whole systems, never single entities: the loop is inside, compiled
with everything it needs. In a component world the world owns the data and a module holds systems that declare what
they read and write.

## Later

- The REPL: a function that a session defines again is the same problem.
- Several modules at once, where one calls another: only through the program, so that each can go alone.
- iOS and consoles forbid new code at run time. There a module is always sealed.
