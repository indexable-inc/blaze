---
status: plan
summary: "Loaded code as an owned value: Code<F> holds machine code that was built apart and can be replaced while the program runs. What makes unloading safe, what the compiler supplies, and how hot reload is an ordinary library on top."
date: 2026-12-23
phase: partial
built: [packages/live, compiler/src/rust/mono/module.zig, compiler/src/project/live.zig]
---
# Code that is loaded, called and replaced

## Today

On macOS for ARM64, `blaze build` writes `target/blaze/PACKAGE.FUNCTION.dylib` for each `#[blaze::module]` function of a
package's library. Every other target refuses it. [`packages/live`](../../../packages/live/README.md) has
`Code<F>` and `Live<F>`, and [the example game](../../../packages/live-game/README.md) uses them. Not built: state that
outlives its type, code from memory, and sealed modules.

```rust
// game/src/lib.rs: the part that changes
#[blaze::module]
pub fn step(world: &mut World, input: Input) { .. }

// the program that stays
let mut game = Live::<fn(&mut World, Input)>::open("game", "step")?;
loop {
    game.refresh();                       // between frames: Same, New or Failed(reason)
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
| a `&'static str`, a function pointer, a vtable, a closure in the data that both share | a type in `F` may not hold, at any depth, a `'static` borrow, a function pointer, a `dyn` or a raw pointer, and [no borrow at all where the module can write](#borrows). The error names the field. `Vec`, `String`, `Box`, `VecDeque` and `BTreeMap` of plain data are fine: both sides use the same allocator |
| a thread, a callback of the system, a destructor of a thread local | [no function in the module's image](#effects) may do I/O, start a thread, register a callback or use a static that can change. The error has the calls that lead there |
| a panic that crosses the border | [the program raises it](#one-runtime) and `Code::call` catches it. It comes back as an error, and the code stays usable |
| a borrow of an argument that the function kept | the ordinary rules for `F`: its signature says so, or it did not keep it |

These rules hold for safe code. A module with `unsafe` can break them, so `Code` is protection against mistakes. Code from
someone you do not trust runs in WebAssembly or behind the [sandbox verifier](formal-verification.md).

### Borrows

A lifetime in the type does not say whose memory a borrow is of, because a constant fits every lifetime:

```rust
#[blaze::module]
pub fn step(name: &mut &str) { *name = "text"; }        // in the module's constants
#[blaze::module]
pub fn name(world: &World) -> &str { "text" }           // the same
```

Both would leave the program with a pointer into code that is gone. So the result holds no borrow, and neither does what
is behind `&mut` or a cell. What the module only reads may hold borrows: `fn(&str)`, `fn(Look<'_>)`.

An empty `HashMap` points to a constant of the code that made it, so a type of an entry cannot hold one.

### Effects

The design asked for a row without `io` and `state`. The row cannot decide this: `state` is in the row of nearly all code
that uses a `Vec`, since a cast of a pointer counts, and a call through a pointer has every effect. So the compiler
looks at the whole image, where it knows each function. It refuses a C function that others can notice or that it does not
know, assembly, linked C code, a thread-local and a static that can change. This also counts code that is never called.
It leaves out `HashMap::new` (random keys of the thread), `catch_unwind`, `println!` and the clock. The program does those
and passes the result in.

So an entry needs no row. One without `state` is refused even for `for i in 0..8` in a debug build: std's check of the
range can panic, and the text of that panic is made with a write through a raw pointer. `x.clamp(1, 5)` fails the same way.

### One runtime

A module has no allocator and no panic of its own. It leaves six symbols open (`given` in `module.zig`), and
`packages/live` writes the addresses of the program's functions there before it calls anything. So there is one
allocator, whichever a program chose, and a panic is one of the program. The design had the entry catch it. But std's
way to panic has thread-locals, and dyld keeps an image that has them, so such a module would never leave memory.
A module with its own `#[global_allocator]`, or with `panic = "abort"`, is refused.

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
