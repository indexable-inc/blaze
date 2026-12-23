# Machine generations

Use `machine-config` for the state of a computer. A future naming pair could
be `machine` for this value and `state-machine` for the sans-IO protocol.

A shared configuration is a function that takes a mutable machine. Give each
declaration a source label. The first definition survives an identical repeat.
An incompatible repeat returns both definitions, even across function calls.

```rust
fn base(m: &mut Machine<'static, 32>) -> Result<(), Error<'static>> {
    m.set("base:1", Item::User { name: "web", uid: 700 })?;
    m.set("base:2", Item::Program { path: "bin/site", bytes: SITE })?;
    m.set("base:3", Item::Service { name: "site", program: "bin/site", user: "web" })
}
```

Paths start at the supplied root. Links are relative to their containing
directory. Supply immutable executable bytes for the target. Use `validate`
after composition to check references and reserved directories. `plan` shows
the logical changes. A switch also stops managed services before changing
their inputs and starts the wanted services last.

`Generations::<32, 3>::new(&initial)` keeps three previous values. Call
`switch(&wanted, &mut backend)`, then `resume(&mut backend)` after any
interruption. A failed attempt pins the pending target. The current pointer
changes only on success. `back` switches to the newest previous value.
For an older one, pass `previous(index)` to `switch`.

The history and pending target live in memory. Keep them across simulated
interruptions. Host operations are individually repeatable and may be visible
before publication. A process restart needs an external durable record of
the generations and intent. No live OS driver ships here.

`Backend` maps settings to string defaults on macOS and sysctl keys on Linux.
Services run one executable under a named account. Linux uses systemd so
units, account creation and sysctl configuration work on a systemd base
without shipping another supervisor. `image` gives a rootfs tar for a Linux
container. It contains only the declared files and generated configuration.
Include a base userspace in the inputs or unpack over one.

See `src/tests.bl` for a host that interrupts each operation after applying it.
