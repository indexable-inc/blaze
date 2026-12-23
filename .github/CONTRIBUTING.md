# Contributing

The long version is [docs/contributing.md](../docs/contributing.md). The short one:

```
git clone https://github.com/indexable-inc/blaze
cd blaze/compiler
zig build           # the compiler, in Zig 0.17.1
zig build quick     # what a pull request must pass
zig build test      # all tests; main runs them on macOS, Linux and Windows
```

- Add a reduced case that fails before your change and passes after.
- Say in the pull request what you ran and on which platform.
- Credit anyone whose idea, diagnosis or patch the change carries with a `Co-authored-by:`
  trailer: [docs/contributing.md](../docs/contributing.md#credit).
- Contributions are accepted under MIT OR Apache-2.0, the project's licence.

Security problems go through [SECURITY.md](SECURITY.md), not public issues.
