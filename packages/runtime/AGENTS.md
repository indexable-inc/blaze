# Runtime

- The driver must never import a capability to construct it. Pass startup authority to native constructors and check the world’s offers before exposing its effects.
- Keep the allocator that grew a `cap::Vec` alive through teardown, including exits through `?`. Across helpers, use `BrandedAlloc::scope` and `BrandedVec`. Check indices separately.
- For text templates, check the constant parser in `packages/text/src/template.bl`. Check selection and borrowing in [ownership.zig](/compiler/src/rust/tests/ownership.zig).
- Keep tests that need a capability with [entry](/packages/entry/AGENTS.md). Core tests exercise the driver directly.
