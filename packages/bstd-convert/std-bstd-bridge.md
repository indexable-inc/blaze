# Moving Rust callers to Blaze packages

## Today

Use the [conversion catalog](/packages/bstd-convert/src/catalog.rs)
and [allocator bridge](/packages/own/src/bridge.rs) as the starting
point for a checked migration. As [bstd splits](/packages/bstd/packages.md), point each
mapping at the package that owns the algorithm. Keep a single implementation
for both editions. The adapter types require the `std` feature of `blaze-own`.
Use [`blaze_runtime::mem::scratch_frame`](/packages/runtime/src/mem.rs) for a bounded frame.

## Order of changes

1. Replace a dependency and remove its grant only when no other caller
   needs it. A Rust caller can keep its entry point and use a heap adapter.
2. Move protocol and storage logic behind explicit inputs and outputs.
   Keep the adapter at the edge so simulation can run the same code.
3. Thread allocator, file, clock and network parameters back through the
   callers to the entry point. Remove the adapters before switching editions.

Apply only changes the compiler can verify. For each remaining use of
ambient state, report its location, what it requires and which choice
the caller must make.
