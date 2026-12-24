# Run the Blaze homepage

The page is a preview. Building it leaves the published site alone.
From the repository root on macOS, use a native build of this checkout so the
REPL can use the confined runner.

```sh
set -e -o pipefail
(cd compiler && zig build)
export PATH="$PWD/compiler/zig-out/bin:$PATH"
out=packages/page-web/dist
mkdir -p "$out"
blaze test packages/page
blaze build packages/page-wasm --target wasm32-unknown-unknown --opt speed -o "$out/page.wasm"
blaze eval 'println!("{}", page::html());' | sed '${/^()$/d;}' > "$out/index.html"
cp packages/page-web/shim.js packages/site-prototype/blaze-mono.woff2 "$out"
```

Serve only the four files in `dist` over HTTP on localhost. The page needs
WebAssembly SIMD and the cloth uses WebGL 2. No package manager is involved.
The last line removed by sed is the unit result printed by the REPL.

## Where things live

- [page](/packages/page/src/lib.bl) supplies the document. Its tests check navigation,
  the sole script, the directory and representative scene output against the frame budget.
- [page-wasm](/packages/page-wasm/src/app.bl) owns controls, state, timing decisions and
  drawing. The browser sends pointer coordinates, UTF-8 bytes and control values.
  The module has no imports. Read a frame before the next call, since the buffer
  is reused and a memory allocation can invalidate a host view.
- [page-code](/packages/page-code/src/lib.bl) shows the source of the functions it calls.
  New examples belong in a module that the lesson includes and the tests execute.
- [page-directory](/packages/page-directory/README.md) lists the real packages.
  Regenerate the index when packages or their subjects change.
- [shim.js](/packages/page-web/shim.js) connects DOM events, drawing surfaces,
  visibility and WebGL. Keep scene logic, geometry, search and shaders in Blaze.

For a browser check, change crew size and switch watch queries. Set Errors to 13
and check the one extra passenger. Drag the linen, move a pin and reset it. Turn
the impeller, close a bridge with the keyboard, start a round and search for
`shortest path`. The result links to [route](/packages/route/src/lib.bl).
Check the same actions with reduced motion enabled.
