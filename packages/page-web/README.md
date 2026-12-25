# Run the Blaze homepage

The page is a preview. Building it leaves the published site alone.
From the repository root on macOS, use a native build of this checkout so the
REPL can use the confined runner. Refresh the [package directory](/packages/page-directory/README.md)
after changing package membership. A change inside an existing package can also
change an answer on the page. Check both inputs before building the WebAssembly
module, which embeds the [source counts](/packages/page-lessons/README.md).

```sh
set -e -o pipefail
(cd compiler && zig build)
export PATH="$PWD/compiler/zig-out/bin:$PATH"
blaze repl < packages/page-directory/index.repl | sed -n '/^packages\//p' | diff -u packages/page-directory/src/index.txt -
blaze eval - < packages/page-directory/links.repl
blaze eval - < packages/page-lessons/census.repl | sed -n 's/^row //p' | diff -u packages/page-lessons/src/snapshot.csv -
out=packages/page-web/dist
mkdir -p "$out"
blaze test packages/page
blaze build packages/page-wasm --target wasm32-unknown-unknown --opt speed -o "$out/page.wasm"
blaze eval 'println!("{}", page::html());' | sed '${/^()$/d;}' > "$out/index.html"
blaze build packages/page-hill --target wasm32-unknown-unknown --opt size -o "$out/hill.wasm"
cp packages/page-web/*.js packages/site-prototype/blaze-mono.woff2 "$out"
```

Serve only the files in `dist` over HTTP on localhost. The page needs
WebAssembly SIMD and WebGL 2 for all scenes. The impeller, hillside, linen
and four block illustrations prefer a shared hardware WebGPU device where
available. No package manager is involved.
The last line removed by sed is the unit result printed by the REPL.

## Where things live

- [page](/packages/page/src/lib.bl) supplies the document. Its tests check navigation,
  the sole script, the directory and representative scene output against the frame budget.
- [page-wasm](/packages/page-wasm/src/app.bl) owns controls, state, timing decisions and
  drawing. The browser sends pointer coordinates, UTF-8 bytes and control values.
  The module has no imports. Read a frame before the next call, since the buffer
  is reused and a memory allocation can invalidate a host view.
- [page-hill](/packages/page-hill/README.md) owns particle buffers in a second
  module loaded when the hill enters view.
- [page-cad](/packages/page-cad/src/shader.bl) emits the impeller's field,
  lighting and accumulation passes. Its WebGPU path uses the shared
  [fullscreen pass](/packages/gpu/src/fullscreen.bl). The vertex and
  texture-copy functions run as typed code on the CPU in tests. The GPU
  package emits their WGSL into the same module as the field shader.
  To catch a flipped image, test an asymmetric texture and compare every
  texel. Check the displayed blade count and
  twist after dragging, both on WebGPU and on WebGL 2. Disable both to test
  the interactive Blaze SVG drawing. The idle queue can start compilation
  for a prepared canvas before scrolling to it. Leave it offscreen and
  verify that it submits no draw commands.
- [shim.js](/packages/page-web/shim.js) forwards browser input and applies returned
  markup and attribute changes. Its WebGPU and WebGL adapters bind the browser's GPU
  APIs. Keep shader sources, geometry, search and application state in Blaze.
  The document declares labels, delays, reset behavior and transition parameters.
  Pass raw key names, bounds, wheel deltas and display limits to Blaze. A binding
  must never infer application state by reading a rendered label. Verify a change
  against the same sequence of inputs at both phone and desktop widths, including
  the frame after a resize and the first frame after restoring the graphics context.
  Declare the graphics adapter, pointer capture area, leave events and idle
  preparation in [the page](/packages/page/src/document.bl) with `data-render`,
  `data-pointer`, `data-leave` and `data-prepare`. The bridge passes surface
  numbers through to WebAssembly without choosing behavior from them.
  Compare motion across multiple refresh intervals, including drags and idle
  frames. Check reduced motion, touch scrolling and a return from offscreen.
  Count actual GPU submissions on the preferred device and exercise the
  fallback separately. A matching image can hide a failed shader.
- [device.js](/packages/page-web/device.js) acquires the shared WebGPU device.
  Blaze emits WGSL and GLSL from the same lighting models for the
  [cloth](/packages/page-wasm/src/display/shader.bl) and
  [blocks](/packages/page-diagrams/src/light.bl). The browser binds those
  programs to the mesh and render targets. Physics still runs in WebAssembly.
  The watch strings use SVG with retained labels. Only the inset camera
  uses the sea renderer, with its own frame limit.
- [page-diagrams](/packages/page-diagrams/src/scene.bl) supplies the four block
  illustrations. Compare the canvas pixels after settling, in light and dark
  mode. Exercise the switches, restart the race, change the mask and switch
  between rows and columns. The browser binds the mesh and the shadow texture.
- [page-directory](/packages/page-directory/README.md) indexes real packages.
  Regenerate its index after adding packages. The editor demo uses that index
  for its [source counts](/packages/page-lessons/README.md) and supports a bounded set of queries.

## Check a change

Compare against the original Blaze Plain prototype at 390, 768, 1280 and 1440
CSS pixels after the font and package shelf load. Compare the rounded bounding
rectangles of `header, header h1, header .lead, header nav, main > section, footer, .stage, h2`.
Check moving content separately in both color schemes and with reduced motion.
The prototype scripts are not needed at build time or in the browser.

Compare the first reduced-motion ocean frame at both widths. The trail and
breaking waves should already be visible. Each lens prepares its own textures
from the setup passes in [the Blaze graph](/packages/page-ocean/src/graph.bl).
Drawing a second lens must leave the ship's clock and sea origin alone.

Check the install command at phone and tablet widths, including both sides
of the layout breakpoint. The whole command should be visible with no
horizontal scrolling. Wrapping is visual so Copy still receives a single line.

Raise wind to 30 and switch the crew count to 40. Go aboard and check the helmsman's
ranked jobs. Return with Escape, select another sailor, then tap the sea to return.
A drag rotates the ship without selecting a sailor. Change a relation,
submit a rename and inspect the draft. Toggle Photos, change gravity, switch the
hill from GPU to CPU, tear and rehang the fabric, rotate the impeller, drag both
map pins and close a street. Open Plop. Check the mouse or touch hint, the
highlighted game and the address. Switch to Sandbox and check that Start again
is hidden. Back closes the gallery and restores focus to the tile. Forward
reopens the game. Escape closes it. Opening a game link directly and closing it
must leave the user on the page. Search for
`shortest path` and check the [route](/packages/route/src/lib.bl) link.

Switch the project between Text and Calls. Compare the label positions
throughout the transition, including reversal partway through. Delete
`total` and check that the three callers regroup and each reports the
missing definition. Repeat with reduced motion and expect no movement.
Blaze supplies the transitions and stable IDs. The browser measures their
layout and animates each change.

Check the [stage](/packages/page-mixer/src/stage.bl) separately from the mixer.
Gallery previews stay silent. After the first press, check the project
tabs, permission switches, sliders and game events. Leave a scene, hide
the tab and return to check that no sound is stuck on.

Press Play in the mixer to start both channels. Compare each side alone and
check that Stop returns to silence. The channel processors run the compiled
Blaze module in AudioWorklets. The bridge connects Web Audio nodes and
streams selected files from local object URLs. No file leaves the browser.
Verify loading, cue, seek, speed, pause, loop, eject and a rejected file.
Drag a dial up and right, then check Home,
End and Enter. The arrows move five units and a double-click centres the dial.
In code, arrows move by one printed step and double-click leaves the number alone.
The [Blaze controls](/packages/page/src/controls.bl) interpret the pointer travel.

The [crew](/packages/page-ship/README.md) walks between stations and moves
with its current work, the helm and the ship. The hanging diagram shows the initial watch.
It shares the ship's task selection and uses a second camera to follow the
selected sailor. Switching the camera leaves the main view alone.
The games use vector graphics.
The city uses the [route](/packages/route/src/lib.bl) A* search and a
[Blaze scene](/packages/page-city/src/town.bl) with WebGL 2 lighting. The
browser measures the search separately from drawing. Drag both pins, toggle
a street with Enter, and check that clearing closures restores the route.
Without floating-point render targets, the same street graph renders as SVG.
The examples include language designs. Check the features panel for tested
syntax and the boundaries of each example.
