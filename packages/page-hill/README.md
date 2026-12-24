# A hillside in parallel

The two waves each supply a value and a signed derivative. The product rule
combines them with the bowl. The displayed equation uses the selected rates
immediately. The camera and grains ease toward the new surface on each frame.

Run `blaze test packages/page-hill` to check all four choices of waves against
finite differences. Build the browser module from the repository root.

```sh
blaze build packages/page-hill --target wasm32-unknown-unknown --opt size -o hill.wasm
```

[The WebGL adapter](/packages/page-web/hill.js) exports `mountHill(root, url)`.
Pass the hill section and the URL of the module. Await the result and call it
with the elapsed frame time and clock time in seconds while the section is
visible. The page supplies rates through `aria-valuenow` and the three
zero-based option indices through `data-choice`. Each index starts at zero.
The adapter forwards pointer events, binds labels and issues WebGL calls.

`frame` takes the unwrapped clock in seconds. Blaze selects the waves and
device, wraps the shader clock every 97 seconds and updates the CPU label
every half second on the original clock. Control changes refresh the label
immediately. After `frame`, read `label(0)` for the equation and `label(1)`
for the count. A zero length leaves the current text in place. The browser
passes CSS dimensions, pixel density and raw pointer bounds. Blaze returns
four shader vectors followed by the canvas dimensions, vertex counts, grain
count, texture rows and the GPU initialization flag. Read this geometry before
sending timings to `budget`. A nonzero `simulate()` result points to the CPU
grains to upload. Zero selects the WebGL update pass.

Call `begin_textures()` once per new or restored WebGL context. It returns
the square texture width and asks the first GPU step to seed the new textures.
The camera, CPU grains and controls remain in the same WebAssembly instance.

With reduced motion enabled the camera stays put until dragged. Hold the
pointer over the slope to check that sand still pours, drag outside the
surface to turn it and check that switching to CPU updates the grain count.

WebGL 2 with floating-point colour buffers is needed in both modes. Switching
to CPU changes where the grains move. The surface and points are still drawn
by WebGL. To check the browser integration, switch to CPU, drag a number,
toggle each wave, pour near the centre, rotate from outside the hill, and
switch back to GPU. The label should return to 1 048 576 grains.
