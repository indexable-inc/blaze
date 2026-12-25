# A hillside in parallel

The two waves each supply a value and a signed derivative. The product rule
combines them with the bowl. The displayed equation uses the selected rates
immediately. The camera and grains ease toward the new surface on each frame.

Run `blaze test packages/page-hill` to check all four choices of waves against
finite differences. Build the browser module from the repository root.

```sh
blaze build packages/page-hill --target wasm32-unknown-unknown --opt size -o hill.wasm
```

[The browser adapter](/packages/page-web/hill.js) exports `mountHill(root, url)`.
Pass the hill section and the URL of the module. Await the result and call it
with the elapsed frame time and clock time in seconds while the section is
visible. The page supplies rates through `aria-valuenow` and the three
zero-based option indices through `data-choice`. Each index starts at zero.
The adapter forwards pointer events, binds labels and submits graphics work.
The [Blaze shader emitter](/packages/page-hill/src/shaders.bl) uses the same
expressions for the two graphics APIs. Shader 11 is one WebGPU module.
Parts 0 through 10 supply the WebGL 2 fallback.

`frame` takes the unwrapped clock in seconds. Blaze selects the waves and
device, wraps the shader clock every 97 seconds and updates the CPU label
every half second on the original clock. Control changes refresh the label
immediately. After `frame`, read `label(0)` for the equation and `label(1)`
for the count. A zero length leaves the current text in place. The browser
passes CSS dimensions, pixel density and raw pointer bounds. Blaze returns
four shader vectors followed by the canvas dimensions, vertex counts, grain
count, texture rows and the GPU initialization flag. Read this geometry before
sending timings to `budget`. A nonzero `simulate()` result points to the CPU
grains to upload. Zero selects the graphics device's update pass.

Call `begin_textures()` once per new or restored device. It returns the
square grid width and asks the first GPU step to seed the grains.
The camera, CPU grains and controls remain in the same WebAssembly instance.

WebGPU dispatches `workgroups()` groups of 128 threads. Each thread reads
and writes just its own position and velocity in one storage buffer. A
separate render pass reads that buffer after compute finishes. The canvas
uses one-pixel points or six vertices per square for larger grains, selected
by `grain_vertices()`. WebGL advances the same grid between two textures.

With reduced motion enabled the camera stays put until dragged. Hold the
pointer over the slope to check that sand still pours, drag outside the
surface to turn it and check that switching to CPU updates the grain count.

Without hardware WebGPU, the demo needs WebGL 2 with floating-point colour
buffers. Switching to CPU changes where the grains move. The same device
still draws the surface and points. To check the integration, switch to CPU, drag a number,
toggle each wave, pour near the centre, rotate from outside the hill, and
switch back to GPU. The label should return to 1 048 576 grains.
