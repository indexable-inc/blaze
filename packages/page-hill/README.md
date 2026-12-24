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
visible. The page owns the two numeric controls and three choice buttons.
The adapter forwards pointer events, reads the controls and issues WebGL calls.

With reduced motion enabled the camera stays put until dragged. Hold the
pointer over the slope to check that sand still pours, drag outside the
surface to turn it and check that switching to CPU updates the grain count.

WebGL 2 with floating-point colour buffers is needed in both modes. Switching
to CPU changes where the grains move. The surface and points are still drawn
by WebGL. To check the browser integration, switch to CPU, drag a number,
toggle each wave, pour near the centre, rotate from outside the hill, and
switch back to GPU. The label should return to 1 048 576 grains.
