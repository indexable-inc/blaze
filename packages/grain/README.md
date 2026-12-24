# Grain

Simulate falling sand, water, oil, seeds, fire and stone. The caller supplies a
random draw in `[0, 1)` and decides when to step. The grid owns its storage and
does no allocation, rendering or input handling.

```blaze
let mut world = grain::Grid::<32, 24>::default();
let mut random = rng::SplitMix64::new(73);
let mut draw = || random.next_u32() as f64 / 4294967296.0;
world.pour(16, 4, 2, .Sand, 1.0, &mut draw);
world.step(&mut draw);
assert_eq!(world.cells[7][16].material, grain::Material::Sand);
```

`Grid<W, H>` has `H` rows of `W` cells. Read `cells[y][x]` with the origin at the
upper left. The outside row and column on each side form an empty margin.
`pour` fills a disk clipped to the interior. Stone replaces existing particles,
air erases, and the other materials fill empty cells according to density.

Each `step` scans from the bottom up and reverses the horizontal scan direction.
Sand sinks through fluids, water displaces oil, seeds drink adjacent water and
fire spreads through seeds and oil. A cell's `variation` travels with it and its
`life` counts remaining fire or growth. Call `clear` to restore an empty grid.
