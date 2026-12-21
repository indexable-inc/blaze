---
name: flecs-ui
description: Load when changing harness views, shortcuts, themes or offscreen captures.
---

# Harness views

Start in [crates/harness/](../../../crates/harness/). Use [flecs](../flecs/SKILL.md) for system ordering and template updates.

## Choose the owner

- Keep session state in `harness-native-model/src/lib.rs`. Trace a missing row through
  `ChildOf`, `Unfolded` and `Archived` before changing layout.
- Compose widgets in `harness-native/src/scene/widgets/`. Register builders in dependency
  order in its `mod.rs`. Put shared sizes and colors in `harness-native/src/scene/tokens.rs`.
- Check `harness-native-ui-prims/src/scene/prims.rs` before adding a primitive.
  Use `ui::Words` for wrapping, `ui::Line` for one line and `ui::Lead` to shrink first.
  Add a gallery example in the same directory's `examples.rs` for a new primitive.

## Bind rows

Use `View::part` in `harness-native-ui-view/src/lib.rs` to update named children.

- Give `for_each` a dedicated parent and stable unique keys. It keeps the first duplicate
  and removes unrelated children except scroller parts and rows already leaving.
- Use `for_each_of` for mixed rows. Changing a key's prefab recreates that row.
- Inside a system, new rows arrive at the end of the system. Check reordering again
  on the next pass, when all rows exist.
- For long lists, pair `lazy_for_each` with `ui::LazyColumn`. Set `Lazy` row height to
  match the rendered rows so the visible range stays accurate.

## Bind shortcuts

In `harness-native/src/scene/keys.rs`, connect a `Keybind` to its action with `Does`.
Add `When` to restrict the context. In `harness-native/src/keys.rs`, `find` prefers the
first matching active context, then the latest binding at that rank. Global bindings rank last.
Handle new actions in `harness-native/src/app/keys.rs`.

## Check without taking focus

- Run the headless `scenes_load` test in `harness-native/src/app.rs` after scene changes.
  Add new prefab names to its checks. A missing prefab can render as a bare node.
- Never activate a window or inject system input on the user's machine.
  Use a private `HARNESS_HOME` to avoid capturing live sessions. For replay, point
  `HARNESS_NATIVE_SHOT_FIXTURE` at a recorded world and leave its daemon stopped.
  Set `HARNESS_NATIVE_SHOT=out.png` for offscreen output. Use `HARNESS_NATIVE_GALLERY=1`
  for examples or `HARNESS_NATIVE_SHOT_HOVER=x,y,t` for a hover at time t in seconds.
  See `harness-native/src/shot.rs` for capture options. Inspect the image at pixel scale.
