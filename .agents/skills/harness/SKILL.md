---
name: harness
description: Load when changing harness systems, templates, views, shortcuts or offscreen captures.
---

# Harness worlds

Use [Rust builders](../../../crates/harness/harness-native-flecs/src/lib.rs) over [blaze-ecs](../../../crates/blaze-ecs/).
Keep `WorldRef` on the owning thread and within the lifetime of `World`.
Wrap registration in [checked](../../../crates/harness/harness-native-flecs/src/checked.rs).
A null system entity can leave the diagnostic in thread-local storage.

- Place a consumer in a later `Phase` than its producer when it needs the result in the same frame.
  `progress_time` in `engine.rs` runs `Update`, `Layout`, `AfterLayout`, `Resolve`, then `Draw`.
  The `reads` and `writes` methods in `system.rs` do nothing.
  Systems marked `manual` need an explicit `run_system` call.
- For missing observer events, check deferred deletion and the outer flush in the tests in `system.rs`.

## Template updates

- Declare named defaults with `PropDef` in `script.rs`. Pass the definitions and apply function to
  `WorldRef::define_template`. Follow [rows.rs](../../../crates/harness/harness-native/src/scene/widgets/rows.rs).
- Send changed values through `EntityView::set_props`. Omitted values persist per entity and template.
  To reset a value, send its default explicitly.
- Handle partial success. In `engine.rs`, valid values reach the apply function before
  `SetPropsError::Refused` returns. The `refused` mask covers the first 64 supplied entries.
  Check `more` for failures beyond them.

## Views

Trace missing rows through `ChildOf`, `Unfolded` and `Archived` before changing layout.
Register [widgets](../../../crates/harness/harness-native/src/scene/widgets/mod.rs) in dependency order.
Add [gallery examples](../../../crates/harness/harness-native-ui-prims/src/scene/examples.rs)
for new primitives. Check [row reconciliation](../../../crates/harness/harness-native-ui-view/src/lib.rs)
when a view loses children.

- Give `for_each` a dedicated parent and stable unique keys. It keeps the first duplicate
  and removes unrelated children except scroller parts and rows already leaving.
- Use `for_each_of` for mixed rows. Changing a key's prefab recreates that row.
- Inside a system, new rows arrive at the end of the system. Check reordering again
  on the next pass, when all rows exist.
- For long lists, pair `lazy_for_each` with `ui::LazyColumn`. Set `Lazy` row height to
  match the rendered rows so the visible range stays accurate.

## Bind shortcuts

In [scene bindings](../../../crates/harness/harness-native/src/scene/keys.rs), connect a `Keybind` to its action with `Does`.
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
