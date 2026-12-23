---
name: harness
description: Harness systems, templates, views, shortcuts or offscreen captures.
---

# Harness worlds

Use [Rust builders](../../../packages/harness/harness-native-flecs/src/lib.rs) over [blaze-ecs](../../../packages/ecs/). Keep `WorldRef` on its owning thread within `World` lifetime. Wrap registration in [checked](../../../packages/harness/harness-native-flecs/src/checked.rs) to catch thread-local diagnostics for null system entities.

- For a dependency within one frame use a later `Phase`. In `engine.rs`, `progress_time` runs Update → Layout → AfterLayout → Resolve → Draw. In `system.rs`, `reads` and `writes` do nothing. Start a `manual` system with `run_system`.
- When an observer event is missing, inspect deferred deletion and outer flush in `system.rs` tests.

## Template updates

- Pass named `PropDef` defaults from `script.rs` and apply function to `WorldRef::define_template` as in [rows.rs](../../../packages/harness/harness-native/src/scene/widgets/rows.rs).
- `EntityView::set_props` keeps the values you omit, per entity and template. To reset one, pass its default.
- `engine.rs` applies valid entries before `SetPropsError::Refused`. Inspect `refused` for the first 64 entries and `more` beyond.

## Views

- When rows are missing, check `ChildOf`, `Unfolded`, `Archived` and [reconciliation](../../../packages/harness/harness-native-ui-view/src/lib.rs) before layout.
- Register [widgets](../../../packages/harness/harness-native/src/scene/widgets/mod.rs) in dependency order. Add [gallery examples](../../../packages/harness/harness-native-ui-prims/src/scene/examples.rs) for new primitives.
- `for_each` needs a dedicated parent and stable unique keys. It keeps the first duplicate and removes unrelated children except scroller parts and departing rows.
- For mixed rows use `for_each_of`. A changed prefab recreates the row. New rows appear at system end, so recheck ordering next pass.
- For long lists use `lazy_for_each` with `ui::LazyColumn`. Match `Lazy` height to rendered rows.

## Bind shortcuts

[Scene bindings](../../../packages/harness/harness-native/src/scene/keys.rs) connect `Keybind` to action via `Does`, restricted by `When`. In `harness-native/src/keys.rs`, `find` prefers first matching active context, then latest binding at that rank. Globals last. Handle actions in `harness-native/src/app/keys.rs`.

## Check without taking focus

- Run the headless test `scenes_load` in `harness-native/src/app.rs` after scene changes. Add new prefab names to its checks: a missing prefab renders as a bare node.
- Never activate windows or inject system input on the user's machine. Use private `HARNESS_HOME` to exclude live sessions. Replay with `HARNESS_NATIVE_SHOT_FIXTURE` pointing at a recorded world and its daemon stopped.
- Capture offscreen with `HARNESS_NATIVE_SHOT=out.png`. Add `HARNESS_NATIVE_GALLERY=1` for the examples and `HARNESS_NATIVE_SHOT_HOVER=x,y,t` (seconds) to hover. See `harness-native/src/shot.rs`. Inspect at pixel scale.
