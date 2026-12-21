---
name: flecs
description: Load when changing harness entities, queries, systems, observers or reactive templates.
---

# Harness worlds

Use the Rust builders in [harness-native-flecs](../../../crates/harness/harness-native-flecs/src/lib.rs).
They run on [blaze-ecs](../../../crates/blaze-ecs/). There is no Flecs script parser here; [script.md](script.md) is the upstream language, for reading old `.flecs` files.
For views, see [flecs-ui](../flecs-ui/SKILL.md). For site pages, edit [blaze-site-gen](../../../crates/blaze-site-gen/src/lib.rs).

## Registration and execution

Paths below start in `crates/harness/harness-native-flecs/src/`.

- Keep the owning `World` alive and pass a borrowed `WorldRef` on its owning thread.
  Check the pointer and lifetime requirements in `world.rs` before using `WorldRef::from_ptr`.
- Wrap registration in `checked` from `checked.rs` and propagate its error.
  A failed system registration can return a null entity and leave a thread-local diagnostic.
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
