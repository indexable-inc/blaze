# Harness

- Keep each `WorldRef` on its owner's thread and within its `World` lifetime.
- Wrap system registration in `harness_native_flecs::checked` to catch thread-local errors.
- Register [widgets](harness-native/src/scene/widgets/mod.bl) in dependency order.
  Add [gallery examples](harness-native-ui-prims/src/scene/examples.bl) for new primitives.
- After scene changes, run [scenes_load](harness-native/src/app.bl) headless.
  Add new prefab names to its checks. A missing prefab leaves a bare node.
- Use a private `HARNESS_HOME` and [offscreen captures](harness-native/src/shot.bl).
  Never activate windows or send system input on the user's machine.
  Stop the private daemon before replaying a recording. Inspect captures at pixel scale.
