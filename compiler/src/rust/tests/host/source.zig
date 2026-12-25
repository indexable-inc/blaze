const bridge = @import("../../host/bridge.zig");
const std = @import("std");
const builtin = @import("builtin");
const Unit = @import("../../package/units.zig").Unit;
const S = []const u8;
const A = std.mem.Allocator;
const Runner = @import("../../host/mod.zig").Runner;
const server = @import("../../host/server.zig");
const Cache = @import("../../host/cache.zig").Cache;
const Image = @import("../../host/cache.zig").Image;
const modules = @import("../../host/modules.zig");
const expansion = @import("../../host/expansion.zig");
const batch = @import("../../host/batch.zig");
const fs = std.fs;

test "rust.host supervised fixture" {
    const t = std.testing;
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const root = t.environ.getPosix("BLAZE_HOST_FIXTURE") orelse return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var runner = Runner{
        .reads = &.{try fs.path.join(a, &.{ root, "dependency" })},
        .io = t.io,
        .worker = try fs.path.join(a, &.{ root, "worker" }),
    };
    const image = try fs.path.join(a, &.{ root, "script.dylib" });
    const src = try fs.path.join(a, &.{ root, "src" });
    const out = try fs.path.join(a, &.{ root, "out" });
    const build_root = try fs.path.join(a, &.{ src, "build.rs" });
    try std.Io.Dir.cwd().writeFile(t.io, .{ .sub_path = build_root, .data = "fn main() {}" });
    var records = t.tmpDir(.{});
    defer records.cleanup();
    var cache = Cache{ .arena = a, .runner = runner, .store = records.dir };
    const script = Unit{
        .package = .{ .dir = src, .name = "example", .version = "1.0.0" },
        .target = .{ .name = "build", .path = "build.rs", .kind = .build },
        .crate_name = "build",
        .root = build_root,
        .edition = .rust2021,
        .features = &.{},
        .cfgs = &.{},
        .env = &.{},
        .run_env = &.{},
        .dependencies = &.{},
        .build_script = null,
        .host = true,
        .harness = false,
    };
    var helper = script;
    helper.target.kind = .lib;
    helper.package.dir = runner.reads[0];
    var build = script;
    build.dependencies = &.{.{ .unit = 0, .extern_name = "helper" }};
    const units = [_]Unit{ helper, build };
    const keys = try modules.plan(a, t.io, &units, &.{ null, null });
    const given = [_]?Image{
        null,
        .{
            .module_id = keys[1],
            .run = keys[1],
            .library = image,
            .reads = runner.reads,
            .source = src,
            .runtime = .{
                .out_dir = out,
                .cargo = "/tools/build",
                .rustc_probe = "/tools/probe",
                .rustdoc = "/tools/docs",
                .jobs = 1,
                .debug_info = true,
                .opt_level = .@"0",
                .profile = .debug,
                .rustflags = &.{},
            },
        },
    };
    const Session = @import("../../session.zig").Session;
    const Plan = @import("../../session.zig").Plan;
    var target = script;
    target.target.kind = .lib;
    target.build_script = 1;
    var unused = build;
    unused.package.dir = "undeclared";
    const plan_units = [_]Unit{ helper, build, unused, target };
    const plan_images = [_]?Image{ null, given[1], null, null };
    var plan = try Plan.init(a, &plan_units, &.{3});
    try plan.prepareHost(a, &cache, &plan_images);
    try plan.prepareHost(a, &cache, &plan_images);
    const result = plan.scripts[1].?;
    try t.expectEqual(1, cache.executions);
    try t.expect(plan.scripts[2] == null);
    var fresh = Cache{ .arena = a, .runner = runner, .store = records.dir };
    try plan.prepareHost(a, &fresh, &plan_images);
    try t.expectEqualDeep(result, plan.scripts[1].?);
    try t.expectEqual(0, fresh.executions);
    const Fixture = struct {
        fn read(_: A, _: S) !S {
            return "#[cfg(confined)] pub struct Included;";
        }
    };
    var session = try Session.init(a, &.{});
    const crate = (try plan.next(&session, Fixture.read)).?;
    try t.expectEqual(1, std.mem.countScalar(@import("../../names/defs.zig").Kind, crate.rows.items(.kind), .struct_));
    try t.expect(try plan.next(&session, Fixture.read) == null);
    try t.expectError(error.HostPlanAlreadyStarted, plan.prepareHost(a, &fresh, &plan_images));
    plan = try Plan.init(a, &plan_units, &.{3});
    const span: bridge.Span = @fromBackingInt(1);
    const loc = server.Location{
        .start = 0,
        .end = 1,
        .file = "caller.rs",
        .local = null,
        .parent = null,
        .source = span,
        .line = 1,
        .column = 1,
        .context = 0,
    };
    const item = try expansion.fixtureInput(a, "pub struct Owner;");
    const request = batch.Request{ .index = 0, .globals = @splat(span), .spans = &.{loc}, .input = item };
    var attr = request;
    attr.index = 1;
    attr.attribute = try expansion.fixtureInput(a, "mode = 42u32");
    var bang = request;
    bang.input = try expansion.fixtureInput(a, "r#type::path([1u8])");
    const client = try fs.path.join(a, &.{ root, "client.dylib" });
    const scratch = try fs.path.join(a, &.{ root, "macros" });
    const calls = [_]batch.Request{ request, attr, bang };
    const packet = try batch.encode(a, &calls, src, scratch, runner.reads, &.{});
    const ran = try runner.expand(a, client, src, scratch, &.{}, packet);
    var frames: [calls.len]S = undefined;
    for (try batch.answers(a, ran.stdout, &calls), &frames) |answer, *frame| {
        const group = answer.expanded.diagnostics;
        try t.expectEqual(2, group.len);
        try t.expectEqualStrings("generated", group[0].message);
        try t.expectEqual(0, group[1].parent.?);
        frame.* = answer.expanded.frame;
    }
    try expansion.checkGenerated(a, &frames);
    try std.Io.Dir.cwd().writeFile(t.io, .{ .sub_path = try fs.path.join(a, &.{ out, "result" }), .data = "changed" });
    try t.expectError(error.ChangedHostOutput, plan.prepareHost(a, &fresh, &plan_images));
    const path = try fs.path.join(a, &.{ helper.package.dir, "edited.rs" });
    try std.Io.Dir.cwd().writeFile(t.io, .{
        .sub_path = path,
        .data = "pub fn changed() {}",
        .flags = .{ .exclusive = true },
    });
    try t.expectError(error.StaleHostModule, plan.prepareHost(a, &cache, &plan_images));
    const applied = try result.apply(a, script);
    try t.expectEqualStrings("confined", applied.cfgs[0]);
    try t.expectEqualStrings("confined", result.ordered[0].cfg);
    try t.expectError(
        error.HostMemoryExceeded,
        runner.run(a, image, src, out, &.{.{ .name = "CASE", .value = "memory" }}),
    );
    try t.expectEqualStrings("the limit of 256 MiB of memory", runner.diagnostic);
    try t.expectError(
        error.HostTimeExceeded,
        runner.run(a, image, src, out, &.{.{ .name = "CASE", .value = "timeout" }}),
    );
}
