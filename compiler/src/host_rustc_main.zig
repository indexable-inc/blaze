//! What a confined build script sees as `rustc`. It answers version and
//! status-only requests with this front end and runs under the script's own
//! sandbox, so it can read only what the script can.
//! `BLAZE_LIBRARY` names the pinned library and `BLAZE_LIBRARY_OUTPUTS` what
//! its own scripts printed, by unit number. Both must be read grants.
const std = @import("std");
const probe = @import("rust/probe.zig");
const host = @import("rust/host/mod.zig");
const cfg = @import("rust/package/cfg.zig");
const Session = @import("rust/session.zig").Session;
const Value = @import("rust/names/cfg.zig").Value;
const S = []const u8;
const A = std.mem.Allocator;

var files: std.Io = undefined;

fn read(a: A, path: S) anyerror!S {
    if (std.mem.eql(u8, path, "-")) {
        var buffer: [4096]u8 = undefined;
        var in = std.Io.File.stdin().readerStreaming(files, &buffer);
        return in.interface.allocRemaining(a, .limited(16 << 20));
    }
    return std.Io.Dir.cwd().readFileAlloc(files, path, a, .limited(64 << 20));
}

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    files = init.io;
    const args = try init.minimal.args.toSlice(a);
    const env = init.environ_map;
    // Without the output directory nothing can carry the reason, and an exit
    // status would be a wrong answer. Wait for the supervisor's time limit.
    const out = env.get("OUT_DIR") orelse while (true) try std.Io.sleep(files, .fromSeconds(60), .awake);
    const result = answer(a, args[1..], out, env) catch |err| probe.Result{ .gap = @errorName(err) };
    switch (result) {
        .stdout => |text| try std.Io.File.stdout().writeStreamingAll(files, text),
        .rejected => |code| {
            std.debug.print("error: {s}\n", .{code});
            std.process.exit(1);
        },
        .gap => |reason| {
            const line = try std.fmt.allocPrint(a, "{s}: {f}", .{ reason, std.json.fmt(args[1..], .{}) });
            var dir = try std.Io.Dir.cwd().openDir(files, out, .{});
            defer dir.close(files);
            try dir.writeFile(files, .{ .sub_path = host.probe_gap, .data = line[0..@min(line.len, 4096)] });
            std.process.exit(101);
        },
    }
}

fn answer(a: A, args: []const S, out: S, env: *const std.process.Environ.Map) !probe.Result {
    const triple = env.get("TARGET") orelse return error.MissingProbeTarget;
    var ctx = probe.Context{ .host = env.get("HOST") orelse return error.MissingProbeHost, .target = triple, .out_dir = out, .read = read };
    if (probe.compiles(args)) {
        const base = env.get("BLAZE_LIBRARY") orelse return error.MissingProbeLibrary;
        var flags: std.ArrayList(S) = .empty;
        var values: std.ArrayList(Value) = .empty;
        for (try cfg.flags(triple, .target)) |flag| {
            if (std.mem.findScalar(u8, flag, '=')) |eq| {
                try values.append(a, .{ .key = flag[0..eq], .value = std.mem.trim(u8, flag[eq + 1 ..], "\"") });
            } else try flags.append(a, flag);
        }
        ctx.cfg = .{ .flags = flags.items, .values = values.items };
        var session = try Session.init(a, &.{});
        var plan = try Session.sysroot(a, files, base, .{ .host = ctx.host, .target = triple }, read);
        const recorded = env.get("BLAZE_LIBRARY_OUTPUTS") orelse return error.MissingProbeLibrary;
        const scripts = try a.alloc(?host.Output, plan.units.len);
        @memset(scripts, null);
        for (plan.units, plan.needed) |unit, needed| {
            if (!needed) continue;
            const index = unit.build_script orelse continue;
            const stdout = try read(a, try std.fmt.allocPrint(a, "{s}/{d}", .{ recorded, index }));
            // The driver refuses a library whose scripts wrote files.
            scripts[index] = .{ .digest = @splat(0), .out_dir = recorded, .ordered = try host.directives.parse(a, stdout), .stderr = "", .stdout = stdout };
        }
        plan.scripts = scripts;
        while (try plan.next(&session, read)) |crate| {
            for (crate.faults()) |fault| if (fault.code == .gap) return error.IncompleteProbeLibrary;
        }
        ctx.libraries = session.crates.items;
    }
    return probe.run(a, args, ctx);
}
