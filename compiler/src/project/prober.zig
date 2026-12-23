//! Answers what a build script asks `rustc`, with the library that the driver holds. It opens no file: the question
//! brings its sources.
const std = @import("std");
const general = @import("../fast/general.zig").general;
const probe = @import("../rust/probe.zig");
const cfg = @import("../rust/package/cfg.zig");
const probes = @import("../rust/host/mod.zig").probes;
const cache = @import("../rust/host/cache.zig");
const Value = @import("../rust/names/cfg.zig").Value;
const Library = @import("library.zig").Library;
const session = @import("../rust/session.zig");
const sources = @import("sources");
const S = []const u8;
const A = std.mem.Allocator;

/// Of the question on this thread. The reader that the front end takes has no context.
threadlocal var files: []const probes.File = &.{};
threadlocal var missing: ?S = null;

fn read(_: A, path: S) anyerror!S {
    for (files) |f| if (std.mem.eql(u8, f.name, path)) return f.text;
    missing = path;
    return error.FileNotFound;
}

pub const Prober = struct {
    io: std.Io,
    /// The library's source directory.
    source: S,
    context: *anyopaque,
    /// The library for a system. Null while its own scripts run: nothing can check a source yet.
    library: *const fn (context: *anyopaque, target: S) anyerror!?*const Library,

    pub fn compiler(p: *const Prober) probes.Compiler {
        return .{ .context = @constCast(p), .answer = answer };
    }

    /// The answers in `dir`, by the sources behind them: any program with those has the same.
    pub fn records(p: *const Prober, dir: std.Io.Dir) probes.Records {
        var h = std.crypto.hash.Blake3.init(.{});
        for ([_]S{ &sources.probes, @import("builtin").zig_version_string, p.source }) |part| cache.add(&h, part);
        return .{ .io = p.io, .dir = dir, .compiler = p.compiler(), .by = cache.finish(&h) };
    }

    fn answer(context: *anyopaque, a: A, q: probes.Question) anyerror!probes.Answer {
        const p: *const Prober = @ptrCast(@alignCast(context));
        files = q.files;
        missing = null;
        const found = p.given(a, q) catch |err| switch (err) {
            // Another run can have the library, so this is no answer.
            error.OutOfMemory, error.UnavailableProbeLibrary => return err,
            else => probes.Answer{ .gap = @errorName(err) },
        };
        // The front end may take it for a missing module, which is an error of the source.
        if (missing) |name| return .{ .gap = try std.fmt.allocPrint(a, "MissingProbeSource {s}", .{name}) };
        return found;
    }

    fn given(p: *const Prober, a: A, q: probes.Question) !probes.Answer {
        // Without the argument the pinned compiler compiles for its own system.
        const target = for (q.args) |arg| {
            if (std.mem.eql(u8, arg, "--target") or std.mem.startsWith(u8, arg, "--target=")) break q.target;
        } else q.host;
        var ctx = probe.Context{ .host = q.host, .target = target, .out_dir = probes.Question.out, .read = read };
        if (!probe.compiles(q.args)) return probe.run(a, q.args, ctx);
        const lib = p.library(p.context, target) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            std.debug.print("the library for {s}: {t}\n", .{ target, err });
            return error.UnavailableProbeLibrary;
        } orelse return error.UnavailableProbeLibrary;
        for (lib.front.crates.items) |crate| for (crate.faults()) |fault| if (fault.code == .gap) return error.IncompleteProbeLibrary;
        var flags: std.ArrayList(S) = .empty;
        var values: std.ArrayList(Value) = .empty;
        for (try cfg.flags(target, .target)) |flag| {
            if (std.mem.findScalar(u8, flag, '=')) |eq| {
                try values.append(a, .{ .key = flag[0..eq], .value = std.mem.trim(u8, flag[eq + 1 ..], "\"") });
            } else try flags.append(a, flag);
        }
        ctx.cfg = .{ .flags = flags.items, .values = values.items };
        ctx.libraries = lib.front.crates.items;
        ctx.base = lib.db;
        ctx.elsewhere = .{ .context = p, .declares = declares };
        return probe.run(a, q.args, ctx);
    }
};

fn declares(context: *const anyopaque, a: A, name: S) !bool {
    const p: *const Prober = @ptrCast(@alignCast(context));
    const attribute = try std.fmt.allocPrint(a, "feature = \"{s}\"", .{name});
    for ([_]S{ "core", "alloc", "std" }) |crate| {
        var dir = try std.Io.Dir.cwd().openDir(p.io, try std.fs.path.join(a, &.{ p.source, crate, "src" }), .{ .iterate = true });
        defer dir.close(p.io);
        var walk = try dir.walk(a);
        defer walk.deinit();
        while (try walk.next(p.io)) |item| {
            if (item.kind != .file or !std.mem.endsWith(u8, item.path, ".rs")) continue;
            const text = try dir.readFileAlloc(p.io, item.path, general, .limited(16 << 20));
            defer general.free(text);
            if (std.mem.find(u8, text, attribute) != null) return true;
        }
    }
    return false;
}

/// The library for each system that a question is about, as earlier runs left it.
pub const Stored = struct {
    a: A,
    io: std.Io,
    by_target: std.StringHashMapUnmanaged(*const Library) = .empty,

    pub fn library(context: *anyopaque, target: S) !?*const Library {
        const s: *Stored = @ptrCast(@alignCast(context));
        if (s.by_target.get(target)) |lib| return lib;
        const lib = try s.a.create(Library);
        const name = try s.a.dupe(u8, target);
        lib.* = try .load(s.a, general, s.io, .{ .target = name }, null);
        try s.by_target.put(s.a, name, lib);
        return lib;
    }

    pub fn prober(s: *Stored) !Prober {
        return .{ .io = s.io, .source = try session.pinned(s.a), .context = s, .library = library };
    }
};

/// `blaze-ladder --probe` with a question on standard input: for probes.py, which gives the same to rustc.
pub fn command(a: A, io: std.Io, w: *std.Io.Writer) !u8 {
    var buffer: [4096]u8 = undefined;
    var in = std.Io.File.stdin().readerStreaming(io, &buffer);
    var stored: Stored = .{ .a = a, .io = io };
    const prober = try stored.prober();
    while (try in.interface.takeDelimiter('\n')) |line| {
        const q = try std.json.parseFromSliceLeaky(probes.Question, a, line, .{ .allocate = .alloc_always });
        const c = prober.compiler();
        try w.print("{f}\n", .{std.json.fmt(try c.answer(c.context, a, q), .{})});
        try w.flush();
    }
    return 0;
}
