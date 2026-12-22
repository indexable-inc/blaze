//! Outputs of build scripts that ran before, confined, and the macros of the plan.
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const session = @import("../rust/session.zig");
const Unit = @import("../rust/package/mod.zig").Unit;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;

/// Changes with any output that the store in `home` can give.
pub fn identity(a: A, io: Io, home: S) !S {
    const store = try host.images.Store.open(a, io, try std.fs.path.join(a, &.{ home, "host" })) orelse return "";
    return store.text(a);
}

/// Reads outputs of earlier runs. It never compiles, and starts only macros, confined.
pub const Replay = struct {
    store: host.images.Store,
    cache: host.Cache,

    pub fn open(a: A, io: Io, home: S) !?Replay {
        const store = try host.images.Store.open(a, io, try std.fs.path.join(a, &.{ home, "host" })) orelse return null;
        return .{ .store = store, .cache = try store.cached(a, true) };
    }

    pub fn close(self: *Replay) void {
        self.cache.store.?.close(self.store.io);
    }

    pub fn outputs(self: *Replay, a: A, plan: *session.Session.Plan, from: enum { library, corpus }) !void {
        var store = self.store;
        if (from == .corpus) store.library = store.published;
        const Supply = struct {
            a: A,
            store: host.images.Store,

            pub fn image(s: @This(), units: []const Unit, index: usize, keys: []const [32]u8, _: []const ?host.Output) !?host.Image {
                return s.store.image(s.a, units, index, keys[index]);
            }

            pub fn refused(_: @This(), _: usize, err: anyerror) !void {
                if (err != error.MissingHostTranscript) return err;
            }
        };
        const found = try self.cache.collect(a, self.store.compiler, plan.units, plan.needed, Supply{ .a = a, .store = store });
        plan.scripts = found.outputs;
        const macros = try a.create(host.expander.Macros);
        macros.* = try .stored(a, self.store, self.cache.store.?, found.macros);
        plan.macros = macros;
    }
};
