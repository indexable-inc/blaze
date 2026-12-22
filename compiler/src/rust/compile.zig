//! From one crate to a `mono.Product`: builds the session and the item queries that `mono` asks.
const std = @import("std");
const mono = @import("mono/mod.zig");
const names = @import("names/crate.zig");
const work = @import("../fast/work_pool.zig");
const Session = @import("session.zig").Session;
const Edition = @import("ids.zig").Edition;
const Product = mono.Product;
const A = std.mem.Allocator;
const S = []const u8;

fn complete(c: *const names.Crate, out: *Product) !void {
    if (c.faults().len != 0) {
        out.fault = @tagName(c.faults()[0].code);
        return error.NameFault;
    }
    if (c.resolved != c.total) return error.UnresolvedNames;
    for (c.buffers.items) |*held| if (held.get().from == .file) {
        const src = held.get();
        const starts = src.tokens.starts orelse return error.MissingFileOffsets;
        out.bytes += starts[starts.len - 1];
    };
}

pub fn compile(a: A, crates: []const *const names.Crate, root: *const names.Crate, workers: ?*work.WorkPool, out: *Product) !void {
    for (crates) |c| try complete(c, out);
    var session = try Session.init(a, crates);
    var db = try session.queries(1);
    return mono.fromDatabase(a, &db, root, workers, out, null);
}

threadlocal var source: ?S = null;

fn read(_: A, file: S) !S {
    if (!std.mem.eql(u8, file, "entry.rs")) return error.GapAdditionalModule;
    return source orelse error.NoSource;
}

pub fn single(a: A, src: S, workers: ?*work.WorkPool, out: *Product) !void {
    return singleEdition(a, src, workers, out, .rust2024);
}

pub fn singleEdition(a: A, src: S, workers: ?*work.WorkPool, out: *Product, edition: Edition) !void {
    var s = try Session.init(a, &.{});
    return onTop(a, &s, src, workers, out, edition, &.{});
}

/// Compiles one file on top of the crates the session already holds.
pub fn onTop(a: A, s: *Session, src: S, workers: ?*work.WorkPool, out: *Product, edition: Edition, deps: []const names.Dependency) !void {
    const c = try add(s, src, out, edition, deps);
    var db = try s.queries(1);
    return mono.fromDatabase(a, &db, c, workers, out, null);
}

/// Adds one file as a crate. A name that does not resolve, here or below, refuses it.
pub fn add(s: *Session, src: S, out: *Product, edition: Edition, deps: []const names.Dependency) !*const names.Crate {
    source = src;
    defer source = null;
    const c = try s.add(.{ .id = @fromBackingInt(@as(u32, @intCast(s.crates.items.len))), .symbols = s.symbols, .libraries = try s.preludes(deps), .edition = edition, .deps = deps, .name = "entry", .file = "entry.rs", .read = read, .cfg = .{ .flags = if (out.test_mode) &.{"test"} else &.{}, .values = out.cfg } });
    for (s.crates.items) |dep| if (s.base == null or @backingInt(dep.options.id) >= s.base.?.crates.len) try complete(dep, out);
    return c;
}
