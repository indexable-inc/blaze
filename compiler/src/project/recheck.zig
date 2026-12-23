//! Try an edit without running scripts, procedural macros or opening the verdict cache.
const std = @import("std");
const check = @import("../rust/check.zig");
const session = @import("../rust/session.zig");
const Crate = @import("../rust/names/crate.zig").Crate;
const again = @import("files.zig").again;
const A = std.mem.Allocator;
const S = []const u8;
const Sources = std.StringHashMapUnmanaged(S);

// The module reader is a bare function pointer. Trials disable the parse queue and run on this thread.
threadlocal var current: ?*const Sources = null;

fn read(_: A, file: S) !S {
    const sources = current orelse return error.NoSourceRoot;
    return sources.get(file) orelse error.FileNotFound;
}

fn before(_: void, x: check.Edit, y: check.Edit) bool {
    const order = std.mem.order(u8, x.file, y.file);
    if (order != .eq) return order == .lt;
    return x.start < y.start;
}

fn overlay(a: A, c: *const Crate, edits: []const check.Edit) !Sources {
    var sources: Sources = .empty;
    var texts = c.texts.iterator();
    while (texts.next()) |entry| {
        // Interpolations carry a copy of the file's line table without the source.
        if (c.buffers.items[@backingInt(entry.key_ptr.*)].from != .file) continue;
        const t = entry.value_ptr;
        const bytes = try t.read(a, again);
        const slot = try sources.getOrPut(a, t.file);
        if (slot.found_existing and !std.mem.eql(u8, slot.value_ptr.*, bytes)) return error.SourceChanged;
        slot.value_ptr.* = bytes;
    }
    const sorted = try a.dupe(check.Edit, edits);
    std.mem.sortUnstable(check.Edit, sorted, {}, before);
    var i: usize = 0;
    while (i < sorted.len) {
        const file = sorted[i].file;
        const slot = sources.getPtr(file) orelse return error.FileNotFound;
        const old = slot.*;
        const first = i;
        while (i < sorted.len and std.mem.eql(u8, file, sorted[i].file)) : (i += 1) {}
        slot.* = try applySorted(a, old, sorted[first..i]);
    }
    return sources;
}

pub fn apply(a: A, old: S, edits: []const check.Edit) !S {
    const sorted = try a.dupe(check.Edit, edits);
    std.mem.sortUnstable(check.Edit, sorted, {}, before);
    return applySorted(a, old, sorted);
}

fn applySorted(a: A, old: S, sorted: []const check.Edit) !S {
    var out: std.ArrayList(u8) = .empty;
    var at: usize = 0;
    for (sorted, 0..) |e, i| {
        if (!std.mem.eql(u8, e.original, old)) return error.SourceChanged;
        if (e.start < at or e.end < e.start or e.end > old.len or
            (i != 0 and sorted[i - 1].start == e.start)) return error.InvalidSourceEdit;
        try out.appendSlice(a, old[at..e.start]);
        try out.appendSlice(a, e.text);
        at = e.end;
    }
    try out.appendSlice(a, old[at..]);

    return out.items;
}

/// Only the affected crate is a root. Keep dependencies at their original numbers and discard all
/// trial queries with the caller's arena, after comparing the two reports.
pub fn run(a: A, fault: check.Fault, edits: []const check.Edit, original: ?*const session.Database) !check.Report {
    const c = (fault.at orelse return error.NoSource).crate;
    return trial(a, c, edits, original);
}

fn trial(a: A, c: *const Crate, edits: []const check.Edit, original: ?*const session.Database) !check.Report {
    const index = @backingInt(c.options.id);
    const crates: []const *const Crate = if (original) |db| db.crates.unkept else &.{};
    if (index > crates.len) return error.InvalidCrateOrder;
    const sources = try overlay(a, c, edits);
    const previous = current;
    current = &sources;
    defer current = previous;

    var front: session.Session = try .init(a, crates[0..index]);
    if (original) |db| if (db.base) |base| {
        if (index < base.crates.unkept.len) return error.InvalidLibraryIndex;
        front.base = base;
    };
    var options = c.options;
    options.symbols = front.symbols;
    options.read = read;
    options.source = null;
    options.shown = .kept;
    options.queue = null;
    options.expander = null;
    // An edit may renumber the syntax nodes to which saved macro output belonged.
    options.outputs = &.{};
    options.again = false;
    const changed = try front.add(options);
    var db = try front.queries(1);
    return check.program(a, @import("../fast/general.zig").general, &db, &.{.{ .crate = changed }}, .{}, null, .flow, null);
}

test "project rechecks each import in the original module and sees the new error" {
    const t = std.testing;
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixture = struct {
        const source = "fn f() -> bool { value() }";
        fn open(_: A, path: S) !S {
            if (std.mem.eql(u8, path, "job.rs")) return source;
            return error.FileNotFound;
        }
    };
    var front: session.Session = try .init(a, &.{});
    const c = try front.add(.{
        .symbols = front.symbols,
        .name = "app",
        .file = "lib.rs",
        .source = "mod job; mod a { pub fn value() -> bool { true } } mod b { pub fn value() -> u8 { 1 } }",
        .id = @fromBackingInt(0),
        .read = fixture.open,
        .edition = .rust2021,
    });
    var db = try front.queries(1);
    const report = try check.program(a, t.allocator, &db, &.{.{ .crate = c }}, .{}, null, .flow, null);
    try t.expectEqual(1, report.status());
    const fault = report.faults[0];
    var rows: @import("rows.zig").Rows = .{ .a = a };
    var out = std.Io.Writer.Allocating.init(a);
    const diagnostics = @import("report.zig");
    try diagnostics.diagnose(a, &out.writer, ".", "app", .{}, &rows, &db);
    try t.expectEqual(0, rows.tried);
    try t.expectEqual(0, rows.items.items.len);
    try diagnostics.diagnose(a, &out.writer, ".", "app", report, &rows, &db);
    try t.expectEqual(2, rows.tried);
    const fixes = rows.items.items[0].fixes;
    try t.expectEqual(2, fixes.len);
    try t.expect(fixes[0].outcome == .checks and fixes[0].removed.len != 0);
    try t.expect(fixes[1].outcome == .then and fixes[1].first.len != 0);
    try t.expect(std.mem.find(u8, out.written(), "project.fix(\"job.rs:1\", \"a\")") != null);
    var noop = fault;
    noop.fixes = &.{.{ .kind = .choice, .name = "same", .edits = &.{.{ .file = "job.rs", .start = 0, .end = 0, .text = "" }} }};
    try diagnostics.diagnose(a, &out.writer, ".", "app", .{ .faults = &.{noop} }, &rows, &db);
    try t.expect(rows.items.items[1].fixes[0].outcome == .unchanged);
    var edit: check.Edit = .{ .file = "job.rs", .start = 0, .end = 0, .text = "use crate::a::value;\n", .original = fixture.source };
    try t.expectEqual(0, (try run(a, fault, &.{edit}, &db)).status());
    edit.text = "use crate::b::value;\n";
    const after = try run(a, fault, &.{edit}, &db);
    try t.expectEqual(1, after.status());
    for (after.faults) |f| {
        if (std.mem.findScalar(u16, f.codes, 308) != null) break;
    } else return error.TestUnexpectedResult;
    try t.expectError(error.InvalidSourceEdit, overlay(a, c, &.{ edit, edit }));
    edit.original = "different";
    try t.expectError(error.SourceChanged, overlay(a, c, &.{edit}));
}

test "project retries the return type edit for an unhandled End error" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixtures = @import("../rust/tests/ownership.zig");
    var front: session.Session = try .init(a, &.{});
    var product: @import("../rust/mono/mod.zig").Product = .{};
    const dep = try @import("../rust/compile.zig").add(&front, fixtures.ending, &product, .rust2024, &.{});
    const app = try @import("../rust/compile.zig").add(&front, fixtures.guard ++ "fn save(move file: Guard) {}", &product, .blaze2027, &.{.{ .name = "dep", .crate = dep }});
    var db = try front.queries(1);
    const report = try check.program(a, t.allocator, &db, &.{.{ .crate = app }}, .{}, null, .flow, null);
    var rows: @import("rows.zig").Rows = .{ .a = a };
    var out = std.Io.Writer.Allocating.init(a);
    try @import("report.zig").diagnose(a, &out.writer, ".", "entry", report, &rows, &db);
    try t.expectEqual(1, rows.tried);
    try t.expectEqual(1, rows.items.items.len);
    const row = rows.items.items[0];
    try t.expect(std.mem.find(u8, row.message, "file.end()") != null);
    try t.expectEqual(1, row.fixes.len);
    try t.expect(row.fixes[0].outcome == .checks);
}
