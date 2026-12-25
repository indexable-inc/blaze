//! Try an edit without running scripts, procedural macros or opening the verdict cache.
const std = @import("std");
const check = @import("../rust/check.zig");
const session = @import("../rust/session.zig");
const Crate = @import("../rust/names/crate.zig").Crate;
const again = @import("files.zig").again;
const A = std.mem.Allocator;
const S = []const u8;
const mem = std.mem;
const Sources = std.StringHashMapUnmanaged(S);

// The module reader is a bare function pointer. Trials disable the parse queue and run on this thread.
threadlocal var current: ?*const Sources = null;

fn read(_: A, file: S) !S {
    const sources = current orelse return error.NoSourceRoot;
    return sources.get(file) orelse error.FileNotFound;
}

fn before(_: void, x: check.Edit, y: check.Edit) bool {
    const order = mem.order(u8, x.file, y.file);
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
        if (slot.found_existing and !mem.eql(u8, slot.value_ptr.*, bytes)) return error.SourceChanged;
        slot.value_ptr.* = bytes;
    }
    const sorted = try a.dupe(check.Edit, edits);
    mem.sortUnstable(check.Edit, sorted, {}, before);
    var i: usize = 0;
    while (i < sorted.len) {
        const file = sorted[i].file;
        const slot = sources.getPtr(file) orelse return error.FileNotFound;
        const old = slot.*;
        const first = i;
        while (i < sorted.len and mem.eql(u8, file, sorted[i].file)) : (i += 1) {}
        slot.* = try applySorted(a, old, sorted[first..i]);
    }
    return sources;
}

pub fn apply(a: A, old: S, edits: []const check.Edit) !S {
    const sorted = try a.dupe(check.Edit, edits);
    mem.sortUnstable(check.Edit, sorted, {}, before);
    return applySorted(a, old, sorted);
}

fn applySorted(a: A, old: S, sorted: []const check.Edit) !S {
    var out: std.ArrayList(u8) = .empty;
    var at: usize = 0;
    for (sorted, 0..) |e, i| {
        if (!mem.eql(u8, e.original, old)) return error.SourceChanged;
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

pub fn trial(a: A, c: *const Crate, edits: []const check.Edit, original: ?*const session.Database) !check.Report {
    const index = @backingInt(c.options.id);
    const crates: []const *const Crate = if (original) |db| db.crates.unkept else &.{};
    if (index > crates.len) return error.InvalidCrateOrder;
    const sources = try overlay(a, c, edits);
    const previous = current;
    current = &sources;
    defer current = previous;

    var front: session.Session = try .init(a, crates[0..index]);
    if (original) |db| {
        if (db.base) |base| {
            if (index < base.crates.unkept.len) return error.InvalidLibraryIndex;
            front.base = base;
        }
    }
    var options = @import("../rust/names/settings.zig").options(c);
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
    return check.program(
        a,
        @import("../fast/general.zig").general,
        &db,
        &.{.{ .crate = changed }},
        .{},
        null,
        .flow,
        null,
    );
}

test "project rechecks each import in the original module and sees the new error" {
    const t = std.testing;
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixture = struct {
        const source = "fn f() -> bool { value() }";

        fn open(_: A, path: S) !S {
            if (mem.eql(u8, path, "job.rs")) return source;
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
    try t.expect(mem.find(u8, out.written(), "project.fix(\"job.rs:1\", \"a\")") != null);
    var noop = fault;
    noop.fixes = &.{.{
        .kind = .choice,
        .name = "same",
        .edits = &.{.{ .file = "job.rs", .start = 0, .end = 0, .text = "" }},
    }};
    try diagnostics.diagnose(a, &out.writer, ".", "app", .{ .faults = &.{noop} }, &rows, &db);
    try t.expect(rows.items.items[1].fixes[0].outcome == .unchanged);
    var edit: check.Edit = .{
        .file = "job.rs",
        .start = 0,
        .end = 0,
        .text = "use crate::a::value;\n",
        .original = fixture.source,
    };
    try t.expectEqual(0, (try run(a, fault, &.{edit}, &db)).status());
    edit.text = "use crate::b::value;\n";
    const after = try run(a, fault, &.{edit}, &db);
    try t.expectEqual(1, after.status());
    for (after.faults) |f| {
        if (mem.findScalar(u16, f.codes, 308) != null) break;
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
    const app = try @import("../rust/compile.zig").add(
        &front,
        fixtures.guard ++ "fn save(move file: Guard) {}",
        &product,
        .blaze2027,
        &.{.{ .name = "dep", .crate = dep }},
    );
    var db = try front.queries(1);
    const report = try check.program(a, t.allocator, &db, &.{.{ .crate = app }}, .{}, null, .flow, null);
    var rows: @import("rows.zig").Rows = .{ .a = a };
    var out = std.Io.Writer.Allocating.init(a);
    try @import("report.zig").diagnose(a, &out.writer, ".", "entry", report, &rows, &db);
    try t.expectEqual(1, rows.tried);
    try t.expectEqual(1, rows.items.items.len);
    const row = rows.items.items[0];
    try t.expect(mem.find(u8, row.message, "file.end()") != null);
    try t.expectEqual(1, row.fixes.len);
    try t.expect(row.fixes[0].outcome == .checks);
}

/// Evidence about the resolved method and argument. A trial cannot establish
/// equivalence on its own: an intermediate conversion may change the cause.
pub const Adapter = union(enum) {
    keep,
    same_conversion,
    same_injection,
    redundant_words,
    setup_cause,
    setup_context: S,
};

pub const ErrorRule = struct {
    method: S,
    harness: S,
    context: S,
    evidence: *const fn (*const session.Database, check.Site) Adapter,
};

/// Try all proven sites in one overlay. An incomplete trial offers no fix.
pub fn rewriteErrors(a: A, c: *const Crate, db: *const session.Database, rule: ErrorRule) !?check.Fix {
    const edits = try adapterEdits(a, c, db, rule);
    if (edits.len == 0) return null;
    const report = try trial(a, c, edits, db);
    if (report.status() != 0) return null;
    return .{ .kind = .sure, .name = "simplify error propagation", .edits = edits, .outcome = .checks };
}

const Place = @FieldType(check.Site, "place");

fn adapterEdits(a: A, c: *const Crate, db: *const session.Database, rule: ErrorRule) ![]const check.Edit {
    var edits: std.ArrayList(check.Edit) = .empty;
    for (c.sources(), 0..) |*src, i| {
        if (src.from != .file) continue;
        const buffer: @FieldType(Place, "buffer") = @fromBackingInt(@as(u32, @intCast(i)));
        const written = c.texts.getPtr(buffer) orelse continue;
        // Only use offsets against the exact bytes parsed.
        const bytes = written.bytes orelse continue;
        const view = c.view(buffer);
        const starts = view.tokens.starts orelse continue;
        const tags = view.tokens.tags;
        const tree = &src.tree;
        for (1..tree.len()) |j| {
            const node: @FieldType(Place, "node") = @fromBackingInt(@as(u32, @intCast(j)));
            if (tree.tag(node) != .expr_try) continue;
            const call = tree.as(.expr_try, node).value;
            if (tree.tag(call) != .expr_method) continue;
            const method = tree.as(.expr_method, call);
            const name = @backingInt(method.name);
            if (method.args.len != 1 or method.generics != .none or name == 0 or name + 1 >= tags.len) continue;
            if (tags[name - 1] != .dot or tags[name + 1] != .l_paren or !mem.eql(u8, view.word(name), rule.method)) {
                continue;
            }
            const close = view.mate(name + 1);
            if (close <= name + 1 or close + 1 >= tags.len or tags[close + 1] != .question) continue;
            const start = starts.at(name - 1);
            const end = @as(usize, starts.at(close)) + 1;
            if (start >= end or end > bytes.len) continue;
            const old = bytes[start..end];
            if (mem.find(u8, old, "//") != null or mem.find(u8, old, "/*") != null) continue;
            const proof = rule.evidence(db, .{
                .crate = c,
                .place = .{ .buffer = buffer, .node = call },
                .token = name,
            });
            const text: S = switch (proof) {
                .keep => continue,
                .same_conversion, .same_injection, .redundant_words => "",
                .setup_cause => try std.fmt.allocPrint(a, ".{s}()", .{rule.harness}),
                .setup_context => |value| try std.fmt.allocPrint(a, ".{s}({s})", .{ rule.context, value }),
            };
            try edits.append(a, .{ .file = written.file, .original = bytes, .start = start, .end = end, .text = text });
        }
    }
    return edits.items;
}

test "project error rules keep unproved conversions, comments and calls without propagation" {
    const t = std.testing;
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source =
        "fn f() { a.map_err(E::from)?; b.map_err(other)?; c.map_err(/* why */ E::from)?; d.map_err(E::from); }";
    var front: session.Session = try .init(a, &.{});
    const c = try front.add(.{
        .symbols = front.symbols,
        .name = "app",
        .file = "lib.rs",
        .source = source,
        .read = read,
        .id = @fromBackingInt(0),
        .edition = .rust2021,
    });
    const fixture = struct {
        fn evidence(_: *const session.Database, site: check.Site) Adapter {
            const tree = site.crate.ast(site.place.buffer);
            const method = tree.as(.expr_method, site.place.node);
            const arg = tree.list(method.args)[0];
            const view = site.crate.view(site.place.buffer);
            return if (mem.eql(u8, view.word(@backingInt(tree.token(arg))), "E")) .same_conversion else .keep;
        }
    };
    const db = try front.queries(1);
    const edits = try adapterEdits(a, c, &db, .{
        .method = "map_err",
        .harness = "harness",
        .context = "context",
        .evidence = fixture.evidence,
    });
    try t.expectEqualStrings(
        "fn f() { a?; b.map_err(other)?; c.map_err(/* why */ E::from)?; d.map_err(E::from); }",
        try apply(a, source, edits),
    );
}
