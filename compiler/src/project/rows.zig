//! Report arenas end before a project query can use its answer.
const std = @import("std");
const check = @import("../rust/check.zig");
const S = []const u8;

pub const Row = struct {
    crate: S = "",
    file: S = "",
    line: usize = 0,
    code: S = "",
    message: S = "",
    fixes: []const check.Fix = &.{},
};

pub const Producer = @FieldType(check.Fix, "producer");
pub const Enabled = [std.meta.fieldNames(Producer).len][std.meta.fieldNames(@FieldType(check.Fix, "kind")).len]bool;

pub const Rows = struct {
    /// A suffix copied verbatim into a rewritten expression. Bytes in its
    /// generated setup and teardown have no corresponding user spelling.
    pub const Input = struct {
        text: S,
        start: usize,
        skip: usize,

        pub fn offset(input: Input, byte: usize) ?usize {
            if (byte < input.start or byte - input.start >= input.text.len - input.skip) return null;
            return input.skip + (byte - input.start);
        }
    };
    pub const Replay = struct { expr: S, earlier: usize, generated: []const S = &.{}, input: ?Input = null };
    input: ?Input = null,
    replay: ?Replay = null,
    a: std.mem.Allocator,
    items: std.ArrayList(Row) = .empty,
    count_only: bool = false,
    total: usize = 0,
    counts: std.StringHashMapUnmanaged(usize) = .empty,
    best: S = "",
    high: usize = 0,

    sources: std.StringArrayHashMapUnmanaged(S) = .empty,
    // Cell checks share one allowance across all rounds.
    cell: ?struct { start: usize, end: usize, limit: usize, enabled: Enabled = @splat(@splat(true)) } = null,
    tried: usize = 0,
    by_file: std.StringHashMapUnmanaged(usize) = .empty,

    pub fn reserveTrial(self: *Rows, file: S) !bool {
        if (self.cell) |cell| {
            if (self.tried >= cell.limit) return false;
            self.tried += 1;
            return true;
        }
        if (self.tried >= 32) return false;
        const slot = try self.by_file.getOrPut(self.a, file);
        if (!slot.found_existing) {
            slot.key_ptr.* = try self.a.dupe(u8, file);
            slot.value_ptr.* = 0;
        }
        if (slot.value_ptr.* >= 8) return false;
        slot.value_ptr.* += 1;
        self.tried += 1;
        return true;
    }

    fn keep(self: *Rows, fixes: []const check.Fix) ![]const check.Fix {
        if (fixes.len == 0) return &.{};
        const a = self.a;
        const copy = try a.dupe(check.Fix, fixes);
        for (copy) |*fix| {
            inline for (.{ "name", "label", "scope", "removed", "first" }) |key|
                @field(fix.*, key) = try a.dupe(u8, @field(fix.*, key));
            const edits = try a.dupe(check.Edit, fix.edits);
            for (edits) |*edit| {
                const entry = try self.sources.getOrPut(a, edit.file);
                if (!entry.found_existing) {
                    entry.key_ptr.* = try a.dupe(u8, edit.file);
                    entry.value_ptr.* = try a.dupe(u8, edit.original);
                } else if (!std.mem.eql(u8, entry.value_ptr.*, edit.original)) return error.SourceChanged;
                edit.file = entry.key_ptr.*;
                edit.original = entry.value_ptr.*;
                edit.text = try a.dupe(u8, edit.text);
            }
            fix.edits = edits;
        }
        return copy;
    }

    pub fn add(self: *Rows, row: Row) !void {
        const entry = try self.counts.getOrPut(self.a, row.code);
        if (!entry.found_existing) {
            entry.key_ptr.* = try self.a.dupe(u8, row.code);
            entry.value_ptr.* = 0;
        }
        entry.value_ptr.* += 1;
        self.total += 1;
        if (entry.value_ptr.* > self.high) {
            self.high = entry.value_ptr.*;
            self.best = entry.key_ptr.*;
        }
        if (!self.count_only) try self.items.append(self.a, .{
            .crate = try self.a.dupe(u8, row.crate),
            .file = try self.a.dupe(u8, row.file),
            .line = row.line,
            .code = entry.key_ptr.*,
            .message = try self.a.dupe(u8, row.message),
            .fixes = try self.keep(row.fixes),
        });
    }

    pub fn hint(self: *const Rows, w: *std.Io.Writer, json: bool, ci: bool) !void {
        if (json or ci or self.total <= 20) return;
        try w.print(
            "hint: blaze eval 'project.check().where(.code == \"{s}\")' filters these; blaze repl keeps the session\n",
            .{self.best},
        );
    }
};

test "project hint counts diagnostics across codes and stays silent for JSON and CI" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{ .a = arena.allocator(), .count_only = true };
    var out = std.Io.Writer.Allocating.init(rows.a);
    for (0..20) |i| try rows.add(.{ .code = if (i < 9) "E0507" else "E0308" });
    try rows.hint(&out.writer, false, false);
    try rows.add(.{ .code = "E0507" });
    try rows.hint(&out.writer, true, false);
    try rows.hint(&out.writer, false, true);
    try t.expectEqual(0, out.written().len);
    try rows.hint(&out.writer, false, false);
    try t.expectEqualStrings(
        "hint: blaze eval 'project.check().where(.code == \"E0308\")' filters these; blaze repl keeps the session\n",
        out.written(),
    );
}

test "project fix trials share the run limit across files" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{ .a = arena.allocator() };
    for ([_]S{ "a", "b", "c", "d" }) |file| {
        for (0..8) |_| try t.expect(try rows.reserveTrial(file));
        try t.expect(!try rows.reserveTrial(file));
    }
    try t.expect(!try rows.reserveTrial("e"));
    try t.expectEqual(32, rows.tried);
}
