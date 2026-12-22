//! Isolated functions in full syntax trees. Includes inactive cfg branches,
//! excludes generated items. The denominator cannot certify crate completion.
const std = @import("std");
const ty = @import("../rust/types/ty.zig");
const defs = @import("../rust/names/defs.zig");
const tree = @import("../rust/syntax/tree.zig");
const Symbols = @import("../rust/symbols.zig").Symbols;
const body = @import("../rust/body/mod.zig");
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const ladder = @import("mod.zig");

pub const Lane = struct {
    global: ty.Global,
    local: ty.Types.Local,
    scratch: std.heap.ArenaAllocator,

    pub fn init(self: *Lane, a: A) !void {
        try self.global.init(a);
        errdefer self.global.deinit();
        try self.local.init(a);
        self.scratch = .init(a);
    }

    pub fn deinit(self: *Lane) void {
        self.local.deinit();
        self.global.deinit();
        self.scratch.deinit();
    }
};

pub const Counts = struct {
    total: u64 = 0,
    checked: u64 = 0,
    no_call: u64 = 0,
    checked_no_call: u64 = 0,
    bytes: u64 = 0,
    lines: u64 = 0,
    ns: u64 = 0,

    pub fn add(self: *Counts, other: Counts) void {
        inline for (comptime std.meta.fieldNames(Counts)) |f| @field(self, f) += @field(other, f);
    }

    pub fn print(self: Counts, w: *std.Io.Writer, wall: u64, threads: usize) !void {
        try w.print("bodies: {d}/{d} isolated functions checked, {d}/{d} without explicit calls\n", .{ self.checked, self.total, self.checked_no_call, self.no_call });
        try w.print("wall {d:.1} ms on {d} threads; per core on checked functions including signatures: {d:.2} MB/s, {d:.3} M lines/s ({d} bytes, {d} lines)\n", .{ @as(f64, @floatFromInt(wall)) / 1e6, threads, ladder.rate(self.bytes, self.ns), ladder.rate(self.lines, self.ns), self.bytes, self.lines });
    }
};

pub const Result = struct {
    counts: Counts = .{},
    faults: []const ladder.Fault = &.{},
};

// Prefix data makes the measurement independent of the size and nesting
// of earlier bodies in the same file.
const Index = struct {
    line: u32,
    calls: u32,
    close: u32 = 0,
};

fn positions(a: A, src: *const defs.Source, bytes: []const u8) ![]Index {
    const starts = src.tokens.starts.?;
    const pos = try a.alloc(Index, starts.len);
    var braces: std.ArrayList(u32) = .empty;
    var line: u32 = 1;
    var last: u32 = 0;
    for (starts, src.tokens.tags, 0..) |start, tag, i| {
        line += @intCast(std.mem.countScalar(u8, bytes[last..start], '\n'));
        last = start;
        pos[i] = .{ .line = line, .calls = 0 };
        switch (tag) {
            .l_brace => try braces.append(a, @intCast(i)),
            .r_brace => pos[braces.pop() orelse return error.UnpairedBodyBrace].close = @intCast(i),
            else => {},
        }
    }
    for (src.tree.rows.items(.tag), src.tree.rows.items(.token)) |tag, token| switch (tag) {
        .expr_call, .expr_method => pos[@backingInt(token)].calls += 1,
        else => {},
    };
    var calls: u32 = 0;
    for (pos) |*p| {
        calls += p.calls;
        p.calls = calls;
    }
    return pos;
}

const Fault = @import("../rust/body/typed.zig").Fault;
const Issues = union(enum) { gap: []const u8, faults: []const Fault };

fn check(lane: *Lane, file: *body.File, node: tree.Index) !Issues {
    _ = lane.scratch.reset(.{ .retain_with_limit = 1024 * 1024 });
    const ts: ty.Types = .{ .global = &lane.global, .local = &lane.local };
    const before = file.q.faults.items.len;
    const result = body.isolated(lane.scratch.allocator(), file, node, ts) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        if (file.q.faults.items.len > before) return .{ .gap = file.q.faults.items[before].reason };
        return .{ .gap = @errorName(err) };
    };
    return .{ .faults = result.faults };
}

pub fn measure(a: A, keep: A, lane: *Lane, symbols: *Symbols, src: *const defs.Source, bytes: []const u8) !Result {
    const starts = src.tokens.starts.?;
    var file = try body.File.init(a, src, symbols, &lane.global);
    const pos = try positions(a, src, bytes);
    var counts: Counts = .{};
    var faults: std.ArrayList(ladder.Fault) = .empty;
    for (src.tree.rows.items(.tag), 0..) |tag, i| {
        if (tag != .item_fn) continue;
        const node: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
        const block = src.tree.as(.item_fn, node).body.unwrap() orelse continue;
        const first = @backingInt(src.tree.token(node));
        const open = @backingInt(src.tree.token(block));
        const close = pos[open].close;
        if (close <= open) return error.MissingBodyBrace;
        const no_call = pos[close].calls == pos[open].calls;
        counts.total += 1;
        counts.no_call += @intFromBool(no_call);
        const start = now();
        const problem = try check(lane, &file, node);
        const elapsed = now() - start;
        const snippet = bytes[starts[first] .. starts[close] + 1];
        if (problem == .gap or problem.faults.len != 0) {
            const excerpt = try keep.dupe(u8, snippet[0..@min(snippet.len, 180)]);
            const total = if (problem == .gap) 1 else problem.faults.len;
            for (0..total) |j| {
                const at = if (problem == .gap) first else @backingInt(problem.faults[j].origin.token);
                const kind = switch (problem) {
                    .gap => |name| name,
                    .faults => |issues| blk: {
                        const fault = issues[j];
                        break :blk if (fault.code == .gap and fault.name != .empty) symbols.get(fault.name) else @tagName(fault.code);
                    },
                };
                try faults.append(a, .{
                    .kind = try keep.dupe(u8, kind),
                    .offset = starts[at],
                    .line = pos[at].line,
                    .size = @intCast(snippet.len),
                    .excerpt = excerpt,
                });
            }
            continue;
        }
        counts.checked += 1;
        counts.checked_no_call += @intFromBool(no_call);
        counts.ns += elapsed;
        counts.bytes += snippet.len;
        counts.lines += pos[close].line - pos[first].line + 1;
    }
    return .{ .counts = counts, .faults = try keep.dupe(ladder.Fault, faults.items) };
}
