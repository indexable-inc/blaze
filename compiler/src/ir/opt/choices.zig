//! What the optimizer decides by a number or case by case, in one place, so that `lab_main.zig` can try other choices
//! without a build. A text has one choice on each line, and `#` starts a remark:
//!
//!     limit graph 1200
//!     call CALLER CALLEE yes
//!     call CALLER CALLEE no
//!     asleep FUNCTION
//!     rule (add (sub x y) y) => x
//!
//! Every choice leaves a valid program that does the same, if its rules are right (`tried.zig`). Functions are numbers
//! here: the names are the front end's. A build that keeps optimized code must not have choices, since they are in no
//! key.
const std = @import("std");
const tried = @import("tried.zig");
const A = std.mem.Allocator;
const mem = std.mem;
const meta = std.meta;

pub const Limits = struct {
    /// The most instructions of a body with branches or calls that a call may bring in.
    graph: u16 = 768,
    /// The same for one straight line that calls nothing.
    leaf: u16 = 155,
    /// What one function may take in during one round.
    caller: u16 = 4096,
    /// What the program may grow by, in percent of its size.
    program: u32 = 200,
    /// A loop that looks for a byte looks at 16 before its first turn, which costs what three or four turns do. Runs in
    /// text are shorter than that where many of its bytes stop the loop, as in one over digits or white space. So this
    /// is how many of the 95 that can be seen may do so. Of the others any number may: bytes from 128 on stop few runs.
    searched: u8 = 32,
    /// Steps of one proof about an order, and how many follow each other (`facts.zig`).
    proof: u32 = 96,
    reach: u32 = 6,
    /// How much of a block a way may copy (`flow.zig`).
    thread: u32 = 8,
    /// How much the second question of `a && b` may compute, besides its comparison, to be asked together with the
    /// first. Asked together it computes this also where the first answer was enough. Any more than 0 costs as much in
    /// some whole programs as it saves in others.
    joined: u8 = 0,
};
/// The most that `Limits.graph` can be.
pub const most = 4096;

pub var limits: Limits = .{};
var calls: std.AutoHashMapUnmanaged([2]u32, bool) = .empty;
var asleep: std.AutoHashMapUnmanaged(u32, void) = .empty;
var arena: ?std.heap.ArenaAllocator = null;

/// Null leaves it to the price.
pub fn call(caller: usize, callee: usize) ?bool {
    if (calls.count() == 0) return null;
    return calls.get(.{ @intCast(caller), @intCast(callee) });
}

/// Nobody runs this function, so no pass needs to look at it.
pub fn sleeps(function: usize) bool {
    return asleep.count() != 0 and asleep.contains(@intCast(function));
}

/// Before the first function is optimized. `bad` gets the line that is no choice.
pub fn read(a: A, text: []const u8, bad: *[]const u8) !void {
    var lines = mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |line| {
        bad.* = line;
        var words = mem.tokenizeAny(u8, line[0 .. mem.findScalar(u8, line, '#') orelse line.len], " \t");
        const kind = meta.stringToEnum(enum { limit, call, asleep, rule }, words.next() orelse continue) orelse
            return error.NoChoice;
        switch (kind) {
            .limit => {
                const name = words.next() orelse return error.NoChoice;
                const value = words.next() orelse return error.NoChoice;
                switch (meta.stringToEnum(meta.FieldEnum(Limits), name) orelse return error.NoChoice) {
                    inline else => |field| @field(limits, @tagName(field)) = std.fmt.parseInt(
                        @FieldType(Limits, @tagName(field)),
                        value,
                        10,
                    ) catch return error.NoChoice,
                }
                if (limits.graph > most or limits.caller > most * 4) return error.NoChoice;
            },
            .call => {
                const pair = [2]u32{ try number(&words), try number(&words) };
                const answer = meta.stringToEnum(enum { no, yes }, words.next() orelse return error.NoChoice) orelse
                    return error.NoChoice;
                try calls.put(a, pair, answer == .yes);
            },
            .asleep => try asleep.put(a, try number(&words), {}),
            .rule => {
                if (arena == null) arena = .init(a);
                try tried.rules.append(a, try tried.read(arena.?.allocator(), words.rest()));
                continue;
            },
        }
        if (words.next() != null) return error.NoChoice;
    }
}

fn number(words: *mem.TokenIterator(u8, .any)) !u32 {
    return std.fmt.parseInt(u32, words.next() orelse return error.NoChoice, 10) catch error.NoChoice;
}

pub fn forget(a: A) void {
    limits = .{};
    calls.clearAndFree(a);
    asleep.clearAndFree(a);
    tried.rules.clearAndFree(a);
    if (arena) |*x| x.deinit();
    arena = null;
}

/// Why each call that is left is still a call, for whoever looks for a better choice. Only one thread decides.
pub const Left = struct { caller: u32, callee: u32, why: @import("call_graph.zig").Refusal, cost: u32, limit: u32 };
pub var left: ?*std.ArrayList(Left) = null;

test "choices are read by line, and a line that is none is named" {
    const t = std.testing;
    defer forget(t.allocator);
    var bad: []const u8 = "";
    try read(t.allocator, "# nothing\nlimit graph 1200\ncall 3 4 yes # a remark\ncall 3 5 no\nasleep 9\n\n", &bad);
    try t.expectEqual(1200, limits.graph);
    try t.expectEqual(155, limits.leaf);
    try t.expectEqual(true, call(3, 4));
    try t.expectEqual(false, call(3, 5));
    try t.expectEqual(null, call(4, 3));
    try t.expect(sleeps(9) and !sleeps(3));
    for ([_][]const u8{
        "limit graph", "limit graph 5000", "limit nothing 3", "call 3 4", "call 3 4 maybe",
        "asleep x",    "wake 3",           "asleep 3 4",
    }) |line| {
        try t.expectError(error.NoChoice, read(t.allocator, line, &bad));
        try t.expectEqualStrings(line, bad);
    }
}
