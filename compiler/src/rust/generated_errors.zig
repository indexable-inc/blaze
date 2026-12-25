//! A control and a single edit share the same generated crate. Check the
//! control first so an unrelated refusal can never kill a mutant.
const std = @import("std");
const checker = @import("check.zig");
const A = std.mem.Allocator;
const S = []const u8;
const testing = std.testing;

const Edit = struct {
    before: S,
    good: S,
    bad: S,
    after: S,
    code: u16,
};

const edits = [_]Edit{
    .{
        .before = "fn probe(x:&mut u32,y:&mut u32){let a=x;let b=",
        .good = "y",
        .bad = "x",
        .after = ";}",
        .code = 382,
    },
    .{
        .before = "fn probe(x:&mut u32,y:&mut u32){pair(x,",
        .good = "y",
        .bad = "x",
        .after = ")} fn pair(a:&mut u32,b:&mut u32){}",
        .code = 499,
    },
    .{
        .before = "fn probe(b:bool)->u32{match b{true=>checksum(1),",
        .good = "false=>0",
        .bad = "",
        .after = "}}",
        .code = 4,
    },
    .{ .before = "fn probe()->u32{checksum(", .good = "1", .bad = "true", .after = ")}", .code = 308 },
};

pub fn check(a: A, valid: S, seed: u64, edition: @import("ids.zig").Edition) !void {
    const edit = edits[seed % edits.len];
    for ([_]bool{ false, true }) |broken| {
        const replacement = if (broken) edit.bad else edit.good;
        const source = try std.mem.concat(a, u8, &.{ valid, "\n", edit.before, replacement, edit.after });
        errdefer std.debug.print("seed {d}, mutant E{d}, broken={}\n{s}\n", .{ seed, edit.code, broken, source });
        var session = try @import("session.zig").Session.init(a, &.{});
        var product: @import("mono/mod.zig").Product = .{};
        const crate = try @import("compile.zig").add(&session, source, &product, edition, &.{});
        var db = try session.queries(1);
        const report = try checker.program(a, testing.allocator, &db, &.{.{ .crate = crate }}, .{}, null, .flow, null);
        errdefer for (report.faults) |fault| std.debug.print("{s} {any}\n", .{ fault.reason, fault.codes });
        if (!broken) {
            if (report.status() == 1) return error.ValidProgramRefused;
            if (report.status() != 0) return error.IncompleteControl;
            continue;
        }
        if (report.status() == 0) return error.AcceptedMutant;
        for (report.faults) |fault| {
            if (fault.certain and fault.codes.len != 0 and fault.codes[0] == edit.code) break;
        } else return error.WrongDiagnostic;
    }
}

// Smith.slice replays a little-endian length followed by the raw bytes.
test "swarm syntax bytes end at EOF or give an ordinary diagnostic" {
    const memory = try testing.allocator.alloc(u8, 8 * 1024 * 1024);
    defer testing.allocator.free(memory);
    try testing.fuzz(memory, syntax, .{ .corpus = &.{
        "\xff\xff\xff\xfffn f(){",
        "\xff\xff\xff\xff/* /* */",
        "\xff\xff\xff\xff\x00\xff",
        "\xff\xff\xff\xfffn f(){}",
    } });
}

fn syntax(memory: []u8, smith: *testing.Smith) !void {
    var bytes: [4097]u8 = undefined;
    bytes[0] = ')';
    const end = 1 + smith.slice(bytes[1..]);
    // A verbatim input may be legal. The leading unmatched delimiter never is.
    for ([_]usize{ 1, 0 }) |start| {
        var buffer = std.heap.FixedBufferAllocator.init(memory);
        const a = buffer.allocator();
        const symbols = try a.create(@import("symbols.zig").Symbols);
        try symbols.init(a);
        const input = bytes[start..end];
        errdefer std.debug.print("syntax input {x}\n", .{input});
        const tokens = try @import("syntax/source.zig").lex(a, symbols, input, .rust2024);
        var fuel: u32 = @intCast(512 * tokens.tags.len);
        const result = try @import("syntax/parse.zig").bounded(a, &tokens, &fuel);
        const faults = result.tree.faults();
        try testing.expect(result.end < tokens.tags.len);
        if (faults.len == 0) {
            try testing.expect(start == 1);
            try testing.expect(tokens.tags[result.end] == .eof);
        }
        for (faults) |fault| {
            try testing.expect(fault.message.len != 0);
            try testing.expect(@backingInt(fault.token) < tokens.tags.len);
        }
    }
}
