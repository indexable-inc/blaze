//! Whether two pieces of code are the same but for the names of their registers and where they stand.
const std = @import("std");
const arm = @import("asm_arm64.zig");
const flow = @import("asm_flow.zig");
const matching = @import("asm_match.zig");
const S = []const u8;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Program = flow.Program;
const Side = matching.Side;
const mem = std.mem;
const testing = std.testing;

/// Registers of one side and the names that they get in the order in which they first appear.
const Names = struct {
    given: [65]u8 = @splat(0),
    next: [2]u8 = .{ 1, 1 },

    fn of(names: *Names, reg: arm.Reg) u8 {
        if (reg == arm.sp) return 0xff;
        const kind = @intFromBool(reg >= arm.first_vector);
        if (names.given[reg] == 0) {
            names.given[reg] = names.next[kind];
            names.next[kind] += 1;
        }
        return names.given[reg];
    }
};

pub fn same(a: Allocator, left: Side, x: u32, right: Side, y: u32) !bool {
    const one = try spelled(a, left, x);
    const other = try spelled(a, right, y);
    return mem.eql(u8, one, other);
}

fn spelled(a: Allocator, side: Side, index: u32) !S {
    const part = side.parts[index];
    const function = side.p.functions[part.function];
    var out: ArrayList(u8) = .empty;
    var names: Names = .{};
    for (function.blocks, 0..) |block, i| {
        const within = !part.isLoop() or for (part.loops) |loop| {
            if (function.loops[loop].holds(@intCast(i))) break true;
        } else false;
        if (!within) continue;
        for (block.first..block.end) |at| try spell(a, side.p, function, @intCast(at), &names, &out);
    }
    return out.items;
}

fn spell(a: Allocator, p: *const Program, function: flow.Function, at: u32, names: *Names, out: *ArrayList(u8)) !void {
    const insn = p.insns[at];
    try out.print(a, "\n{s} {d}", .{ insn.op, insn.lane });
    var it = mem.tokenizeAny(u8, insn.args, " ,{}");
    while (it.next()) |word| {
        const plain = mem.trim(u8, word, "[]!");
        if (mem.startsWith(u8, plain, "0x")) {
            const inside = p.at(insn.target);
            // How far a jump goes, but not where the linker put a function or a table.
            if (inside != null and inside.? >= function.first and inside.? < function.end)
                try out.print(a, " {d}", .{@as(i64, inside.?) - at})
            else
                try out.appendSlice(a, " away");
        } else if (plain.len > 0 and plain[0] == '<') {
            continue;
        } else if (arm.register(plain)) |reg| {
            try out.print(a, " {c}{d}{s}{s}", .{
                plain[0],
                names.of(reg),
                if (mem.findScalar(u8, plain, '.')) |dot| plain[dot..] else "",
                if (word[word.len - 1] == '!') "!" else "",
            });
        } else if (plain.len > 0 and plain[0] == '#' and lowHalf(p, at)) {
            try out.appendSlice(a, " low");
        } else try out.print(a, " {s}", .{plain});
    }
}

/// The rest of an address that `adrp` began just before: another place in another file.
fn lowHalf(p: *const Program, at: u32) bool {
    const insn = p.insns[at];
    const base = if (insn.mem) |access|
        access.base
    else if (insn.is("add"))
        arm.register(insn.operand(1)) orelse return false
    else
        return false;
    var i = at;
    for (0..4) |_| {
        if (i == 0) return false;
        i -= 1;
        if (p.insns[i].writes.isSet(base)) return p.insns[i].is("adrp");
    }
    return false;
}

fn sameText(a: Allocator, one: S, other: S) !bool {
    const p = try flow.fromText(a, one);
    const q = try flow.fromText(a, other);
    return same(a, try .init(a, &p), 0, try .init(a, &q), 0);
}

test "other registers and another place are the same code, another constant or order is not" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const code =
        \\0000000000001000 <f>:
        \\    1000:  ldr x3, [x0], #0x8
        \\    1004:  eor x2, x2, x3
        \\    1008:  subs x1, x1, #0x1
        \\    100c:  b.ne 0x1000 <f>
        \\    1010:  ret
    ;
    try testing.expect(try sameText(a, code,
        \\0000000000002000 <g>:
        \\    2000:  ldr x8, [x20], #0x8
        \\    2004:  eor x9, x9, x8
        \\    2008:  subs x10, x10, #0x1
        \\    200c:  b.ne 0x2000 <g>
        \\    2010:  ret
    ));
    try testing.expect(!try sameText(a, code,
        \\0000000000002000 <g>:
        \\    2000:  ldr x8, [x20], #0x10
        \\    2004:  eor x9, x9, x8
        \\    2008:  subs x10, x10, #0x1
        \\    200c:  b.ne 0x2000 <g>
        \\    2010:  ret
    ));
    // The same words, but it adds up the pointer.
    try testing.expect(!try sameText(a, code,
        \\0000000000002000 <g>:
        \\    2000:  ldr x8, [x20], #0x8
        \\    2004:  eor x9, x9, x20
        \\    2008:  subs x10, x10, #0x1
        \\    200c:  b.ne 0x2000 <g>
        \\    2010:  ret
    ));
}
