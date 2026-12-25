//! A program out of a disassembler's listing: its functions, what they call, and inside each the blocks, the loops and
//! the paths that end the program. Registers are followed back to constants, which finds calls through the loader's
//! pointers, tables of cases and the text and tables that code uses.
const std = @import("std");
const arm = @import("asm_arm64.zig");
const images = @import("asm_image.zig");
const S = []const u8;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Image = images.Image;
const Insn = arm.Insn;
const Reg = arm.Reg;
const assert = std.debug.assert;
const fmt = std.fmt;
const mem = std.mem;
const testing = std.testing;
const DynamicBitSetUnmanaged = std.DynamicBitSetUnmanaged;
const math = std.math;
const sort = std.sort;

/// More cases than this in one jump are not followed.
const cases_max = 1024;
/// Tables inside cases of tables are followed so deep.
const switch_depth_max = 4;
/// So many steps back from a register to its constant.
const steps_max = 16;

pub const Callee = union(enum) {
    /// An index into `Program.functions`.
    function: u32,
    /// A function outside the program, by name.
    import: S,
    unknown,
};

pub const Call = struct { at: u32, to: Callee };

pub const Block = struct {
    /// Instructions of the whole program, `end` excluded.
    first: u32,
    end: u32,
    next: []const u32 = &.{},
    /// The block that every path to this one goes through. Itself for the entry, null where no path is known.
    dominator: ?u32 = null,
    /// The innermost loop.
    loop: ?u32 = null,
    /// Every path from here ends the program: a panic, an abort.
    dead_end: bool = false,
};

pub const Loop = struct {
    head: u32,
    /// In the order of the program, inner loops included.
    blocks: []const u32,
    parent: ?u32 = null,
    depth: u32 = 1,

    pub fn holds(loop: Loop, block: u32) bool {
        return sort.binarySearch(u32, loop.blocks, block, order) != null;
    }
};

fn order(a: u32, b: u32) math.Order {
    return math.order(a, b);
}

pub const Function = struct {
    first: u32,
    end: u32,
    /// Every symbol at its start. Empty in a stripped program.
    names: []const images.Symbol = &.{},
    blocks: []Block = &.{},
    loops: []Loop = &.{},
    calls: []const Call = &.{},
    /// Only passes on to this one, as the linker's stubs do.
    stub: ?S = null,
    returns: bool = true,
};

pub const Program = struct {
    a: Allocator,
    image: Image,
    insns: []Insn,
    /// Source positions, `FILE:LINE`. The first is empty.
    lines: []const S,
    functions: []Function,

    /// The instruction at an address.
    pub fn at(p: Program, addr: u64) ?u32 {
        const i = sort.binarySearch(Insn, p.insns, addr, struct {
            fn compare(wanted: u64, insn: Insn) math.Order {
                return math.order(wanted, insn.addr);
            }
        }.compare) orelse return null;
        return @intCast(i);
    }

    pub fn functionOf(p: Program, insn: u32) ?u32 {
        const after = sort.upperBound(Function, p.functions, insn, struct {
            fn compare(wanted: u32, function: Function) math.Order {
                return math.order(wanted, function.first);
            }
        }.compare);
        if (after == 0 or insn >= p.functions[after - 1].end) return null;
        return @intCast(after - 1);
    }

    pub fn blockOf(function: Function, insn: u32) ?u32 {
        const after = sort.upperBound(Block, function.blocks, insn, struct {
            fn compare(wanted: u32, block: Block) math.Order {
                return math.order(wanted, block.first);
            }
        }.compare);
        if (after == 0 or insn >= function.blocks[after - 1].end) return null;
        return @intCast(after - 1);
    }

    pub fn body(p: Program, block: Block) []const Insn {
        return p.insns[block.first..block.end];
    }

    pub fn callAt(p: Program, function: Function, insn: u32) ?Callee {
        _ = p;
        for (function.calls) |call| if (call.at == insn) return call.to;
        return null;
    }

    /// The name of a function outside, also behind a stub.
    pub fn importOf(p: Program, to: Callee) ?S {
        return switch (to) {
            .import => |name| name,
            .function => |i| p.functions[i].stub,
            .unknown => null,
        };
    }
};

/// Those after which nothing goes on. A name in a program that is not stripped counts too.
fn endsProgram(name: S) bool {
    const exact = [_]S{
        "abort",              "exit",                "_exit",          "__stack_chk_fail",
        "__assert_rtn",       "__cxa_throw",         "_Unwind_Resume", "pthread_exit",
        "__abort_msg",        "__assert_fail",       "longjmp",        "__cxa_rethrow",
        "abort_with_payload", "__pthread_kill_self",
    };
    for (exact) |one| if (mem.eql(u8, name, one)) return true;
    return false;
}

const Listing = struct { insns: []Insn, lines: []const S };

/// The text that LLVM's `objdump -d -l --no-show-raw-insn` prints.
pub fn listing(a: Allocator, text: S) !Listing {
    var insns: ArrayList(Insn) = .empty;
    var lines: ArrayList(S) = .empty;
    try lines.append(a, "");
    var known: std.StringHashMapUnmanaged(u32) = .empty;
    var line: u32 = 0;
    var it = mem.splitScalar(u8, text, '\n');
    while (it.next()) |row| {
        if (mem.startsWith(u8, row, "; ")) {
            const position = mem.trimEnd(u8, row[2..], " \r");
            const colon = mem.findScalarLast(u8, position, ':') orelse continue;
            _ = fmt.parseUnsigned(u32, position[colon + 1 ..], 10) catch continue;
            const entry = try known.getOrPut(a, position);
            if (!entry.found_existing) {
                entry.value_ptr.* = @intCast(lines.items.len);
                try lines.append(a, position);
            }
            line = entry.value_ptr.*;
            continue;
        }
        const colon = mem.findScalar(u8, row, ':') orelse continue;
        const addr = fmt.parseUnsigned(u64, mem.trim(u8, row[0..colon], " "), 16) catch {
            line = 0;
            continue;
        };
        const rest = mem.trim(u8, row[colon + 1 ..], " \t\r");
        const gap = mem.findAny(u8, rest, " \t") orelse rest.len;
        if (gap == 0) continue;
        var insn = arm.parse(addr, rest[0..gap], uncommented(mem.trim(u8, rest[gap..], " \t")));
        insn.line = line;
        if (insns.items.len > 0 and insns.items[insns.items.len - 1].addr >= addr) return error.ListingOutOfOrder;
        try insns.append(a, insn);
    }
    if (insns.items.len == 0) return error.NoInstructions;
    return .{ .insns = insns.items, .lines = lines.items };
}

fn uncommented(args: S) S {
    const end = @min(mem.findScalar(u8, args, ';') orelse args.len, mem.find(u8, args, "//") orelse args.len);
    return mem.trimEnd(u8, args[0..end], " \t");
}

pub fn build(a: Allocator, image: Image, text: S) !Program {
    const read = try listing(a, text);
    var p: Program = .{ .a = a, .image = image, .insns = read.insns, .lines = read.lines, .functions = &.{} };
    p.functions = try split(&p);
    for (p.functions) |*function| {
        function.blocks = try blocks(&p, function.*, &.{});
        try dominators(a, function.blocks);
        // A case may start with another table.
        var known: usize = 0;
        for (0..switch_depth_max) |_| {
            const found = try switches(&p, function.*);
            if (found.len == known) break;
            known = found.len;
            function.blocks = try blocks(&p, function.*, found);
            try dominators(a, function.blocks);
        }
    }
    for (p.functions) |*function| function.calls = try calls(&p, function.*);
    for (p.functions) |*function| function.stub = stubOf(p, function.*);
    try endings(&p);
    for (p.functions) |*function| {
        try dominators(a, function.blocks);
        function.loops = try loops(a, function.blocks);
    }
    return p;
}

/// Functions start at symbols, at what the linker recorded and at the targets of calls.
fn split(p: *Program) ![]Function {
    const a = p.a;
    var starts: ArrayList(u64) = .empty;
    try starts.append(a, p.insns[0].addr);
    try starts.append(a, p.image.entry);
    for (p.image.symbols) |symbol| try starts.append(a, symbol.addr);
    try starts.appendSlice(a, p.image.starts);
    for (p.insns, 0..) |insn, i| {
        if (insn.kind == .call) try starts.append(a, insn.target);
        if (i > 0 and insn.addr != p.insns[i - 1].addr + 4) try starts.append(a, insn.addr);
    }
    mem.sort(u64, starts.items, {}, sort.asc(u64));
    var out: ArrayList(Function) = .empty;
    var last: u64 = 0;
    for (starts.items) |start| {
        if (start == last) continue;
        last = start;
        const first = p.at(start) orelse continue;
        if (out.items.len > 0) out.items[out.items.len - 1].end = first;
        try out.append(a, .{ .first = first, .end = @intCast(p.insns.len), .names = namesAt(p.image.symbols, start) });
    }
    return out.items;
}

fn namesAt(symbols: []const images.Symbol, addr: u64) []const images.Symbol {
    const range = sort.equalRange(images.Symbol, symbols, addr, struct {
        fn compare(wanted: u64, symbol: images.Symbol) math.Order {
            return math.order(wanted, symbol.addr);
        }
    }.compare);
    return symbols[range[0]..range[1]];
}

fn endsBlock(insn: Insn) bool {
    return switch (insn.kind) {
        .plain, .load, .store => false,
        // Whether a call comes back is known only later.
        .jump, .jump_register, .branch, .call, .call_register, .ret, .trap => true,
    };
}

/// The target inside the function, as an instruction.
fn inside(p: *const Program, function: Function, addr: u64) ?u32 {
    if (addr < p.insns[function.first].addr) return null;
    const i = p.at(addr) orelse return null;
    return if (i >= function.first and i < function.end) i else null;
}

/// A jump through a table: where it stands, and the instructions that it goes to.
const Switch = struct { at: u32, to: []const u32 };

fn blocks(p: *const Program, function: Function, tables: []const Switch) ![]Block {
    const a = p.a;
    const n = function.end - function.first;
    var leads: DynamicBitSetUnmanaged = try .initEmpty(a, n + 1);
    defer leads.deinit(a);
    leads.set(0);
    for (p.insns[function.first..function.end], 0..) |insn, i| {
        if (!endsBlock(insn)) continue;
        leads.set(i + 1);
        if (insn.kind != .branch and insn.kind != .jump) continue;
        if (inside(p, function, insn.target)) |to| leads.set(to - function.first);
    }
    for (tables) |table| for (table.to) |to| leads.set(to - function.first);
    leads.unset(n);
    var out: ArrayList(Block) = .empty;
    var it = leads.iterator(.{});
    while (it.next()) |lead| {
        const first: u32 = function.first + @as(u32, @intCast(lead));
        if (out.items.len > 0) out.items[out.items.len - 1].end = first;
        try out.append(a, .{ .first = first, .end = function.end });
    }
    for (out.items, 0..) |*block, i| {
        const last = p.insns[block.end - 1];
        const follows = i + 1 < out.items.len;
        var next: [2]u32 = undefined;
        var count: usize = 0;
        if (last.kind == .branch or last.kind == .jump) {
            if (inside(p, function, last.target)) |to| {
                next[count] = leading(out.items, to);
                count += 1;
            }
        }
        const goes_on = switch (last.kind) {
            .jump, .jump_register, .ret, .trap => false,
            else => true,
        };
        if (goes_on and follows and (count == 0 or next[0] != i + 1)) {
            next[count] = @intCast(i + 1);
            count += 1;
        }
        block.next = try a.dupe(u32, next[0..count]);
    }
    for (tables) |table| {
        const to = try a.alloc(u32, table.to.len);
        for (to, table.to) |*block, insn| block.* = leading(out.items, insn);
        out.items[Program.blockOf(.{ .first = 0, .end = 0, .blocks = out.items }, table.at).?].next = to;
    }
    return out.items;
}

/// The block that starts at this instruction.
fn leading(all: []const Block, insn: u32) u32 {
    const i = sort.binarySearch(Block, all, insn, struct {
        fn compare(wanted: u32, block: Block) math.Order {
            return math.order(wanted, block.first);
        }
    }.compare);
    return @intCast(i.?);
}

fn predecessors(a: Allocator, all: []const Block) ![]const []const u32 {
    const lists = try a.alloc(ArrayList(u32), all.len);
    @memset(lists, .empty);
    for (all, 0..) |block, i| for (block.next) |to| try lists[to].append(a, @intCast(i));
    const out = try a.alloc([]const u32, all.len);
    for (out, lists) |*to, from| to.* = from.items;
    return out;
}

/// The blocks that the entry reaches, each after what leads to it except along loops.
pub fn reversePostorder(a: Allocator, all: []const Block) ![]const u32 {
    var out: ArrayList(u32) = .empty;
    if (all.len == 0) return out.items;
    var seen: DynamicBitSetUnmanaged = try .initEmpty(a, all.len);
    var stack: ArrayList(struct { block: u32, edge: u32 }) = .empty;
    seen.set(0);
    try stack.append(a, .{ .block = 0, .edge = 0 });
    while (stack.items.len > 0) {
        const top = &stack.items[stack.items.len - 1];
        const next = all[top.block].next;
        if (top.edge == next.len) {
            try out.append(a, top.block);
            _ = stack.pop();
            continue;
        }
        const to = next[top.edge];
        top.edge += 1;
        if (seen.isSet(to)) continue;
        seen.set(to);
        try stack.append(a, .{ .block = to, .edge = 0 });
    }
    mem.reverse(u32, out.items);
    return out.items;
}

/// Cooper, Harvey and Kennedy, "A Simple, Fast Dominance Algorithm".
fn dominators(a: Allocator, all: []Block) !void {
    if (all.len == 0) return;
    for (all) |*block| block.dominator = null;
    const sequence = try reversePostorder(a, all);
    const place = try a.alloc(u32, all.len);
    for (sequence, 0..) |block, i| place[block] = @intCast(i);
    const before = try predecessors(a, all);
    all[0].dominator = 0;
    var changed = true;
    // Each round moves some dominator closer to the entry, so it ends.
    while (changed) {
        changed = false;
        for (sequence[1..]) |block| {
            var best: ?u32 = null;
            for (before[block]) |from| {
                if (all[from].dominator == null) continue;
                best = if (best) |other| meet(all, place, from, other) else from;
            }
            if (all[block].dominator != best) {
                all[block].dominator = best;
                changed = true;
            }
        }
    }
}

fn meet(all: []const Block, place: []const u32, a: u32, b: u32) u32 {
    var x = a;
    var y = b;
    while (x != y) {
        while (place[x] > place[y]) x = all[x].dominator.?;
        while (place[y] > place[x]) y = all[y].dominator.?;
    }
    return x;
}

pub fn dominates(all: []const Block, above: u32, below: u32) bool {
    var at = below;
    while (at != above) {
        const up = all[at].dominator orelse return false;
        if (up == at) return false;
        at = up;
    }
    return true;
}

/// Natural loops: an edge back to a block that dominates its start, and all that reaches the edge without that block.
fn loops(a: Allocator, all: []Block) ![]Loop {
    const before = try predecessors(a, all);
    var out: ArrayList(Loop) = .empty;
    for (0..all.len) |head| {
        var members: DynamicBitSetUnmanaged = try .initEmpty(a, all.len);
        var todo: ArrayList(u32) = .empty;
        for (before[head]) |from| {
            if (all[from].dominator == null or !dominates(all, @intCast(head), from)) continue;
            try todo.append(a, from);
        }
        if (todo.items.len == 0) continue;
        members.set(head);
        while (todo.pop()) |block| {
            if (members.isSet(block)) continue;
            members.set(block);
            for (before[block]) |from| if (all[from].dominator != null) try todo.append(a, from);
        }
        var list: ArrayList(u32) = .empty;
        var it = members.iterator(.{});
        while (it.next()) |block| try list.append(a, @intCast(block));
        try out.append(a, .{ .head = @intCast(head), .blocks = list.items });
    }
    for (out.items, 0..) |*loop, i| {
        for (out.items, 0..) |outer, j| {
            if (i == j or outer.blocks.len <= loop.blocks.len or !outer.holds(loop.head)) continue;
            if (loop.parent) |known| if (out.items[known].blocks.len <= outer.blocks.len) continue;
            loop.parent = @intCast(j);
        }
    }
    for (out.items) |*loop| {
        var up = loop.parent;
        while (up) |outer| : (up = out.items[outer].parent) loop.depth += 1;
    }
    for (out.items, 0..) |loop, i| {
        for (loop.blocks) |block| {
            const inner = if (all[block].loop) |known| out.items[known].depth else 0;
            if (loop.depth > inner) all[block].loop = @intCast(i);
        }
    }
    return out.items;
}

fn calls(p: *const Program, function: Function) ![]const Call {
    var out: ArrayList(Call) = .empty;
    for (p.insns[function.first..function.end], function.first..) |insn, i| {
        const at: u32 = @intCast(i);
        switch (insn.kind) {
            .call => try out.append(p.a, .{ .at = at, .to = calleeAt(p, insn.target) }),
            .call_register => try out.append(p.a, .{ .at = at, .to = through(p, function, at, insn) }),
            // A last call that goes there instead of coming back.
            .jump => if (inside(p, function, insn.target) == null) {
                try out.append(p.a, .{ .at = at, .to = calleeAt(p, insn.target) });
            },
            else => {},
        }
    }
    return out.items;
}

fn calleeAt(p: *const Program, addr: u64) Callee {
    const insn = p.at(addr) orelse return .unknown;
    return .{ .function = p.functionOf(insn) orelse return .unknown };
}

fn through(p: *const Program, function: Function, at: u32, insn: Insn) Callee {
    const reg = insn.first() orelse return .unknown;
    return switch (valueOf(p, function, at, reg) orelse return .unknown) {
        .import => |name| .{ .import = name },
        .number => |addr| calleeAt(p, addr),
    };
}

/// `adrp x16; ldr x16, [x16]; br x16`.
fn stubOf(p: Program, function: Function) ?S {
    if (function.end - function.first > 4 or function.blocks.len == 0) return null;
    for (function.first..function.end) |i| {
        if (p.insns[i].kind != .jump_register) continue;
        const reg = p.insns[i].first() orelse return null;
        const value = valueOf(&p, function, @intCast(i), reg) orelse return null;
        return if (value == .import) value.import else null;
    }
    return null;
}

pub const Value = union(enum) { number: u64, import: S };

/// What a register holds just before an instruction, when that is the same on every path and known without running.
pub fn valueOf(p: *const Program, function: Function, before: u32, reg: Reg) ?Value {
    return valueWithin(p, function, before, reg, steps_max);
}

fn valueWithin(p: *const Program, function: Function, before: u32, reg: Reg, steps: u32) ?Value {
    if (steps == 0) return null;
    const at = definition(p, function, before, reg) orelse return null;
    const insn = p.insns[at];
    if (insn.kind == .load) {
        const slot = if (insn.mem) |access| slot: {
            if (access.index != null or access.size != 8 or access.advance != 0) return null;
            const base = valueWithin(p, function, at, access.base, steps - 1) orelse return null;
            if (base != .number) return null;
            break :slot base.number +% @as(u64, @bitCast(access.offset));
        } else insn.target;
        if (p.image.imports.get(slot)) |name| return .{ .import = name };
        if (p.image.pointers.get(slot)) |addr| return .{ .number = addr };
        const bytes = p.image.constant(slot, 8) orelse return null;
        return .{ .number = mem.readInt(u64, bytes[0..8], .little) };
    }
    if (insn.kind != .plain) return null;
    if (insn.is("adr") or insn.is("adrp")) return .{ .number = insn.target };
    if (insn.is("mov") or insn.is("movz") or insn.is("dup") or insn.is("movi") or insn.is("fmov")) {
        if (insn.constant) |value| return .{ .number = @bitCast(value) };
        const from = arm.register(insn.operand(1)) orelse {
            const word = insn.operand(1);
            return if (mem.eql(u8, word, "xzr") or mem.eql(u8, word, "wzr")) .{ .number = 0 } else null;
        };
        return valueWithin(p, function, at, from, steps - 1);
    }
    if (insn.is("movk")) {
        const low = valueWithin(p, function, at, reg, steps - 1) orelse return null;
        const shift = shiftOf(insn);
        const piece: u64 = @bitCast(arm.number(insn.operand(1)) orelse return null);
        if (low != .number or shift > 48) return null;
        return .{ .number = low.number & ~(@as(u64, 0xffff) << shift) | piece << shift };
    }
    if ((insn.is("add") or insn.is("sub")) and insn.lane == 0) {
        const from = arm.register(insn.operand(1)) orelse return null;
        const left = valueWithin(p, function, at, from, steps - 1) orelse return null;
        const amount: u64 = @bitCast(arm.number(insn.operand(2)) orelse return null);
        const right = amount << shiftOf(insn);
        if (left != .number) return null;
        return .{ .number = if (insn.is("add")) left.number +% right else left.number -% right };
    }
    return null;
}

fn shiftOf(insn: Insn) u6 {
    const word = insn.operand(operandsOf(insn) - 1);
    const mark = mem.find(u8, word, "lsl #") orelse return 0;
    return @intCast(@min(63, arm.number(word[mark + 4 ..]) orelse 0));
}

fn operandsOf(insn: Insn) usize {
    var it: arm.Operands = .{ .text = insn.args };
    var n: usize = 0;
    while (it.next()) |_| n += 1;
    return @max(n, 1);
}

fn writes(insn: Insn, reg: Reg) bool {
    if (insn.writes.isSet(reg)) return true;
    // A callee may use the registers below x19 and the vectors except the low halves of v8 to v15.
    if (insn.kind != .call and insn.kind != .call_register) return false;
    return reg < 19 or reg == 30 or reg == arm.flags or reg >= arm.first_vector and (reg < 40 or reg >= 48);
}

/// The one instruction that gave the register its value here. Null when several may have, or it came with the call.
pub fn definition(p: *const Program, function: Function, before: u32, reg: Reg) ?u32 {
    var block = Program.blockOf(function, before) orelse return null;
    var end = before;
    while (true) {
        var i = end;
        while (i > function.blocks[block].first) {
            i -= 1;
            if (writes(p.insns[i], reg)) return if (p.insns[i].writes.isSet(reg)) i else null;
        }
        const up = function.blocks[block].dominator orelse return null;
        // Up the dominators, so it ends at the entry.
        if (up == block) return null;
        if (changedBetween(p, function, up, block, reg)) return null;
        block = up;
        end = function.blocks[up].end;
    }
}

/// Whether some path from the end of `above` to the start of `below` writes it, going by the order in the program: what
/// stands elsewhere counts only when it can come back, which is a loop around both and holds `below`.
fn changedBetween(p: *const Program, function: Function, above: u32, below: u32, reg: Reg) bool {
    var from = above + 1;
    var to = below;
    // A later jump back to `below` or to something between.
    for (function.blocks, 0..) |block, i| {
        if (i < below) continue;
        for (block.next) |next| {
            if (next <= below and next > above) {
                to = @max(to, @as(u32, @intCast(i)) + 1);
            }
        }
    }
    if (above > below) {
        from = below;
        to = @intCast(function.blocks.len);
    }
    for (from..to) |i| {
        if (i == above) continue;
        for (p.body(function.blocks[i])) |insn| if (writes(insn, reg)) return true;
    }
    return false;
}

fn switches(p: *const Program, function: Function) ![]const Switch {
    var out: ArrayList(Switch) = .empty;
    for (p.insns[function.first..function.end], function.first..) |insn, i| {
        if (insn.kind != .jump_register) continue;
        const at: u32 = @intCast(i);
        const to = try cases(p, function, at);
        if (to.len > 0) try out.append(p.a, .{ .at = at, .to = to });
    }
    return out.items;
}

/// The instructions that a jump through a table goes to. LLVM and Blaze both add an entry of the table, times four or
/// not, to an address, or load the whole address.
fn cases(p: *const Program, function: Function, at: u32) ![]const u32 {
    const reg = p.insns[at].first() orelse return &.{};
    const made = definition(p, function, at, reg) orelse return &.{};
    var from: u64 = 0;
    var scale: u6 = 0;
    var load = p.insns[made];
    var load_at = made;
    if (load.is("add")) {
        const left = arm.register(load.operand(1)) orelse return &.{};
        const right = arm.register(load.operand(2)) orelse return &.{};
        scale = @max(shiftOf(load), @as(u6, if (mem.endsWith(u8, load.args, "#2")) 2 else 0));
        const one = valueOf(p, function, made, left);
        const other = valueOf(p, function, made, right);
        const entry = if (one != null) right else left;
        const base = one orelse other orelse return &.{};
        if (base != .number) return &.{};
        from = base.number;
        load_at = definition(p, function, made, entry) orelse return &.{};
        load = p.insns[load_at];
    }
    if (load.kind != .load) return &.{};
    const access = load.mem orelse return &.{};
    if (access.index == null) return &.{};
    const table = valueOf(p, function, load_at, access.base) orelse return &.{};
    if (table != .number) return &.{};
    const signed = mem.startsWith(u8, load.op, "ldrs");
    return entries(
        p,
        function,
        .{ .addr = table.number, .size = @intCast(access.size), .signed = signed },
        from,
        scale,
    );
}

const Table = struct { addr: u64, size: u8, signed: bool };

fn entries(p: *const Program, function: Function, table: Table, from: u64, scale: u6) ![]const u32 {
    var out: ArrayList(u32) = .empty;
    for (0..cases_max) |i| {
        const slot = table.addr + i * table.size;
        const entry: u64 = if (p.image.pointers.get(slot)) |addr| addr else entry: {
            const bytes = p.image.bytes(slot, table.size) orelse break;
            break :entry switch (table.size) {
                1 => bytes[0],
                2 => mem.readInt(u16, bytes[0..2], .little),
                4 => word: {
                    const word = mem.readInt(u32, bytes[0..4], .little);
                    break :word if (table.signed) @bitCast(@as(i64, @as(i32, @bitCast(word)))) else word;
                },
                8 => mem.readInt(u64, bytes[0..8], .little),
                else => break,
            };
        };
        // Nothing says how long the table is: it ends at the first entry that leads elsewhere.
        const insn = inside(p, function, from +% (entry << scale)) orelse break;
        if (mem.findScalar(u32, out.items, insn) == null) try out.append(p.a, insn);
    }
    return out.items;
}

/// Which functions come back, and which blocks cannot.
fn endings(p: *Program) !void {
    var changed = true;
    // A function only ever goes from returning to not, so it ends.
    while (changed) {
        changed = false;
        for (p.functions) |*function| {
            if (!function.returns) continue;
            if (function.stub) |name| {
                function.returns = !endsProgram(name);
            } else {
                for (function.names) |symbol| {
                    if (endsProgram(symbol.name)) {
                        function.returns = false;
                    }
                }
                if (function.returns) function.returns = try comesBack(p.*, function.*);
            }
            changed = changed or !function.returns;
        }
    }
    for (p.functions) |function| {
        for (function.blocks) |*block| {
            if (stops(p.*, function, block.*)) {
                block.next = &.{};
                block.dead_end = true;
            }
        }
        var again = true;
        // A block only ever becomes a dead end.
        while (again) {
            again = false;
            for (function.blocks) |*block| {
                if (block.dead_end or block.next.len == 0) continue;
                for (block.next) |to| {
                    if (!function.blocks[to].dead_end) break;
                } else {
                    block.dead_end = true;
                    again = true;
                }
            }
        }
    }
}

fn stops(p: Program, function: Function, block: Block) bool {
    const last = p.insns[block.end - 1];
    return switch (last.kind) {
        .trap => true,
        .call, .call_register, .jump => switch (p.callAt(function, block.end - 1) orelse return false) {
            .function => |i| !p.functions[i].returns,
            .import => |name| endsProgram(name),
            .unknown => false,
        },
        else => false,
    };
}

fn comesBack(p: Program, function: Function) !bool {
    var seen: DynamicBitSetUnmanaged = try .initEmpty(p.a, function.blocks.len);
    defer seen.deinit(p.a);
    var todo: ArrayList(u32) = .empty;
    defer todo.deinit(p.a);
    try todo.append(p.a, 0);
    while (todo.pop()) |i| {
        if (seen.isSet(i)) continue;
        seen.set(i);
        const block = function.blocks[i];
        if (stops(p, function, block)) continue;
        const last = p.insns[block.end - 1];
        // Also where the way on is not known, and where the last function of a section runs out.
        if (last.kind == .ret or block.next.len == 0) return true;
        if (last.kind == .jump and p.callAt(function, block.end - 1) != null) return true;
        try todo.appendSlice(p.a, block.next);
    }
    return false;
}

/// A program out of a listing alone, for tests. Labels stand as `NAME:` before the code.
pub fn fromText(a: Allocator, text: S) !Program {
    var image: Image = .{ .format = .elf, .base = 0 };
    var symbols: ArrayList(images.Symbol) = .empty;
    var it = mem.splitScalar(u8, text, '\n');
    // As the disassembler heads a function: `0000000100000dac <name>:`.
    while (it.next()) |row| {
        if (!mem.endsWith(u8, row, ">:")) continue;
        const gap = mem.find(u8, row, " <") orelse continue;
        const addr = fmt.parseUnsigned(u64, row[0..gap], 16) catch continue;
        try symbols.append(a, .{ .addr = addr, .name = row[gap + 2 .. row.len - 2] });
    }
    image.symbols = symbols.items;
    if (symbols.items.len > 0) image.entry = symbols.items[0].addr;
    return build(a, image, text);
}

test "blocks, nested loops and paths that end the program" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const p = try fromText(arena.allocator(),
        \\0000000000001000 <work>:
        \\; /src/work.rs:7
        \\    1000:  mov x9, #0x0 ; =0
        \\    1004:  mov x10, #0x0
        \\    1008:  cmp x10, x1
        \\    100c:  b.hs 0x1030 <work+0x30>
        \\; /src/work.rs:8
        \\    1010:  ldr x11, [x0, x10, lsl #3]
        \\    1014:  add x9, x9, x11
        \\    1018:  add x10, x10, #0x1
        \\    101c:  cmp x10, x2
        \\    1020:  b.lo 0x1008 <work+0x8>
        \\    1024:  subs x3, x3, #0x1
        \\    1028:  b.ne 0x1004 <work+0x4>
        \\    102c:  ret
        \\    1030:  bl 0x1034 <stop>
        \\0000000000001034 <stop>:
        \\    1034:  brk #0x1
    );
    try testing.expectEqual(2, p.functions.len);
    try testing.expect(!p.functions[1].returns);
    const work = p.functions[0];
    try testing.expect(work.returns);
    try testing.expectEqual(2, work.loops.len);
    const inner = work.loops[1];
    try testing.expectEqual(0x1008, p.insns[work.blocks[inner.head].first].addr);
    try testing.expectEqual(2, inner.depth);
    try testing.expectEqual(0, inner.parent.?);
    try testing.expectEqual(2, inner.blocks.len);
    try testing.expect(work.blocks[work.blocks.len - 1].dead_end);
    try testing.expect(!work.blocks[inner.head].dead_end);
    try testing.expectEqualStrings("/src/work.rs:8", p.lines[p.insns[4].line]);
}

test "a constant is followed through moves, halves and dominating blocks but not past a change" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const p = try fromText(arena.allocator(),
        \\0000000000001000 <f>:
        \\    1000:  mov x9, #0x1234
        \\    1004:  movk x9, #0x5678, lsl #16
        \\    1008:  mov x10, x9
        \\    100c:  mov x11, #0x1
        \\    1010:  cbz x0, 0x1018 <f+0x18>
        \\    1014:  add x11, x11, #0x1
        \\    1018:  add x12, x10, #0x4
        \\    101c:  ret
    );
    const f = p.functions[0];
    try testing.expectEqual(0x56781234, valueOf(&p, f, 6, 10).?.number);
    try testing.expectEqual(0x56781238, valueOf(&p, f, 7, 12).?.number);
    try testing.expectEqual(null, valueOf(&p, f, 6, 11));
    try testing.expectEqual(null, valueOf(&p, f, 6, 0));
}
