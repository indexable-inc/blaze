//! Not for landing: real counts of blocks instead of guesses.
const std = @import("std");
extern "c" fn fopen([*:0]const u8, [*:0]const u8) ?*anyopaque;
extern "c" fn fread([*]u8, usize, usize, *anyopaque) usize;
extern "c" fn fclose(*anyopaque) c_int;
var state: std.atomic.Value(u8) = .init(0);
var text: []const u8 = "";
fn load() []const u8 {
    while (true) switch (state.load(.acquire)) {
        2 => return text,
        0 => if (state.cmpxchgStrong(0, 1, .acq_rel, .acquire) == null) {
            if (std.c.getenv("ORACLE")) |path| {
                const file = fopen(path, "r") orelse unreachable;
                const buffer = std.heap.page_allocator.alloc(u8, 64 << 20) catch unreachable;
                text = buffer[0..fread(buffer.ptr, 1, buffer.len, file)];
                _ = fclose(file);
            }
            state.store(2, .release);
        },
        else => std.atomic.spinLoopHint(),
    };
}
pub threadlocal var id: u32 = 0;
/// Lines `name count count ...`, one count for each block.
pub fn counts(often: []u32) void {
    if (std.c.getenv("JUDGE") == null or std.c.getenv("REAL") != null) _ = judge(often);
}
/// How often the function runs, where that is known.
pub fn judge(often: []u32) ?u64 {
    var buffer: [16]u8 = undefined;
    const name = std.fmt.bufPrint(&buffer, "f{d}", .{id}) catch unreachable;
    const all = load();
    if (all.len == 0) return null;
    var from: usize = 0;
    while (std.mem.findPos(u8, all, from, name)) |at| {
        from = at + name.len;
        if (at != 0 and all[at - 1] != '\n' or all[from] != ' ') continue;
        const end = std.mem.findScalarPos(u8, all, from, '\n') orelse all.len;
        var words = std.mem.tokenizeScalar(u8, all[from..end], ' ');
        const once = std.fmt.parseInt(u64, words.next() orelse return null, 10) catch unreachable;
        if (once == 0) return null;
        words.reset();
        for (often) |*x| {
            const n = std.fmt.parseInt(u64, words.next() orelse return null, 10) catch unreachable;
            x.* = @intCast(@max(1, @min(1 << 31, n * 1024 / once)));
        }
        return once;
    }
    return null;
}

const ssa = @import("../ir/ssa/mod.zig");
/// One line for each block: what a guess can see of it.
pub fn describe(f: *const ssa.Function, often: []const u32, masks: []const u32) void {
    for (f.blocks.items, often, 0..) |block, x, b| {
        var calls: u32 = 0;
        var indirect: u32 = 0;
        var rares: u32 = 0;
        var stores: u32 = 0;
        var traps: u32 = @intFromBool(f.isRare(@intCast(b)));
        for (block.inst_start..block.inst_end) |i| switch (f.insts.items(.op)[i]) {
            .call => if (f.insts.items(.aux)[i] < masks.len and ssa.frequency.marked(masks[f.insts.items(.aux)[i]])) {
                rares += 1;
            } else {
                calls += 1;
            },
            .call_indirect => indirect += 1,
            .store8, .store16, .store32, .store64 => stores += 1,
            .trap => traps += 1,
            else => {},
        };
        const end = f.terminator(@intCast(b));
        const to = end.edges();
        var how: []const u8 = "-";
        var zero = false;
        var constant = false;
        var ty: []const u8 = "-";
        if (end.op == .branch) {
            const c = f.insts.get(end.lhs);
            how = @tagName(c.op);
            if (c.op.operands() == .pair) {
                const y = f.insts.get(c.rhs);
                constant = y.op == .const_u64;
                zero = constant and y.constVal() == 0;
                ty = @tagName(f.insts.items(.ty)[c.lhs]);
            }
        }
        std.debug.print("BB {d} {d} {t} {d} {d} {s} {s} {d} {d} insts {d} calls {d} {d} {d} stores {d} traps {d} guess {d}\n", .{ id, b, end.op, @as(i32, @bitCast(to[0])), @as(i32, @bitCast(to[1])), how, ty, @intFromBool(constant), @intFromBool(zero), block.inst_end - block.inst_start, calls, indirect, rares, stores, traps, x });
    }
}
