//! What follows a call that can unwind. The graph names a cleanup block, which many calls share. SSA
//! wants a landing pad with one predecessor, so each call gets its own, and the pad jumps there.
//! A call without an edge lets the unwinder pass this frame, so `resume_` costs nothing.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const dispatch = @import("dispatch.zig");
const floats = @import("floats.zig");
const Context = lower.Context;
const Options = lower.calls.Options;

/// What code calls once a panic is under way. Null where the target or the library has none.
pub const Runtime = struct {
    /// The unwinder's routine that goes on after a cleanup, as a position in the list of foreign functions.
    @"resume": ?u32 = null,
    ends: std.EnumArray(End, ?ty.Ty) = .initFill(null),
};
/// Why a panic that must not leave ends the program.
pub const End = enum {
    cannot_unwind,
    in_cleanup,

    pub fn of(block: g.BlockInfo) End {
        return if (block.cleanup) .in_cleanup else .cannot_unwind;
    }
};

/// The edge that the terminator asks for, whether or not it becomes a call.
pub fn edge(terminator: g.Terminator) g.Unwind {
    return switch (terminator) {
        inline .call, .assert, .drop => |x| x.unwind,
        .goto,
        .switch_int,
        .return_,
        .unwind_resume,
        .unwind_terminate,
        .unreachable_,
        .canceled,
        .tail_call,
        .yield,
        .false_edge,
        .false_unwind,
        => .unreachable_,
    };
}

/// The blocks that something enters, or null when no block is a cleanup. A drop without glue and an
/// intrinsic make no call, so a cleanup block can lose every way in; it has no value to read then.
pub fn entered(c: *Context, a: std.mem.Allocator, opts: Options) !?[]const bool {
    const body = c.body;
    for (body.blocks) |block| {
        if (block.cleanup) break;
    } else return null;
    const live = try a.alloc(bool, body.blocks.len);
    errdefer a.free(live);
    @memset(live, false);
    const todo = try a.alloc(g.Block, body.blocks.len);
    defer a.free(todo);
    live[0] = true;
    todo[0] = .entry;
    var n: usize = 1;
    while (n != 0) {
        n -= 1;
        const terminator = body.blocks[@backingInt(todo[n])].terminator;
        var next: [2]?g.Block = .{ null, null };
        var more: []const g.Target = &.{};
        switch (terminator) {
            .goto => |to| next[0] = to,
            .switch_int => |s| {
                next[0] = s.otherwise;
                more = try lower.range(g.Target, body.targets, s.targets);
            },
            .call => |x| {
                next[0] = x.target;
                const t = try c.operandType(x.callee);
                if (opts.intrinsics == null or !opts.intrinsics.?.contains(t)) next[1] = pad(x.unwind);
            },
            .drop => |x| {
                next[0] = x.target;
                if (try dispatch.resolve(opts.drops, (try c.slot(x.place)).t, x) == .item) next[1] = pad(x.unwind);
            },
            .assert => |x| next = .{ x.target, pad(x.unwind) },
            .return_, .unreachable_, .canceled, .tail_call, .unwind_resume, .unwind_terminate => {},
            .yield, .false_edge, .false_unwind => return error.InvalidLoweredTerminator,
        }
        for (0..next.len + more.len) |i| {
            const to = @backingInt((if (i < next.len) next[i] else more[i - next.len].block) orelse continue);
            if (to >= live.len) return error.InvalidTarget;
            if (live[to]) continue;
            live[to] = true;
            todo[n] = @fromBackingInt(to);
            n += 1;
        }
    }
    return live;
}

fn pad(unwind: g.Unwind) ?g.Block {
    return if (unwind == .cleanup) unwind.cleanup else null;
}

/// The variable after those of the locals. Cleanup blocks share their pads, so the exception reaches
/// `resume` as any other value does.
fn exception(c: *Context) ssa.VarId {
    return @intCast(c.body.locals.len * lower.stride);
}

/// Splits the block right after the call just made. What follows runs only if that call returns.
pub fn leave(c: *Context, unwind: g.Unwind) !void {
    const to = switch (unwind) {
        .resume_, .unreachable_ => return,
        .cleanup => |block| try c.blockId(block),
        .terminate => try c.end(.of(c.body.blocks[@backingInt(c.block)])),
    };
    const b = c.b;
    const normal = try b.createBlock();
    const landing = try b.createBlock();
    try b.unwind(normal, landing);
    try b.sealBlock(normal);
    try b.sealBlock(landing);
    b.switchToBlock(landing);
    const caught = try b.caught(.cleanup);
    // Read before it is written counts as a word, so it is one everywhere.
    if (unwind == .cleanup) try b.writeVar(exception(c), landing, try b.reinterpret(caught, .u64));
    try b.jump(to);
    b.switchToBlock(normal);
}

/// Ends the last cleanup block: the panic goes on in the caller.
pub fn onward(c: *Context, runtime: Runtime) !void {
    const b = c.b;
    const routine = try b.externAddr(runtime.@"resume" orelse return error.GapUnwindRuntime);
    const value = try b.readVar(exception(c), b.current_block);
    _ = try b.invoke(.{ .indirect = routine }, .{ .params = &.{.u64}, .result = .void }, &.{value});
    try b.trap();
}

/// The block that `Context.end` promised.
pub fn finish(c: *Context, end: End, opts: Options) !void {
    const item = opts.unwinding.ends.get(end) orelse return error.GapUnwindRuntime;
    const instance = (opts.instances orelse return error.GapInstance).get(item) orelse return error.GapInstance;
    const sig = instance.signature.get(c.ts);
    const types = c.ts.items(sig.tys);
    if (instance.location() or sig.abi != .empty or types.len != 1 or types[0].term() != ty.Ty.never) {
        return error.InvalidUnwindRuntime;
    }
    _ = try c.b.invoke(try instance.callee(c.b), .{ .params = &.{}, .result = .void }, &.{});
    try c.b.trap();
}

/// `catch_unwind(run, data, caught)`: false after `run(data)` returns. After a panic it calls
/// `caught(data, exception)`, which must not unwind, and gives true.
pub fn catching(c: *Context, dest: @import("places.zig").Slot, args: []const g.Operand) !void {
    if (args.len != 3) return error.CallArity;
    if (dest.t != ty.Ty.bool) return error.InvalidIntrinsic;
    for ([_]usize{ 0, 2 }) |i| {
        const t = try c.operandType(args[i]);
        if (c.ts.tag(t) != .fn_ptr or c.ts.get(c.ts.get(t).fn_ptr.sig).sig.abi != .empty) return error.InvalidIntrinsic;
    }
    const b = c.b;
    const run = try c.operand(args[0]);
    const data = try floats.bits(b, try c.operand(args[1]), .u64);
    const caught = try c.operand(args[2]);
    _ = try b.invoke(.{ .indirect = run }, .{ .params = &.{.u64}, .result = .void }, &.{data});
    const normal = try b.createBlock();
    const landing = try b.createBlock();
    const join = try b.createBlock();
    try b.unwind(normal, landing);
    try b.sealBlock(normal);
    try b.sealBlock(landing);
    b.switchToBlock(normal);
    try dest.put(c, try b.constU64(0));
    try b.jump(join);
    b.switchToBlock(landing);
    const object = try b.reinterpret(try b.caught(.catch_all), .u64);
    _ = try b.invoke(.{ .indirect = caught }, .{ .params = &.{ .u64, .u64 }, .result = .void }, &.{ data, object });
    try dest.put(c, try b.constU64(1));
    try b.jump(join);
    try b.sealBlock(join);
    b.switchToBlock(join);
}
