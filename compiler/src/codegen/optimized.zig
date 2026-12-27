//! Optimized functions from earlier builds, for the optimizer to ask for.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const digest = ssa.digest;
const pack = @import("pack.zig");
const squeeze = @import("../fast/squeeze.zig");
const Kept = @import("../ir/opt.zig").Kept;
const A = std.mem.Allocator;
const F = ssa.Function;

pub const Session = struct {
    home: []const u8,
    io: std.Io,
    options: pack.Options,
    target: []const u8,
    cpu: @import("../cpu_features.zig").CpuFeatures,
    hits: usize = 0,
    round: ?Round = null,

    pub fn kept(s: *Session) Kept {
        return .{ .context = s, .calls = &.{ .open = open, .take = take, .close = close } };
    }

    /// A round that failed is still open.
    pub fn deinit(s: *Session) void {
        if (s.round) |*r| r.arena.deinit();
        s.round = null;
    }

    fn of(context: *anyopaque) *Session {
        return @ptrCast(@alignCast(context));
    }

    fn open(
        context: *anyopaque,
        index: usize,
        m: *const ssa.Module,
        callees: ssa.CalleeFacts,
        callee_counts: []const u64,
        layout: bool,
    ) !void {
        const s = of(context);
        std.debug.assert(s.round == null);
        s.round = .{
            .arena = .init(std.heap.smp_allocator),
            .store = undefined,
            .callees = callees,
            .callee_counts = callee_counts,
            .layout = layout,
            .module = m,
        };
        errdefer s.deinit();
        const r = &s.round.?;
        r.store = try .openPack(r.arena.allocator(), s.io, s.home, s.options, s.target, s.cpu, m, index);
    }

    fn take(context: *anyopaque, a: A, i: usize, f: *F) !bool {
        return of(context).round.?.take(a, i, f);
    }

    fn close(context: *anyopaque, m: *const ssa.Module) !void {
        const s = of(context);
        try s.round.?.store.publish(m.functions.items, encode);
        s.hits += s.round.?.store.hits;
        s.deinit();
    }
};

const Round = struct {
    arena: std.heap.ArenaAllocator,
    store: pack.Store,
    callees: ssa.CalleeFacts,
    callee_counts: []const u64,
    layout: bool,
    module: *const ssa.Module,

    fn take(c: *Round, a: A, i: usize, f: *F) !bool {
        if (f.machine != null or f.insts.len == 0) return false;
        var h = std.crypto.hash.sha2.Sha256.init(.{});
        var input = f.*;
        input.name = "";
        digest.add(&h, input);
        digest.add(&h, c.layout);
        for (f.insts.items(.op), 0..) |op, id| {
            if (op == .str_ptr or op == .global_addr) digest.add(&h, c.module.constant(f.insts.get(id)));
        }
        if (c.store.options.goal == .speed) {
            for (f.insts.items(.op), f.insts.items(.aux)) |op, id| {
                if (op != .call) continue;
                if (id >= c.callees.len) return false;
                digest.add(&h, c.callees[id]);
                const count: u64 = if (id < c.callee_counts.len) c.callee_counts[id] else 0;
                digest.add(&h, count);
            }
        }
        var reader = c.store.lookup(i, h.finalResult()) orelse return false;
        try restore(&reader, a, f);
        return true;
    }
};

const lists = .{ "blocks", "block_preds", "phi_incomings", "call_args" };
const fields = std.enums.values(std.meta.FieldEnum(ssa.Inst));

fn encode(w: *squeeze.Writer, f: *const F) A.Error!bool {
    const n: u32 = @intCast(f.insts.len);
    try w.one(u32, &n);
    inline for (fields) |field| try w.all(f.insts.items(field));
    inline for (lists) |name| {
        const items = @field(f, name).items;
        const len: u32 = @intCast(items.len);
        try w.one(u32, &len);
        try w.all(items);
    }
    return true;
}

// Only native build arenas request reuse. Size builds can still be
// borrowing the input here, so never resize or free the old columns.
fn restore(r: *squeeze.Reader, a: A, f: *F) !void {
    var body: F = .{ .name = f.name };
    try body.insts.resize(a, try r.one(a, u32));
    inline for (fields) |field| try r.all(@FieldType(ssa.Inst, @tagName(field)), body.insts.items(field));
    inline for (lists) |name| {
        const list = &@field(body, name);
        try list.resize(a, try r.one(a, u32));
        try r.all(std.meta.Elem(@TypeOf(list.items)), list.items);
    }
    if (r.bytes.len != 0) return error.OutOfStep;
    f.insts = body.insts;
    inline for (lists) |name| @field(f, name) = @field(body, name);
}
