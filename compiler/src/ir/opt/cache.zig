//! Local cleanup after each inline round. Imported bodies are already in
//! the input SSA. Local passes also consume callee effects and coldness.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const digest = @import("../ssa/digest.zig");
const saved = @import("pack.zig");
const squeeze = @import("../../fast/squeeze.zig");
const A = std.mem.Allocator;
const F = ssa.Function;

pub const Session = struct {
    home: []const u8,
    io: std.Io,
    options: saved.Options,
    target: []const u8,
    cpu: @import("../../cpu_features.zig").CpuFeatures,
    hits: usize = 0,
};

pub const Round = struct {
    session: *Session,
    index: usize,
};

pub const Cache = struct {
    store: saved.Store,
    attrs: []const ssa.Attributes,
    layout: bool,

    pub fn open(a: A, round: Round, m: *const ssa.Module, layout: bool) !Cache {
        const s = round.session;
        const attrs = if (m.callee_attrs.len == m.functions.items.len) m.callee_attrs else blk: {
            const snapshot = try a.alloc(ssa.Attributes, m.functions.items.len);
            for (m.functions.items, snapshot) |*f, *slot| slot.* = f.attrs;
            break :blk snapshot;
        };
        return .{
            .store = try .openPack(a, s.io, s.home, s.options, s.target, s.cpu, m, round.index),
            .attrs = attrs,
            .layout = layout,
        };
    }

    pub fn take(c: *Cache, a: A, i: usize, f: *F) !bool {
        if (f.machine != null or f.insts.len == 0) return false;
        var h = std.crypto.hash.sha2.Sha256.init(.{});
        var input = f.*;
        input.name = "";
        digest.add(&h, input);
        digest.add(&h, c.layout);
        if (c.store.options.goal == .speed) {
            for (f.insts.items(.op), f.insts.items(.aux)) |op, id| {
                if (op != .call) continue;
                if (id >= c.attrs.len) return false;
                digest.add(&h, c.attrs[id]);
            }
        }
        var reader = c.store.lookup(i, h.finalResult()) orelse return false;
        try restore(&reader, a, f);
        return true;
    }

    pub fn finish(c: *Cache, s: *Session, m: *const ssa.Module) !void {
        try c.store.publish(m.functions.items, encode);
        s.hits += c.store.hits;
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
