//! What a set of instances exercises of `mono/`, `code/` and `layout/`, as a set of numbers: each form of a statement,
//! a terminator and a call with the classes of its types, and each instruction with those that it reads. `ladder/sample.zig`
//! chooses the crates that have them all. A number means the same in each process of one compiler.
const std = @import("std");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const g = @import("../flow/graph.zig");
const Records = @import("../code/records.zig").Table;
const Lock = @import("../../fast/sync.zig").Lock;
const A = std.mem.Allocator;
const Hash = std.hash.Wyhash;
const hash = std.hash;
const Set = std.AutoHashMapUnmanaged(u64, void);

pub const Forms = struct {
    a: A,
    lock: Lock = .{},
    seen: Set = .empty,

    /// Many threads make code of one program. `body`: null for what the compiler makes without a graph.
    pub fn note(
        f: *Forms,
        scratch: A,
        ts: ty.Types,
        records: *const Records,
        body: ?*const g.Body,
        function: *const ssa.Function,
    ) !void {
        var own: Set = .empty;
        defer own.deinit(scratch);
        if (body) |b| {
            const r: Reader = .{ .ts = ts, .records = records, .b = b };
            for (b.statements) |*x| try own.put(scratch, r.of(x), {});
            for (b.blocks) |*block| {
                try own.put(scratch, r.of(&block.terminator), {});
                const args = switch (block.terminator) {
                    inline .call, .tail_call => |c| c.args,
                    else => continue,
                };
                // The way that an argument goes depends on those before it, but not on each of their classes.
                for (b.operands[args.start..][0..args.len], 0..) |*arg, i| {
                    var h: Hash = .init(1);
                    r.add(&h, @min(i, 8));
                    h.update(std.mem.asBytes(&r.of(arg)));
                    try own.put(scratch, h.final(), {});
                }
            }
        }
        const ops = function.insts.items(.op);
        for (0..function.insts.len) |i| {
            const inst = function.insts.get(i);
            var h: Hash = .init(2);
            hash.autoHash(&h, inst.op);
            hash.autoHash(&h, inst.ty);
            const reads: []const u32 = switch (inst.op.operands()) {
                .none, .arguments => &.{},
                .indirect => &.{inst.aux},
                .lhs => &.{inst.lhs},
                .pair => &.{ inst.lhs, inst.rhs },
                .triple => &.{ inst.lhs, inst.rhs, inst.aux },
            };
            for (reads) |v| if (v < ops.len) hash.autoHash(&h, ops[v]);
            try own.put(scratch, h.final(), {});
        }
        f.lock.lock();
        defer f.lock.unlock();
        var each = own.keyIterator();
        while (each.next()) |x| try f.seen.put(f.a, x.*, {});
    }
};

const Reader = struct {
    ts: ty.Types,
    records: *const Records,
    b: *const g.Body,

    fn of(r: *const Reader, x: anytype) u64 {
        var h: Hash = .init(0);
        r.add(&h, x.*);
        return h.final();
    }

    /// Without the numbers of locals, blocks and items, which say nothing about the form.
    fn add(r: *const Reader, h: *Hash, x: anytype) void {
        const V = @TypeOf(x);
        switch (V) {
            g.Place => {
                r.class(h, r.b.locals[@backingInt(x.local)].ty);
                for (r.b.projection(x)) |step| r.add(h, step);
                return;
            },
            ty.Term => return r.class(h, x),
            g.Range => return,
            else => {},
        }
        switch (@typeInfo(V)) {
            .void => {},
            .bool => hash.autoHash(h, x),
            .@"enum" => |e| if (e.mode == .exhaustive) hash.autoHash(h, x),
            .int => if (V == usize) hash.autoHash(h, x),
            .optional => {
                hash.autoHash(h, x != null);
                if (x) |some| r.add(h, some);
            },
            .@"struct" => inline for (comptime std.meta.fieldNames(V)) |name| r.add(h, @field(x, name)),
            .@"union" => switch (x) {
                inline else => |inner, tag| {
                    hash.autoHash(h, tag);
                    r.add(h, inner);
                },
            },
            else => @compileError("a form has no " ++ @typeName(V)),
        }
    }

    fn class(r: *const Reader, h: *Hash, t: ty.Ty) void {
        hash.autoHash(h, r.ts.tag(t));
        switch (r.ts.get(t)) {
            .prim => |p| hash.autoHash(h, p),
            else => {},
        }
        const record = r.records.get(t) orelse return;
        hash.autoHash(h, .{
            record.c,               record.overlay,             record.pack != null,
            record.refused != null, @min(record.fields.len, 3), record.enumeration != null,
        });
        const l = record.info;
        hash.autoHash(h, .{
            l.class,       l.metadata,              std.meta.activeTag(l.tag), l.niche.width,
            l.uninhabited, @min(l.variants.len, 3), @min(l.alignment, 32),
        });
        // Up to 16 bytes go in registers, each size in its own way.
        hash.autoHash(
            h,
            if (l.size <= 16) l.size else @as(u64, if (l.size <= 32) 17 else if (l.size <= 64) 18 else 19),
        );
    }
};
