//! Rust passes scalar bits in machine words. Pair returns cross the call
//! in two registers. Beyond the inline SSA limit the last argument points at
//! the remaining words, so large signatures don't inflate every function.
pub const records_api = @import("records.zig");
const slices = @import("slices.zig");
const virtual = @import("virtual.zig");
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const V = ssa.ValueId;
const Builder = ssa.SsaBuilder;
pub const limit: u32 = ssa.MAX_PARAMS;
const lower = @import("lower.zig");
const arrays = @import("arrays.zig");
const places = @import("places.zig");
const floats = @import("floats.zig");
const Integer = lower.Integer;

pub const Instance = struct { id: ssa.FnId, signature: ty.Sig };
pub const Instances = std.AutoHashMapUnmanaged(ty.Ty, Instance);
pub const Target = enum { apple_arm64, aapcs64, sysv, win64 };
pub const Checks = struct {
    ub: bool,
    contracts: bool,
    overflow: bool,
    pub fn enabled(self: Checks, kind: @FieldType(g.Rvalue, "runtime_check")) bool {
        return switch (kind) {
            .ub => self.ub,
            .contracts => self.contracts,
            .overflow => self.overflow,
        };
    }
};
pub const Options = struct {
    checks: ?Checks = null,
    assertions: ?*const @import("dispatch.zig").Assertions = null,
    vtables: ?*const virtual.Registry = null,
    drops: ?*const @import("dispatch.zig").Table = null,
    pool: ?*const lower.constants.Pool = null,
    records: ?*const records_api.Table = null,
    instances: ?*const Instances = null,
    c_abi: ?@import("../ids.zig").Symbol = null,
    intrinsics: ?*const @import("intrinsics.zig").Table = null,
    variadic_definition: bool = false,
    export_c: bool = false,
    target: ?Target = null,
};

pub fn words(ts: ty.Types, t: ty.Ty, c: bool, records: ?*const records_api.Table) !u2 {
    if (ts.tag(t) == .adt) {
        if ((try records_api.lookup(records, t)).emptyRecord()) return if (c) error.GapCEmptyRecord else 0;
        if ((try records_api.lookup(records, t)).enumeration) |e| {
            if (c) return error.GapCEnum;
            return e.words();
        }
        if (try records_api.large(ts, records, t)) {
            if (c and !(try records_api.lookup(records, t)).c) return error.GapCRepresentation;
            return 1;
        }
        const rec = try records_api.pair(ts, records, t, c);
        if (rec.fields.len == 1 or (c and rec.compact())) return 1;
        return 2;
    }
    if (ts.tag(t) == .fn_def) return if (c) error.GapCFunctionItem else 0;
    if (t == ty.Ty.unit) return 0;
    if (slices.fat(ts, t)) return if (c) error.GapCAggregate else 2;
    if (places.pointer(ts, t)) {
        try places.thinWith(ts, t, records);
        return 1;
    }
    if (floats.kind(t) != null) return 1;
    if (ts.tag(t) == .array) {
        if (c) return error.GapCAggregate;
        _ = try arrays.shape(ts, t);
        return 1;
    }
    if (lower.wide(t)) return 2;
    if (ts.tag(t) == .tuple) {
        if (c) return error.GapCAggregate;
        const fields = ts.items(ts.get(t).tuple.elems);
        if (fields.len != 2) return error.GapTupleAbi;
        for (fields) |f| _ = try Integer.of(ts, f.term());
        return 2;
    }
    _ = try Integer.of(ts, t);
    return 1;
}

const Stack = struct {
    offset: u32,
    size: u8,

    pub fn load(slot: Stack, b: *Builder, base: V) !V {
        return switch (slot.size) {
            1 => b.load8(base, slot.offset),
            2 => b.load16(base, slot.offset),
            4 => b.load32(base, slot.offset),
            8 => b.load64(base, slot.offset),
            else => error.InvalidStackArgument,
        };
    }
    pub fn store(slot: Stack, b: *Builder, base: V, v: V) !void {
        return switch (slot.size) {
            1 => b.store8(base, v, slot.offset),
            2 => b.store16(base, v, slot.offset),
            4 => b.store32(base, v, slot.offset),
            8 => b.store64(base, v, slot.offset),
            else => error.InvalidStackArgument,
        };
    }
};

// Walk twice so the full signature and frame are known before emitting
// instructions. Only register arguments occupy the fixed SSA header.
pub const Cursor = struct {
    gp: u8 = 0,
    fp: u8 = 0,
    bytes: u32 = 0,
    apple_varargs: bool = false,

    const Wide = union(enum) {
        regs: bool,
        stack: u32,
        indirect: ?Stack,

        pub fn count(w: Wide) u32 {
            return switch (w) {
                .regs => |pad| if (pad) @as(u32, 3) else 2,
                .stack => 0,
                .indirect => |slot| @intFromBool(slot == null),
            };
        }
    };

    pub fn wide(cur: *Cursor, target: Target, ts: ty.Types, t: ty.Ty, bank: ssa.IrType) !Wide {
        if (target == .win64) return .{ .indirect = try cur.next(target, ts, .prim(.u64)) };
        const max: u8 = if (target == .sysv) 6 else 8;
        if (bank != .pair64) {
            const fp: u8 = if (bank == .pair_ff) 2 else 1;
            if (cur.fp + fp <= 8 and cur.gp + 2 - fp <= max) {
                cur.fp += fp;
                cur.gp += 2 - fp;
                return .{ .regs = false };
            }
            if (target != .sysv) cur.fp = 8;
            if (cur.bytes > std.math.maxInt(u24) - 24) return error.ArgumentAreaTooLarge;
            const offset = std.mem.alignForward(u32, cur.bytes, 8);
            cur.bytes = offset + 16;
            return .{ .stack = offset };
        }
        const pad = lower.wide(t) and target == .aapcs64 and cur.gp % 2 != 0;
        if (cur.gp + @as(u8, @intFromBool(pad)) + 2 <= max) {
            cur.gp += 2 + @as(u8, @intFromBool(pad));
            return .{ .regs = pad };
        }
        // SysV rolls back an incomplete assignment. AAPCS closes the bank.
        if (target != .sysv) cur.gp = max;
        if (cur.bytes > std.math.maxInt(u24) - 32) return error.ArgumentAreaTooLarge;
        const offset = std.mem.alignForward(u32, cur.bytes, if (lower.wide(t)) 16 else 8);
        cur.bytes = offset + 16;
        return .{ .stack = offset };
    }

    // Darwin aligns the stack record by its fields, even when the packed register is wider.
    pub fn singles(cur: *Cursor, target: Target) !?Stack {
        const needed: u8 = if (target == .sysv) 1 else 2;
        if (cur.fp + needed <= 8) {
            cur.fp += needed;
            return null;
        }
        cur.fp = 8;
        if (cur.bytes > std.math.maxInt(u24) - 16) return error.ArgumentAreaTooLarge;
        const offset = std.mem.alignForward(u32, cur.bytes, if (target == .apple_arm64) @as(u32, 4) else 8);
        cur.bytes = offset + 8;
        return .{ .offset = offset, .size = 8 };
    }
    pub fn compact(cur: *Cursor, target: Target, rec: records_api.Record) !?Stack {
        const capacity: u8 = switch (target) {
            .win64 => 4,
            .sysv => 6,
            .apple_arm64, .aapcs64 => 8,
        };
        if (cur.gp < capacity) {
            cur.gp += 1;
            return null;
        }
        if (cur.bytes > std.math.maxInt(u24) - 16) return error.ArgumentAreaTooLarge;
        const size: u8 = @intCast(rec.info.size);
        const offset = std.mem.alignForward(u32, cur.bytes, if (target == .apple_arm64) rec.info.alignment else 8);
        cur.bytes = offset + if (target == .apple_arm64) @as(u32, size) else 8;
        return .{ .offset = offset, .size = size };
    }
    pub fn memory(cur: *Cursor, target: Target, ts: ty.Types, t: ty.Ty, records: ?*const records_api.Table) !?Stack {
        if (target != .sysv) return cur.next(target, ts, .prim(.u64));
        const bytes: u32 = @intCast((try records_api.lookup(records, t)).info.size);
        if (cur.bytes > std.math.maxInt(u24) - bytes) return error.ArgumentAreaTooLarge;
        defer cur.bytes += bytes;
        return .{ .offset = cur.bytes, .size = 8 };
    }
    pub fn variadic(cur: *Cursor, target: Target) void {
        if (target == .apple_arm64) {
            cur.gp = 8;
            cur.fp = 8;
            cur.apple_varargs = true;
        }
    }
    pub fn next(cur: *Cursor, target: Target, ts: ty.Types, t: ty.Ty) !?Stack {
        const f = floats.kind(t);
        const counter = if (f != null and target != .win64) &cur.fp else &cur.gp;
        const capacity: u8 = switch (target) {
            .win64 => 4,
            .sysv => if (f != null) @as(u8, 8) else 6,
            .apple_arm64, .aapcs64 => 8,
        };
        if (counter.* < capacity) {
            counter.* += 1;
            return null;
        }
        const size: u8 = if (f) |ft| ft.byteWidth() else if (places.pointer(ts, t)) 8 else @max(1, (try Integer.of(ts, t)).bits / 8);
        const stride = if (target == .apple_arm64 and !cur.apple_varargs) size else @as(u8, 8);
        if (cur.bytes > std.math.maxInt(u24) - 16) return error.ArgumentAreaTooLarge;
        const offset = std.mem.alignForward(u32, cur.bytes, stride);
        cur.bytes = offset + stride;
        return .{ .offset = offset, .size = size };
    }
};

pub const Plan = struct {
    count: u32 = 0,
    result: u2,
    indirect: bool = false,
    win_record: bool = false,
    records: ?*const records_api.Table,
    c: bool,
    target: ?Target,
    output: ssa.IrType,
    cursor: Cursor = .{},
    params: [limit]ssa.IrType = @splat(.u64),

    pub fn init(ts: ty.Types, output: ty.Ty, c: bool, opts: Options) !Plan {
        const result = if (output == ty.Ty.never) @as(u2, 0) else try words(ts, output, c, opts.records);
        if (c and opts.target == null) return error.GapCTarget;
        var plan: Plan = .{ .records = opts.records, .result = result, .c = c, .target = opts.target, .output = if (result != 1) .void else if (c) floats.kind(output) orelse .u64 else .u64 };
        if (ts.tag(output) == .array or (ts.tag(output) == .adt and result == 1 and (try records_api.lookup(opts.records, output)).info.size > 16)) {
            plan.indirect = true;
            plan.output = .void;
            plan.params[0] = .u64;
            if (c) switch (opts.target.?) {
                .apple_arm64, .aapcs64 => plan.params[0] = .arm_result,
                .win64, .sysv => {
                    plan.cursor.gp = 1;
                    plan.output = .u64;
                },
            };
            plan.count = 1;
        }
        if (c and ts.tag(output) == .adt and (try records_api.lookup(opts.records, output)).singles()) {
            switch (opts.target.?) {
                .apple_arm64, .aapcs64 => {
                    plan.result = 2;
                    plan.output = .pair_ff;
                    plan.params[0] = .ptr;
                    plan.count = 1;
                },
                .sysv => plan.output = .f64,
                .win64 => {},
            }
            return plan;
        }
        if (c and result == 2 and ts.tag(output) == .adt and opts.target == .win64) {
            plan.win_record = true;
            plan.params[0] = .u64;
            plan.cursor.gp = 1;
            plan.count = 1;
            plan.output = .u64;
        } else if (result == 2) {
            plan.output = if (c) try records_api.banks(ts, opts.records, output, opts.target.?) else .pair64;
            plan.params[0] = .ptr;
            plan.count = 1;
        }
        return plan;
    }
    pub fn add(p: *Plan, ts: ty.Types, t: ty.Ty) !void {
        const n = try words(ts, t, p.c, p.records);
        if (n == 0 and p.c) return error.GapCUnitArgument;
        if (p.c) {
            if (n == 2) {
                const bank = try records_api.banks(ts, p.records, t, p.target.?);
                const slot = try p.cursor.wide(p.target.?, ts, t, bank);
                if (slot == .regs) {
                    if (bank == .pair_ff or bank == .pair_fi) p.params[p.count] = .f64;
                    if (bank == .pair_ff or bank == .pair_if) p.params[p.count + 1] = .f64;
                }
                p.count += slot.count();
                return;
            }
            if (ts.tag(t) == .adt) {
                const rec = try records_api.lookup(p.records, t);
                if (rec.singles() and p.target != .win64) {
                    if (try p.cursor.singles(p.target.?) == null) {
                        if (p.target == .sysv) {
                            p.params[p.count] = .f64;
                            p.count += 1;
                        } else {
                            p.params[p.count] = .f32;
                            p.params[p.count + 1] = .f32;
                            p.count += 2;
                        }
                    }
                    return;
                }
                const slot = if (rec.compact()) try p.cursor.compact(p.target.?, rec) else try p.cursor.memory(p.target.?, ts, t, p.records);
                if (slot == null) p.count += 1;
                return;
            }
            if (try p.cursor.next(p.target.?, ts, t) == null) {
                p.params[p.count] = floats.kind(t) orelse .u64;
                p.count += 1;
            }
            return;
        }
        if (p.count > std.math.maxInt(u29) - @as(u32, n)) return error.ArgumentAreaTooLarge;
        p.count += n;
        if (p.count > limit) {
            p.params[limit - 1] = .ptr;
        }
    }
    pub fn signature(p: *const Plan) ssa.Signature {
        return .{ .params = p.params[@intFromBool(p.output.isPair())..@min(p.count, limit)], .result = p.output };
    }
    pub fn offset(p: *const Plan, i: u32) ?u32 {
        if (p.count <= limit or i < limit - 1) return null;
        return (i - (limit - 1)) * 8;
    }
};

pub fn definition(ts: ty.Types, body: *const g.Body, opts: Options) !Plan {
    var plan = try Plan.init(ts, body.locals[0].ty, opts.export_c, opts);
    for (body.locals[1..][0..body.args]) |arg| try plan.add(ts, arg.ty);
    return plan;
}
