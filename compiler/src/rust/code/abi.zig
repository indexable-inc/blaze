//! Rust passes scalar bits in machine words. Pair returns cross the call
//! in two registers. Beyond the inline SSA limit the last argument points at
//! the remaining words, so large signatures don't inflate every function.
pub const records_api = @import("records.zig");
const slices = @import("slices.zig");
const virtual = @import("virtual.zig");
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const V = ssa.ValueId;
const Builder = ssa.SsaBuilder;
pub const limit: u32 = ssa.MAX_PARAMS;
const lower = @import("lower.zig");
const places = @import("places.zig");
const values = @import("values.zig");
const floats = @import("floats.zig");
const soft = @import("soft.zig");
const aggregate = @import("aggregate.zig");
const Integer = lower.Integer;
const math = std.math;
const mem = std.mem;

pub const Instance = struct {
    /// A function of the module, or with `symbol` a position in the list of foreign functions.
    id: ssa.FnId,
    signature: ty.FnShape,
    how: How = .plain,

    comptime {
        std.debug.assert(@sizeOf(Instance) == 12);
    }
    /// One word: a program has a million instances.
    pub const How = packed struct(u32) {
        kind: enum(u2) { plain, foreign, located, shimmed },
        /// The symbol of a `foreign` one, the shim of a `shimmed` one.
        number: u30 = 0,

        pub const plain: How = .{ .kind = .plain };

        /// Another image defines it under C's convention: calls and pointers go straight to it.
        pub fn foreign(external: u32) error{TooManyInstances}!How {
            return .{ .kind = .foreign, .number = math.cast(u30, external) orelse return error.TooManyInstances };
        }

        /// `yes`: it takes the address of its caller's location as a hidden last argument. The signature omits it.
        pub fn located(yes: bool) How {
            return .{ .kind = if (yes) .located else .plain };
        }

        /// `located`, and something takes its address: `shim` is the function without the hidden argument.
        pub fn shimmed(shim: ssa.FnId) error{TooManyInstances}!How {
            return .{ .kind = .shimmed, .number = math.cast(u30, shim) orelse return error.TooManyInstances };
        }
    };

    pub fn symbol(self: Instance) ?u32 {
        return if (self.how.kind == .foreign) self.how.number else null;
    }

    pub fn location(self: Instance) bool {
        return switch (self.how.kind) {
            .plain, .foreign => false,
            .located, .shimmed => true,
        };
    }

    pub fn pointer(self: Instance) !ssa.FnId {
        return switch (self.how.kind) {
            .plain => self.id,
            .foreign => error.GapForeignPointer,
            .located => error.GapLocationShim,
            .shimmed => self.how.number,
        };
    }

    /// A function pointer in data names either an import or a local function (possibly its shim).
    pub fn dataAddress(self: Instance) !@FieldType(ssa.DataPointer, "target") {
        if (self.symbol()) |sym| return .{ .external = .{ .sym = sym } };
        return .{ .function = try self.pointer() };
    }

    pub fn callee(self: Instance, b: *ssa.SsaBuilder) !ssa.Callee {
        return if (self.symbol()) |s| .{ .indirect = try b.externAddr(s) } else .{ .direct = self.id };
    }
};
pub const Instances = IdMap(ty.Ty, Instance);
pub const convention = ssa.convention;
pub const Target = convention.Target;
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
/// The conventions that have a name in Rust, `Rust`'s own aside. A name that is missing here or that
/// `follows` refuses has no code yet, or the system has no such convention.
pub const Foreign = struct {
    names: [table.len]Symbol,
    const Symbol = @import("../ids.zig").Symbol;
    const Meaning = enum { c, sysv, win64, efi, windows };
    /// A panic may leave through each name with `-unwind` after it. The two rows of a name are neighbours.
    const table = blk: {
        const plain = [_]struct { []const u8, Meaning }{
            .{ "C", .c },         .{ "system", .c },   .{ "cdecl", .c },         .{ "sysv64", .sysv },
            .{ "win64", .win64 }, .{ "efiapi", .efi }, .{ "stdcall", .windows }, .{ "fastcall", .windows },
        };
        var all: [plain.len * 2]struct { []const u8, Meaning } = undefined;
        for (plain, 0..) |x, i| all[2 * i ..][0..2].* = .{ .{ x[0], x[1] }, .{ x[0] ++ "-unwind", x[1] } };
        break :blk all;
    };

    pub fn init(from: anytype, comptime intern: @EnumLiteral()) !Foreign {
        const f = @field(@TypeOf(from.*), @tagName(intern));
        var out: Foreign = undefined;
        inline for (table, &out.names) |x, *name| name.* = try f(from, x[0]);
        return out;
    }

    /// For a table without the other names: `symbol` spells `name`.
    pub fn only(symbol: Symbol, comptime name: []const u8) Foreign {
        var out: Foreign = .{ .names = @splat(.empty) };
        out.names[
            comptime for (table, 0..) |x, i| {
                if (mem.eql(u8, x[0], name)) break i;
            } else unreachable
        ] = symbol;
        return out;
    }

    pub fn c(f: *const Foreign) Symbol {
        return f.names[0];
    }

    /// The convention that `abi` names in code for `system`.
    pub fn follows(f: *const Foreign, abi: Symbol, system: Target) ?Target {
        const i = mem.findScalar(Symbol, &f.names, abi) orelse return null;
        const intel = system == .sysv or system == .win64;
        return switch (table[i][1]) {
            .c => system,
            .sysv => if (intel) .sysv else null,
            .win64 => if (intel) .win64 else null,
            .efi => if (intel) .win64 else system,
            // Only 32-bit code tells these from C's.
            .windows => if (system == .win64) system else null,
        };
    }

    /// A panic that reaches the end of such a function ends the program.
    pub fn holds(f: *const Foreign, abi: Symbol) bool {
        return (mem.findScalar(Symbol, &f.names, abi) orelse return false) % 2 == 0;
    }
};
/// What the body of a callee proves of the number that it returns. See `flow/contracts.zig`.
pub const Returns = struct { callee: ty.Ty, bounds: []const @import("../body/contracts.zig").Bound };
pub const Options = struct {
    returns: []const Returns = &.{},
    /// Indexed by source argument, before splitting into ABI words.
    frozen_inputs: u32 = 0,
    /// `&mut T` where T is `Unpin`, or a struct that is nothing but one: nobody else uses these bytes while the
    /// function runs.
    exclusive_inputs: u32 = 0,
    /// For a cell, the host slot of each graph local. Argument zero points to the table of addresses.
    slots: []const ?u32 = &.{},
    checks: ?Checks = null,
    assertions: ?*const @import("dispatch.zig").Assertions = null,
    vtables: ?*const virtual.Registry = null,
    drops: ?*const @import("dispatch.zig").Table = null,
    pool: ?*const lower.constants.Pool = null,
    records: ?*const records_api.Table = null,
    instances: ?*const Instances = null,
    c_abi: ?Foreign = null,
    routines: ?*const soft.Routines = null,
    intrinsics: ?*const @import("intrinsics.zig").Table = null,
    unwinding: @import("unwind.zig").Runtime = .{},
    /// Rust bodies bind the cursor as their last argument. Raw graphs can consume it directly.
    variadic_definition: enum { none, frame, parameter } = .none,
    /// The body itself is `Instance.location`.
    location: bool = false,
    /// What the body follows, null for Rust's own convention.
    export_c: ?Target = null,
    /// The system's convention.
    target: ?Target = null,

    /// Whether argument `i`, counted from 1, is in `exclusive_inputs`.
    pub fn alone(o: *const Options, i: usize) bool {
        return i <= ssa.MAX_PARAMS and o.exclusive_inputs & (@as(u32, 1) << @intCast(i - 1)) != 0;
    }

    /// What `sig` follows, null for Rust's own convention.
    pub fn follows(o: *const Options, abi: @import("../ids.zig").Symbol) !?Target {
        if (abi == .empty) return null;
        const names = &(o.c_abi orelse return error.GapAbi);
        return names.follows(abi, o.target orelse return error.GapCTarget) orelse error.GapAbi;
    }
};

/// The type whose registers `t` travels in. Rust promises that a transparent wrapper is passed as its
/// field is, and `Option` of a non-null pointer or integer as the pointer or integer, so a call may
/// name one type and the function another. Every wrapper counts, because nothing here needs the
/// attribute. To C a `repr(C)` record is a struct, which matters unless it fills a whole word.
pub fn carrier(ts: ty.Types, records: ?*const records_api.Table, t: ty.Ty, c: bool) !ty.Ty {
    if (!records_api.nominal(ts, t) or !try values.inMemory(ts, records, t)) return t;
    var at = t;
    var structure = false;
    // The field of a union or an enum may hold bytes that are no value of it. Loads and stores keep every bit.
    while (records_api.nominal(ts, at)) {
        const rec = try records_api.lookup(records, at);
        const field = try wrapped(ts, records, rec) orelse break;
        structure = structure or rec.c;
        at = ts.bare(field);
    }
    switch (ts.tag(at)) {
        .prim, .ref, .ptr, .fn_ptr => {},
        .adt, .closure, .coroutine, .coroutine_closure, .tuple => if (c or try values.inMemory(ts, records, at))
            return t,
        else => return t,
    }
    if (c) {
        const size = (try values.layoutOf(ts, records, at)).size;
        if (size > 8 or structure and (size != 8 or floats.kind(at) != null)) return t;
    }
    return at;
}

/// The pointer that a record is once its wrappers are taken off, as `Pin<Box<T>>` is `*const T`. A pointer is itself.
pub fn unwrapped(ts: ty.Types, records: ?*const records_api.Table, t: ty.Ty) !ty.Ty {
    var at = t;
    while (records_api.nominal(ts, at)) {
        at = ts.bare(try wrapped(ts, records, try records_api.lookup(records, at)) orelse
            return error.GapWrappedPointer);
    }
    return if (places.pointer(ts, at)) at else error.GapWrappedPointer;
}

/// The one field that is all the bytes of a record, or of an enum whose other variant is zero.
pub fn wrapped(ts: ty.Types, records: ?*const records_api.Table, rec: *const records_api.Record) !?ty.Ty {
    if (rec.info.class == .vector) return null;
    const fields, const offsets = if (rec.enumeration) |e| switch (e.info.tag) {
        .niche => |n| if (n.value == 0 and e.count == 2)
            .{ e.variants[n.payload], e.info.variants[n.payload].offsets }
        else
            return null,
        .direct, .single, .none => return null,
    } else .{ rec.fields, rec.info.offsets };
    var found: ?ty.Ty = null;
    for (fields, offsets) |field, offset| {
        const info = try values.layoutOf(ts, records, ts.bare(field));
        if (info.size == 0 and info.metadata == .none) continue;
        if (found != null or offset != 0 or info.size != rec.info.size or info.alignment != rec.info.alignment) {
            return null;
        }
        found = field;
    }
    return found;
}

/// Nothing of it goes to C or comes back, also where it has an address, as `[u8; 0]` does.
pub fn empty(ts: ty.Types, records: ?*const records_api.Table, t: ty.Ty) !bool {
    const info = try values.layoutOf(ts, records, t);
    return info.size == 0 and info.metadata == .none;
}

/// Rust holds it in words that are not its bytes in order: a tuple's, whose fields the layout may swap, and those of an
/// enum with a value in it. C gets the bytes, so on that side it goes through memory.
pub fn spread(ts: ty.Types, records: ?*const records_api.Table, t: ty.Ty) !bool {
    const known = ts.tag(t) == .tuple or
        records_api.nominal(ts, t) and (try records_api.lookup(records, t)).enumeration != null;
    if (!known or try empty(ts, records, t) or try values.inMemory(ts, records, t)) return false;
    return ts.tag(t) == .tuple or (try records_api.lookup(records, t)).number() == null;
}

pub fn words(ts: ty.Types, whole: ty.Ty, c: bool, records: ?*const records_api.Table) !u2 {
    const t = try carrier(ts, records, whole, c);
    const class = try values.classify(ts, records, t);
    if (!c) return switch (class) {
        .none => 0,
        .word, .memory => 1,
        .pair => 2,
    };
    if (ts.tag(t) == .fn_def) return error.GapCFunctionItem;
    if (try empty(ts, records, t)) return 0;
    switch (ts.tag(t)) {
        .array, .tuple => return 1,
        .adt, .closure, .coroutine, .coroutine_closure => {
            const rec = try records_api.lookup(records, t);
            if (rec.enumeration != null) return 1;
            // One field that is all of it is passed as the field, whatever the attribute.
            const inner = if (rec.c) null else try wrapped(ts, records, rec);
            return if (inner) |field|
                words(ts, ts.bare(field), c, records)
            else if (class == .pair and !rec.compact())
                2
            else
                1;
        },
        else => {},
    }
    return if (class == .word) 1 else 2;
}

pub const Stack = struct {
    offset: u32,
    size: u32,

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

/// The registers of one value, in order. None if the convention passes it in memory.
pub const Registers = struct {
    /// An unused integer register before the first one.
    pad: bool = false,
    types: [4]ssa.IrType = @splat(.u64),
    len: u3,
    /// Of a record: the largest alignment of a scalar in it, which `repr(align)` does not raise.
    natural: u32 = 0,

    pub fn one(t: ssa.IrType) Registers {
        return .{ .len = 1, .types = .{ t, .u64, .u64, .u64 } };
    }

    pub fn count(r: Registers) u32 {
        return @as(u32, r.len) + @intFromBool(r.pad);
    }

    fn floats(r: Registers) u8 {
        var n: u8 = 0;
        for (r.types[0..r.len]) |t| n += @intFromBool(t.isFloat() or t == .quad_lo);
        return n;
    }

    /// Bytes of a record in each register.
    pub fn step(r: Registers) u32 {
        return if (r.types[0] == .f32) 4 else 8;
    }

    fn quad(r: Registers) bool {
        return r.len == 2 and r.types[0] == .quad_lo;
    }
};

pub const Passed = union(enum) {
    registers: Registers,
    /// The bytes of the value itself.
    stack: Stack,
    /// The address of a copy, in the next integer register or in this slot.
    pointer: ?Stack,

    /// SSA arguments it takes.
    pub fn count(p: Passed) u32 {
        return switch (p) {
            .registers => |r| r.count(),
            .stack => 0,
            .pointer => |slot| @intFromBool(slot == null),
        };
    }
};

fn composite(ts: ty.Types, t: ty.Ty) bool {
    return records_api.nominal(ts, t) or ts.tag(t) == .tuple or ts.tag(t) == .array;
}

fn registers(row: *const convention.Convention, ts: ty.Types, records: ?*const records_api.Table, t: ty.Ty) !Registers {
    if (floats.kind(t)) |f| return .one(f);
    // All of the vector register's low half, with the rest clear.
    if (t == ty.Ty.prim(.f16)) return .one(.f32);
    if (t == ty.Ty.prim(.f128)) {
        return .{ .len = if (row.quad == .pointer) 0 else 2, .types = .{ .quad_lo, .quad_hi, .u64, .u64 } };
    }
    if (lower.wideInteger(ts, t)) return .{ .len = if (row.wide == .pointer) 0 else 2 };
    // A slice pointer is a record of two words.
    if (slices.fat(ts, records, t)) return .{ .len = if (row.records == .integer) 0 else 2 };
    if (!composite(ts, t)) return .one(.u64);
    return aggregate.registers(row, ts, records, t);
}

// Walk twice so the full signature and frame are known before emitting
// instructions. Only register arguments occupy the fixed SSA header.
pub const Cursor = struct {
    target: Target,
    gp: u8 = 0,
    fp: u8 = 0,
    bytes: u32 = 0,
    unnamed: bool = false,

    fn take(cur: *Cursor, r: Registers) bool {
        const row = convention.of(cur.target);
        const fp: u8 = if (row.positional) 0 else r.floats();
        const gp: u8 = if (r.quad()) 0 else @intCast(r.count() - fp);
        if (cur.gp + gp <= row.gp.len and cur.fp + fp <= row.fp.len) {
            cur.gp += gp;
            cur.fp += fp;
            return true;
        }
        if (row.closes and gp != 0) cur.gp = @intCast(row.gp.len);
        if (row.closes and fp != 0) cur.fp = @intCast(row.fp.len);
        return false;
    }

    fn push(cur: *Cursor, size: u64, alignment: u32) !Stack {
        const slot: u32 = if (cur.unnamed) 8 else convention.of(cur.target).slot;
        if (size > math.maxInt(u24) - 32 or cur.bytes > math.maxInt(u24) - 32 - size) return error.ArgumentAreaTooLarge;
        const offset = mem.alignForward(u32, cur.bytes, @max(slot, alignment));
        cur.bytes = offset + mem.alignForward(u32, @intCast(size), slot);
        return .{ .offset = offset, .size = @intCast(size) };
    }

    /// From here on the arguments are unnamed.
    pub fn variadic(cur: *Cursor) void {
        const row = convention.of(cur.target);
        if (row.variadic != .stack) return;
        cur.gp = @intCast(row.gp.len);
        cur.fp = @intCast(row.fp.len);
        cur.unnamed = true;
    }

    /// `t` is a `carrier`.
    pub fn next(cur: *Cursor, ts: ty.Types, records: ?*const records_api.Table, t: ty.Ty) !Passed {
        const row = convention.of(cur.target);
        if (try empty(ts, records, t)) {
            // rustc 1.102 passes nothing, and crashes on such an argument for Windows.
            return if (row.records == .integer) error.GapCEmptyArgument else .{ .registers = .{ .len = 0 } };
        }
        var regs = try registers(row, ts, records, t);
        if (regs.len == 0 and (row.large == .pointer or lower.wide(ts, t)))
            return .{ .pointer = if (cur.take(.one(.u64))) null else try cur.push(8, 8) };
        regs.pad = (lower.wideInteger(ts, t) or regs.len == 2 and regs.floats() == 0 and regs.natural == 16) and
            row.wide == .even_pair and
            cur.gp % 2 != 0;
        if (regs.len != 0 and cur.take(regs)) return .{ .registers = regs };
        if (lower.wide(ts, t)) return .{ .stack = try cur.push(16, 16) };
        if (slices.fat(ts, records, t)) return .{ .stack = try cur.push(16, 8) };
        if (composite(ts, t)) {
            const info = try values.layoutOf(ts, records, t);
            if (records_api.nominal(ts, t) and (try records_api.lookup(records, t)).number() != null) {
                return .{ .stack = try cur.push(info.size, info.alignment) };
            }
            // Only a record of floats packs. Any other one travels as whole words, even on Apple.
            const words_only = regs.len != 0 and regs.floats() == 0;
            // Only AAPCS64 itself ignores `repr(align)` here. Apple and x86-64 follow it.
            const alignment = if (row.wide == .even_pair and regs.natural != 0) regs.natural else info.alignment;
            const slot = try cur.push(info.size, if (words_only) @max(8, alignment) else alignment);
            if (words_only) cur.bytes = mem.alignForward(u32, cur.bytes, 8);
            return .{ .stack = slot };
        }
        const size: u8 = if (floats.kind(t)) |f|
            f.byteWidth()
        else if (places.pointer(ts, t))
            8
        else
            (try Integer.of(ts, t)).bytes();
        return .{ .stack = try cur.push(size, size) };
    }
};

pub const Plan = struct {
    fixed: u32 = 0,
    count: u32 = 0,
    location: bool = false,
    result: u2,
    /// The caller passes the address where a result in memory goes.
    indirect: bool = false,
    /// As `indirect`, for a result that Rust code holds in two words.
    indirect_pair: bool = false,
    records: ?*const records_api.Table,
    c: ?struct {
        /// After the hidden result address, before the first argument.
        start: Cursor,
        cursor: Cursor,
    } = null,
    output: ssa.IrType,
    convention: convention.Choice = .system,
    /// Where a C result travels, and one of Rust code that lies in memory on both sides.
    registers: Registers = .{ .len = 0 },
    params: [limit]ssa.IrType = @splat(.u64),

    /// `foreign` is null for Rust's own convention.
    pub fn init(ts: ty.Types, whole: ty.Ty, foreign: ?Target, opts: Options) !Plan {
        const output = try carrier(ts, opts.records, whole, foreign != null);
        const result = if (output == ty.Ty.never) @as(u2, 0) else try words(ts, output, foreign != null, opts.records);
        var plan: Plan = .{ .records = opts.records, .result = result, .output = switch (result) {
            0 => .void,
            1 => .u64,
            else => .pair64,
        } };
        const memory = result != 0 and
            (try values.inMemory(ts, opts.records, output) or foreign != null and try spread(ts, opts.records, output));
        const target = foreign orelse {
            if (memory) {
                const info = try values.layoutOf(ts, opts.records, output);
                // Its bytes in order, whatever its fields are: no two functions name one type and disagree on them.
                if (info.size != 0 and info.size <= 16 and info.class != .vector) {
                    plan.registers = .{ .len = @intCast((info.size + 7) / 8) };
                    plan.result = @intCast(plan.registers.len);
                    if (plan.result == 2) {
                        plan.output = .pair64;
                        plan.params[0] = .ptr;
                        plan.count = 1;
                    }
                    return plan;
                }
            }
            plan.indirect = memory;
            if (memory) plan.output = .void;
            if (memory or result == 2) {
                plan.params[0] = if (memory) .u64 else .ptr;
                plan.count = 1;
            }
            return plan;
        };
        plan.convention = convention.Choice.of(target, opts.target orelse return error.GapCTarget) orelse
            return error.GapCTarget;
        const row = convention.of(target);
        var start: Cursor = .{ .target = target };
        // A 128-bit integer result has a register rule of its own, which the code generator reads.
        const regs: Registers = if (result == 0 or lower.wideInteger(ts, output))
            .{ .len = result }
        else
            try registers(row, ts, opts.records, output);
        plan.registers = regs;
        if (result != 0 and regs.len == 0) {
            plan.indirect = memory;
            plan.indirect_pair = !memory;
            plan.count = 1;
            switch (row.indirect) {
                .register => {
                    plan.params[0] = .arm_result;
                    plan.output = .void;
                },
                .argument => {
                    start.gp = 1;
                    plan.output = .u64;
                },
            }
        } else if (regs.len > 2) {
            plan.output = if (regs.len == 3) .floats3 else .floats4;
            plan.result = 2;
            plan.params[0] = .ptr;
            plan.count = 1;
        } else if (regs.len == 2) {
            const left = regs.types[0].isFloat();
            const right = regs.types[1].isFloat();
            plan.output = if (regs.quad())
                .pair_quad
            else if (left and right)
                .pair_ff
            else if (left)
                .pair_fi
            else if (right)
                .pair_if
            else
                .pair64;
            plan.result = 2;
            plan.params[0] = .ptr;
            plan.count = 1;
        } else if (regs.len == 1) {
            plan.output = regs.types[0];
            plan.result = 1;
        }
        plan.c = .{ .start = start, .cursor = start };
        return plan;
    }

    pub fn add(p: *Plan, ts: ty.Types, t: ty.Ty) !void {
        const n = try words(ts, t, p.c != null, p.records);
        if (p.c) |*c| {
            const passed = try c.cursor.next(ts, p.records, try carrier(ts, p.records, t, true));
            if (passed == .registers) {
                const r = passed.registers;
                for (r.types[0..r.len], p.count + @intFromBool(r.pad)..) |part, i| p.params[i] = part;
            }
            p.count += passed.count();
            return;
        }
        try p.push(n);
    }

    fn push(p: *Plan, n: u32) !void {
        if (p.count > math.maxInt(u29) - n) return error.ArgumentAreaTooLarge;
        p.count += n;
        if (p.count > limit) {
            p.params[limit - 1] = .ptr;
        }
    }

    /// The hidden argument of `Instance.location`, after every other one.
    pub fn addLocation(p: *Plan) !void {
        if (p.c != null) return error.GapLocationAbi;
        try p.push(1);
        p.location = true;
    }

    /// Bytes of stack arguments under the C convention.
    pub fn bytes(p: *const Plan) u32 {
        return if (p.c) |c| c.cursor.bytes else 0;
    }

    /// Whether SSA argument 0 is where the result goes, on either side of the call.
    pub fn hidden(p: *const Plan) bool {
        return p.output.isPair() or p.indirect or p.indirect_pair;
    }

    /// The bytes that argument 0 points at then, unless it is the result itself.
    pub fn slot(p: *const Plan) u32 {
        return if (p.output.isPair()) p.output.byteWidth() else 16;
    }

    pub fn signature(p: *const Plan) ssa.Signature {
        return .{
            .params = p.params[@intFromBool(p.output.isPair())..@min(p.count, limit)],
            .result = p.output,
            .convention = p.convention,
        };
    }

    pub fn offset(p: *const Plan, i: u32) ?u32 {
        if (p.count <= limit or i < limit - 1) return null;
        return (i - (limit - 1)) * 8;
    }
};

comptime {
    // C register arguments never reach the spill rule of `offset`.
    for (std.enums.values(Target)) |target| {
        const row = convention.of(target);
        if (row.gp.len + row.fp.len + 1 >= limit) @compileError("too many argument registers for one SSA header");
    }
}

pub fn definition(ts: ty.Types, body: *const g.Body, opts: Options) !Plan {
    var plan = try Plan.init(ts, body.locals[0].ty, opts.export_c, opts);
    plan.fixed = math.sub(u32, body.args, @intFromBool(opts.variadic_definition == .parameter)) catch
        return error.GapVariadicDefinition;
    for (body.locals[1..][0..plan.fixed]) |arg| try plan.add(ts, arg.ty);
    if (opts.location) try plan.addLocation();
    return plan;
}
