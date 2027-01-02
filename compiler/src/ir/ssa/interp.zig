//! Runs functions as they are written. The partial evaluator asks it for the result of a call, and the tests
//! compare a program with what a pass or a code generator makes of it.
const std = @import("std");
const ssa = @import("mod.zig");
const meaning = @import("meaning.zig");
const Function = ssa.Function;
const Inst = ssa.Inst;
const NONE = ssa.NONE;
const Interp = @This();

pub const Limits = struct { fuel: u32 = 16_384, depth: u32 = 8 };
const memory_bytes = 4096;
const object_bytes = 1024;
/// The smallest page of any target.
const smallest_page = ssa.smallest_page;

/// Unknown: the program does what this does not model, or ran out of fuel. Trap: the program stops there.
/// FalseClaim: a copy says of its value what is not so, and `lie` says which. Whoever relied on it made wrong code.
pub const Error = error{ Unknown, Trap, FalseClaim, OutOfMemory };
/// `copy` of the function `in` says `known` of a value that is `word`.
pub const Lie = struct { in: []const u8, copy: ssa.ValueId, of: ssa.ValueId, known: ssa.Known, word: u64 };

/// A pointer keeps its object, so an access outside of it is found. The pointer itself may leave it and come back.
pub const Value = union(enum) {
    unknown,
    word: u64,
    rodata: u32,
    slot: Slot,
    packet: [2]u64,

    pub const Slot = struct { base: u16, size: u16, off: u64 };

    pub fn bits(v: Value) Error!u64 {
        return if (v == .word) v.word else error.Unknown;
    }
};

module: *const ssa.Module,
a: std.mem.Allocator,
fuel: u32,
depth: u32,
sp: u16 = 0,
/// The operation that ended the run early.
stopped: ?ssa.Op = null,
lie: ?Lie = null,
mem: [memory_bytes]u8 = @splat(0),
/// The bytes of `Module.globals` from the first that a program may name. Unknown without them.
globals: ?Value.Slot = null,
/// The bytes of `mem` that were written.
written: std.StaticBitSet(memory_bytes) = .empty,
/// Pointers stored at aligned offsets of `mem`.
pointers: [memory_bytes / 8]Value = @splat(.unknown),
/// Where `mem` lies in its page, a multiple of 64. Without it a program learns nothing of the bits of an address.
place: ?u64 = null,
watch: ?*Watch = null,
/// Optional per-function allowlist used by cross-round replay to abort if partial evaluation
/// would interpret a function outside `Cone(Dirty)`.
allowed_fns: ?[]const bool = null,
/// Optional per-function atomic marker populated in record mode whenever `call` enters a function.
touched_fns: ?[]u8 = null,
disallowed_call: ?ssa.FnId = null,

/// Is told what a run does, for a test that compares it with what was claimed of the function.
pub const Watch = struct {
    /// Control came to `block`, and its phis have their values.
    came: *const fn (w: *Watch, f: *const Function, values: []const Value, block: ssa.BlockId, from: ssa.BlockId) void,
    /// The instruction has run. A store has no value.
    did: *const fn (w: *Watch, f: *const Function, values: []const Value, inst: ssa.ValueId) void,
};

pub fn init(a: std.mem.Allocator, module: *const ssa.Module, limits: Limits) Interp {
    return .{ .module = module, .a = a, .fuel = limits.fuel, .depth = limits.depth };
}

pub fn allocate(m: *Interp, size: u32, alignment: u32) Error!Value.Slot {
    if (size == 0 or size > object_bytes) return error.Unknown;
    const natural = if (alignment == 0 or !std.math.isPowerOfTwo(alignment)) 8 else @min(alignment, 64);
    const base = std.mem.alignForward(u32, m.sp, @max(8, natural));
    if (base + size > memory_bytes) return error.Unknown;
    m.sp = @intCast(base + size);
    const object: Value.Slot = .{ .base = @intCast(base), .off = 0, .size = @intCast(size) };
    m.forget(object);
    return object;
}

/// Gives the program its globals. Only for one whose run nothing else sees: it may write to them.
pub fn give(m: *Interp) Error!void {
    std.debug.assert(m.globals == null);
    const bytes = m.module.globals.items;
    if (bytes.len <= ssa.Module.runtime_globals_size or m.module.data_pointers.items.len != 0) return;
    const own = bytes[ssa.Module.runtime_globals_size..];
    m.globals = try m.allocate(@intCast(own.len), 8);
    for (own, 0..) |byte, k| try m.store(.{ .slot = m.globals.? }, @intCast(k), 1, .{ .word = byte });
}

fn global(m: *const Interp, at: u32) Error!Value {
    const object = m.globals orelse return error.Unknown;
    if (at < ssa.Module.runtime_globals_size) return error.Unknown;
    return .{ .slot = .{ .base = object.base, .size = object.size, .off = at - ssa.Module.runtime_globals_size } };
}

/// Nothing runs beside this program, so an ordered access is an access.
fn ordered(m: *Interp, x: Inst, ptr: Value, v: Value) Error!Value {
    const log = @backingInt(x.ty.atomicWidth() orelse return error.Unknown);
    const width = @as(u32, 1) << log;
    const old = if (x.op == .atomic_store) Value.unknown else try m.load(ptr, 0, width);
    const new: u64 = switch (x.op) {
        .atomic_load => return old,
        .atomic_store, .atomic_rmw_xchg => try v.bits(),
        .atomic_rmw_add => try old.bits() +% try v.bits(),
        else => return error.Unknown,
    };
    try m.store(ptr, 0, width, .{ .word = new });
    return old;
}

/// After this a load of any byte of the object fails.
pub fn forget(m: *Interp, object: Value.Slot) void {
    const end = @as(usize, object.base) + object.size;
    m.written.setRangeValue(.{ .start = object.base, .end = end }, false);
    @memset(m.pointers[object.base / 8 .. (end + 7) / 8], .unknown);
}

fn address(object: Value.Slot, off: u32, width: u32) Error!usize {
    const at = object.off +% off;
    if (at >= object.size or at + width > object.size) return error.Unknown;
    return @intCast(object.base + at);
}

pub fn store(m: *Interp, ptr: Value, off: u32, width: u32, v: Value) Error!void {
    if (ptr != .slot or v == .unknown or (v == .packet) != (width == 16)) return error.Unknown;
    if (v == .packet) {
        for (v.packet, 0..) |word, k| try m.store(ptr, off + @as(u32, @intCast(8 * k)), 8, .{ .word = word });
        return;
    }
    const at = try address(ptr.slot, off, width);
    @memset(m.pointers[at / 8 .. (at + width + 7) / 8], .unknown);
    const pointer = v != .word;
    if (pointer) {
        if (width != 8 or at % 8 != 0) return error.Unknown;
        m.pointers[at / 8] = v;
    }
    const word: u64 = if (pointer) 0 else v.word;
    for (0..width) |k| m.mem[at + k] = @truncate(word >> @intCast(k * 8));
    m.written.setRangeValue(.{ .start = at, .end = at + width }, true);
}

pub fn load(m: *const Interp, ptr: Value, off: u32, width: u32) Error!Value {
    if (width == 16) {
        const low = try m.load(ptr, off, 8);
        const high = try m.load(ptr, off + 8, 8);
        return .{ .packet = .{ try low.bits(), try high.bits() } };
    }
    const bytes = switch (ptr) {
        .rodata => |base| blk: {
            const start = @as(u64, base) + off;
            if (start + width > m.module.rodata.items.len) return error.Unknown;
            break :blk m.module.rodata.items[@intCast(start)..][0..width];
        },
        .slot => |object| blk: {
            const at = try address(object, off, width);
            if (width == 8 and at % 8 == 0 and m.pointers[at / 8] != .unknown) return m.pointers[at / 8];
            for (at..at + width) |k| if (!m.written.isSet(k)) return error.Unknown;
            break :blk m.mem[at..][0..width];
        },
        .word, .packet, .unknown => return error.Unknown,
    };
    var word: u64 = 0;
    for (bytes, 0..) |byte, k| word |= @as(u64, byte) << @intCast(k * 8);
    return .{ .word = word };
}

pub fn offset(m: *const Interp, base: Value, index: Value, scale: u32) Error!Value {
    const i = try index.bits();
    const delta = @as(i128, @as(i64, @bitCast(i))) * scale;
    switch (base) {
        .rodata => |off| {
            const next = off + delta;
            if (next < 0 or next > m.module.rodata.items.len) return .unknown;
            return .{ .rodata = @intCast(next) };
        },
        .slot => |object| return .{ .slot = .{
            .base = object.base,
            .size = object.size,
            .off = object.off +% i *% scale,
        } },
        .word => |w| return .{ .word = w +% i *% scale },
        .packet, .unknown => return error.Unknown,
    }
}

/// A vector operation on what the interpreter follows. What it does is in meaning.zig.
fn packet(aux: u32, l: Value, r: Value) Error!Value {
    const op = ssa.VectorOp.decode(aux) orelse return error.Unknown;
    switch (op) {
        .vwords => return .{ .packet = .{ try l.bits(), try r.bits() } },
        .vsplat64, .vsplat32, .splat => return .{ .packet = meaning.packet(aux, @splat(try l.bits()), .{ 0, 0 }).? },
        .shrn => return .{
            .word = (meaning.packet(aux, if (l == .packet)
                l.packet
            else
                return error.Unknown, .{ try r.bits(), 0 }) orelse return error.Unknown)[0],
        },
        .vshuf_u32x4 => return .{
            .packet = meaning.packet(aux, if (l == .packet)
                l.packet
            else
                return error.Unknown, .{ try r.bits(), 0 }) orelse return error.Unknown,
        },
        else => if (l != .packet or r != .packet) return error.Unknown,
    }
    const both = meaning.packet(aux, l.packet, r.packet) orelse return error.Unknown;
    return if (op.vectorResult()) .{ .packet = both } else .{ .word = both[0] };
}

/// The bytes that the program may not read are other ones each time.
fn peek(m: *const Interp, ptr: Value, off: u32) Error!Value {
    // Constants may be read, so there it is a load.
    if (ptr == .rodata) return m.load(ptr, off, 16);
    if (ptr != .slot) return error.Unknown;
    const object = ptr.slot;
    const place = m.place orelse return error.Unknown;
    const low = (place +% object.base +% object.off) % smallest_page;
    // The offset may lie before the object, as far as the page goes.
    const ahead = 0 -% object.off;
    const shares = if (object.off < object.size)
        true
    else
        ahead <= smallest_page and object.size != 0 and low + ahead < smallest_page;
    if (!shares or low + off + 16 > smallest_page) return error.FalseClaim;
    var bytes: [16]u8 = undefined;
    std.mem.writeInt(u128, &bytes, @as(u128, m.fuel + 1) *% 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835, .little);
    for (&bytes, 0..) |*byte, k| {
        const at = object.off +% off +% k;
        if (at < object.size and m.written.isSet(@intCast(object.base + at))) {
            byte.* = m.mem[@intCast(object.base + at)];
        }
    }
    return .{ .packet = @bitCast(bytes) };
}

fn find(m: *const Interp, ptr: Value, needle: Value, len: Value) Error!Value {
    const byte: u8 = @truncate(try needle.bits());
    const n = try len.bits();
    if (n > memory_bytes) return error.Unknown;
    for (0..@intCast(n)) |k| {
        const found = try m.load(ptr, @intCast(k), 1);
        if (try found.bits() == byte) return .{ .word = k };
    }
    return .{ .word = n };
}

/// A `.rodata` address or in-bounds / one-past-end `.slot` pointer cannot wrap to address zero.
fn isNonNull(v: Value) bool {
    return switch (v) {
        .rodata => true,
        .slot => |object| object.off <= object.size,
        else => false,
    };
}

pub fn binary(m: *const Interp, op: ssa.Op, ty: ssa.IrType, l: Value, r: Value) Error!Value {
    var words: [2]u64 = undefined;
    if (l == .word and r == .word) {
        words = .{ l.word, r.word };
    } else if (op == .add) {
        return if (r == .word) m.offset(l, r, 1) else m.offset(r, l, 1);
    } else if (op == .sub and l == .slot and r == .word) {
        return m.offset(l, .{ .word = 0 -% r.word }, 1);
    } else if (op == .bit_and and
        l == .slot and
        r == .word and
        m.place != null and
        (r.word < smallest_page or ~r.word < smallest_page))
    {
        const low = (m.place.? +% l.slot.base +% l.slot.off) % smallest_page;
        if (r.word < smallest_page) return .{ .word = low & r.word };
        return .{ .slot = .{ .base = l.slot.base, .size = l.slot.size, .off = l.slot.off -% (low & ~r.word) } };
    } else {
        // Two pointers into one object differ by their offsets, wherever it is.
        if (op != .sub and op != .cmp_eq and op != .cmp_ne and op != .cmp_ult and op != .cmp_ule) return error.Unknown;
        // Nothing lies at address zero, so proven non-null pointers are >= 1.
        if (op != .sub and
            ((l == .word and l.word == 0 and isNonNull(r)) or (r == .word and r.word == 0 and isNonNull(l))))
        {
            words = .{ @intFromBool(l != .word), @intFromBool(r != .word) };
        } else if ((op == .cmp_ult and isNonNull(l) and r == .word and r.word == 1) or
            (op == .cmp_ule and isNonNull(r) and l == .word and l.word == 1))
        {
            words = .{ 1, 1 };
        } else if (l == .rodata and r == .rodata) {
            words = .{ l.rodata, r.rodata };
        } else if (l == .slot and r == .slot and l.slot.base == r.slot.base) {
            const anywhere = 1 << 40;
            words = .{ anywhere +% l.slot.off, anywhere +% r.slot.off };
        } else return error.Unknown;
    }
    return .{ .word = meaning.typed(op, ty, words[0], words[1]) orelse return error.Unknown };
}

pub fn unary(op: ssa.Op, from: ssa.IrType, to: ssa.IrType, v: Value) Error!Value {
    const pointer = v == .rodata or v == .slot;
    if (pointer and op == .reinterpret and (from == .ptr or from == .u64) and (to == .ptr or to == .u64)) return v;
    return .{ .word = meaning.unary(op, from, to, try v.bits()) orelse return error.Unknown };
}

pub fn call(m: *Interp, id: ssa.FnId, args: []const Value) Error!Value {
    if (id >= m.module.functions.items.len) return error.Unknown;
    if (m.touched_fns) |t| {
        if (id < t.len) @atomicStore(u8, &t[id], 1, .monotonic);
    }
    if (m.allowed_fns) |allow| {
        if (id >= allow.len or !allow[id]) {
            m.disallowed_call = id;
            return error.Unknown;
        }
    }
    return m.run(&m.module.functions.items[id], args);
}

/// A pair is returned in memory, whose address is then the first argument.
pub fn run(m: *Interp, f: *const Function, args: []const Value) Error!Value {
    if (m.depth == 0 or f.machine != null or f.blocks.items.len == 0 or f.convention != .system) return error.Unknown;
    const pair = f.ret_type.isPair();
    if (pair and f.ret_type != .pair64) return error.Unknown;
    if (args.len != @as(usize, f.param_count) + @intFromBool(pair)) return error.Unknown;
    const sp = m.sp;
    m.depth -= 1;
    defer {
        m.depth += 1;
        m.sp = sp;
    }
    const vals = try m.a.alloc(Value, f.insts.len);
    defer m.a.free(vals);
    @memset(vals, .unknown);
    const frame: Frame = .{ .m = m, .f = f, .vals = vals, .params = args[@intFromBool(pair)..] };
    var block: ssa.BlockId = 0;
    var from: ssa.BlockId = NONE;
    while (true) {
        const end = try frame.body(block, from);
        from = block;
        block = switch (end.op.terminator() orelse return error.Unknown) {
            .jump => end.aux,
            .branch => if (try vals[end.lhs].bits() != 0) end.rhs else end.aux,
            // Nothing here unwinds.
            .unwind => end.aux,
            .trap => return error.Trap,
            .ret => {
                if (!pair) return if (end.lhs == NONE) .{ .word = 0 } else vals[end.lhs];
                if (end.lhs == NONE) return error.Unknown;
                const words = [2]Value{ try m.load(vals[end.lhs], 0, 8), try m.load(vals[end.lhs], 8, 8) };
                for (words, 0..) |w, k| try m.store(args[0], @intCast(8 * k), 8, w);
                return args[0];
            },
        };
    }
}

const Frame = struct {
    m: *Interp,
    f: *const Function,
    vals: []Value,
    params: []const Value,

    /// Everything of a block but what it ends with.
    fn body(c: *const Frame, block: ssa.BlockId, from: ssa.BlockId) Error!Inst {
        const b = c.f.blocks.items[block];
        var i = try c.phis(b.inst_start + 1, from);
        if (c.m.watch) |w| w.came(w, c.f, c.vals, block, from);
        while (i < b.inst_end - 1) : (i += 1) {
            if (c.m.fuel == 0) return error.Unknown;
            c.m.fuel -= 1;
            errdefer if (c.m.stopped == null) {
                c.m.stopped = c.f.insts.items(.op)[i];
            };
            c.vals[i] = try c.inst(i);
            if (c.m.watch) |w| w.did(w, c.f, c.vals, i);
        }
        if (c.m.fuel == 0) return error.Unknown;
        c.m.fuel -= 1;
        return c.f.insts.get(i);
    }

    /// All phis of a block read what the predecessor left, so none sees another's new value.
    fn phis(c: *const Frame, first: u32, from: ssa.BlockId) Error!u32 {
        var next: [64]Value = undefined;
        const ops = c.f.insts.items(.op);
        var len: u32 = 0;
        while (ops[first + len] == .phi) : (len += 1) {
            if (len == next.len) return error.Unknown;
            next[len] = for (c.f.phiArgsOf(first + len)) |arg| {
                if (arg.block == from) break c.vals[arg.value];
            } else return error.Unknown;
        }
        @memcpy(c.vals[first..][0..len], next[0..len]);
        return first + len;
    }

    fn inst(c: *const Frame, i: u32) Error!Value {
        const m = c.m;
        const v = c.vals;
        const x = c.f.insts.get(i);
        const tys = c.f.insts.items(.ty);
        switch (x.op) {
            .nop => {},
            .const_u64 => return .{ .word = x.constVal() },
            .str_ptr => return .{ .rodata = x.lhs },
            .copy => {
                // It was moved to where that does not hold, or got a value that it was not said of.
                if (ssa.Known.decode(x)) |k| {
                    if (v[x.lhs] == .word) {
                        const w = v[x.lhs].word;
                        if (k.nonzero and w == 0 or k.below != 0 and w >= k.below) {
                            m.lie = .{ .in = c.f.name, .copy = i, .of = x.lhs, .known = k, .word = w };
                            return error.FalseClaim;
                        }
                    }
                }
                return v[x.lhs];
            },
            // Nothing here has an address outside of the program, but a program may name one and not use it.
            .extern_addr => return .unknown,
            .param => return if (x.aux < c.params.len) c.params[x.aux] else error.Unknown,
            .stack_alloc => {
                if (x.aux != NONE) return error.Unknown;
                // Each has one place in the frame, however often control comes past.
                if (v[i] != .slot) return .{ .slot = try m.allocate(x.lhs, x.rhs) };
                m.forget(v[i].slot);
                return v[i];
            },
            .gep => return m.offset(v[x.lhs], v[x.rhs], x.aux),
            .v128 => return packet(x.aux, v[x.lhs], v[x.rhs]),
            .vfma => {
                const a = if (v[x.lhs] == .packet) v[x.lhs].packet else return error.Unknown;
                const b = if (v[x.rhs] == .packet) v[x.rhs].packet else return error.Unknown;
                const acc = if (v[x.aux] == .packet) v[x.aux].packet else return error.Unknown;
                if (x.ty == .f64x2) {
                    const fa: [2]f64 = @bitCast(a);
                    const fb: [2]f64 = @bitCast(b);
                    const fc: [2]f64 = @bitCast(acc);
                    return .{ .packet = @bitCast([2]f64{
                        @mulAdd(f64, fa[0], fb[0], fc[0]),
                        @mulAdd(f64, fa[1], fb[1], fc[1]),
                    }) };
                }
                const fa: [4]f32 = @bitCast(a);
                const fb: [4]f32 = @bitCast(b);
                const fc: [4]f32 = @bitCast(acc);
                return .{ .packet = @bitCast([4]f32{
                    @mulAdd(f32, fa[0], fb[0], fc[0]),
                    @mulAdd(f32, fa[1], fb[1], fc[1]),
                    @mulAdd(f32, fa[2], fb[2], fc[2]),
                    @mulAdd(f32, fa[3], fb[3], fc[3]),
                }) };
            },
            .load8, .load16, .load32, .load64, .load128 => return m.load(v[x.lhs], x.rhs, x.op.accessWidth()),
            .store8, .store16, .store32, .store64, .store128 => try m.store(
                v[x.lhs],
                x.aux,
                x.op.accessWidth(),
                v[x.rhs],
            ),
            .global_addr => return m.global(x.lhs),
            .atomic_fence => {},
            .atomic_load => return m.ordered(x, v[x.lhs], .unknown),
            .atomic_store, .atomic_rmw_add, .atomic_rmw_xchg => return m.ordered(x, v[x.lhs], v[x.rhs]),
            .peek128 => return m.peek(v[x.lhs], x.rhs),
            .memchr => return m.find(v[x.lhs], v[x.rhs], v[x.aux]),
            .select => return if (try v[x.lhs].bits() != 0) v[x.rhs] else v[x.aux],
            .fneg,
            .fsqrt,
            .reinterpret,
            .float_resize,
            .u64_to_f64,
            .i64_to_f64,
            .f64_to_u64,
            .f64_to_i64,
            => return unary(
                x.op,
                tys[x.lhs],
                x.ty,
                v[x.lhs],
            ),
            .call => {
                var args: [ssa.MAX_PARAMS + 1]Value = undefined;
                const ids = c.f.callArgsOf(i);
                if (ids.len > args.len) return error.Unknown;
                for (ids, args[0..ids.len]) |id, *arg| arg.* = v[id];
                return m.call(x.aux, args[0..ids.len]);
            },
            else => return if (x.op.operands() == .pair)
                m.binary(x.op, tys[x.lhs], v[x.lhs], v[x.rhs])
            else
                error.Unknown,
        }
        return .unknown;
    }
};

test "a copy that says what is not so stops the run and is named" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const module: ssa.Module = .{};
    for ([_]ssa.Known{ .{ .nonzero = true }, .{ .below = 8 } }, [_]u64{ 0, 8 }) |known, word| {
        var b = try ssa.SsaBuilder.init(a, "claim", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.know(try b.param(0), known));
        const f = try b.finish();
        var good = init(a, &module, .{});
        try t.expectEqual(3, try (try good.run(&f, &.{.{ .word = 3 }})).bits());
        var m = init(a, &module, .{});
        try t.expectError(error.FalseClaim, m.run(&f, &.{.{ .word = word }}));
        try t.expectEqual(known, m.lie.?.known);
        try t.expectEqual(word, m.lie.?.word);
        try t.expectEqualStrings("claim", m.lie.?.in);
    }
}

test "f64x2 arithmetic keeps the order, sign and precision of each lane" {
    const x: [2]u64 = @bitCast([2]f64{ 7.5, -0.0 });
    const y: [2]u64 = @bitCast([2]f64{ 2.5, 0x1p-1074 });
    for ([_]ssa.VectorOp{ .vadd_f64x2, .vsub_f64x2, .vmul_f64x2, .vdiv_f64x2 }, [_][2]f64{
        .{ 10, 0x1p-1074 },
        .{ 5, -0x1p-1074 },
        .{ 18.75, -0.0 },
        .{ 3, -0.0 },
    }) |op, expected| {
        try std.testing.expectEqual(
            @as([2]u64, @bitCast(expected)),
            (try packet(op.encode(), .{ .packet = x }, .{ .packet = y })).packet,
        );
    }
}

test "the interpreter divides f64x2 by signed zero in just one lane" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const module: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "divide", &.{ .u64, .u64 }, .u64);
    b.switchToBlock(try b.createBlock());
    const one = try b.param(0);
    const x = try b.v128(.vsplat64, one, NONE);
    const y = try b.v128(.vwords, one, try b.param(1));
    const result = try b.v128(.vdiv_f64x2, x, y);
    try b.ret(try b.v128(.vword1, result, NONE));
    const f = try b.finish();
    try ssa.validateFunc(a, &f, null);
    var m = init(a, &module, .{});
    const value = try m.run(&f, &.{ .{ .word = @bitCast(@as(f64, 1)) }, .{ .word = @bitCast(@as(f64, -0.0)) } });
    try t.expectEqual(@as(u64, @bitCast(-std.math.inf(f64))), try value.bits());
}

test "non-null pointers satisfy unsigned threshold checks equivalent to non-zero" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const module: ssa.Module = .{};
    var m = init(a, &module, .{});
    const slot = try m.allocate(8, 8);
    const end_slot = try m.offset(.{ .slot = slot }, .{ .word = 8 }, 1);
    const wrapped_slot = try m.offset(.{ .slot = slot }, .{ .word = 0 -% @as(u64, 1) }, 1);
    const oob_slot = try m.offset(.{ .slot = slot }, .{ .word = 9 }, 1);
    const zero: Value = .{ .word = 0 };
    const one: Value = .{ .word = 1 };
    const two: Value = .{ .word = 2 };
    for ([_]Value{ .{ .slot = slot }, end_slot, .{ .rodata = 0 } }) |ptr| {
        try t.expectEqual(@as(u64, 0), try (try m.binary(.cmp_ult, .u64, ptr, one)).bits());
        try t.expectEqual(@as(u64, 1), try (try m.binary(.cmp_ule, .u64, one, ptr)).bits());
        try t.expectError(error.Unknown, m.binary(.cmp_ult, .u64, one, ptr));
        try t.expectError(error.Unknown, m.binary(.cmp_ule, .u64, ptr, one));
        try t.expectError(error.Unknown, m.binary(.cmp_ult, .u64, ptr, two));
        try t.expectError(error.Unknown, m.binary(.cmp_eq, .u64, ptr, one));
    }
    for ([_]Value{ wrapped_slot, oob_slot }) |ptr| {
        try t.expectError(error.Unknown, m.binary(.cmp_eq, .u64, ptr, zero));
        try t.expectError(error.Unknown, m.binary(.cmp_ult, .u64, ptr, one));
        try t.expectError(error.Unknown, m.binary(.cmp_ule, .u64, one, ptr));
    }
}
