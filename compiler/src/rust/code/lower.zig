//! Scalar Rust ABI. Registers carry the bytes that memory would, zero extended:
//! an integer of odd width is extended to its storage by its sign. Signed
//! operations sign extend at the use, including casts.
pub const constants = @import("constants.zig");
pub const validity = @import("validity.zig");
pub const records_api = @import("records.zig");
const slices = @import("slices.zig");
const enums = @import("enums.zig");
const virtual = @import("virtual.zig");
const std = @import("std");
const interchangeable = @import("../types/relate.zig").interchangeable;
const layout = @import("../layout/mod.zig");
const graph = @import("../flow/graph.zig");
pub const evaluator = @import("eval.zig");
pub const eval = evaluator.eval;
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const arrays = @import("arrays.zig");
const places = @import("places.zig");
pub const values = @import("values.zig");
const floats = @import("floats.zig");
const soft = @import("soft.zig");
pub const unwind = @import("unwind.zig");
const abi = @import("abi.zig");
const heap = std.heap;
const math = std.math;
const testing = std.testing;
// The words of the widest value that lives in registers.
pub const stride = 2;
const V = ssa.ValueId;
const Builder = ssa.SsaBuilder;

pub const Integer = struct {
    bits: u8,
    signed: bool = false,

    pub fn of(ts: ty.Types, whole: ty.Ty) !Integer {
        const t = ts.bare(whole);
        const p = switch (ts.get(t)) {
            .prim => |p| p,
            .arbitrary_int => |v| return if (v.value.bits > 64)
                error.GapWideInteger
            else
                .{ .bits = v.value.bits, .signed = v.value.signed },
            else => return error.GapNonScalar,
        };
        const signed = switch (p) {
            .bool => return .{ .bits = 1 },
            .u8, .u16, .u32, .char, .u64, .usize => false,
            .i8, .i16, .i32, .i64, .isize => true,
            .u128, .i128 => return error.GapWideInteger,
            // The bits of a half travel as an integer. `soft` computes with them.
            .f16 => false,
            .f32, .f64, .f128 => return error.GapFloat,
            .str, .never => return error.GapNonInteger,
        };
        return .{ .bits = @intCast(layout.primitive(p, ts.word()).size * 8), .signed = signed };
    }

    /// As `of`, or the whole width of an integer that is a pair.
    pub fn any(ts: ty.Types, whole: ty.Ty) !Integer {
        const t = ts.bare(whole);
        if (t == ty.Ty.prim(.u128) or t == ty.Ty.prim(.i128)) return .{ .bits = 128, .signed = t == ty.Ty.prim(.i128) };
        if (ts.tag(t) == .arbitrary_int) {
            const v = ts.get(t).arbitrary_int.value;
            return .{ .bits = v.bits, .signed = v.signed };
        }
        return of(ts, t);
    }

    pub fn bytes(t: Integer) u8 {
        return @max(1, math.ceilPowerOfTwoAssert(u8, t.bits) / 8);
    }

    /// Whether every pattern of the storage is a value.
    pub fn full(t: Integer) bool {
        return t.bits == t.bytes() * 8;
    }

    /// The bits that a value can have set in its register.
    pub fn mask(t: Integer) u64 {
        const bits = if (t.signed) t.bytes() * 8 else t.bits;
        return @as(u64, math.maxInt(u64)) >> @intCast(64 - bits);
    }

    /// `narrow` of a known value.
    pub fn word(t: Integer, n: u64) u64 {
        const shift: u6 = @intCast(64 - t.bits);
        const v = if (t.signed) @as(u64, @bitCast(@as(i64, @bitCast(n << shift)) >> shift)) else n;
        return v & t.mask();
    }

    pub fn narrow(t: Integer, b: *Builder, v: V) !V {
        if (t.bits == 64) return v;
        return b.bitAnd(if (t.full()) v else try t.extend(b, v), try b.constU64(t.mask()));
    }

    /// Shifting by the width or more wraps. A width that is no power of two divides.
    pub fn amount(t: Integer, b: *Builder, n: V) !V {
        // Keep immediate shifts visible to instruction selection. Overflow checks use the original operand.
        if (b.constantOf(n)) |by| return if (by < t.bits) n else b.constU64(by % t.bits);
        if (math.isPowerOfTwo(t.bits)) return b.bitAnd(n, try b.constU64(t.bits - 1));
        return b.urem(n, try b.constU64(t.bits));
    }

    pub fn extend(t: Integer, b: *Builder, v: V) !V {
        if (!t.signed or t.bits == 64) return v;
        const shift = try b.constU64(64 - t.bits);
        return b.asr(try b.shl(v, shift), shift);
    }
};

pub const calls = @import("calls.zig");

pub fn lower(a: std.mem.Allocator, ts: ty.Types, body: *const graph.Body) !ssa.Function {
    return lowerWith(a, ts, body, .{});
}

pub fn lowerWith(a: std.mem.Allocator, ts: ty.Types, body: *const graph.Body, opts: calls.Options) !ssa.Function {
    return lowerLocated(a, ts, body, opts, null);
}

/// Resolve statement_origins and block.origin in the requested file.
/// Zero denotes synthetic code or another file. Supply a fresh output.
pub const Locations = struct {
    statements: []const u32,
    terminators: []const u32,
    out: *Builder.Lines,
};

pub fn lowerLocated(
    a: std.mem.Allocator,
    ts: ty.Types,
    body: *const graph.Body,
    opts: calls.Options,
    locations: ?Locations,
) !ssa.Function {
    if (locations) |loc| {
        std.debug.assert(loc.statements.len == body.statements.len);
        std.debug.assert(loc.terminators.len == body.blocks.len);
    }
    if (body.phase != .lowered) return error.GraphNotLowered;
    if (body.spread) return error.GapSpread;
    if (body.blocks.len == 0 or body.locals.len <= body.args) return error.InvalidBody;
    if (body.locals.len > math.maxInt(u32) / stride) return error.TooManyLocals;
    const plan = try calls.definition(ts, body, opts);
    const sig = plan.signature();
    var b = try Builder.define(a, "", sig);
    defer b.deinit();
    // A branch to the first graph block must not reload the arguments.
    const prologue = needsPrologue(body);
    if (prologue) _ = try b.createBlock();
    for (body.blocks) |_| _ = try b.createBlock();
    b.switchToBlock(0);

    // Single blocks need neither a reaching definition map nor phis.
    const direct = if (!prologue and body.blocks.len == 1) try a.alloc(V, body.locals.len * stride) else null;
    defer if (direct) |d| a.free(d);
    if (direct) |d| @memset(d, ssa.NONE);
    if (direct == null) {
        for (body.locals, 0..) |local, i| if (floats.kind(local.ty)) |f| try b.declareVar(@intCast(i * stride), f);
    }
    // The variable after those of the locals.
    const exception: ssa.VarId = @intCast(body.locals.len * stride);
    var c: Context = .{
        .ts = ts,
        .body = body,
        .exception = exception,
        .next_var = exception + 1,
        .b = &b,
        .direct = direct,
        .checks = opts.checks,
        .watched = if (opts.checks) |checks| checks.ub else false,
        .block_base = @intFromBool(prologue),
        .pool = opts.pool,
        .vtables = opts.vtables,
        .records = opts.records,
        .instances = opts.instances,
        .routines = opts.routines,
        .target = opts.target,
    };
    defer c.scratch.deinit(a);
    defer if (c.homes) |homes| a.free(homes);
    // The host has the addresses of a cell's locals.
    var lives = if (opts.slots.len == 0) try @import("lives.zig").of(a, ts, opts.records, body) else null;
    defer if (lives) |*l| l.deinit();
    const runs = @import("../../ir/passes.zig").runs;
    if (lives) |*l| {
        if (runs(.handover)) {
            c.handover = try @import("handover.zig").plan(a, l);
        }
    }
    defer c.handover.deinit(a);
    if (lives) |*l| {
        if (runs(.shared_places)) {
            c.sharing = try @import("frame.zig").plan(a, ts, opts.records, l);
        }
    }
    defer if (c.sharing) |x| a.free(x);
    const entry = try calls.parameters(&c, &plan, opts);
    c.location = entry.location;
    const entered = try unwind.entered(&c, a, opts);
    defer if (entered) |x| a.free(x);
    if (opts.variadic_definition != .none) try @import("intrinsics.zig").start(&c, &plan);
    if (prologue) try b.jump(1);
    for (body.blocks, 0..) |block, i| {
        c.site = .{ .crate = body.crateOf(block), .origin = block.origin };
        c.block = @fromBackingInt(@as(u32, @intCast(i)));
        if (i != 0 or prologue) b.switchToBlock(@intCast(i + c.block_base));
        if (entered) |x| {
            if (!x[i]) {
                try b.trap();
                continue;
            }
        }
        const stmts = try range(graph.Statement, body.statements, block.statements);
        var position: usize = 0;
        while (position < stmts.len) : (position += 1) {
            const start = if (locations != null) b.boundary() else 0;
            switch (stmts[position]) {
                .assign => |x| try c.assign(x.place, x.value),
                // places.reserve already shared homes with disjoint lifetimes.
                .storage_dead => {},
                .storage_live => |tmp| if (try arrays.forward(&c, tmp, stmts[position + 1 ..])) {
                    position += 2;
                },
                .assume => |op| {
                    if (try c.operandType(op) != ty.Ty.bool) return error.InvalidAssumption;
                    // A claim without a proof is no fact for the optimizer, so a test of it would only cost time.
                    if (c.watched) {
                        const next = try b.createBlock();
                        try b.branch(try c.operand(op), next, try c.failure());
                        b.switchToBlock(next);
                    }
                },
                .set_discriminant => |d| try enums.set(&c, try c.slot(d.place), d.variant),
                .copy_nonoverlapping => |op| try arrays.copyNonoverlapping(&c, op),
                .fake_read, .ascribe, .mention => return error.BorrowStatementAfterLowering,
            }
            if (locations) |loc| try loc.out.mark(&b, start, loc.statements[block.statements.start + position]);
        }
        const term_start = if (locations != null) b.boundary() else 0;
        switch (block.terminator) {
            .return_ => try entry.finish(&c),
            .goto => |target| try b.jump(try c.blockId(target)),
            .switch_int => |sw| {
                const n = if (wide(c.ts, sw.ty))
                    try c.pair(sw.value)
                else
                    Pair{ .lo = try c.operand(sw.value), .hi = ssa.NONE };
                const int: Integer = if (n.hi == ssa.NONE) try .of(ts, sw.ty) else .{ .bits = 64 };
                const targets = try range(graph.Target, body.targets, sw.targets);
                const names: ?*const enums.Enum = if (sw.names == .variants)
                    try enums.get(c.records, (try c.slot(try enums.subject(body, block, sw.value))).t)
                else
                    null;
                // The type has no other value, so what is left when all targets but one are ruled out is that one.
                // A build that looks for undefined behavior tests it all the same.
                const closed = targets.len != 0 and
                    !c.watched and
                    (sw.otherwise == null or try neverRuns(body, sw.otherwise.?));
                const fallback = if (closed)
                    ssa.NONE
                else if (sw.otherwise) |other|
                    try c.blockId(other)
                else
                    try c.failure();
                for (targets, 0..) |target, j| {
                    const hit = try c.blockId(target.block);
                    if (closed and j + 1 == targets.len) {
                        try b.jump(hit);
                        break;
                    }
                    const next = if (j + 1 == targets.len) fallback else try b.createBlock();
                    const value = if (names) |e| try e.value(target.value) else target.value;
                    const literal = try b.constU64(int.word(@truncate(value)));
                    const match = if (n.hi == ssa.NONE)
                        try b.cmp(.cmp_eq, n.lo, literal)
                    else
                        try limbs.compare(
                            &b,
                            .eq,
                            n,
                            .{ .lo = literal, .hi = try b.constU64(@truncate(value >> 64)) },
                            false,
                        );
                    try b.branch(match, hit, next);
                    if (j + 1 < targets.len) b.switchToBlock(next);
                }
                if (targets.len == 0) try b.jump(fallback);
            },
            .unwind_resume => try unwind.onward(&c, opts.unwinding),
            .unwind_terminate, .unreachable_ => try b.trap(),
            .drop => |d| try @import("dispatch.zig").emit(&c, d, opts),
            .call => |call| try calls.emit(&c, call, opts),
            .tail_call => |call| try calls.tail(&c, call, &plan, opts),
            .assert => |check| try @import("dispatch.zig").assertion(&c, c.block, check, opts),
            .yield, .canceled, .false_edge, .false_unwind => return error.InvalidLoweredTerminator,
        }
        if (locations) |loc| try loc.out.mark(&b, term_start, loc.terminators[i]);
    }
    if (c.never_block) |id| {
        b.switchToBlock(id);
        try b.never();
    }
    if (c.trap_block) |id| {
        b.switchToBlock(id);
        try b.trap();
    }
    for (std.enums.values(unwind.End)) |end| {
        if (c.ends.get(end)) |id| {
            b.switchToBlock(id);
            try unwind.finish(&c, end, opts);
        }
    }
    var f = try b.finishLocated(if (locations) |loc| loc.out else null);
    if (opts.variadic_definition == .none and opts.slots.len == 0) {
        f.param_noalias_mask = exclusiveInputs(ts, body, &plan) | exclusiveBorrows(&f);
    }
    return f;
}

/// Whether the front end proved that control never gets here. No statement leaves a block, so one that ends
/// in nothing is never entered.
fn neverRuns(body: *const graph.Body, id: graph.Block) !bool {
    if (@backingInt(id) >= body.blocks.len) return error.InvalidTarget;
    return body.blocks[@backingInt(id)].terminator == .unreachable_;
}

/// Inputs whose type is a unique borrow of something that may move.
fn exclusiveBorrows(f: *const ssa.Function) u32 {
    var mask: u32 = 0;
    for (0..f.insts.len) |i| {
        const x = f.insts.get(i);
        if (x.op != .param) continue;
        if (ssa.Borrow.decode(x)) |proof| mask |= @as(u32, @intFromBool(proof.exclusive)) << proof.input;
    }
    return mask;
}

// Only primitive data can be proved free of interior mutability, embedded
// pointers and pinning here without querying the definitions of user types.
fn plainScalar(ts: ty.Types, t: ty.Ty) bool {
    return ts.tag(t) == .prim and t != ty.Ty.never and t != ty.Ty.prim(.str);
}

fn exclusiveInputs(ts: ty.Types, body: *const graph.Body, plan: *const abi.Plan) u32 {
    if (body.args == 0 or plan.c != null or plan.hidden() or plan.location or
        plan.fixed != body.args or plan.count > ssa.MAX_PARAMS) return 0;
    const result = body.locals[0].ty;
    if (result != ty.Ty.unit and !plainScalar(ts, result)) return 0;
    var mask: u32 = 0;
    var word: u32 = 0;
    const args = body.locals[1..][0..body.args];
    for (args) |arg| {
        if (ts.tag(arg.ty) == .ref and ts.get(arg.ty).ref.mutability == .mut) break;
    } else return 0;
    for (args) |arg| {
        if (arg.ty == ty.Ty.unit) continue;
        if (ts.tag(arg.ty) == .ref) {
            const r = ts.get(arg.ty).ref;
            const elem = switch (ts.get(r.ty)) {
                .array => |array| blk: {
                    if ((arrays.length(ts, array.len) catch return 0) == 0) return 0;
                    break :blk array.elem;
                },
                .slice => |slice| slice.elem,
                else => r.ty,
            };
            if (!plainScalar(ts, elem) or word >= ssa.MAX_PARAMS) return 0;
            // Only the first word is an address. Empty slices can share a
            // dangling address but permit no memory access through it.
            if (r.mutability == .mut) mask |= @as(u32, 1) << @intCast(word);
        } else if (!plainScalar(ts, arg.ty)) return 0;
        word += abi.words(ts, arg.ty, false, plan.records) catch return 0;
    }
    if (mask == 0 or word != plan.count) return 0;
    // No calls, reborrows, address exposure, pointer arithmetic or opaque copies.
    for (body.blocks) |block| switch (block.terminator) {
        .goto, .switch_int, .assert, .return_, .unreachable_ => {},
        else => return 0,
    };
    for (body.statements) |stmt| switch (stmt) {
        .storage_live, .storage_dead => {},
        .assign => |x| switch (x.value) {
            .use, .unary => {},
            inline .binary, .checked, .unchecked => |op| if (op.op == .offset) return 0,
            .cast => |cast| switch (cast.kind) {
                .int_to_int, .int_to_float, .float_to_int, .float_to_float => {},
                .ptr_to_ptr,
                .fn_ptr_to_ptr,
                .expose_address,
                .with_exposed_provenance,
                .reify_fn,
                .unsafe_fn,
                .closure_fn,
                .unsize,
                .transmute,
                .dyn_star,
                .member,
                => return 0,
            },
            else => return 0,
        },
        else => return 0,
    };
    return mask;
}

fn needsPrologue(body: *const graph.Body) bool {
    for (body.blocks) |block| {
        if (switch (block.terminator) {
            .goto => |t| t == .entry,
            .switch_int => |s| s.otherwise == .entry,
            .call => |s| s.target == .entry,
            .drop => |s| s.target == .entry,
            .assert => |s| s.target == .entry,
            else => false,
        }) return true;
    }
    for (body.targets) |t| if (t.block == .entry) return true;
    return false;
}

pub fn range(comptime T: type, items: []const T, r: graph.Range) ![]const T {
    if (r.start > items.len or r.len > items.len - r.start) return error.InvalidRange;
    return items[r.start..][0..r.len];
}

/// Two whole words that together are one value.
pub fn wide(ts: ty.Types, t: ty.Ty) bool {
    return ts.bare(t) == ty.Ty.prim(.f128) or wideInteger(ts, t);
}

pub fn wideInteger(ts: ty.Types, whole: ty.Ty) bool {
    const t = ts.bare(whole);
    if (ts.tag(t) == .arbitrary_int) return ts.get(t).arbitrary_int.value.bits > 64;
    return t == ty.Ty.prim(.u128) or t == ty.Ty.prim(.i128);
}

const limbs = @import("wide.zig");
pub const Pair = limbs.Pair;
pub const Context = struct {
    ts: ty.Types,
    body: *const graph.Body,
    b: *Builder,
    direct: ?[]V,
    block_base: u32 = 0,
    va_list: V = ssa.NONE,
    checks: ?calls.Checks = null,
    trap_block: ?ssa.BlockId = null,
    never_block: ?ssa.BlockId = null,
    /// The exception on its way to `resume`. Many landing pads jump to one cleanup block, so it is a variable. Only
    /// `unwind.leave` writes it.
    exception: ssa.VarId,
    /// The first variable that nothing has yet. `newVars` gives it out.
    next_var: ssa.VarId,
    /// The build looks for undefined behavior, so what is proved is tested too.
    watched: bool = false,
    ends: std.EnumArray(unwind.End, ?ssa.BlockId) = .initFill(null),
    /// The block being lowered.
    block: graph.Block = .entry,
    vtables: ?*const virtual.Registry = null,
    pool: ?*const constants.Pool = null,
    records: ?*const records_api.Table = null,
    scratch: std.ArrayList(V) = .empty,
    homes: ?[]places.Home = null,
    instances: ?*const calls.Instances = null,
    routines: ?*const soft.Routines = null,
    target: ?abi.Target = null,
    handover: @import("handover.zig").Handover = .{},
    /// By local, the one whose place in memory it has: see `frame.zig`.
    sharing: ?[]const u32 = null,
    /// The hidden argument of a body that is `Instance.location`.
    location: V = ssa.NONE,
    /// The terminator of the block being lowered.
    site: constants.Site = undefined,

    /// The location that this block's terminator reports as its caller.
    pub fn callerLocation(c: *Context) !V {
        if (c.location != ssa.NONE) return c.location;
        return constants.located(c.pool, c.b, c.site);
    }

    /// Whether the call that ends the block being lowered makes its result in its destination.
    pub fn makesInPlace(c: *const Context) bool {
        const results = c.handover.results;
        return results.capacity() != 0 and results.isSet(@backingInt(c.block));
    }

    /// Whether a call may give away the place of its operand with this number.
    pub fn givesAway(c: *const Context, operand_number: usize) bool {
        const arguments = c.handover.arguments;
        return arguments.capacity() != 0 and arguments.isSet(operand_number);
    }

    fn failure(c: *Context) !ssa.BlockId {
        if (c.trap_block == null) c.trap_block = try c.b.createBlock();
        return c.trap_block.?;
    }

    /// The way that is not taken, for what a proof says. What the source only claims is no
    /// proof: `unreachable_unchecked` stops there, and `assert_unchecked` does nothing. See `ssa.proved_away`.
    pub fn never(c: *Context) !ssa.BlockId {
        if (c.watched) return c.failure();
        if (c.never_block == null) c.never_block = try c.b.createBlock();
        return c.never_block.?;
    }

    /// The block that reports a panic which must not go on.
    pub fn end(c: *Context, why: unwind.End) !ssa.BlockId {
        if (c.ends.get(why) == null) c.ends.set(why, try c.b.createBlock());
        return c.ends.get(why).?;
    }

    /// The first of `count` variables that nothing else has, for an operation with blocks of its own.
    pub fn newVars(c: *Context, count: u32) !ssa.VarId {
        const first = c.next_var;
        c.next_var = math.add(u32, first, count) catch return error.TooManyLocals;
        return first;
    }

    pub fn blockId(c: *Context, id: graph.Block) !ssa.BlockId {
        if (@backingInt(id) >= c.body.blocks.len) return error.InvalidTarget;
        return @backingInt(id) + c.block_base;
    }

    pub fn write(c: *Context, id: u32, value: V) !void {
        if (c.homes) |homes| if (homes[id].base != ssa.NONE) return homes[id].store(c.b, value);
        if (c.direct) |d| d[id] = value else try c.b.writeVar(id, c.b.current_block, value);
    }

    pub fn read(c: *Context, id: u32) !V {
        if (c.homes) |homes| if (homes[id].base != ssa.NONE) return homes[id].load(c.b);
        if (c.direct) |d| {
            if (d[id] == ssa.NONE) return error.UndefinedLocal;
            return d[id];
        }
        return c.b.readVar(id, c.b.current_block);
    }

    pub fn slot(c: *Context, p: graph.Place) !places.Slot {
        return places.Slot.of(c, p);
    }

    pub fn integer(c: *Context, op: graph.Operand) !Integer {
        return Integer.of(c.ts, try c.operandType(op));
    }

    pub fn operandType(c: *Context, op: graph.Operand) !ty.Ty {
        return switch (op) {
            .copy, .move => |p| (try c.slot(p)).t,
            .constant => |k| k.ty,
        };
    }

    pub fn operand(c: *Context, op: graph.Operand) !V {
        return switch (op) {
            .copy, .move => |p| blk: {
                const s = try c.slot(p);
                if (slices.fat(c.ts, c.records, s.t)) return error.GapScalarSlice;
                if (floats.kind(s.t) == null and !places.pointer(c.ts, s.t)) _ = try Integer.of(c.ts, s.t);
                break :blk s.get(c);
            },
            .constant => |k| try constants.operand(c, k),
        };
    }

    /// The low word of a shift amount for a value of type `t`.
    pub fn shiftBy(c: *Context, t: Integer, op: graph.Operand) !V {
        const by = try Integer.any(c.ts, try c.operandType(op));
        if (by.bits > 64) {
            const n = try c.pair(op);
            if (math.isPowerOfTwo(t.bits)) return n.lo;
            // An amount is unsigned at the width of its own type.
            const hi = if (by.bits == 128)
                n.hi
            else
                try c.b.bitAnd(n.hi, try c.b.constU64((@as(u64, 1) << @intCast(by.bits - 64)) - 1));
            const carry = try c.b.constU64(@intCast((@as(u128, 1) << 64) % t.bits));
            return c.b.add(try c.b.mul(try t.amount(c.b, hi), carry), try t.amount(c.b, n.lo));
        }
        const n = try c.operand(op);
        return if (by.signed and !by.full())
            c.b.bitAnd(n, try c.b.constU64((@as(u64, 1) << @intCast(by.bits)) - 1))
        else
            n;
    }

    pub fn pair(c: *Context, op: graph.Operand) !Pair {
        if (!wide(c.ts, try c.operandType(op))) return error.ExpectedWide;
        switch (op) {
            .copy, .move => |p| {
                const src = try c.slot(p);
                return src.readPair(c);
            },
            .constant => |k| {
                const n = try constants.bits(c.ts, c.pool, k);
                return .{ .lo = try c.b.constU64(@truncate(n)), .hi = try c.b.constU64(@truncate(n >> 64)) };
            },
        }
    }

    fn assign(c: *Context, p: graph.Place, r: graph.Rvalue) !void {
        const dest = try c.slot(p);
        const b = c.b;
        if (r == .cast and r.cast.kind == .transmute) return values.transmute(c, dest, r.cast.value);
        if (records_api.nominal(c.ts, dest.t)) return records_api.assign(c, dest, r);
        if (c.ts.tag(dest.t) == .array) return arrays.assign(c, dest, r);
        if (dest.t != ty.Ty.unit and c.ts.tag(dest.t) == .tuple and r == .use) {
            if (!try interchangeable(c.ts, try c.operandType(r.use), dest.t)) return error.InvalidAssignment;
            return values.put(c, dest, try values.read(c, r.use));
        }
        if (dest.t != ty.Ty.unit and c.ts.tag(dest.t) == .tuple and r == .aggregate) {
            if (r.aggregate.kind != .tuple) return error.InvalidPair;
            if (!values.registerTuple(c.ts, c.records, dest.t)) {
                const rec = try records_api.lookup(c.records, dest.t);
                return values.aggregate(
                    c,
                    dest,
                    try range(graph.Operand, c.body.operands, r.aggregate.fields),
                    rec.fields,
                    rec.info.offsets,
                );
            }
            const elements = c.ts.items(c.ts.get(dest.t).tuple.elems);
            if (r.aggregate.fields.len != 2) return error.InvalidPair;
            const operands = try range(graph.Operand, c.body.operands, r.aggregate.fields);
            for (elements, operands) |field, op| {
                if (!try interchangeable(c.ts, field.term(), try c.operandType(op))) return error.InvalidField;
                _ = try places.width(c.ts, field.term(), c.records);
            }
            // Either source can alias either destination.
            const first = try floats.bits(b, try c.operand(operands[0]), .u64);
            const second = try floats.bits(b, try c.operand(operands[1]), .u64);
            return values.put(c, dest, .{ .pair = .{ .lo = first, .hi = second } });
        }
        if (r == .checked) {
            if (p.path.len != 0) return error.GapNestedPair;
            const fields = if (c.ts.tag(dest.t) == .tuple)
                c.ts.items(c.ts.get(dest.t).tuple.elems)
            else
                return error.InvalidCheckedType;
            if (fields.len != 2 or fields[1].term() != ty.Ty.bool) return error.InvalidCheckedType;
            const x = r.checked;
            const lhs = try c.operandType(x.lhs);
            if (fields[0].term() != lhs) return error.InvalidCheckedType;
            if (wide(c.ts, lhs)) return limbs.checked(c, dest, x, try .any(c.ts, lhs));
            const t = try c.integer(x.lhs);
            const a = try c.operand(x.lhs);
            const y = if (x.op == .shl or x.op == .shr) try c.shiftBy(t, x.rhs) else try c.operand(x.rhs);
            const v = try binary(b, t, x.op, a, y);
            const overflow = try checkedOverflow(b, t, x.op, a, y, v);
            try c.write(dest.id, v);
            return c.write(dest.id + 1, overflow);
        }
        if (c.ts.tag(dest.t) == .fn_def) {
            if (r != .use or try c.operandType(r.use) != dest.t) return error.InvalidFunctionItem;
            return calls.checkItem(r.use);
        }
        if (values.empty(dest.t)) {
            switch (r) {
                .aggregate => |ag| if (ag.kind == .tuple and ag.fields.len == 0) return,
                .use => |v| return if (!try interchangeable(c.ts, try c.operandType(v), dest.t))
                    error.InvalidAssignment,
                else => {},
            }
            return error.GapUnitValue;
        }
        if (try soft.assign(c, dest, r)) return;
        if (wide(c.ts, dest.t)) {
            return dest.writePair(c, try limbs.value(c, r, dest.t));
        }
        if (slices.fat(c.ts, c.records, dest.t)) return slices.assign(c, dest, r);
        if (places.pointer(c.ts, dest.t)) return places.assign(c, dest, r);
        if (try floats.value(c, dest.t, r)) |v| return dest.put(c, v);
        const t = try Integer.of(c.ts, dest.t);
        const value = switch (r) {
            .use => |v| try c.operand(v),
            inline .binary, .unchecked => |x| blk: {
                const left = try c.operandType(x.lhs);
                if (places.pointer(c.ts, left)) break :blk try slices.compare(c, x.op, x.lhs, x.rhs);
                if (wide(c.ts, left)) {
                    break :blk try limbs.compare(
                        b,
                        x.op,
                        try c.pair(x.lhs),
                        try c.pair(x.rhs),
                        (try Integer.any(c.ts, left)).signed,
                    );
                }
                const rhs = if (x.op == .shl or x.op == .shr)
                    try c.shiftBy(try c.integer(x.lhs), x.rhs)
                else
                    try c.operand(x.rhs);
                break :blk try binary(b, try c.integer(x.lhs), x.op, try c.operand(x.lhs), rhs);
            },
            .checked => return error.InvalidCheckedType,
            .unary => |x| switch (x.op) {
                .neg => try t.narrow(b, try b.sub(try b.constU64(0), try c.operand(x.value))),
                .not => try b.bitXor(try c.operand(x.value), try b.constU64(t.mask())),
                .ptr_metadata => try slices.metadata(c, dest.t, x.value),
            },
            .cast => |x| blk: {
                if (x.kind == .expose_address) {
                    try places.thinWith(c.ts, try c.operandType(x.value), c.records);
                    break :blk try t.narrow(b, try floats.bits(b, try c.operand(x.value), .u64));
                }
                if (x.kind != .int_to_int) return error.GapCast;
                if (wide(c.ts, try c.operandType(x.value))) break :blk try t.narrow(b, (try c.pair(x.value)).lo);
                const from = try c.integer(x.value);
                break :blk try t.narrow(b, try from.extend(b, try c.operand(x.value)));
            },
            .repeat, .aggregate => return error.GapAggregate,
            .ref, .raw_ref => return error.GapAddress,
            .thread_local => return error.GapThreadLocal,
            .discriminant => |src| try t.narrow(b, (try enums.discriminant(c, src)).lo),
            inline .size_of, .align_of => |whole, kind| blk: {
                const item = c.ts.bare(whole);
                const l: layout.Extent = if (item == ty.Ty.unit) .{} else switch (c.ts.get(item)) {
                    .prim => |prim| layout.known(prim, c.ts.word()).extent(),
                    .arbitrary_int => (try layout.widths.scalar(c.ts, item)).extent(),
                    .fn_def => .{},
                    .fn_ptr => layout.known(.usize, c.ts.word()).extent(),
                    .ref, .ptr => blk_ptr: {
                        if (slices.fat(c.ts, c.records, item)) {
                            break :blk_ptr .{ .size = 2 * c.ts.word(), .alignment = c.ts.word() };
                        }
                        try places.thinWith(c.ts, item, c.records);
                        break :blk_ptr layout.known(.usize, c.ts.word()).extent();
                    },
                    .adt, .closure, .coroutine, .coroutine_closure, .tuple => (try records_api.lookup(
                        c.records,
                        item,
                    )).info.extent(),
                    .array => try arrays.shape(c.ts, c.records, item),
                    else => return error.GapLayoutQuery,
                };
                if (l.metadata != .none) return error.UnsizedLayoutQuery;
                break :blk try b.constU64(if (kind == .size_of) l.size else l.alignment);
            },
            .runtime_check => |kind| blk: {
                if (dest.t != ty.Ty.bool) return error.InvalidCheckType;
                break :blk try b.constU64(@intFromBool((c.checks orelse return error.GapRuntimeCheck).enabled(kind)));
            },
        };
        try dest.put(c, value);
    }
};

pub fn binary(b: *Builder, t: Integer, op: graph.BinaryOp, x: V, y: V) !V {
    const value = switch (op) {
        .add => try b.add(x, y),
        .sub => try b.sub(x, y),
        .mul => try b.mul(x, y),
        .div => if (t.signed) try b.sdiv(try t.extend(b, x), try t.extend(b, y)) else try b.udiv(x, y),
        .rem => blk: {
            if (!t.signed) return b.urem(x, y);
            const quotient = try b.sdiv(try t.extend(b, x), try t.extend(b, y));
            break :blk try b.sub(x, try b.mul(quotient, y));
        },
        .bit_xor => return b.bitXor(x, y),
        .bit_or => return b.bitOr(x, y),
        .bit_and => return b.bitAnd(x, y),
        .shl, .shr => blk: {
            const amount = try t.amount(b, y);
            if (op == .shl) break :blk try b.shl(x, amount);
            if (!t.signed) return b.lsr(x, amount);
            break :blk try b.asr(try t.extend(b, x), amount);
        },
        .eq => return b.cmp(.cmp_eq, x, y),
        .ne => return b.cmp(.cmp_ne, x, y),
        .lt, .le, .gt, .ge => {
            const swap = op == .gt or op == .ge;
            const strict = op == .lt or op == .gt;
            const cmp: ssa.Op = if (t.signed)
                (if (strict) .cmp_lt else .cmp_le)
            else
                (if (strict) .cmp_ult else .cmp_ule);
            return b.cmp(cmp, try t.extend(b, if (swap) y else x), try t.extend(b, if (swap) x else y));
        },
        .cmp => return error.GapThreeWayComparison,
        .offset => return error.GapPointerOffset,
    };
    return t.narrow(b, value);
}

fn checkedOverflow(b: *Builder, t: Integer, op: graph.BinaryOp, x: V, y: V, v: V) !V {
    switch (op) {
        .shl, .shr => return b.cmp(.cmp_ule, try b.constU64(t.bits), y),
        .mul => {
            if (t.bits <= 32) {
                const full = try b.mul(try t.extend(b, x), try t.extend(b, y));
                return b.cmp(.cmp_ne, full, try t.extend(b, v));
            }
            // At the top of its word, one factor makes the product leave the word exactly when it leaves the type.
            const top = if (t.bits == 64) x else try b.shl(x, try b.constU64(64 - t.bits));
            if (!t.signed) return b.cmp(.cmp_ne, try b.umulh(top, y), try b.constU64(0));
            const other = try t.extend(b, y);
            const low = if (t.bits == 64) v else try b.mul(top, other);
            return b.cmp(.cmp_ne, try b.smulh(top, other), try b.asr(low, try b.constU64(63)));
        },
        .add, .sub => {
            if (!t.signed) return if (op == .add) b.cmp(.cmp_ult, v, x) else b.cmp(.cmp_ult, x, y);
            // For addition both inputs must differ in sign from the
            // result. For subtraction the input signs must differ.
            const a = try b.bitXor(x, v);
            const d = try b.bitXor(y, if (op == .add) v else x);
            const sign = try b.constU64(@as(u64, 1) << @intCast(t.bits - 1));
            return b.cmp(.cmp_ule, sign, try b.bitAnd(a, d));
        },
        .div,
        .rem,
        .bit_xor,
        .bit_and,
        .bit_or,
        .eq,
        .lt,
        .le,
        .ne,
        .ge,
        .gt,
        .cmp,
        .offset,
        => return error.InvalidCheckedOperation,
    }
}

test "rust.code backedge argument phis and shared unreachable paths" {
    const native = @import("native_test.zig");
    const calling = @import("../../codegen/tests/calling.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var body = try native.parse(
        a,
        "2 u64 u64 u64 bool bool; 3 eq 1 2; 0 add 1 2; 1 copy 2; switch 3 2 0 0 1 1; 4 copy 3; ret; ret",
    );
    const blocks = try a.dupe(graph.BlockInfo, body.blocks);
    body.blocks = blocks;
    blocks[2].terminator = .unreachable_;
    const st = try a.dupe(graph.Statement, body.statements);
    body.statements = st;
    st[3] = .{ .assume = .{ .copy = .of(@fromBackingInt(3)) } };
    try native.runCases(ts, &body, false);
    blocks[0].terminator.switch_int.otherwise = null;
    try native.runCases(ts, &body, false);
    var check = try native.parse(a, "0 bool; 0 copy 0; ret");
    const statement = try a.dupe(graph.Statement, check.statements);
    check.statements = statement;
    const opts: calls.Checks = .{ .contracts = false, .ub = true, .overflow = true };
    var module: ssa.Module = .{};
    inline for (.{ .ub, .contracts, .overflow }) |kind| {
        statement[0].assign.value = .{ .runtime_check = kind };
        try testing.expectError(error.GapRuntimeCheck, lower(a, ts, &check));
        const id = try module.addFunction(a, try lowerWith(a, ts, &check, .{ .checks = opts }));
        var code = try calling.publish(a, &module);
        defer code.deinit();
        const run = try code.getFn(*const fn () callconv(.c) u64, id);
        const expected = try evaluator.program(a, ts, &check, &.{}, &.{}, 10, .{ .checks = opts });
        try testing.expectEqual(@as(u128, @intFromBool(kind != .contracts)), expected);
        try testing.expectEqual(expected, @as(u128, run()));
    }
}

test "rust.code a claim is tested only where undefined behavior is looked for" {
    const native = @import("native_test.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var body = try native.parse(a, "1 bool bool; 0 copy 1; 0 copy 1; ret");
    const st = try a.dupe(graph.Statement, body.statements);
    body.statements = st;
    st[0] = .{ .assume = .{ .copy = .of(@fromBackingInt(1)) } };
    for ([_]bool{ false, true }) |ub| {
        const f = try lowerWith(a, ts, &body, .{ .checks = .{ .contracts = false, .ub = ub, .overflow = false } });
        var branches: usize = 0;
        for (0..f.blocks.items.len) |block| {
            if (f.terminator(@intCast(block)).op == .branch) branches += 1;
        }
        try testing.expectEqual(@intFromBool(ub), branches);
    }
}

test "rust.code exclusive inputs reject ambiguous loans and hidden arguments" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var body = try @import("native_test.zig").parse(a, "2 u64 u64 u64; ret");
    const locals = try a.dupe(graph.LocalInfo, body.locals);
    body.locals = locals;
    locals[0].ty = ty.Ty.unit;
    const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 16, .w1 = 0, .w2 = 0, .w3 = 0 } });
    const elem = ty.Ty.prim(.u8);
    const array = try ts.make(.{ .array = .{ .elem = elem, .len = len } });
    const shared = try ts.make(.{ .ref = .{ .ty = array, .region = .re_erased, .mutability = .not } });
    const exclusive = try ts.make(.{ .ref = .{ .ty = array, .region = .re_erased, .mutability = .mut } });
    locals[1].ty = exclusive;
    locals[2].ty = shared;
    const lowered = try lower(a, ts, &body);
    try t.expectEqual(1, lowered.param_noalias_mask);
    const first = lowered.borrow(1).?;
    const second = lowered.borrow(2).?;
    try t.expect(first.exclusive and !first.frozen);
    try t.expect(second.frozen and !second.exclusive);
    try t.expectEqual(1, second.alignment);
    try t.expectEqual(0, (try lowerWith(a, ts, &body, .{ .location = true })).param_noalias_mask);
    try t.expectEqual(0, (try lowerWith(a, ts, &body, .{ .export_c = .sysv, .target = .sysv })).param_noalias_mask);
    locals[0].ty = array;
    const indirect = try calls.definition(ts, &body, .{});
    try t.expect(indirect.hidden());
    try t.expectEqual(0, exclusiveInputs(ts, &body, &indirect));
    locals[0].ty = ty.Ty.unit;
    const raw = try ts.make(.{ .ptr = .{ .ty = array, .mutability = .not } });
    const slice = try ts.make(.{ .slice = .{ .elem = elem } });
    locals[2].ty = try ts.make(.{ .ref = .{ .ty = slice, .region = .re_erased, .mutability = .not } });
    try t.expectEqual(1, (try lower(a, ts, &body)).param_noalias_mask);
    const nested = try ts.make(.{ .array = .{ .elem = raw, .len = len } });
    for ([_]ty.Ty{
        raw,
        try ts.make(.{ .ref = .{
            .ty = try ts.make(.{ .slice = .{ .elem = raw } }),
            .region = .re_erased,
            .mutability = .not,
        } }),
        try ts.make(.{ .ref = .{ .ty = nested, .region = .re_erased, .mutability = .not } }),
    }) |other| {
        locals[2].ty = other;
        try t.expectEqual(0, (try lower(a, ts, &body)).param_noalias_mask);
    }
    locals[2].ty = shared;
    locals[1].ty = shared;
    try t.expectEqual(0, (try lower(a, ts, &body)).param_noalias_mask);
    // Reborrow the first array before the loan activates.
    var loan = try @import("native_test.zig").parse(a, "2 u64 u64 u64 u64; 3 copy 1; ret");
    const args = try a.dupe(graph.LocalInfo, loan.locals);
    loan.locals = args;
    args[0].ty = ty.Ty.unit;
    args[1].ty = exclusive;
    args[2].ty = shared;
    args[3].ty = exclusive;
    loan.projections = &.{.deref};
    const stmts = try a.dupe(graph.Statement, loan.statements);
    loan.statements = stmts;
    stmts[0].assign.value = .{ .ref = .{
        .kind = .two_phase,
        .region = .erased,
        .place = .{ .local = @fromBackingInt(1), .path = .{ .len = 1 } },
    } };
    try t.expectEqual(0, (try lower(a, ts, &loan)).param_noalias_mask);
}

test "rust.code exclusive slice facts mark data words in mixed Rust signatures" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var body = try @import("native_test.zig").parse(a, "6 u64 u64 u128 u64 u64 u64 u64; 0 copy 1; ret");
    const locals = try a.dupe(graph.LocalInfo, body.locals);
    body.locals = locals;
    const input = try ts.make(.{ .slice = .{ .elem = .prim(.f32) } });
    const output = try ts.make(.{ .slice = .{ .elem = .prim(.i16) } });
    locals[3].ty = try ts.make(.{ .ref = .{ .ty = input, .region = .re_erased, .mutability = .not } });
    locals[4].ty = ty.Ty.unit;
    locals[5].ty = try ts.make(.{ .ref = .{ .ty = output, .region = .re_erased, .mutability = .mut } });
    locals[6].ty = try ts.make(.{ .ref = .{ .ty = .prim(.i64), .region = .re_erased, .mutability = .mut } });
    const f = try lower(a, ts, &body);
    // u64, u128 x 2, input, length, output, length, scalar reference.
    try t.expectEqual(8, f.param_count);
    try t.expectEqual(0b1010_0000, f.param_noalias_mask);

    locals[3].ty = try ts.make(.{ .ptr = .{ .ty = input, .mutability = .not } });
    try t.expectEqual(0, (try lower(a, ts, &body)).param_noalias_mask);
}
