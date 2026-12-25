//! The statements of a body that only compute on numbers, decoded once for all its frames.
//! A number that nobody takes the address of is a register of the frame and has no place in memory: a table that
//! a constant builds in a loop is millions of such steps, and as many calls that take and return numbers.
//! A local of type `()` is nothing at all. Every other statement stays with `eval.zig`.
const std = @import("std");
const graph = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const traces = @import("traces.zig");
const constants = @import("constants.zig");
const Int = @import("scalar_eval.zig").Int;
const A = std.mem.Allocator;
const enums = std.enums;

pub const Register = struct {
    bits: u128 = 0,
    /// `pointer`: part of an address, which is no number. rustc refuses to copy either of the two without bits; here
    /// the copies that only our own bodies have look the same, so the first use is what fails.
    state: enum(u8) { dead, uninitialized, pointer, number } = .dead,
    /// What a checked operation says beside its result.
    overflow: enum(u8) { no, yes, absent } = .absent,

    pub inline fn start(r: *Register) void {
        r.state = .uninitialized;
        r.overflow = .absent;
    }

    /// What copying a number whose read gave `found` leaves here.
    pub fn put(r: *Register, found: anyerror!u128) !void {
        if (r.state == .dead) return error.DeadLocal;
        if (found) |bits| {
            r.bits = bits;
            r.state = .number;
        } else |err| r.state = switch (err) {
            error.Uninitialized => .uninitialized,
            error.PointerAsInteger => .pointer,
            else => return err,
        };
    }

    fn fault(r: *const Register) error{ DeadLocal, Uninitialized, PointerAsInteger } {
        return switch (r.state) {
            .dead => error.DeadLocal,
            .pointer => error.PointerAsInteger,
            .uninitialized, .number => error.Uninitialized,
        };
    }
};

/// A read of a register.
pub const Held = struct {
    register: u32,
    part: enum { bits, overflow, nothing },
    /// What becomes of the register.
    after: enum { kept, moved, dead },

    pub inline fn take(h: Held, registers: []Register) error{ DeadLocal, Uninitialized, PointerAsInteger }!u128 {
        if (h.part == .nothing) return 0;
        const r = &registers[h.register];
        defer switch (h.after) {
            .kept => {},
            .moved => if (h.part == .overflow) {
                r.overflow = .absent;
            } else if (r.state == .number) {
                r.state = .uninitialized;
            },
            .dead => r.state = .dead,
        };
        if (h.part == .bits) return if (r.state == .number) r.bits else r.fault();
        if (r.state == .dead or r.overflow == .absent) return r.fault();
        return @backingInt(r.overflow);
    }
};
pub const Arg = union(enum) {
    held: Held,
    number: u128,
    operand: graph.Operand,
};
const Compute = struct {
    to: union(enum) { register: u32, place: graph.Place },
    t: ty.Ty,
    /// What `t` holds.
    holds: Int,
    checks: bool,
    does: union(enum) {
        use,
        not,
        neg,
        cast: Int,
        binary: struct { op: graph.BinaryOp, int: Int, kind: Kind },
    },
    a: Arg,
    b: Arg = .{ .number = 0 },
};
/// A `Compute` from registers of at most 64 bits to one. Most steps are, and each costs a few machine instructions.
pub const Quick = struct {
    to: u32,
    a: Source,
    b: Source = .{ .bits = 0 },
    /// The bits that the result has.
    mask: u64,
    /// How far up the sign of an operand is from its place in 64 bits, or 0 for one without a sign.
    up: u6 = 0,
    signed: bool = false,
    /// The life of the result starts here.
    fresh: bool = false,
    kind: Kind = .wraps,
    does: Does,

    const Does = enum {
        use,
        cast,
        not,
        neg,
        add,
        sub,
        mul,
        div,
        rem,
        bit_and,
        bit_or,
        bit_xor,
        shl,
        shr,
        eq,
        ne,
        lt,
        le,
        gt,
        ge,
    };
    pub const Source = union(enum) { held: Held, bits: u64 };

    fn of(c: Compute) ?Quick {
        if (c.to != .register or c.holds.bytes > 8) return null;
        const from = switch (c.does) {
            .use, .not, .neg => c.holds,
            .cast => |int| int,
            .binary => |b| b.int,
        };
        if (from.bytes > 8 or from.spare != 0 or c.holds.spare != 0) return null;
        var q: Quick = .{
            .to = c.to.register,
            .a = source(c.a) orelse return null,
            .mask = @intCast(c.holds.mask()),
            .does = .use,
        };
        if (from.signed) {
            q.signed = true;
            q.up = @intCast(64 - from.bytes * 8);
        }
        switch (c.does) {
            .use => {},
            .cast => q.does = .cast,
            .not => {
                q.does = .not;
                if (c.t == ty.Ty.bool) q.mask = 1;
            },
            .neg => q.does = .neg,
            .binary => |b| {
                q.b = source(c.b) orelse return null;
                q.kind = b.kind;
                q.does = switch (b.op) {
                    .add => .add,
                    .sub => .sub,
                    .mul => .mul,
                    // The one quotient that does not fit is an error.
                    .div => if (from.signed) return null else .div,
                    .rem => if (from.signed) return null else .rem,
                    .bit_and => .bit_and,
                    .bit_or => .bit_or,
                    .bit_xor => .bit_xor,
                    .shl => .shl,
                    .shr => .shr,
                    .eq => .eq,
                    .ne => .ne,
                    .lt => .lt,
                    .le => .le,
                    .gt => .gt,
                    .ge => .ge,
                    .offset, .cmp => return null,
                };
                // The amount of a shift may be wider than what it shifts, and is read without its sign.
                if ((q.does == .shl or q.does == .shr) and q.kind != .wraps) return null;
            },
        }
        return q;
    }

    fn source(arg: Arg) ?Source {
        return switch (arg) {
            .held => |h| .{ .held = h },
            .number => |bits| .{ .bits = std.math.cast(u64, bits) orelse return null },
            .operand => null,
        };
    }

    inline fn get(s: Source, registers: []Register) !u64 {
        return switch (s) {
            .held => |h| @truncate(try h.take(registers)),
            .bits => |bits| bits,
        };
    }

    inline fn wide(q: *const Quick, x: u64) i64 {
        return @as(i64, @bitCast(x << q.up)) >> q.up;
    }

    pub inline fn run(q: *const Quick, registers: []Register) !void {
        const x = get(q.a, registers) catch |err| {
            if (q.does != .use) return err;
            if (q.fresh) registers[q.to].start();
            return registers[q.to].put(err);
        };
        const y = try get(q.b, registers);
        var overflow = false;
        const word: u64 = switch (q.does) {
            .use => x,
            .cast => @bitCast(q.wide(x)),
            .not => ~x,
            .neg => 0 -% x,
            inline .add, .sub, .mul => |op| blk: {
                if (q.kind == .wraps) break :blk switch (op) {
                    .add => x +% y,
                    .sub => x -% y,
                    .mul => x *% y,
                    else => comptime unreachable,
                };
                if (q.signed) {
                    const r = with(op, q.wide(x), q.wide(y));
                    overflow = r[1] != 0 or q.wide(@bitCast(r[0])) != r[0];
                    break :blk @bitCast(r[0]);
                }
                const r = with(op, x, y);
                overflow = r[1] != 0 or r[0] & ~q.mask != 0;
                break :blk r[0];
            },
            .div => if (y == 0) return error.DivisionByZero else x / y,
            .rem => if (y == 0) return error.DivisionByZero else x % y,
            .bit_and => x & y,
            .bit_or => x | y,
            .bit_xor => x ^ y,
            .shl => x << @truncate(y & q.last()),
            .shr => if (q.signed) @bitCast(q.wide(x) >> @truncate(y & q.last())) else x >> @truncate(y & q.last()),
            .eq => @intFromBool(x == y),
            .ne => @intFromBool(x != y),
            .lt => @intFromBool(if (q.signed) q.wide(x) < q.wide(y) else x < y),
            .le => @intFromBool(if (q.signed) q.wide(x) <= q.wide(y) else x <= y),
            .gt => @intFromBool(if (q.signed) q.wide(x) > q.wide(y) else x > y),
            .ge => @intFromBool(if (q.signed) q.wide(x) >= q.wide(y) else x >= y),
        };
        if (overflow and q.kind == .unchecked) return error.UncheckedOverflow;
        const r = &registers[q.to];
        if (q.fresh) r.overflow = .absent else if (r.state == .dead) return error.DeadLocal;
        r.bits = word & q.mask;
        r.state = .number;
        if (q.kind == .checked) r.overflow = if (overflow) .yes else .no;
    }

    /// The largest amount of a shift, whose result is as wide as what it shifts.
    inline fn last(q: *const Quick) u64 {
        return @as(u64, @popCount(q.mask)) - 1;
    }

    inline fn with(comptime op: Does, x: anytype, y: @TypeOf(x)) struct { @TypeOf(x), u1 } {
        return switch (op) {
            .add => @addWithOverflow(x, y),
            .sub => @subWithOverflow(x, y),
            .mul => @mulWithOverflow(x, y),
            else => comptime unreachable,
        };
    }
};
const Kind = enum { wraps, unchecked, checked };

/// How a block ends that only asks a register.
pub const End = union(enum) {
    other,
    goto: graph.Block,
    pick: struct { of: Held, targets: []graph.Target, otherwise: ?graph.Block },
    check: struct { of: Held, expected: bool, target: graph.Block },
};
pub const Step = union(enum) {
    /// Which statement it is.
    other: u32,
    nothing,
    quick: Quick,
    live: u32,
    dead: u32,
    /// The end of a block that only one block follows.
    check: struct { of: Held, expected: bool },
    compute: Compute,
    /// Of a local that is no place, by a value that `compute` does not know.
    put: struct { to: Home, statement: u32 },
};
/// Where a local is.
pub const Home = union(enum) {
    nothing,
    register: u32,
    /// Which of the frame's places. One past the last for a local that the body does not have.
    memory: u32,
};
/// Whether calls hand the arguments and the result over. Otherwise whoever starts the evaluation has them in memory.
pub const Entry = enum { called, outermost };

pub const Numbers = struct {
    steps: []Step,
    /// By block.
    traces: []?traces.Trace,
    /// Those of all `End.pick`, whose values are words.
    targets: []graph.Target,
    /// The register of each local, or `nothing`, or `placed` and more: the number of its place.
    of: []u32,
    /// The registers.
    count: u32,
    places: u32,

    const none = std.math.maxInt(u32);
    const nothing = none - 1;
    const placed = 1 << 31;

    pub fn create(
        a: A,
        ts: ty.Types,
        pool: ?*const constants.Pool,
        body: *const graph.Body,
        entry: Entry,
    ) A.Error!Numbers {
        const steps = try a.alloc(Step, body.statements.len);
        defer a.free(steps);
        const of = try a.alloc(u32, body.locals.len);
        errdefer a.free(of);
        for (of, body.locals, 0..) |*r, local, i| {
            const own = i > body.args;
            r.* = if (!own and entry == .outermost)
                none
            else if (local.ty == ty.Ty.unit)
                nothing
            else if (number(ts, local.ty) != null or (own and pair(ts, local.ty) != null))
                0
            else
                none;
        }
        var d: Decoder = .{ .ts = ts, .pool = pool, .body = body, .of = of };
        for (body.statements, steps, 0..) |stmt, *step, i| {
            step.* = if (d.statement(stmt)) |c| .{ .compute = c } else .{ .other = @intCast(i) };
        }
        for (body.blocks) |block| d.terminator(block.terminator);
        const targets = try a.dupe(graph.Target, body.targets);
        errdefer a.free(targets);
        const ends = try a.alloc(End, body.blocks.len);
        defer a.free(ends);
        var self: Numbers = .{ .steps = &.{}, .traces = &.{}, .targets = targets, .of = of, .count = 0, .places = 0 };
        for (of) |*r| switch (r.*) {
            nothing => {},
            none => {
                r.* = placed + self.places;
                self.places += 1;
            },
            else => {
                r.* = self.count;
                self.count += 1;
            },
        };
        for (steps, body.statements, 0..) |*step, stmt, i| switch (step.*) {
            .other => switch (stmt) {
                inline .storage_live, .storage_dead => |l, tag| switch (self.home(l)) {
                    .nothing => step.* = .nothing,
                    .register => |r| step.* = if (tag == .storage_live) .{ .live = r } else .{ .dead = r },
                    .memory => {},
                },
                .assign => |s| if (s.place.path.len == 0) switch (self.home(s.place.local)) {
                    .nothing => step.* = if (s.value == .use or
                        (s.value == .aggregate and s.value.aggregate.fields.len == 0))
                        .nothing
                    else
                        .{ .put = .{ .to = .nothing, .statement = @intCast(i) } },
                    .register => |r| step.* = .{ .put = .{ .to = .{ .register = r }, .statement = @intCast(i) } },
                    .memory => {},
                },
                else => {},
            },
            .compute => |*c| {
                const p = stmt.assign.place;
                if (p.path.len == 0) {
                    if (self.register(p.local)) |r| {
                        c.to = .{ .register = r };
                    }
                }
                // Only a register holds a pair.
                if (c.does == .binary and c.does.binary.kind == .checked and c.to == .place) {
                    step.* = .{ .other = @intCast(i) };
                    continue;
                }
                inline for (.{ &c.a, &c.b }) |arg| {
                    if (arg.* == .operand) {
                        if (self.held(body, arg.operand)) |known| {
                            arg.* = .{ .held = known };
                        }
                    }
                }
                // From memory to memory go bytes, which may be no number.
                if (c.does == .use and c.to == .place and c.a == .operand) {
                    step.* = .{ .other = @intCast(i) };
                } else if (Quick.of(c.*)) |q| step.* = .{ .quick = q };
            },
            .quick, .live, .dead, .check, .nothing, .put => unreachable,
        };
        for (body.blocks, ends) |block, *end| end.* = switch (block.terminator) {
            .switch_int => |s| pick: {
                const int = number(d.ts, s.ty) orelse break :pick .other;
                const r = s.targets;
                if (s.names != .values or r.start > targets.len or r.len > targets.len - r.start) break :pick .other;
                const all = targets[r.start..][0..r.len];
                const known = self.held(body, s.value) orelse break :pick .other;
                // Each switch has targets of its own, and a word of a word is itself.
                for (all) |*x| x.value = int.word(x.value);
                break :pick .{ .pick = .{ .of = known, .targets = all, .otherwise = s.otherwise } };
            },
            .assert => |x| if (self.held(body, x.cond)) |known|
                .{ .check = .{ .of = known, .expected = x.expected, .target = x.target } }
            else
                .other,
            .goto => |target| .{ .goto = target },
            else => .other,
        };
        for (ends) |*end| switch (end.*) {
            .other => {},
            .goto => |*target| target.* = past(body, ends, target.*),
            .pick => |*x| {
                for (x.targets) |*target| target.block = past(body, ends, target.block);
                if (x.otherwise) |*b| b.* = past(body, ends, b.*);
            },
            .check => |*x| x.target = past(body, ends, x.target),
        };
        const built = try traces.build(a, &self, body, steps, ends);
        self.steps = built.steps;
        self.traces = built.traces;
        return self;
    }

    /// Where a jump to `b` ends up, past the blocks that only jump on. Each cycle that is left still has a jump that
    /// does not go forward, and so uses fuel.
    fn past(body: *const graph.Body, ends: []End, b: graph.Block) graph.Block {
        const on = struct {
            fn on(to: *const graph.Body, all: []const End, i: usize) bool {
                return i < all.len and all[i] == .goto and to.blocks[i].statements.len == 0;
            }
        }.on;
        var at = b;
        for (0..ends.len) |_| {
            const i = @backingInt(at);
            if (!on(body, ends, i) or ends[i].goto == at) return at;
            const next = ends[i].goto;
            // The next jump here takes half the way.
            if (on(body, ends, @backingInt(next))) ends[i].goto = ends[@backingInt(next)].goto;
            at = next;
        }
        return at;
    }

    pub fn destroy(self: Numbers, a: A) void {
        a.free(self.traces);
        a.free(self.targets);
        a.free(self.of);
        a.free(self.steps);
    }

    pub fn home(self: *const Numbers, l: graph.Local) Home {
        const i = @backingInt(l);
        if (i >= self.of.len) return .{ .memory = self.places };
        const r = self.of[i];
        return if (r < placed) .{ .register = r } else if (r == nothing) .nothing else .{ .memory = r - placed };
    }

    pub fn register(self: *const Numbers, l: graph.Local) ?u32 {
        const h = self.home(l);
        return if (h == .register) h.register else null;
    }

    /// The register that an operand reads.
    pub fn held(self: *const Numbers, body: *const graph.Body, op: graph.Operand) ?Held {
        const p = switch (op) {
            .copy, .move => |p| p,
            .constant => return null,
        };
        const r = switch (self.home(p.local)) {
            .memory => return null,
            .nothing => return .{ .register = 0, .part = .nothing, .after = .kept },
            .register => |r| r,
        };
        const whole = p.path.len == 0 or body.projections[p.path.start].field.index == 0;
        return .{ .register = r, .part = if (whole) .bits else .overflow, .after = if (op == .move) .moved else .kept };
    }
};

pub fn number(ts: ty.Types, t: ty.Ty) ?Int {
    return if (ty.primOf(t)) |p| Int.integer(ts, p) else null;
}

fn pair(ts: ty.Types, t: ty.Ty) ?ty.Ty {
    if (ts.tag(t) != .tuple) return null;
    const fields = ts.items(ts.get(t).tuple.elems);
    if (fields.len != 2 or fields[1].term() != ty.Ty.bool or number(ts, fields[0].term()) == null) return null;
    return fields[0].term();
}

const Decoder = struct {
    ts: ty.Types,
    pool: ?*const constants.Pool,
    body: *const graph.Body,
    of: []u32,

    /// Something else than a step decoded here writes the place.
    fn into(d: *Decoder, p: graph.Place) void {
        const i = @backingInt(p.local);
        // `Frame.put` takes a whole number, and only a step decoded here makes a pair.
        if (p.path.len != 0 or (i < d.of.len and d.of[i] == 0 and number(d.ts, d.body.locals[i].ty) == null)) {
            d.touch(p);
        }
    }

    /// Something needs the local to have an address.
    fn touch(d: *Decoder, p: graph.Place) void {
        const i = @backingInt(p.local);
        if (i < d.of.len) d.of[i] = Numbers.none;
    }

    fn touchOperand(d: *Decoder, op: graph.Operand) void {
        switch (op) {
            .copy, .move => |p| d.touch(p),
            .constant => {},
        }
    }

    fn readAll(d: *Decoder, r: graph.Range) void {
        if (r.start > d.body.operands.len or r.len > d.body.operands.len - r.start) return;
        for (d.body.operands[r.start..][0..r.len]) |op| d.read(op);
    }

    /// An operand that is read as one number, by `Frame.operand`, `Frame.assign`, `Frame.slotOperand` or here.
    fn read(d: *Decoder, op: graph.Operand) void {
        const p = switch (op) {
            .copy, .move => |p| p,
            .constant => return,
        };
        const i = @backingInt(p.local);
        if (i >= d.of.len or d.of[i] == Numbers.none) return;
        if (d.of[i] == Numbers.nothing) {
            if (p.path.len != 0) d.of[i] = Numbers.none;
            return;
        }
        const t = d.body.locals[i].ty;
        if (p.path.len == 0 and number(d.ts, t) != null) return;
        if (p.path.len == 1 and p.path.start < d.body.projections.len) switch (d.body.projections[p.path.start]) {
            .field => |f| if (pair(d.ts, t)) |first| {
                if (f.index == 0 and f.ty == first) return;
                if (f.index == 1 and f.ty == ty.Ty.bool) return;
            },
            else => {},
        };
        d.of[i] = Numbers.none;
    }

    fn typeOf(d: *Decoder, op: graph.Operand) ?ty.Ty {
        switch (op) {
            .copy, .move => |p| if (@backingInt(p.local) >= d.body.locals.len or
                p.path.start > d.body.projections.len or
                p.path.len > d.body.projections.len - p.path.start) return null,
            .constant => |c| return c.ty,
        }
        // The frame says what is wrong with the place when it gets there.
        return graph.operandType(d.ts, d.body.locals, d.body.projections, op) catch null;
    }

    fn arg(d: *Decoder, op: graph.Operand) Arg {
        // A constant without a value yet fails where it is used.
        if (op == .constant) {
            if (constants.bits(d.ts, d.pool, op.constant)) |bits| {
                const int = number(d.ts, op.constant.ty).?;
                const word = int.word(bits);
                if (valid(op.constant.ty, word)) return .{ .number = word };
            } else |_| {}
        }
        return .{ .operand = op };
    }

    fn compute(d: *Decoder, to: graph.Place, value: graph.Rvalue) ?Compute {
        const t = d.typeOf(.{ .copy = to }) orelse return null;
        var out: Compute = .{
            .to = .{ .place = to },
            .t = t,
            .holds = undefined,
            .checks = false,
            .does = .use,
            .a = undefined,
        };
        switch (value) {
            .use => |op| {
                if (number(d.ts, t) == null or d.typeOf(op) != t) return null;
                out.a = d.arg(op);
            },
            .cast => |c| {
                if (c.kind != .int_to_int or number(d.ts, t) == null or c.ty != t) return null;
                out.does = .{ .cast = number(d.ts, d.typeOf(c.value) orelse return null) orelse return null };
                out.a = d.arg(c.value);
            },
            .unary => |u| {
                if (number(d.ts, t) == null or d.typeOf(u.value) != t) return null;
                out.does = switch (u.op) {
                    .not => .not,
                    .neg => .neg,
                    .ptr_metadata => return null,
                };
                out.a = d.arg(u.value);
            },
            inline .binary, .unchecked, .checked => |b, kind| {
                if (b.op == .offset or b.op == .cmp) return null;
                const left = d.typeOf(b.lhs) orelse return null;
                const int = number(d.ts, left) orelse return null;
                if (number(d.ts, d.typeOf(b.rhs) orelse return null) == null) return null;
                if (kind == .checked) {
                    if (to.path.len != 0 or pair(d.ts, t) != left) return null;
                    out.t = left;
                } else if (number(d.ts, t) == null) return null;
                out.does = .{ .binary = .{ .op = b.op, .int = int, .kind = switch (kind) {
                    .binary => .wraps,
                    .unchecked => .unchecked,
                    .checked => .checked,
                    else => comptime unreachable,
                } } };
                out.a = d.arg(b.lhs);
                out.b = d.arg(b.rhs);
            },
            .repeat,
            .ref,
            .raw_ref,
            .thread_local,
            .discriminant,
            .aggregate,
            .size_of,
            .align_of,
            .runtime_check,
            => return null,
        }
        out.holds = number(d.ts, out.t).?;
        out.checks = out.t == ty.Ty.bool or out.t == ty.Ty.prim(.char);
        return out;
    }

    fn statement(d: *Decoder, stmt: graph.Statement) ?Compute {
        switch (stmt) {
            .assign => |s| {
                if (d.compute(s.place, s.value)) |c| {
                    if (s.place.path.len != 0) d.touch(s.place);
                    switch (s.value) {
                        .use => |op| d.read(op),
                        .cast => |x| d.read(x.value),
                        .unary => |x| d.read(x.value),
                        inline .binary, .unchecked, .checked => |x| {
                            d.read(x.lhs);
                            d.read(x.rhs);
                        },
                        else => unreachable,
                    }
                    return c;
                }
                d.into(s.place);
                switch (s.value) {
                    .use => |op| d.read(op),
                    .repeat => |x| d.read(x.value),
                    .ref => |x| d.touch(x.place),
                    .raw_ref => |x| d.touch(x.place),
                    .cast => |x| d.read(x.value),
                    inline .binary, .unchecked, .checked => |x| {
                        d.read(x.lhs);
                        d.read(x.rhs);
                    },
                    .unary => |x| d.read(x.value),
                    .discriminant => |p| d.touch(p),
                    .aggregate => |x| d.readAll(x.fields),
                    .thread_local, .size_of, .align_of, .runtime_check => {},
                }
            },
            .assume => |op| d.read(op),
            .set_discriminant => |x| d.touch(x.place),
            .copy_nonoverlapping => |x| {
                d.read(x.from);
                d.read(x.to);
                d.read(x.count);
            },
            .fake_read => |x| d.touch(x.place),
            .ascribe => |x| d.touch(x.place),
            .mention => |p| d.touch(p),
            .storage_live, .storage_dead => {},
        }
        return null;
    }

    fn terminator(d: *Decoder, end: graph.Terminator) void {
        switch (end) {
            .switch_int => |s| switch (s.names) {
                .values => d.read(s.value),
                .variants => d.touchOperand(s.value),
            },
            // Nobody evaluates the message.
            .assert => |x| d.read(x.cond),
            .drop => |x| d.touch(x.place),
            .call => |x| {
                d.touchOperand(x.callee);
                d.readAll(x.args);
                d.into(x.dest);
            },
            .tail_call => |x| {
                d.touchOperand(x.callee);
                d.readAll(x.args);
            },
            .yield => |x| {
                d.touchOperand(x.value);
                d.touch(x.resume_arg);
            },
            .goto,
            .return_,
            .unwind_resume,
            .unwind_terminate,
            .unreachable_,
            .canceled,
            .false_edge,
            .false_unwind,
            => {},
        }
    }
};

pub fn valid(t: ty.Ty, value: u128) bool {
    if (t == ty.Ty.bool) return value <= 1;
    return t != ty.Ty.prim(.char) or (value <= 0x10ffff and (value < 0xd800 or value > 0xdfff));
}

inline fn load(frame: anytype, arg: Arg) !u128 {
    return switch (arg) {
        .number => |bits| bits,
        .held => |h| h.take(frame.registers),
        .operand => |op| (try frame.operand(op)).bits,
    };
}

pub fn run(frame: anytype, c: *const Compute) !void {
    const slot = if (c.to == .place) try frame.place(c.to.place) else null;
    const x = load(frame, c.a) catch |err|
        return if (c.does == .use and
            c.to == .register and
            (c.a != .operand or frame.ours(if (c.a.operand == .copy) c.a.operand.copy else c.a.operand.move)))
            frame.registers[c.to.register].put(err)
        else
            err;
    var overflow = false;
    const bits = switch (c.does) {
        .use => x,
        .not => if (c.t == ty.Ty.bool) x ^ 1 else ~x,
        .neg => 0 -% x,
        .cast => |from| from.extend(x),
        .binary => |b| blk: {
            const y = try load(frame, c.b);
            const result = try b.int.binary(b.op, x, y);
            if (b.kind == .unchecked and result.overflow) return error.UncheckedOverflow;
            overflow = result.overflow;
            break :blk result.bits;
        },
    };
    if (slot) |s| return frame.write(s, bits);
    const r = &frame.registers[c.to.register];
    if (r.state == .dead) return error.DeadLocal;
    const word = c.holds.word(bits);
    if (c.checks and !valid(c.t, word)) return if (c.t == ty.Ty.bool) error.InvalidBool else error.InvalidChar;
    r.bits = word;
    r.state = .number;
    if (c.does == .binary and c.does.binary.kind == .checked) r.overflow = if (overflow) .yes else .no;
}

test "rust.code.eval a quick step computes what the full one does" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    var known: usize = 0;
    for (enums.values(ty.Prim)) |p| {
        const int = Int.integer(ts, p) orelse continue;
        if (int.bytes > 8 or p == .bool or p == .char) continue;
        const top = @as(u128, 1) << @intCast(int.bytes * 8 - 1);
        const values = [_]u128{ 0, 1, 2, 7, top - 1, top, top + 1, int.mask() - 1, int.mask() };
        for (enums.values(graph.BinaryOp)) |op| {
            for (enums.values(Kind)) |kind| {
                const compares = switch (op) {
                    .eq, .ne, .lt, .le, .gt, .ge => true,
                    else => false,
                };
                const to: ty.Ty = if (compares) .bool else .prim(p);
                for (values) |x| {
                    for (values) |y| {
                        const q = Quick.of(.{
                            .to = .{ .register = 0 },
                            .t = to,
                            .holds = number(ts, to).?,
                            .checks = false,
                            .does = .{ .binary = .{ .op = op, .int = int, .kind = kind } },
                            .a = .{ .number = x },
                            .b = .{ .number = y },
                        }) orelse continue;
                        known += 1;
                        var r = [_]Register{.{ .state = .uninitialized }};
                        const got = q.run(&r);
                        const full = int.binary(op, x, y) catch |err| {
                            try t.expectError(err, got);
                            continue;
                        };
                        if (kind == .unchecked and full.overflow) {
                            try t.expectError(error.UncheckedOverflow, got);
                            continue;
                        }
                        try got;
                        try t.expectEqual(number(ts, to).?.word(full.bits), r[0].bits);
                        if (kind == .checked) try t.expectEqual(full.overflow, r[0].overflow == .yes);
                    }
                }
            }
        }
        for (enums.values(ty.Prim)) |to| {
            const holds = Int.integer(ts, to) orelse continue;
            if (to == .bool or to == .char) continue;
            for (values) |x| {
                const q = Quick.of(.{
                    .to = .{ .register = 0 },
                    .t = .prim(to),
                    .holds = holds,
                    .checks = false,
                    .does = .{ .cast = int },
                    .a = .{ .number = x },
                }) orelse continue;
                var r = [_]Register{.{ .state = .uninitialized }};
                try q.run(&r);
                try t.expectEqual(holds.word(int.extend(x)), r[0].bits);
            }
        }
    }
    try t.expect(known > 20_000);
}

test "rust.code.eval a register behaves as its place in memory" {
    const t = std.testing;
    const g = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(g);
    try g.init(t.allocator);
    defer g.deinit();
    const ts: ty.Types = .{ .global = g };
    const two = try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, .i32), .of(.ty, .bool) }) } });
    const origin: @import("../body/hir.zig").Origin = .{
        .place = .{ .buffer = @fromBackingInt(0), .node = .none },
        .token = @fromBackingInt(0),
    };
    const types = [_]ty.Ty{
        .i32,
        .i32,
        .i32,
        .i32,
        two,
        .bool,
        try ts.make(.{ .ptr = .{ .ty = .i32, .mutability = .mut } }),
        try ts.make(.{ .ptr = .{ .ty = two, .mutability = .mut } }),
        try ts.make(.{ .ptr = .{ .ty = .bool, .mutability = .mut } }),
    };
    var locals: [types.len]graph.LocalInfo = undefined;
    for (&locals, types) |*l, x| l.* = .{ .ty = x, .mutable = true, .origin = origin };
    const place = struct {
        fn at(i: u32) graph.Place {
            return .of(@fromBackingInt(i));
        }

        fn part(i: u32) graph.Place {
            return .{ .local = @fromBackingInt(4), .path = .{ .start = i, .len = 1 } };
        }

        fn set(to: graph.Place, value: graph.Rvalue) graph.Statement {
            return .{ .assign = .{ .place = to, .value = value } };
        }

        fn copy(to: graph.Place, from: graph.Place) graph.Statement {
            return set(to, .{ .use = .{ .copy = from } });
        }

        fn move(to: graph.Place, from: graph.Place) graph.Statement {
            return set(to, .{ .use = .{ .move = from } });
        }
    };
    const ret = place.at(0);
    const a: graph.Operand = .{ .copy = place.at(1) };
    const b: graph.Operand = .{ .copy = place.at(2) };
    const x = place.at(3);
    const p = place.at(4);
    const y = place.at(5);
    const start: graph.Statement = .{ .storage_live = x.local };
    const end: graph.Statement = .{ .storage_dead = x.local };
    const init = place.copy(x, a.copy);
    const Case = struct { []const graph.Statement, anyerror!u128 };
    for ([_]Case{
        .{ &.{ start, init, place.copy(ret, x) }, 0x7fffffff },
        .{ &.{ start, place.copy(ret, x) }, error.Uninitialized },
        .{ &.{ start, init, place.move(ret, x), place.copy(ret, x) }, error.Uninitialized },
        .{ &.{ start, init, end, place.copy(ret, x) }, error.DeadLocal },
        .{ &.{ init, start }, error.DeadLocal },
        .{ &.{ start, init, end, start, place.copy(ret, x) }, error.Uninitialized },
        .{
            &.{ start, place.set(x, .{ .binary = .{ .op = .add, .lhs = a, .rhs = b } }), place.copy(ret, x) },
            0x80000001,
        },
        .{ &.{ start, place.set(x, .{ .unchecked = .{ .op = .add, .lhs = a, .rhs = b } }) }, error.UncheckedOverflow },
        .{ &.{ start, place.set(x, .{ .unary = .{ .op = .neg, .value = b } }), place.copy(ret, x) }, 0xfffffffe },
        .{ &.{ start, place.set(x, .{ .unary = .{ .op = .not, .value = b } }), place.copy(ret, x) }, 0xfffffffd },
        .{
            &.{
                place.set(p, .{ .checked = .{ .op = .add, .lhs = a, .rhs = b } }),
                place.move(y, place.part(1)),
                .{ .assume = .{ .copy = y } },
                place.copy(ret, place.part(0)),
            },
            0x80000001,
        },
        .{
            &.{
                place.set(p, .{ .checked = .{ .op = .sub, .lhs = a, .rhs = b } }),
                .{ .assume = .{ .copy = place.part(1) } },
            },
            error.AssumptionViolated,
        },
        .{
            &.{
                place.set(p, .{ .checked = .{ .op = .add, .lhs = a, .rhs = b } }),
                place.move(y, place.part(1)),
                place.copy(y, place.part(1)),
            },
            error.Uninitialized,
        },
        .{
            &.{
                place.set(y, .{ .binary = .{ .op = .lt, .lhs = b, .rhs = a } }),
                place.set(ret, .{ .cast = .{ .kind = .int_to_int, .value = .{ .copy = y }, .ty = .i32 } }),
            },
            1,
        },
    }) |case| {
        for ([_]bool{ false, true }) |exposed| {
            const code, const want = case;
            // A pointer that nobody makes keeps the locals in memory.
            const taken = [_]graph.Statement{
                place.set(place.at(6), .{ .raw_ref = .{ .mutability = .mut, .place = x } }),
                place.set(place.at(7), .{ .raw_ref = .{ .mutability = .mut, .place = p } }),
                place.set(place.at(8), .{ .raw_ref = .{ .mutability = .mut, .place = y } }),
            };
            const all = try std.mem.concat(t.allocator, graph.Statement, &.{ code, &taken });
            defer t.allocator.free(all);
            const n: u32 = @intCast(code.len);
            const body: graph.Body = .{
                .phase = .lowered,
                .owner = .none,
                .args = 2,
                .locals = &locals,
                .blocks = &.{
                    .{ .origin = origin, .statements = .{ .len = n }, .terminator = .return_ },
                    .{ .origin = origin, .statements = .{ .start = n, .len = taken.len }, .terminator = .return_ },
                },
                .statements = all[0..if (exposed) all.len else n],
                .statement_origins = &@as([16]@TypeOf(origin), @splat(origin)),
                .projections = &.{
                    .{ .field = .{ .index = 0, .ty = .i32 } },
                    .{ .field = .{ .index = 1, .ty = .bool } },
                },
                .targets = &.{},
                .operands = &.{},
                .promoted = &.{},
                .asms = &.{},
                .annotations = &.{},
            };
            const known: Numbers = try .create(t.allocator, ts, null, &body, .outermost);
            defer known.destroy(t.allocator);
            try t.expectEqual(@as(u32, if (exposed) 0 else 3), known.count);
            const got = @import("eval.zig").eval(t.allocator, ts, &body, &.{ 0x7fffffff, 2 });
            if (want) |bits| try t.expectEqual(bits, try got) else |err| try t.expectError(err, got);
        }
    }
}
