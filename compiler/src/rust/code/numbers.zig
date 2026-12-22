//! The statements of a body that only compute on numbers, decoded once for all its frames.
//! A local that nothing else touches is a register of the frame and has no place in memory: a table that
//! a constant builds in a loop is millions of such steps. Every other statement stays with `eval.zig`.
const std = @import("std");
const graph = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const constants = @import("constants.zig");
const Int = @import("scalar_eval.zig").Int;
const A = std.mem.Allocator;

pub const Register = struct {
    bits: u128 = 0,
    /// What a checked operation says beside its result.
    overflow: bool = false,
    live: bool = false,
    /// Why there are no bits. rustc refuses to copy such a number; here the copies that only our own bodies
    /// have look the same, so the first use of it is what fails.
    absent: ?Absent = error.Uninitialized,
    has_overflow: bool = false,
};

const Absent = error{ Uninitialized, PointerAsInteger };

/// A read of a register.
pub const Held = struct {
    register: u32,
    part: enum { bits, overflow },
    move: bool,

    pub fn take(h: Held, registers: []Register) (error{DeadLocal} || Absent)!u128 {
        const r = &registers[h.register];
        if (!r.live) return error.DeadLocal;
        switch (h.part) {
            .bits => {
                if (r.absent) |why| return why;
                if (h.move) r.absent = error.Uninitialized;
                return r.bits;
            },
            .overflow => {
                if (!r.has_overflow) return error.Uninitialized;
                if (h.move) r.has_overflow = false;
                return @intFromBool(r.overflow);
            },
        }
    }
};
const Arg = union(enum) {
    held: Held,
    number: u128,
    operand: graph.Operand,
};
const Compute = struct {
    to: union(enum) { register: u32, place: graph.Place },
    t: ty.Ty,
    does: union(enum) {
        use,
        not,
        neg,
        cast: Int,
        binary: struct { op: graph.BinaryOp, int: Int, kind: enum { wraps, unchecked, checked } },
    },
    a: Arg,
    b: Arg = .{ .number = 0 },
};
pub const Step = union(enum) { other, live: u32, dead: u32, compute: Compute };

pub const Numbers = struct {
    /// One for each of the body's statements.
    steps: []Step,
    /// The register of each local.
    of: []u32,
    count: u32,

    pub const none = std.math.maxInt(u32);

    pub fn create(a: A, ts: ty.Types, pool: ?*const constants.Pool, body: *const graph.Body) A.Error!Numbers {
        const steps = try a.alloc(Step, body.statements.len);
        errdefer a.free(steps);
        const of = try a.alloc(u32, body.locals.len);
        errdefer a.free(of);
        // The caller writes the arguments and reads the result.
        for (of, body.locals, 0..) |*r, local, i| r.* = if (i > body.args and (number(local.ty) != null or pair(ts, local.ty) != null)) 0 else none;
        var d: Decoder = .{ .ts = ts, .pool = pool, .body = body, .of = of };
        for (body.statements, steps) |stmt, *step| step.* = d.statement(stmt);
        for (body.blocks) |block| d.terminator(block.terminator);
        var self: Numbers = .{ .steps = steps, .of = of, .count = 0 };
        for (of) |*r| if (r.* != none) {
            r.* = self.count;
            self.count += 1;
        };
        for (steps, body.statements) |*step, stmt| switch (step.*) {
            .other => switch (stmt) {
                .storage_live => |l| if (self.register(l)) |r| {
                    step.* = .{ .live = r };
                },
                .storage_dead => |l| if (self.register(l)) |r| {
                    step.* = .{ .dead = r };
                },
                else => {},
            },
            .compute => |*c| {
                const p = stmt.assign.place;
                if (p.path.len == 0) if (self.register(p.local)) |r| {
                    c.to = .{ .register = r };
                };
                // Only a register holds a pair.
                if (c.does == .binary and c.does.binary.kind == .checked and c.to == .place) {
                    step.* = .other;
                    continue;
                }
                inline for (.{ &c.a, &c.b }) |arg| if (arg.* == .operand) if (self.held(body, arg.operand)) |known| {
                    arg.* = .{ .held = known };
                };
                // From memory to memory go bytes, which may be no number.
                if (c.does == .use and c.to == .place and c.a == .operand) step.* = .other;
            },
            .live, .dead => unreachable,
        };
        return self;
    }
    pub fn destroy(self: Numbers, a: A) void {
        a.free(self.of);
        a.free(self.steps);
    }

    pub fn register(self: *const Numbers, l: graph.Local) ?u32 {
        const i = @backingInt(l);
        return if (i < self.of.len and self.of[i] != none) self.of[i] else null;
    }
    /// The register that an operand reads.
    pub fn held(self: *const Numbers, body: *const graph.Body, op: graph.Operand) ?Held {
        if (self.count == 0) return null;
        const p = switch (op) {
            .copy, .move => |p| p,
            .constant => return null,
        };
        const r = self.register(p.local) orelse return null;
        const whole = p.path.len == 0 or body.projections[p.path.start].field.index == 0;
        return .{ .register = r, .part = if (whole) .bits else .overflow, .move = op == .move };
    }
};

fn number(t: ty.Ty) ?Int {
    return if (ty.primOf(t)) |p| Int.integer(p) else null;
}
fn pair(ts: ty.Types, t: ty.Ty) ?ty.Ty {
    if (ts.tag(t) != .tuple) return null;
    const fields = ts.items(ts.get(t).tuple.elems);
    if (fields.len != 2 or fields[1].term() != ty.Ty.bool or number(fields[0].term()) == null) return null;
    return fields[0].term();
}

const Decoder = struct {
    ts: ty.Types,
    pool: ?*const constants.Pool,
    body: *const graph.Body,
    of: []u32,

    /// Something else than a step decoded here uses the local.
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
    fn touchAll(d: *Decoder, r: graph.Range) void {
        if (r.start > d.body.operands.len or r.len > d.body.operands.len - r.start) return;
        for (d.body.operands[r.start..][0..r.len]) |op| d.touchOperand(op);
    }
    /// An operand that is read as one number, by `Frame.operand` or here.
    fn read(d: *Decoder, op: graph.Operand) void {
        const p = switch (op) {
            .copy, .move => |p| p,
            .constant => return,
        };
        const i = @backingInt(p.local);
        if (i >= d.of.len or d.of[i] == Numbers.none) return;
        const t = d.body.locals[i].ty;
        if (p.path.len == 0 and number(t) != null) return;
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
            .copy, .move => |p| if (@backingInt(p.local) >= d.body.locals.len or p.path.start > d.body.projections.len or p.path.len > d.body.projections.len - p.path.start) return null,
            .constant => |c| return c.ty,
        }
        // The frame says what is wrong with the place when it gets there.
        return graph.operandType(d.ts, d.body.locals, d.body.projections, op) catch null;
    }
    fn arg(d: *Decoder, op: graph.Operand) Arg {
        // A constant without a value yet fails where it is used.
        if (op == .constant) if (constants.bits(d.ts, d.pool, op.constant)) |bits| {
            const int = number(op.constant.ty).?;
            const word = int.word(bits);
            if (valid(op.constant.ty, word)) return .{ .number = word };
        } else |_| {};
        return .{ .operand = op };
    }

    fn compute(d: *Decoder, to: graph.Place, value: graph.Rvalue) ?Compute {
        const t = d.typeOf(.{ .copy = to }) orelse return null;
        var out: Compute = .{ .to = .{ .place = to }, .t = t, .does = .use, .a = undefined };
        switch (value) {
            .use => |op| {
                if (number(t) == null or d.typeOf(op) != t) return null;
                out.a = d.arg(op);
            },
            .cast => |c| {
                if (c.kind != .int_to_int or number(t) == null or c.ty != t) return null;
                out.does = .{ .cast = number(d.typeOf(c.value) orelse return null) orelse return null };
                out.a = d.arg(c.value);
            },
            .unary => |u| {
                if (number(t) == null or d.typeOf(u.value) != t) return null;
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
                const int = number(left) orelse return null;
                if (number(d.typeOf(b.rhs) orelse return null) == null) return null;
                if (kind == .checked) {
                    if (to.path.len != 0 or pair(d.ts, t) != left) return null;
                    out.t = left;
                } else if (number(t) == null) return null;
                out.does = .{ .binary = .{ .op = b.op, .int = int, .kind = switch (kind) {
                    .binary => .wraps,
                    .unchecked => .unchecked,
                    .checked => .checked,
                    else => comptime unreachable,
                } } };
                out.a = d.arg(b.lhs);
                out.b = d.arg(b.rhs);
            },
            .repeat, .ref, .raw_ref, .thread_local, .discriminant, .aggregate, .size_of, .align_of, .runtime_check => return null,
        }
        return out;
    }

    fn statement(d: *Decoder, stmt: graph.Statement) Step {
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
                    return .{ .compute = c };
                }
                d.touch(s.place);
                switch (s.value) {
                    .use => |op| d.touchOperand(op),
                    .repeat => |x| d.touchOperand(x.value),
                    .ref => |x| d.touch(x.place),
                    .raw_ref => |x| d.touch(x.place),
                    .cast => |x| d.touchOperand(x.value),
                    inline .binary, .unchecked, .checked => |x| {
                        d.touchOperand(x.lhs);
                        d.touchOperand(x.rhs);
                    },
                    .unary => |x| d.touchOperand(x.value),
                    .discriminant => |p| d.touch(p),
                    .aggregate => |x| d.touchAll(x.fields),
                    .thread_local, .size_of, .align_of, .runtime_check => {},
                }
            },
            .assume => |op| d.read(op),
            .set_discriminant => |x| d.touch(x.place),
            .copy_nonoverlapping => |x| {
                d.touchOperand(x.from);
                d.touchOperand(x.to);
                d.touchOperand(x.count);
            },
            .fake_read => |x| d.touch(x.place),
            .ascribe => |x| d.touch(x.place),
            .mention => |p| d.touch(p),
            .storage_live, .storage_dead => {},
        }
        return .other;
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
                d.touchAll(x.args);
                d.touch(x.dest);
            },
            .tail_call => |x| {
                d.touchOperand(x.callee);
                d.touchAll(x.args);
            },
            .yield => |x| {
                d.touchOperand(x.value);
                d.touch(x.resume_arg);
            },
            .goto, .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .false_edge, .false_unwind => {},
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
    const x = load(frame, c.a) catch |err| {
        if (c.does != .use or c.to != .register) return err;
        const r = &frame.registers[c.to.register];
        if (!r.live) return error.DeadLocal;
        r.absent = switch (err) {
            error.Uninitialized => error.Uninitialized,
            error.PointerAsInteger => error.PointerAsInteger,
            else => return err,
        };
        return;
    };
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
    if (!r.live) return error.DeadLocal;
    const word = number(c.t).?.word(bits);
    if (!valid(c.t, word)) return if (c.t == ty.Ty.bool) error.InvalidBool else error.InvalidChar;
    r.bits = word;
    r.absent = null;
    if (c.does == .binary and c.does.binary.kind == .checked) {
        r.overflow = overflow;
        r.has_overflow = true;
    }
}

test "rust.code.eval a register behaves as its place in memory" {
    const t = std.testing;
    const g = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(g);
    try g.init(t.allocator);
    defer g.deinit();
    const ts: ty.Types = .{ .global = g };
    const two = try ts.make(.{ .tuple = .{ .elems = try ts.list(&.{ .of(.ty, .i32), .of(.ty, .bool) }) } });
    const origin: @import("../body/hir.zig").Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = .none }, .token = @fromBackingInt(0) };
    const types = [_]ty.Ty{ .i32, .i32, .i32, .i32, two, .bool, try ts.make(.{ .ptr = .{ .ty = .i32, .mutability = .mut } }), try ts.make(.{ .ptr = .{ .ty = two, .mutability = .mut } }), try ts.make(.{ .ptr = .{ .ty = .bool, .mutability = .mut } }) };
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
        .{ &.{ start, place.set(x, .{ .binary = .{ .op = .add, .lhs = a, .rhs = b } }), place.copy(ret, x) }, 0x80000001 },
        .{ &.{ start, place.set(x, .{ .unchecked = .{ .op = .add, .lhs = a, .rhs = b } }) }, error.UncheckedOverflow },
        .{ &.{ start, place.set(x, .{ .unary = .{ .op = .neg, .value = b } }), place.copy(ret, x) }, 0xfffffffe },
        .{ &.{ start, place.set(x, .{ .unary = .{ .op = .not, .value = b } }), place.copy(ret, x) }, 0xfffffffd },
        .{ &.{ place.set(p, .{ .checked = .{ .op = .add, .lhs = a, .rhs = b } }), place.move(y, place.part(1)), .{ .assume = .{ .copy = y } }, place.copy(ret, place.part(0)) }, 0x80000001 },
        .{ &.{ place.set(p, .{ .checked = .{ .op = .sub, .lhs = a, .rhs = b } }), .{ .assume = .{ .copy = place.part(1) } } }, error.AssumptionViolated },
        .{ &.{ place.set(p, .{ .checked = .{ .op = .add, .lhs = a, .rhs = b } }), place.move(y, place.part(1)), place.copy(y, place.part(1)) }, error.Uninitialized },
        .{ &.{ place.set(y, .{ .binary = .{ .op = .lt, .lhs = b, .rhs = a } }), place.set(ret, .{ .cast = .{ .kind = .int_to_int, .value = .{ .copy = y }, .ty = .i32 } }) }, 1 },
    }) |case| for ([_]bool{ false, true }) |exposed| {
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
            .projections = &.{ .{ .field = .{ .index = 0, .ty = .i32 } }, .{ .field = .{ .index = 1, .ty = .bool } } },
            .targets = &.{},
            .operands = &.{},
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
        };
        const known: Numbers = try .create(t.allocator, ts, null, &body);
        defer known.destroy(t.allocator);
        try t.expectEqual(@as(u32, if (exposed) 0 else 3), known.count);
        const got = @import("eval.zig").eval(t.allocator, ts, &body, &.{ 0x7fffffff, 2 });
        if (want) |bits| try t.expectEqual(bits, try got) else |err| try t.expectError(err, got);
    };
}
