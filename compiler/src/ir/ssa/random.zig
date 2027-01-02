//! Random programs, and whether a change keeps what they do. For tests alone.
//!
//! A program has branches in branches, loops that end, exits from the middle, checked accesses to an array of its
//! caller and to one of its own, and calls. Its constants and conditions repeat, so that many branches are decided by
//! earlier ones and many checks can be proved. State machines jump into and between the arms of their loop, and an
//! address is read again after a write that may or may not reach it. Every fourth program also asks whether a word is
//! one of several constants. The others are what they were before that.
//!
//! Every function also gets a shared borrow of the first words of an object, and a pointer to what lies behind them.
//! No function writes to the borrowed words, and each reads and writes behind them, also by way of the borrow. The
//! array is an exclusive input of some functions. No caller passes it, or a part of it, twice.
const std = @import("std");
const ssa = @import("mod.zig");
const Op = ssa.Op;
const Id = ssa.ValueId;
const Allocator = std.mem.Allocator;
const debug = std.debug;
const math = std.math;
const testing = std.testing;

/// What a program does to the word and to the array it is given.
pub const Outcome = struct {
    end: union(enum) { returned: u64, trapped },
    array: [array_bytes]u8,
    object: [array_bytes]u8,
};
pub const array_bytes = 64;
pub const words = 3;
const table = std.mem.alignForward(u32, ssa.Module.runtime_globals_size, 8);
const table_bytes = 32;
const functions = 3;
/// The one that nothing calls, which is where a program starts.
pub const main: ssa.FnId = functions - 1;
const steps = 1 << 18;
const params = [_]ssa.IrType{.ptr} ++ @as([words]ssa.IrType, @splat(.u64)) ++ [_]ssa.IrType{ .ptr, .ptr };
pub const borrowed_bytes = 16;

pub fn program(a: Allocator, seed: u64) !ssa.Module {
    var m: ssa.Module = .{};
    errdefer m.deinit(a);
    var bytes: [2 * table_bytes]u8 = undefined;
    for (&bytes, 0..) |*byte, k| byte.* = @truncate(k *% 29 +% seed);
    // Programs write to the second half.
    debug.assert(try m.addGlobal(a, &bytes, 8) == table);
    try m.fix(a, table, table_bytes);
    var random = std.Random.DefaultPrng.init(seed);
    for (0..functions) |id| {
        var b = try ssa.SsaBuilder.init(a, "random", &params, .u64);
        defer b.deinit();
        var g: Generator = .{ .b = &b, .r = random.random(), .callees = @intCast(id), .sets = seed % 4 == 3 };
        try g.function();
        var f = try b.finish();
        errdefer f.deinit(a);
        if (g.alone) f.param_noalias_mask = 1;
        _ = try m.addFunction(a, f);
    }
    return m;
}

/// Sees every run until the test takes it away.
pub threadlocal var watch: ?*ssa.Interp.Watch = null;

/// Null when the program does what the interpreter cannot follow, such as a loop for longer than its fuel.
/// `lie` is the claim of error.FalseClaim.
pub fn outcome(
    a: Allocator,
    m: *const ssa.Module,
    id: ssa.FnId,
    input: [words]u64,
    lie: *?ssa.Interp.Lie,
) error{ FalseClaim, OutOfMemory }!?Outcome {
    var i = ssa.Interp.init(a, m, .{ .fuel = steps });
    i.watch = watch;
    const array = i.allocate(array_bytes, 8) catch unreachable;
    const object = i.allocate(array_bytes, 8) catch unreachable;
    i.give() catch unreachable;
    for (0..array_bytes) |k| {
        i.store(.{ .slot = array }, @intCast(k), 1, .{ .word = k *% 37 +% input[0] }) catch unreachable;
    }
    for (0..array_bytes) |k| {
        i.store(.{ .slot = object }, @intCast(k), 1, .{ .word = k *% 53 +% input[1] }) catch unreachable;
    }
    var args: [params.len]ssa.Interp.Value = undefined;
    args[0] = .{ .slot = array };
    for (args[1..][0..words], input) |*arg, word| arg.* = .{ .word = word };
    args[1 + words] = .{ .slot = object };
    args[2 + words] = i.offset(.{ .slot = object }, .{ .word = borrowed_bytes }, 1) catch unreachable;
    var out: Outcome = undefined;
    if (i.call(id, &args)) |v| {
        if (v != .word) return null;
        out.end = .{ .returned = v.word };
    } else |err| switch (err) {
        error.Trap => out.end = .trapped,
        error.Unknown => {
            std.log.debug("stopped at {?}", .{i.stopped});
            return null;
        },
        error.FalseClaim => {
            lie.* = i.lie;
            return error.FalseClaim;
        },
        error.OutOfMemory => return error.OutOfMemory,
    }
    @memcpy(&out.array, i.mem[array.base..][0..array_bytes]);
    @memcpy(&out.object, i.mem[object.base..][0..array_bytes]);
    return out;
}

fn inputs(seed: u64) [8][words]u64 {
    const special = [_]u64{ 0, 1, 2, 3, 7, 8, 255, 1 << 31, math.maxInt(u32), 1 << 63, math.maxInt(u64) };
    var random = std.Random.DefaultPrng.init(~seed);
    const r = random.random();
    var all: [8][words]u64 = undefined;
    for (&all) |*input| {
        for (input) |*word| {
            word.* = switch (r.uintLessThan(u8, 4)) {
                0 => r.int(u64),
                1 => special[r.uintLessThan(usize, special.len)],
                else => r.uintLessThan(u64, 10),
            };
        }
    }
    return all;
}

/// Programs that once came out wrong, each with what was wrong then.
const again = [_]u64{
    604, // Threading cut both entries of a loop, and whoever asked for a value in it never came to an end.
    1358, // A copy that says something of its value got another one that agrees only in the bits that are read.
    51561428248115312, // An unrolled body read what its second counter is next, which its copies left out.
    241220262108024, // A carry comparison looked for a new addend before its instruction was inserted.
    53282993748118513, // A combined zero test on a pointer emitted `cmp_ult(x, 1)` instead of `cmp_eq(x, 0)`.
};

/// Gives the programs from 0 to `least`, and those of `again`, to `one` with their number and what they do with each
/// input. It says for how many inputs it could compare something. The environment asks for others:
/// BLAZE_RANDOM_SEEDS for more than `least`, BLAZE_SEED for a stretch of programs of its own instead of those from 0,
/// and BLAZE_RANDOM_PROGRAM for one alone, which is printed first.
pub fn each(a: Allocator, least: usize, one: anytype) !void {
    return until(a, least, one, null);
}

/// Stop a witness search once every requested example has been found.
/// Ordinary checks use each, which always runs the whole sequence.
pub fn until(a: Allocator, least: usize, one: anytype, comptime complete: ?*const fn () bool) !void {
    if (try number("BLAZE_RANDOM_PROGRAM")) |seed| {
        _ = try single(a, seed, one, true);
        return;
    }
    const count = @max(least, try number("BLAZE_RANDOM_SEEDS") orelse 0);
    const start = (try number("BLAZE_SEED") orelse 0) *% stretch;
    var compared: usize = 0;
    for (0..count) |k| {
        compared += try single(a, start +% k, one, false);
        if (complete) |done| if (done()) return;
    }
    // Most of the programs must say something.
    try testing.expect(compared >= count * 4);
    for (again) |seed| {
        _ = try single(a, seed, one, false);
        if (complete) |done| if (done()) return;
    }
}

test "a witness search stops after the first successful program" {
    const Probe = struct {
        var calls: usize = 0;

        fn one(_: Allocator, _: *ssa.Module, _: *const Run) !usize {
            calls += 1;
            return 0;
        }

        fn done() bool {
            return calls != 0;
        }
    };
    Probe.calls = 0;
    try until(testing.allocator, 2, Probe.one, Probe.done);
    try testing.expectEqual(1, Probe.calls);
}

/// Two values of BLAZE_SEED have no program in common, up to this many programs each.
const stretch = 100_000;

pub const Run = struct {
    seed: u64,
    input: [8][words]u64,
    /// Null where the interpreter could not follow.
    outcome: [8]?Outcome,
    loud: bool,
};

/// Replay a regression through the same generator and interpreter as the random suite.
pub fn replay(a: Allocator, seed: u64, one: anytype) !void {
    _ = try single(a, seed, one, false);
}

fn single(a: Allocator, seed: u64, one: anytype, loud: bool) !usize {
    // A crash says no more than what the runner knows.
    const runner = @import("root");
    if (@hasDecl(runner, "program")) runner.program.store(seed, .monotonic);
    defer if (@hasDecl(runner, "program")) runner.program.store(runner.no_program, .monotonic);
    errdefer debug.print("random program {d}, alone with BLAZE_RANDOM_PROGRAM={d}\n", .{ seed, seed });
    var m = try program(a, seed);
    defer m.deinit(a);
    try ssa.validateModule(a, &m);
    var run: Run = .{ .seed = seed, .input = inputs(seed), .outcome = undefined, .loud = loud };
    for (run.input, &run.outcome) |input, *o| {
        var lie: ?ssa.Interp.Lie = null;
        errdefer if (lie) |x| tell(x);
        o.* = try outcome(a, &m, main, input, &lie);
    }
    if (loud) show(&m, "before");
    return one(a, &m, &run);
}

fn tell(x: ssa.Interp.Lie) void {
    debug.print("false claim: %{d} of {s} says", .{ x.copy, x.in });
    if (x.known.nonzero) debug.print(" not zero", .{});
    if (x.known.below != 0) debug.print(" below {d}", .{x.known.below});
    debug.print(" of %{d}, which is {d}\n", .{ x.of, x.word });
}

/// error.Different when a program returns, stores or stops differently after `change`, error.FalseClaim when a copy
/// says of its value what is not so, and error.NotFollowed when the interpreter cannot say, though it could before. `change`
/// keeps the number of the last function, and leaves a valid module.
pub fn check(a: Allocator, least: usize, change: anytype) !void {
    return each(a, least, struct {
        fn one(gpa: Allocator, m: *ssa.Module, run: *const Run) !usize {
            try change(gpa, m);
            if (run.loud) show(m, "after");
            try ssa.validateModule(gpa, m);
            var compared: usize = 0;
            for (run.input, run.outcome) |input, o| {
                const want = o orelse continue;
                errdefer debug.print("with {any}\n", .{input});
                var lie: ?ssa.Interp.Lie = null;
                errdefer if (lie) |x| tell(x);
                const got = try outcome(gpa, m, main, input, &lie) orelse return error.NotFollowed;
                if (!std.meta.eql(want, got)) return error.Different;
                compared += 1;
            }
            return compared;
        }
    }.one);
}

/// A number from the environment, which only a test asks for.
pub fn number(name: [:0]const u8) !?u64 {
    if (@import("builtin").os.tag == .windows) return null;
    return try std.fmt.parseInt(u64, testing.environ.getPosix(name) orelse return null, 10);
}

/// One line for each instruction, with its fields as they are.
pub fn show(m: *const ssa.Module, when: []const u8) void {
    for (m.functions.items, 0..) |*f, n| {
        debug.print("{s}: function {d}\n", .{ when, n });
        for (0..f.insts.len) |i| {
            const x = f.insts.get(i);
            if (x.op == .nop) continue;
            debug.print("  %{d} {t} {t}", .{ i, x.op, x.ty });
            if (x.op == .const_u64) {
                debug.print(" {d}", .{x.constVal()});
            } else for ([_]Id{ x.lhs, x.rhs, x.aux }) |field| {
                if (field == ssa.NONE) debug.print(" -", .{}) else debug.print(" {d}", .{field});
            }
            if (ssa.Known.decode(x)) |k| debug.print(" (below {d}, nonzero {})", .{ k.below, k.nonzero });
            if (x.op == .phi) for (f.phiArgsOf(i)) |arg| debug.print(" [{d}: %{d}]", .{ arg.block, arg.value });
            if (x.op == .call) for (f.callArgsOf(i)) |arg| debug.print(" %{d}", .{arg});
            debug.print("\n", .{});
        }
    }
}

const Generator = struct {
    b: *ssa.SsaBuilder,
    r: std.Random,
    callees: u32,
    array: Id = undefined,
    /// What is read and written where only the running program knows. In some functions that is never the array of the
    /// caller, so that its words can be values between the calls that get it.
    far: Id = undefined,
    own: Id = undefined,
    /// A slot whose address nothing else uses, so that its words can be values.
    pair: Id = undefined,
    /// A slot that calls borrow, and that is read and written at known places between them.
    loan: Id = undefined,
    borrowed: Id = undefined,
    behind: Id = undefined,
    alone: bool = false,
    sets: bool,
    block: ssa.BlockId = 0,
    open: [5]Open = undefined,
    depth: u8 = 0,
    loops: u8 = 0,
    /// The latest conditions, so that some are asked twice.
    asked: [3]Question = @splat(.{ .op = .cmp_ult, .l = .{ .variable = 0 }, .r = .{ .constant = 5 } }),

    const variables = 5;
    const counters = variables;
    const fuel: u32 = counters + @typeInfo(@FieldType(Generator, "open")).array.len;
    const state: u32 = fuel + 1;
    /// Each counter again, for a loop that counts the same in two values.
    const twins: u32 = state + 1;
    const compares = [_]Op{ .cmp_eq, .cmp_ne, .cmp_ult, .cmp_ule, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ult };
    const binaries = [_]Op{
        .add, .sub,     .mul,   .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .add, .sub,
        .add, .bit_and, .umulh, .udiv,    .urem,
    };
    const Operand = union(enum) { variable: u32, constant: u64 };
    const Question = struct { op: Op, l: Operand, r: Operand };
    const Open = struct {
        kind: enum { then, otherwise, loop },
        next: ssa.BlockId,
        exit: ssa.BlockId,
        counter: u32 = 0,
        step: u64 = 1,
    };

    fn below(g: *Generator, n: u64) u64 {
        return g.r.uintLessThan(u64, n);
    }

    fn enter(g: *Generator, block: ssa.BlockId) void {
        g.block = block;
        g.b.switchToBlock(block);
    }

    fn function(g: *Generator) !void {
        const b = g.b;
        g.enter(try b.createBlock());
        for (0..twins + g.open.len) |v| try b.declareVar(@intCast(v), .u64);
        g.array = try b.param(0);
        b.insts.items(.rhs)[g.array] = @bitCast(ssa.Borrow{ .input = 0, .alignment = 8, .bytes = array_bytes });
        for (0..words) |k| try b.writeVar(@intCast(k), g.block, try b.param(@intCast(k + 1)));
        g.borrowed = try b.param(1 + words);
        b.insts.items(.rhs)[g.borrowed] = @bitCast(ssa.Borrow{
            .input = 1 + words,
            .frozen = true,
            .alignment = 8,
            .bytes = borrowed_bytes,
        });
        g.behind = try b.param(2 + words);
        g.alone = g.below(2) == 0;
        for (words..twins + g.open.len) |v| try b.writeVar(@intCast(v), g.block, try b.constU64(v));
        g.own = try b.stackAlloc(array_bytes, 8);
        g.far = if (g.below(3) == 0) g.own else g.array;
        for (0..array_bytes / 8) |k| try b.store64(g.own, try b.constU64(k * 11), @intCast(8 * k));
        g.loan = try b.stackAlloc(array_bytes, 8);
        for (0..array_bytes / 8) |k| try b.store64(g.loan, try b.constU64(k * 13), @intCast(8 * k));
        g.pair = try b.stackAlloc(16, 8);
        for (0..2) |k| try b.store64(g.pair, try g.read(g.operand()), @intCast(8 * k));
        for (0..8 + g.below(32)) |_| try g.statement();
        while (g.depth != 0) try g.close();
        // A wrong value of any variable changes the result.
        var all = try b.readVar(0, g.block);
        for (1..variables) |v| all = try b.add(try b.mul(all, try b.constU64(31)), try b.readVar(@intCast(v), g.block));
        try b.ret(all);
    }

    fn operand(g: *Generator) Operand {
        const constants = [_]u64{
            0,      1,                2,       3,                5,  8,
            8,      9,                16,      63,               64, 0xff,
            0xffff, math.maxInt(u32), 1 << 63, math.maxInt(u64),
        };
        return switch (g.below(8)) {
            0, 1 => .{ .constant = constants[g.below(constants.len)] },
            // The counters are among them, so some loops have an index that is used.
            2 => .{ .variable = @intCast((if (g.below(2) == 0) counters else twins) + g.below(g.open.len)) },
            else => .{ .variable = @intCast(g.below(variables)) },
        };
    }

    fn read(g: *Generator, x: Operand) !Id {
        return switch (x) {
            .variable => |v| g.b.readVar(v, g.block),
            .constant => |c| g.b.constU64(c),
        };
    }

    fn condition(g: *Generator) !Id {
        const q = &g.asked[g.below(g.asked.len)];
        if (g.below(2) == 0) q.* = .{ .op = compares[g.below(compares.len)], .l = g.operand(), .r = g.operand() };
        const c = if (g.below(4) == 0)
            try g.b.cmp(q.op, try g.read(q.r), try g.read(q.l))
        else
            try g.b.cmp(q.op, try g.read(q.l), try g.read(q.r));
        return if (g.below(6) == 0) g.b.cmp(.cmp_eq, c, try g.b.constU64(0)) else c;
    }

    fn write(g: *Generator, v: Id) !void {
        try g.b.writeVar(@intCast(g.below(variables)), g.block, v);
    }

    /// A sum or a difference that stops at the end of its range, or that is taken only where it did not wrap.
    fn saturated(g: *Generator) !void {
        const b = g.b;
        const add = g.below(2) == 0;
        const x = try g.read(g.operand());
        const y = try g.read(g.operand());
        const v = if (add) try b.add(x, y) else try b.sub(x, y);
        const wrapped = if (add) try b.cmp(.cmp_ult, v, if (g.below(2) == 0) x else y) else try b.cmp(.cmp_ult, x, y);
        try g.write(switch (g.below(3)) {
            0 => try b.select(.u64, wrapped, try g.read(g.operand()), v),
            1 => try b.select(
                .u64,
                try b.cmp(.cmp_eq, wrapped, try b.constU64(0)),
                v,
                try b.constU64(math.maxInt(u64)),
            ),
            else => if (add)
                try b.bitOr(v, try b.sub(try b.constU64(0), wrapped))
            else
                try b.bitAnd(v, try b.sub(wrapped, try b.constU64(1))),
        });
    }

    /// Takes some of what is left, a few times, and asks each time whether there is enough. Else there is more, or an
    /// end.
    fn filled(g: *Generator) !void {
        const b = g.b;
        const whole: u32 = @intCast(g.below(variables));
        const stops = g.below(3) == 0;
        var at = try g.read(g.operand());
        if (g.below(4) != 0) at = try b.sub(try b.readVar(whole, g.block), try b.constU64(g.below(20)));
        for (0..2 + g.below(3)) |_| {
            const n = 1 + g.below(6);
            const end = try b.readVar(whole, g.block);
            const left = try b.sub(end, at);
            const enough = try b.createBlock();
            const short = try b.createBlock();
            switch (g.below(3)) {
                0 => try b.branch(try b.cmp(.cmp_ult, left, try b.constU64(n)), short, enough),
                1 => try b.branch(try b.cmp(.cmp_ule, try b.constU64(n), left), enough, short),
                else => try b.branch(try b.cmp(.cmp_ne, at, end), enough, short),
            }
            g.enter(short);
            if (stops) try b.trap() else {
                try b.writeVar(whole, short, try b.add(end, try b.constU64(8)));
                try b.jump(enough);
            }
            g.enter(enough);
            at = try b.add(at, try b.constU64(n));
            if (g.below(2) == 0) try g.access(try b.bitAnd(at, try b.constU64(7)));
        }
        try g.write(at);
    }

    fn statement(g: *Generator) !void {
        if (g.sets and g.below(8) == 0) return g.member();
        switch (g.below(52)) {
            0...6 => try g.compute(),
            7, 8 => if (g.depth < g.open.len) try g.branch(),
            9 => if (g.depth < g.open.len and g.loops < 2) try g.loop(),
            10, 11, 12 => if (g.depth != 0) try g.close(),
            13 => try g.leave(),
            14, 15 => try g.checked(),
            16 => try g.write(try g.condition()),
            17 => try g.write(try g.b.select(
                .u64,
                try g.condition(),
                try g.read(g.operand()),
                try g.read(g.operand()),
            )),
            18 => if (g.callees != 0) {
                try g.write(try g.call(([_]Id{ g.array, g.own, g.loan })[g.below(3)], .{
                    try g.read(g.operand()),
                    try g.read(g.operand()),
                    try g.read(g.operand()),
                }));
            },
            19 => try g.access(try g.b.bitAnd(try g.read(g.operand()), try g.b.constU64(7))),
            20, 21 => try g.signed(),
            22 => try g.rounded(),
            23, 24 => try g.packed_(),
            25 => try g.scaled(),
            26, 27 => try g.again(),
            28 => try g.lookup(),
            29, 30 => try g.optional(),
            31, 32 => try g.wide(),
            33 => if (g.loops == 0) try g.machine(),
            34, 35 => try g.guarded(),
            48, 49 => try g.saturated(),
            50, 51 => try g.filled(),
            36, 37, 38 => try g.shared(),
            39 => try g.choice(),
            40, 41 => try g.bytewise(),
            42, 43 => try g.part(),
            44 => try g.either(),
            45, 46, 47 => try g.lent(),
            else => unreachable,
        }
    }

    /// A word near zero, on both sides of it, or any word.
    fn near(g: *Generator) !Id {
        const b = g.b;
        const x = try g.read(g.operand());
        if (g.below(4) == 0) return x;
        const low = try b.bitAnd(x, try b.constU64(([_]u64{ 7, 0xff, 1023, 0xffff_ffff })[g.below(4)]));
        return b.sub(low, try b.constU64(([_]u64{ 0, 3, 100, 512, 1 << 31 })[g.below(5)]));
    }

    /// Arithmetic with a sign, with the test for an overflow that the front end writes.
    fn signed(g: *Generator) !void {
        const b = g.b;
        const l = try g.near();
        const r = if (g.below(3) == 0)
            try b.constU64(([_]u64{ 1, 3, 60, 0 -% @as(u64, 1), 0 -% @as(u64, 60), 1 << 62 })[g.below(6)])
        else
            try g.near();
        const sign = try b.constU64(1 << 63);
        const kind = g.below(3);
        const v = switch (kind) {
            0 => try b.add(l, r),
            1 => try b.sub(l, r),
            else => try b.mul(l, r),
        };
        const bad = if (kind == 2)
            try b.cmp(.cmp_ne, try b.binop(.smulh, .u64, l, r), try b.binop(.asr, .u64, v, try b.constU64(63)))
        else
            try b.cmp(
                .cmp_ule,
                sign,
                try b.bitAnd(try b.bitXor(l, v), try b.bitXor(if (kind == 0) r else l, if (kind == 0) v else r)),
            );
        if (g.below(2) == 0) {
            const over = try b.createBlock();
            const fits = try b.createBlock();
            try b.branch(bad, over, fits);
            g.enter(over);
            try b.trap();
            g.enter(fits);
        } else try g.write(bad);
        try g.write(if (g.below(4) == 0)
            try b.binop(.asr, .u64, try b.shl(v, try b.constU64(32)), try b.constU64(32))
        else
            v);
    }

    /// A division with a sign, as it is or rounded down.
    fn rounded(g: *Generator) !void {
        const b = g.b;
        const x = try g.near();
        const by = ([_]u64{ 1, 2, 3, 7, 10, 60, 1461 })[g.below(7)];
        const d = try b.constU64(by);
        const q = try b.sdiv(x, d);
        const rest = try b.sub(x, try b.mul(q, d));
        const down = try b.cmp(.cmp_lt, rest, try b.constU64(0));
        try g.write(switch (g.below(4)) {
            0 => q,
            1 => rest,
            2 => try b.select(.u64, down, try b.sub(q, try b.constU64(1)), q),
            else => try b.select(.u64, down, try b.add(rest, d), rest),
        });
    }

    /// Two values in one word, and one of them out again.
    fn packed_(g: *Generator) !void {
        const b = g.b;
        const by = ([_]u64{ 1, 8, 32 })[g.below(3)];
        const width = try b.constU64(by);
        const mask = try b.constU64((@as(u64, 1) << @intCast(by)) - 1);
        const tag = try b.bitAnd(try g.read(g.operand()), mask);
        const load = try b.shl(try g.read(g.operand()), width);
        const both = switch (g.below(3)) {
            0 => try b.add(load, tag),
            1 => try b.bitOr(tag, load),
            else => try b.bitXor(load, tag),
        };
        if (g.below(3) == 0) try g.write(both);
        try g.write(switch (g.below(3)) {
            0 => try b.bitAnd(both, mask),
            1 => try b.lsr(both, width),
            else => try b.bitAnd(try b.lsr(both, width), try b.constU64(0xff)),
        });
    }

    /// A product of something small, divided again.
    fn scaled(g: *Generator) !void {
        const b = g.b;
        const small = try b.bitAnd(
            try g.read(g.operand()),
            try b.constU64(([_]u64{ 63, 1023, 0xffff, math.maxInt(u64) })[g.below(4)]),
        );
        const by = [_]u64{ 1, 2, 3, 10, 60, 120, 1000 };
        const product = try b.mul(small, try b.constU64(by[g.below(by.len)]));
        try g.write(try b.udiv(product, try b.constU64(by[g.below(by.len)])));
    }

    fn compute(g: *Generator) !void {
        const op = binaries[g.below(binaries.len)];
        const l = try g.read(g.operand());
        var r = try g.read(g.operand());
        if (op == .udiv or op == .urem) r = try g.b.add(try g.b.bitAnd(r, try g.b.constU64(15)), try g.b.constU64(1));
        const v = try g.b.binop(op, .u64, l, r);
        const masks = [_]u64{ 0xff, 0xffff, math.maxInt(u32), 7 };
        try g.write(if (g.below(3) == 0) try g.b.bitAnd(v, try g.b.constU64(masks[g.below(masks.len)])) else v);
    }

    /// A field of the slot that calls borrow, or of the array in a function that knows all its places.
    fn lent(g: *Generator) !void {
        const b = g.b;
        const base = if (g.far == g.own and g.below(2) == 0) g.array else g.loan;
        const at: u32 = @intCast(8 * g.below(3));
        const v = if (g.below(2) == 0) try g.read(g.operand()) else null;
        // The third word is also used by its halves, or by one of its bytes.
        const width = if (at == 16) g.below(3) else 0;
        switch (width) {
            0 => if (v) |x| try b.store64(base, x, at) else try g.write(try b.load64(base, at)),
            1 => if (v) |x| try b.store32(base, x, at + 4) else try g.write(try b.load32(base, at + 4)),
            else => if (v) |x| try b.store8(base, x, 24) else try g.write(try b.load8(base, 24)),
        }
    }

    /// One of eight words of an array, or a part of one.
    fn access(g: *Generator, index: Id) !void {
        const b = g.b;
        const at = try b.gep(if (g.below(2) == 0) g.far else g.own, index, 8);
        const v = if (g.below(2) == 0) try g.read(g.operand()) else null;
        switch (g.below(5)) {
            0 => if (v) |x|
                try b.store8(at, x, @intCast(g.below(8)))
            else
                try g.write(try b.load8(at, @intCast(g.below(8)))),
            1 => if (v) |x| try b.store32(at, x, 4) else try g.write(try b.load32(at, 0)),
            else => if (v) |x| try b.store64(at, x, 0) else try g.write(try b.load64(at, 0)),
        }
    }

    /// Reads a word by its bytes, most often in the order of memory, and at times with a store among them.
    fn bytewise(g: *Generator) !void {
        const b = g.b;
        const count = ([_]u32{ 2, 3, 4, 4, 8 })[g.below(5)];
        const from: u32 = @intCast(g.below(array_bytes - 8));
        const base = if (g.below(2) == 0) g.far else g.own;
        const swapped = g.below(6) == 0;
        const up = if (count <= 4 and g.below(4) == 0) 8 * g.below(4) else 0;
        const store_at = g.below(3 * count);
        const join = ([_]Op{ .bit_or, .bit_or, .add, .bit_xor })[g.below(4)];
        var bytes: [8]Id = undefined;
        for (bytes[0..count], 0..) |*byte, k| {
            if (k == store_at) {
                try b.store8(
                    if (g.below(2) == 0) g.far else g.own,
                    try g.read(g.operand()),
                    from + @as(u32, @intCast(g.below(count))),
                );
            }
            const at = from + @as(u32, @intCast(k));
            byte.* = if (g.below(2) == 0)
                try b.load8(base, at)
            else
                try b.load8(try b.gep(base, try b.constU64(at), 1), 0);
        }
        const first = g.below(count);
        var all: ?Id = null;
        for (0..count) |n| {
            const k = (first + n) % count;
            const one = try b.shl(bytes[k], try b.constU64(up + 8 * (if (swapped) count - 1 - k else k)));
            all = if (all) |x| try b.binop(join, .u64, x, one) else one;
        }
        try g.write(all.?);
        if (g.below(5) == 0) try g.write(bytes[0]);
    }

    fn call(g: *Generator, array: Id, input: [words]Id) !Id {
        return g.b.call(@intCast(g.below(g.callees)), .u64, &([_]Id{array} ++ input ++ [_]Id{ g.borrowed, g.behind }));
    }

    /// A word of an object twice, by way of a borrow that covers only its first words. In between there is a write
    /// to a word behind those, or one to the array, or a call.
    fn shared(g: *Generator) !void {
        const b = g.b;
        const seven = try b.constU64(7);
        const known: ?u32 = if (g.below(3) != 0) @intCast(8 * g.below(array_bytes / 8)) else null;
        const at = if (known) |n|
            (if (g.below(2) == 0) g.borrowed else try b.add(g.borrowed, try b.constU64(n)))
        else
            try b.gep(g.borrowed, try b.bitAnd(try g.read(g.operand()), seven), 8);
        const by = if (at == g.borrowed) known.? else 0;
        const first = try b.load64(at, by);
        const index = try b.bitAnd(try g.read(g.operand()), try b.constU64(3));
        switch (g.below(3)) {
            0 => try b.store64(try b.gep(g.behind, index, 8), try g.read(g.operand()), 0),
            1 => try b.store32(
                g.behind,
                try g.read(g.operand()),
                @intCast(4 * g.below((array_bytes - borrowed_bytes) / 4)),
            ),
            else => try g.disturb(try b.gep(g.far, index, 8)),
        }
        try g.write(try b.add(try b.mul(first, try b.constU64(3)), try b.load64(at, by)));
    }

    /// Reads an address twice, with something in between that may write there.
    fn again(g: *Generator) !void {
        const b = g.b;
        const eight = try b.constU64(7);
        const at = try b.gep(if (g.below(2) == 0) g.far else g.own, try b.bitAnd(try g.read(g.operand()), eight), 8);
        // Another pointer, whose object is known only when the program runs.
        const base = if (g.below(2) == 0) g.far else try b.select(.ptr, try g.condition(), g.far, g.own);
        const other = try b.gep(base, try b.bitAnd(try g.read(g.operand()), eight), 8);
        const first = try b.load64(at, 0);
        if (g.below(3) == 0) {
            const writes = try b.createBlock();
            const both = try b.createBlock();
            try b.branch(try g.condition(), writes, both);
            g.enter(writes);
            try g.disturb(other);
            try b.jump(both);
            g.enter(both);
        } else try g.disturb(other);
        const second = if (g.below(4) == 0) try b.atomicLoad(.u64, at) else try b.load64(at, 0);
        try g.write(try b.add(try b.mul(first, try b.constU64(3)), second));
    }

    fn disturb(g: *Generator, ptr: Id) !void {
        const b = g.b;
        const v = try g.read(g.operand());
        switch (g.below(7)) {
            0 => {},
            1 => try b.store64(ptr, v, 0),
            2 => try b.store8(ptr, v, @intCast(g.below(8))),
            3 => try b.atomicStore(.u64, ptr, v),
            4 => _ = try b.atomicRmwAdd(.u64, ptr, v),
            5 => try b.atomicFence(),
            else => if (g.callees != 0) {
                _ = try g.call(g.array, .{ v, v, v });
            },
        }
    }

    /// Sixteen bytes at once, of an array that words and bytes are written to as well.
    fn wide(g: *Generator) !void {
        const b = g.b;
        const base = if (g.below(2) == 0) g.far else g.own;
        const at: u32 = @intCast(8 * g.below(array_bytes / 8 - 1));
        const v = switch (g.below(4)) {
            0 => try b.v128(.vwords, try g.read(g.operand()), try g.read(g.operand())),
            1 => try b.v128(.vsplat64, try g.read(g.operand()), ssa.NONE),
            else => try b.load128(
                .u8x16,
                if (g.below(2) == 0) g.far else g.own,
                @intCast(8 * g.below(array_bytes / 8 - 1)),
            ),
        };
        const sum = switch (g.below(3)) {
            0 => v,
            1 => try b.v128(.vxor128, v, try b.load128(.u8x16, base, at)),
            else => try b.v128(.vadd_u8x16, v, v),
        };
        if (g.below(2) == 0) try b.store128(base, sum, at);
        try g.write(if (g.below(2) == 0)
            try b.v128(if (g.below(2) == 0) .vword0 else .vword1, sum, ssa.NONE)
        else
            try b.load8(base, at + @as(u32, @intCast(g.below(16)))));
    }

    /// Data that nothing writes, and data beside it that every function may write.
    fn lookup(g: *Generator) !void {
        const b = g.b;
        const at: u32 = @intCast(8 * g.below(table_bytes / 8));
        if (g.below(2) == 0) try b.store64(try b.globalAddr(table + table_bytes), try g.read(g.operand()), at);
        const from = try b.globalAddr(if (g.below(2) == 0) table + table_bytes else table);
        try g.write(if (g.below(2) == 0) try b.load64(from, at) else try b.load8(from, at + 3));
    }

    /// The tag of a value that is there or not, taken apart again: first in the pointer, then in a word of its own.
    fn optional(g: *Generator) !void {
        const b = g.b;
        const zero = try b.constU64(0);
        const there = try g.condition();
        const index = try b.bitAnd(try g.read(g.operand()), try b.constU64(7));
        const none = try b.reinterpret(zero, .ptr);
        const ptr = try b.select(.ptr, there, try b.gep(g.far, index, 8), none);
        const tag = try b.select(
            .u64,
            try b.cmp(.cmp_ne, try b.reinterpret(ptr, .u64), zero),
            try b.constU64(1 + g.below(2)),
            zero,
        );
        const some = try b.createBlock();
        const otherwise = try b.createBlock();
        const both = try b.createBlock();
        try b.branch(if (g.below(2) == 0) tag else try b.cmp(.cmp_ne, tag, zero), some, otherwise);
        g.enter(some);
        try g.write(try b.load64(ptr, 0));
        try b.jump(both);
        g.enter(otherwise);
        try g.write(try g.read(g.operand()));
        try b.jump(both);
        g.enter(both);
        if (g.below(2) == 0) try g.write(tag);
    }

    /// Some bytes of a slot, which others take by the word.
    fn part(g: *Generator) !void {
        const b = g.b;
        const word: u32 = @intCast(8 * g.below(2));
        const v = if (g.below(2) == 0) try g.read(g.operand()) else null;
        switch (g.below(6)) {
            // From one word into the next.
            5 => if (v) |x| try b.store64(g.pair, x, 4) else try g.write(try b.load64(g.pair, 4)),
            0, 1 => {
                const at = word + @as(u32, @intCast(g.below(8)));
                if (v) |x| try b.store8(g.pair, x, at) else try g.write(try b.load8(g.pair, at));
            },
            2 => {
                const at = word + 4 * @as(u32, @intCast(g.below(2)));
                if (v) |x| try b.store32(g.pair, x, at) else try g.write(try b.load32(g.pair, at));
            },
            else => if (v) |x| try b.store64(g.pair, x, word) else try g.write(try b.load64(g.pair, word)),
        }
    }

    /// A value of a sum type with a tag of one byte. One arm writes the tag and one byte, the other a word that has the
    /// tag inside. It moves to another slot, and a match takes it apart. The bytes that no arm wrote decide nothing.
    fn either(g: *Generator) !void {
        const b = g.b;
        const tag = try b.constU64(0xff);
        const made = try b.stackAlloc(16, 8);
        const some = try b.createBlock();
        const other = try b.createBlock();
        const both = try b.createBlock();
        try b.branch(try g.condition(), some, other);
        g.enter(some);
        try b.store8(made, try g.read(g.operand()), 1);
        try b.store8(made, tag, 0);
        try b.jump(both);
        g.enter(other);
        try b.store64(made, try b.shl(try g.read(g.operand()), try b.constU64(g.below(2) * 8)), 0);
        if (g.below(2) == 0) try b.store8(made, try b.constU64(g.below(3)), 0);
        try b.jump(both);
        g.enter(both);
        const moved = if (g.below(2) == 0) made else try b.stackAlloc(8, 8);
        if (moved != made) try b.store64(moved, try b.load64(made, 0), 0);
        const has = if (g.below(2) == 0) try b.load8(moved, 0) else try b.bitAnd(try b.load64(moved, 0), tag);
        const one = try b.createBlock();
        const all = try b.createBlock();
        const end = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, has, tag), one, all);
        g.enter(one);
        try g.write(try b.load8(moved, 1));
        try b.jump(end);
        g.enter(all);
        try g.write(has);
        try b.jump(end);
        g.enter(end);
    }

    /// One of two constants, and the question which one it was. The condition is a comparison or any word.
    fn choice(g: *Generator) !void {
        const b = g.b;
        const c = if (g.below(2) == 0) try g.condition() else try b.bitAnd(try g.read(g.operand()), try b.constU64(3));
        const arms = [_]u64{ g.below(4), g.below(4) };
        const one = try b.select(.u64, c, try b.constU64(arms[0]), try b.constU64(arms[1]));
        try g.write(try b.cmp(compares[g.below(compares.len)], one, try b.constU64(arms[g.below(2)])));
    }

    /// A word of which something is known only behind its test, as of a reference made from a tested pointer.
    fn guarded(g: *Generator) !void {
        const b = g.b;
        const zero = try b.constU64(0);
        const word = try g.read(g.operand());
        const below_: u22 = @intCast(if (g.below(3) == 0) 1 + g.below(9) else 0);
        const answer: u32 = @intCast(g.below(variables));
        const some = try b.createBlock();
        const both = try b.createBlock();
        const otherwise = if (g.below(2) == 0) both else try b.createBlock();
        try b.writeVar(answer, g.block, zero);
        const holds = if (below_ != 0)
            try b.cmp(.cmp_ult, word, try b.constU64(below_))
        else
            try b.cmp(.cmp_ne, word, zero);
        try b.branch(holds, some, otherwise);
        g.enter(some);
        const known = try b.know(word, if (below_ != 0) .{ .below = below_ } else .{ .nonzero = true });
        try b.writeVar(answer, g.block, if (g.below(3) == 0) try b.add(known, try b.constU64(1)) else known);
        try b.jump(both);
        if (otherwise != both) {
            g.enter(otherwise);
            if (g.below(3) == 0) try g.write(try g.read(g.operand()));
            try b.jump(both);
        }
        g.enter(both);
        const got = try b.readVar(answer, g.block);
        if (g.below(3) != 0) try g.write(try b.select(.u64, try b.cmp(.cmp_eq, got, zero), try b.constU64(7), got));
    }

    /// Whether a word is one of several constants, each asked in a block of its own. What the last of these blocks made
    /// is read where no member was found: in a block of its own, or in a phi right behind the question.
    fn member(g: *Generator) !void {
        const b = g.b;
        const x = if (g.below(3) == 0)
            try g.read(g.operand())
        else
            try b.bitAnd(try g.read(g.operand()), try b.constU64(15));
        const base = ([_]u64{ 0, 0, 1, 1 << 31, 0 -% @as(u64, 30) })[g.below(5)];
        const found = try b.createBlock();
        const both = try b.createBlock();
        const answer: u32 = @intCast(g.below(variables));
        const count = 2 + g.below(4);
        const direct = g.below(2) == 0;
        var asked: Id = undefined;
        var is: Id = undefined;
        var says: Id = x;
        for (0..count) |k| {
            const last = k + 1 == count;
            const next = if (last and direct) both else try b.createBlock();
            // Zero comes first, so the blocks behind it know that the word is not zero.
            const value = base +% if (k == 0) 0 else 1 + g.below(24);
            asked = try b.constU64(value);
            const not = g.below(4) == 0;
            is = try b.cmp(if (not) .cmp_ne else .cmp_eq, x, asked);
            if (last) try b.writeVar(answer, g.block, switch (g.below(4)) {
                0 => asked,
                1 => is,
                2 => says,
                else => try g.read(g.operand()),
            });
            if (not) try b.branch(is, next, found) else try b.branch(is, found, next);
            if (next == both) break;
            g.enter(next);
            if (base == 0 and !last) says = try b.know(x, .{ .nonzero = true });
        }
        if (!direct) {
            try b.writeVar(answer, g.block, try b.add(try b.mul(try g.read(g.operand()), asked), try b.add(is, says)));
            try b.jump(both);
        }
        g.enter(found);
        try b.writeVar(answer, g.block, try g.read(g.operand()));
        try b.jump(both);
        g.enter(both);
    }

    /// A loop around a chain of tests of one word. Arms know the next state, or not, and some jump right to it.
    fn machine(g: *Generator) !void {
        const b = g.b;
        const dispatch = try b.createBlock();
        const exit = try b.createBlock();
        var arms: [4]ssa.BlockId = undefined;
        for (&arms) |*arm| arm.* = try b.createBlock();
        try b.writeVar(fuel, g.block, try b.constU64(1 + g.below(12)));
        try b.writeVar(
            state,
            g.block,
            if (g.below(2) == 0)
                try b.constU64(g.below(5))
            else
                try b.bitAnd(try g.read(g.operand()), try b.constU64(3)),
        );
        // Often a second way into the loop.
        if (g.below(3) == 0) {
            try b.branch(try g.condition(), arms[g.below(arms.len)], dispatch);
        } else {
            try b.jump(dispatch);
        }
        g.enter(dispatch);
        for (arms, 0..) |arm, k| {
            const next = if (k + 1 == arms.len) exit else try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, try b.readVar(state, g.block), try b.constU64(k)), arm, next);
            if (next != exit) g.enter(next);
        }
        for (arms) |arm| {
            g.enter(arm);
            switch (g.below(4)) {
                0 => try g.access(try b.bitAnd(try g.read(g.operand()), try b.constU64(7))),
                1 => try g.again(),
                else => try g.compute(),
            }
            const left = try b.sub(try b.readVar(fuel, g.block), try b.constU64(1));
            try b.writeVar(fuel, g.block, left);
            const on = try b.createBlock();
            try b.branch(left, on, exit);
            g.enter(on);
            try b.writeVar(state, g.block, switch (g.below(4)) {
                0, 1 => try b.constU64(g.below(5)),
                2 => try b.select(.u64, try g.condition(), try b.constU64(g.below(5)), try b.constU64(g.below(5))),
                else => try b.bitAnd(try g.read(g.operand()), try b.constU64(3)),
            });
            try b.jump(if (g.below(4) == 0) arms[g.below(arms.len)] else dispatch);
        }
        g.enter(exit);
    }

    /// An access that stops the program outside of the array.
    fn checked(g: *Generator) !void {
        const b = g.b;
        var index = try g.read(g.operand());
        if (g.below(8) != 0) index = try b.bitAnd(index, try b.constU64(@as(u64, 7) >> @intCast(g.below(3))));
        const inside = try b.createBlock();
        const outside = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, index, try b.constU64(8 - g.below(5) / 4 * g.below(8))), inside, outside);
        g.enter(outside);
        try b.trap();
        g.enter(inside);
        try g.access(index);
    }

    fn branch(g: *Generator) !void {
        const then = try g.b.createBlock();
        const otherwise = try g.b.createBlock();
        const exit = try g.b.createBlock();
        try g.b.branch(try g.condition(), then, otherwise);
        g.open[g.depth] = .{ .kind = .then, .next = otherwise, .exit = exit };
        g.depth += 1;
        g.enter(then);
    }

    fn loop(g: *Generator) !void {
        const b = g.b;
        const header = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        const counter: u32 = counters + g.depth;
        const step = 1 + g.below(2);
        const signed_ = g.below(4) == 0;
        const first = try b.constU64(if (signed_) 0 -% g.below(6) else g.below(3));
        for ([_]u32{ counters, twins }) |which| try b.writeVar(which + g.depth, g.block, first);
        const limit = if (g.below(2) == 0)
            try b.constU64(g.below(12))
        else
            try b.bitAnd(try g.read(g.operand()), try b.constU64(7));
        try b.jump(header);
        g.enter(header);
        try b.branch(
            try b.cmp(
                if (g.below(3) == 0) if (signed_) .cmp_le else .cmp_ule else if (signed_) .cmp_lt else .cmp_ult,
                try b.readVar(counter, header),
                limit,
            ),
            body,
            exit,
        );
        g.open[g.depth] = .{ .kind = .loop, .next = header, .exit = exit, .counter = counter, .step = step };
        g.depth += 1;
        g.loops += 1;
        g.enter(body);
    }

    fn close(g: *Generator) !void {
        const o = &g.open[g.depth - 1];
        if (o.kind == .loop) {
            for ([_]u32{ o.counter, o.counter - counters + twins }) |v| {
                try g.b.writeVar(v, g.block, try g.b.add(try g.b.readVar(v, g.block), try g.b.constU64(o.step)));
            }
            g.loops -= 1;
        }
        try g.b.jump(if (o.kind == .loop) o.next else o.exit);
        if (o.kind == .then) {
            o.kind = .otherwise;
            return g.enter(o.next);
        }
        g.enter(o.exit);
        g.depth -= 1;
    }

    /// Out of a loop or out of the function, on a condition.
    fn leave(g: *Generator) !void {
        const b = g.b;
        const stay = try b.createBlock();
        const at = g.below(@as(u64, g.depth) + 1);
        if (at < g.depth and g.open[at].kind == .loop) {
            try b.branch(try g.condition(), g.open[at].exit, stay);
        } else {
            const out = try b.createBlock();
            try b.branch(try g.condition(), out, stay);
            g.enter(out);
            if (g.below(8) == 0) try b.trap() else try b.ret(try g.read(g.operand()));
        }
        g.enter(stay);
    }
};

test "a random program does the same each time, and a wrong change of one is found" {
    const a = testing.allocator;
    try check(a, 200, struct {
        fn nothing(_: Allocator, _: *ssa.Module) !void {}
    }.nothing);
    var found: usize = 0;
    for (0..100) |seed| {
        var m = try program(a, seed);
        defer m.deinit(a);
        const all = inputs(seed);
        var before: [all.len]?Outcome = undefined;
        var lie: ?ssa.Interp.Lie = null;
        for (all, &before) |input, *o| {
            o.* = try outcome(a, &m, functions - 1, input, &lie);
        }
        // Every comparison with a bound lets one more through.
        for (m.functions.items) |*f| {
            for (f.insts.items(.op)) |*op| {
                if (op.* == .cmp_ult) op.* = .cmp_ule;
            }
        }
        for (all, before) |input, o| {
            const want = o orelse continue;
            // Some of those bounds are what a copy then says of the word.
            if (outcome(a, &m, functions - 1, input, &lie)) |after| {
                const got = after orelse continue;
                if (std.meta.eql(want, got)) continue;
            } else |err| if (err != error.FalseClaim) return err;
            found += 1;
            break;
        }
    }
    try testing.expect(found >= 10);
}
