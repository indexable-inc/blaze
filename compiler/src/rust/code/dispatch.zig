const std = @import("std");
const IdMap = @import("../map.zig").Map;
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const calls = lower.calls;
const places = @import("places.zig");
const eval = @import("eval.zig");
const memory = @import("memory.zig");
const Drop = @FieldType(g.Terminator, "drop");

// Only the owner of the monomorphic instance graph knows which drops
// have been proved trivial. An absent entry is never that proof.
pub const Glue = union(enum) { trivial, item: ty.Ty };
pub const Table = IdMap(ty.Ty, Glue);

pub fn resolve(table: ?*const Table, t: ty.Ty) !Glue {
    const map = table orelse return error.GapDrop;
    return map.get(t) orelse error.GapDropGlue;
}

pub fn emit(c: *lower.Context, d: Drop, opts: calls.Options) !void {
    const s = try c.slot(d.place);
    const glue = try resolve(opts.drops, s.t);
    const target = try c.blockId(d.target);
    if (glue == .item) {
        if (d.unwind != .unreachable_) return error.GapDropUnwind;
        const instances = opts.instances orelse return error.GapInstance;
        const instance = instances.get(glue.item) orelse return error.GapInstance;
        if (instance.location) return error.InvalidDropSignature;
        if (c.ts.tag(instance.signature) != .sig) return error.InvalidSignature;
        const sig = c.ts.get(instance.signature).sig;
        const types = c.ts.items(sig.tys);
        if (sig.abi != .empty or sig.flags.variadic or types.len != 2 or types[0].sort != .ty or types[1].sort != .ty or types[1].term() != ty.Ty.unit) return error.InvalidDropSignature;
        try checkReceiver(c.ts, s.t, types[0].term());
        try places.thinWith(c.ts, types[0].term(), c.records);
        const b = c.b;
        const ptr = try @import("floats.zig").bits(b, try s.address(c), .u64);
        _ = try b.invoke(.{ .direct = instance.id }, .{ .params = &.{.u64}, .result = .void }, &.{ptr});
    }
    try c.b.jump(target);
}

pub fn checkReceiver(ts: ty.Types, t: ty.Ty, receiver: ty.Ty) !void {
    if (ts.tag(receiver) != .ptr) return error.InvalidDropSignature;
    const ptr = ts.get(receiver).ptr;
    if (ptr.ty != t or ptr.mutability != .mut) return error.InvalidDropSignature;
}

pub const Functions = struct {
    by_type: IdMap(ty.Ty, memory.Pointer) = .empty,
    by_address: IdMap(u32, ty.Ty) = .empty,

    pub fn deinit(f: *Functions, a: std.mem.Allocator) void {
        f.by_type.deinit(a);
        f.by_address.deinit(a);
    }
    pub fn reify(f: *Functions, frame: *eval.Frame, dst: eval.Slot, op: g.Operand) !void {
        try calls.checkItem(op);
        const item = switch (op) {
            .constant => |k| k.ty,
            .copy, .move => |p| blk: {
                const src = try frame.place(p);
                try frame.consume(op, src);
                break :blk src.t;
            },
        };
        if (frame.ts.tag(item) != .fn_def or frame.ts.tag(dst.t) != .fn_ptr) return error.GapFunctionItem;
        const slot = try f.by_type.getOrPut(frame.a, item);
        if (!slot.found_existing) {
            const p = try frame.mem.alloc(frame.a, 0, 1);
            try frame.mem.freeze(p);
            slot.value_ptr.* = p;
            try f.by_address.put(frame.a, p.id, item);
        }
        try frame.mem.writePointer(dst.address, 8, slot.value_ptr.*);
    }
    pub fn callee(f: *Functions, frame: *eval.Frame, op: g.Operand) !ty.Ty {
        const src = switch (op) {
            .constant => |k| {
                if (k.value != .zero_sized) return error.GapFunctionItem;
                return k.ty;
            },
            .copy, .move => |p| try frame.place(p),
        };
        if (frame.ts.tag(src.t) == .fn_def) {
            try frame.consume(op, src);
            return src.t;
        }
        if (frame.ts.tag(src.t) != .fn_ptr) return error.GapCallee;
        const ptr = try frame.mem.readPointer(src.address, 8);
        if (ptr.offset != 0) return error.InvalidFunctionAddress;
        try frame.consume(op, src);
        return f.by_address.get(ptr.id) orelse error.InvalidFunctionAddress;
    }
};

test "rust.code drop glue observes fields and mutates the original pointee" {
    const native = @import("native_test.zig");
    const layout = @import("../layout/mod.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const word = ty.Ty.prim(.u64);
    const ptr = try ts.make(.{ .ptr = .{ .ty = word, .mutability = .mut } });
    const record = try ts.make(.{ .adt = .{ .def = .fromRaw(4), .args = .no_args } });
    const receiver = try ts.make(.{ .ptr = .{ .ty = record, .mutability = .mut } });
    const item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(6), .args = .no_args } });
    const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(&.{ .of(.ty, receiver), .of(.ty, .unit) }), .abi = .empty, .flags = .{} } });
    var records: calls.records_api.Table = .{};
    try records.put(a, record, .{ .info = try layout.record(a, &.{ layout.pointer(false, .none), layout.primitive(.u64) }, .{ .c = true }), .fields = &.{ ptr, word }, .c = true });
    var caller = try native.parse(a, "2 u64 u64 u64 u64 u64; 3 copy 1; 4 copy 2; goto 1; 0 copy 1; ret");
    const locals = try a.dupe(g.LocalInfo, caller.locals);
    caller.locals = locals;
    locals[3].ty = ptr;
    locals[4].ty = record;
    const stmts = try a.dupe(g.Statement, caller.statements);
    caller.statements = stmts;
    stmts[0].assign.value = .{ .raw_ref = .{ .mutability = .mut, .place = .of(@fromBackingInt(1)) } };
    stmts[1].assign.value = .{ .aggregate = .{ .kind = .{ .adt = .{ .def = .fromRaw(4), .variant = 0, .args = .no_args } }, .fields = .{ .len = 2 } } };
    caller.operands = &.{ .{ .copy = .of(@fromBackingInt(3)) }, .{ .copy = .of(@fromBackingInt(2)) } };
    const blocks = try a.dupe(g.BlockInfo, caller.blocks);
    caller.blocks = blocks;
    blocks[0].terminator = .{ .drop = .{ .place = .of(@fromBackingInt(4)), .target = @fromBackingInt(1), .unwind = .unreachable_ } };
    var glue = try native.parse(a, "1 u64 u64 u64; 2 copy 1; 2 sub 2 1; ret");
    const args = try a.dupe(g.LocalInfo, glue.locals);
    glue.locals = args;
    args[0].ty = .unit;
    args[1].ty = receiver;
    args[2].ty = ptr;
    const update = try a.dupe(g.Statement, glue.statements);
    glue.statements = update;
    glue.projections = &.{ .deref, .{ .field = .{ .index = 0, .ty = ptr } }, .deref, .{ .field = .{ .index = 1, .ty = word } } };
    update[0].assign.value.use.copy.path.len = 2;
    update[1].assign.place.path.len = 1;
    update[1].assign.value.binary.lhs.copy.path.len = 1;
    update[1].assign.value.binary.rhs.copy.path = .{ .start = 2, .len = 2 };
    var table: Table = .{};
    var instances: calls.Instances = .{};
    var module: ssa.Module = .{};
    const id = try module.addFunction(a, try lower.lowerWith(a, ts, &glue, .{ .records = &records }));
    try instances.put(a, item, .{ .id = id, .signature = sig });
    try std.testing.expectError(error.GapDropGlue, lower.lowerWith(a, ts, &caller, .{ .records = &records, .drops = &table }));
    try table.put(a, record, .{ .item = item });
    const entry = try module.addFunction(a, try lower.lowerWith(a, ts, &caller, .{ .instances = &instances, .records = &records, .drops = &table }));
    var code = try native.publish(a, &module);
    defer code.deinit();
    const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, entry);
    var bodies: eval.Bodies = .{};
    try bodies.put(a, item, &glue);
    var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer scratch.deinit();
    var random = std.Random.DefaultPrng.init(322);
    const rng = random.random();
    for (0..2048) |_| {
        defer _ = scratch.reset(.retain_capacity);
        const x = rng.int(u64);
        const y = rng.int(u64);
        const result = try eval.program(scratch.allocator(), ts, &caller, &.{ x, y }, &bodies, 100, .{ .table = &records, .drops = &table });
        try std.testing.expectEqual(@as(u128, x -% y), result);
        try std.testing.expectEqual(result, @as(u128, run(x, y)));
    }
}

// Each cold shim owns the source location and static payload of one
// assertion. Only the dynamic fields have to cross the call boundary.
pub const Assertions = IdMap(g.Block, ty.Ty);
pub fn assertion(c: *lower.Context, block: g.Block, check: @FieldType(g.Terminator, "assert"), opts: calls.Options) !void {
    if (check.unwind != .unreachable_) return error.GapAssertUnwind;
    const shims = opts.assertions orelse return error.GapAssert;
    const item = shims.get(block) orelse return error.GapAssert;
    const instances = opts.instances orelse return error.GapInstance;
    const instance = instances.get(item) orelse return error.GapInstance;
    if (c.ts.tag(item) != .fn_def or c.ts.tag(instance.signature) != .sig) return error.InvalidAssertSignature;
    const sig = c.ts.get(instance.signature).sig;
    const types = c.ts.items(sig.tys);
    const args: []const g.Operand = switch (check.message) {
        .bounds => |x| &.{ x.len, x.index },
        .misaligned => |x| &.{ x.required, x.found },
        .invalid_enum => |x| &.{x},
        .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed_after_return, .resumed_after_panic, .resumed_after_drop => &.{},
    };
    if (sig.abi != .empty or sig.flags.variadic or types.len != args.len + 1 or types[args.len].sort != .ty or types[args.len].term() != ty.Ty.never) return error.InvalidAssertSignature;
    if (try c.operandType(check.cond) != ty.Ty.bool) return error.InvalidAssertCondition;
    const b = c.b;
    const success = try c.blockId(check.target);
    const failure = try b.createBlock();
    try b.branch(try c.operand(check.cond), if (check.expected) success else failure, if (check.expected) failure else success);
    b.switchToBlock(failure);
    var words: [3]ssa.ValueId = undefined;
    for (args, 0..) |arg, i| {
        const t = try c.operandType(arg);
        if (types[i].sort != .ty or types[i].term() != t) return error.InvalidAssertSignature;
        _ = try lower.Integer.of(c.ts, t);
        words[i] = try c.operand(arg);
    }
    if (instance.location) words[args.len] = try c.callerLocation();
    const n = args.len + @intFromBool(instance.location);
    _ = try b.invoke(.{ .direct = instance.id }, .{ .params = (&[_]ssa.IrType{ .u64, .u64, .u64 })[0..n], .result = .void }, words[0..n]);
    try b.trap();
}

test "rust.code assert shims and diverging calls have no return edge" {
    const native = @import("native_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const word = ty.Ty.prim(.u64);
    const item = try ts.make(.{ .fn_def = .{ .def = .fromRaw(1), .args = .no_args } });
    const sig = try ts.make(.{ .sig = .{ .abi = .empty, .flags = .{}, .tys = try ts.list(&.{ .of(.ty, word), .of(.ty, word), .of(.ty, ty.Ty.never) }) } });
    var shim = try native.parse(a, "2 u64 u64 u64; ret");
    const inputs = try a.dupe(g.LocalInfo, shim.locals);
    shim.locals = inputs;
    inputs[0].ty = ty.Ty.never;
    try std.testing.expectError(error.ReturnFromNever, lower.lower(a, ts, &shim));
    const cold = try a.dupe(g.BlockInfo, shim.blocks);
    shim.blocks = cold;
    cold[0].terminator = .unreachable_;
    var module: ssa.Module = .{};
    const id = try module.addFunction(a, try lower.lower(a, ts, &shim));
    var instances: calls.Instances = .{};
    try instances.put(a, item, .{ .id = id, .signature = sig });
    var assertions: Assertions = .{};
    try assertions.put(a, .entry, item);
    const opts: calls.Options = .{ .assertions = &assertions, .instances = &instances };
    var caller = try native.parse(a, "2 u64 u64 u64 bool u64; 3 lt 1 2; goto 1; 0 sub 2 1; ret; ret");
    const locals = try a.dupe(g.LocalInfo, caller.locals);
    caller.locals = locals;
    locals[4].ty = ty.Ty.never;
    const blocks = try a.dupe(g.BlockInfo, caller.blocks);
    caller.blocks = blocks;
    const x: g.Operand = .{ .copy = .of(@fromBackingInt(1)) };
    const y: g.Operand = .{ .copy = .of(@fromBackingInt(2)) };
    caller.operands = &.{ x, y };
    blocks[2].terminator = .{ .call = .{ .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } }, .args = .{ .len = 2 }, .dest = .of(@fromBackingInt(4)), .target = null, .unwind = .unreachable_ } };
    blocks[0].terminator = .{ .assert = .{ .cond = .{ .copy = .of(@fromBackingInt(3)) }, .expected = true, .target = @fromBackingInt(1), .message = .{ .bounds = .{ .len = y, .index = x } }, .unwind = .unreachable_ } };
    try std.testing.expectError(error.GapAssert, lower.lower(a, ts, &caller));
    try std.testing.expectError(error.AssertionFailed, eval.eval(a, ts, &caller, &.{ 2, 1 }));
    const entry = try module.addFunction(a, try lower.lowerWith(a, ts, &caller, opts));
    var code = try native.publish(a, &module);
    defer code.deinit();
    const run = try code.getFn(*const fn (u64, u64) callconv(.c) u64, entry);
    var rand = std.Random.DefaultPrng.init(173);
    const rng = rand.random();
    for (0..2048) |_| {
        const i = rng.int(u32);
        const n = @as(u64, rng.int(u32)) + i + 1;
        try std.testing.expectEqual(try eval.eval(a, ts, &caller, &.{ i, n }), @as(u128, run(i, n)));
    }
    var bodies: eval.Bodies = .{};
    try bodies.put(a, item, &shim);
    blocks[0].terminator = .{ .goto = @fromBackingInt(2) };
    try std.testing.expectError(error.UnreachableExecuted, eval.evalProgram(a, ts, &caller, &.{ 1, 2 }, &bodies, 50));
}

/// Add the coordinator's reduced program as a call to expectSource. Supply
/// an f() -> i32 and any additional declarations its body needs.
pub fn expectSource(source: []const u8, expected: i32) !void {
    return expectEdition(source, expected, .rust2024);
}

pub fn expectEdition(source: []const u8, expected: i32, edition: Edition) !void {
    const mono = @import("../mono/mod.zig");
    return expect(mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?], source, expected, edition);
}

/// `prefix` declares the lang items.
pub fn expectProgram(prefix: []const u8, source: []const u8, expected: i32) !void {
    return expect(prefix, source, expected, .rust2024);
}

const Edition = @import("../ids.zig").Edition;
fn expect(prefix: []const u8, source: []const u8, expected: i32, edition: Edition) !void {
    const mono = @import("../mono/mod.zig");
    const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{ f() }";
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    errdefer std.debug.print("source {s} fault {?s}\n", .{ source, product.fault });
    try mono.singleEdition(a, try std.mem.concat(a, u8, &.{ prefix, source, entry }), null, &product, edition);
    var code = try @import("native_test.zig").publish(a, &product.module);
    defer code.deinit();
    const run = try code.getFn(*const fn () callconv(.c) i32, 0);
    try std.testing.expectEqual(expected, run());
}

test "rust.code reify a function item from a lowered source program" {
    try expectSource("fn leaf()->i32 {37} fn f()->i32{let p:fn()->i32=leaf; p()}", 37);
    try expectSource("fn leaf()->i32 {41} fn pass(p:fn()->i32)->fn()->i32{p} fn f()->i32{pass(leaf)()}", 41);
}

test "rust.code an assignment inside another value ends the old one first" {
    const prefix = "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} struct R(*mut i32,i32); impl Drop for R{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1}}} struct W<T>{a:T,b:i32} struct G<T>{a:T} impl<T> Drop for G<T>{fn drop(&mut self){}} ";
    inline for (.{
        // Behind a reference, then the owner.
        .{ "fn put<T>(x:&mut T,y:T){*x=y} fn g(n:*mut i32){let mut x=R(n,1); put(&mut x,R(n,2));}", 12 },
        .{ "fn put<T>(x:&mut W<T>,y:T){x.a=y} fn g(n:*mut i32){let mut x=W{a:R(n,1),b:0}; put(&mut x,R(n,2));}", 12 },
        // In a value with a destructor.
        .{ "fn g(n:*mut i32){let mut x=G{a:R(n,1)}; x.a=R(n,2);}", 12 },
        // Moved out first, so there is nothing to end.
        .{ "fn g(n:*mut i32){let mut x=W{a:R(n,1),b:0}; let y=x.a; x.a=R(n,2);}", 12 },
        .{ "fn take<T>(x:W<T>)->T{x.a} fn g(n:*mut i32){let y=take(W{a:R(n,3),b:0}); R(n,4);}", 43 },
    }) |row| try expectSource(prefix ++ row[0] ++ " fn f()->i32{let mut n=0; g(&raw mut n); n}", row[1]);
}

test "rust.code patterns with alternatives, nested bindings and slice rests run" {
    const prefix = "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} enum O{A(i32),B(i32),C} ";
    inline for (.{
        .{ "fn g(x:O)->i32{match x{O::A(y)|O::B(y)=>y,O::C=>5}} fn f()->i32{g(O::A(100))+g(O::B(20))+g(O::C)}", 125 },
        .{ "fn g(x:i32,y:i32)->i32{match (x,y){(1,z)|(z,1)=>z,_=>0}} fn f()->i32{g(1,40)+g(2,1)+g(3,3)}", 42 },
        .{ "fn g(x:i32)->i32{match x{-5..=-2=>1,-1=>2,y@(3|4)=>y*10,_=>0}} fn f()->i32{g(-5)+g(-1)+g(4)+g(-6)}", 43 },
        .{ "fn g(x:&[i32])->i32{match x{[a,m@..,b]=>*a+*b+g(m),[a]=>*a*100,[]=>0}} fn f()->i32{g(&[1,2,3,4,5])}", 312 },
    }) |row| try expectSource(prefix ++ row[0], row[1]);
}

test "rust.code closures over parts of a place run" {
    const prefix = "#[lang=\"drop\"] trait Dispose {} struct V{a:i32,b:(i32,i32)} fn once<F:FnOnce()->i32>(f:F)->i32{f()} ";
    const mono = @import("../mono/mod.zig");
    const callable = mono.closure_fixture[0..comptime std.mem.indexOf(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?];
    inline for (.{
        .{ "fn g(s:&mut V)->i32{let mut k=||{s.b.1+=s.a; s.b.0}; k()+k()} fn f()->i32{let mut v=V{a:3,b:(10,1)}; let r=g(&mut v); r+v.b.1}", 27 },
        .{ "fn g(s:&V)->i32{let k=||{let h=||s.a*s.b.1; h()+s.b.0}; k()} fn f()->i32{g(&V{a:3,b:(10,4)})}", 22 },
        .{ "fn g(s:&V)->i32{once(move||s.a+once(||s.b.1))} fn f()->i32{g(&V{a:3,b:(10,4)})}", 7 },
    }) |row| try expectProgram(callable, prefix ++ row[0], row[1]);
}

test "rust.code borrowed constants, struct updates and repeated constants run" {
    const prefix = "#[lang=\"copy\"] trait Copy{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} struct W(i32); enum E{A,B(i32),C{x:W}} ";
    inline for (.{
        .{ "fn g()->&'static [E;3]{&[E::A,E::B(3),E::C{x:W(-1)}]} fn v(e:&E)->i32{match e{E::A=>10,E::B(n)=>*n,E::C{x}=>x.0}} fn f()->i32{let [a,b,c]=g(); v(a)+v(b)+v(c)}", 12 },
        .{ "struct P{a:W,b:W,c:i32} fn g(p:P)->P{P{b:W(5),..p}} fn f()->i32{let p=g(P{a:W(1),b:W(20),c:300}); p.a.0+p.b.0+p.c}", 306 },
        .{ "fn f()->i32{const N:W=W(4); let [a,_,c]=[N;3]; a.0+c.0}", 8 },
    }) |row| try expectSource(prefix ++ row[0], row[1]);
}

pub fn throughTemporary(a: std.mem.Allocator, ts: ty.Types, native_caller: *g.Body, item: ty.Ty, sig: ty.Sig) !void {
    const origin = native_caller.locals[0].origin;
    const ptr = try ts.make(.{ .fn_ptr = .{ .regions = 0, .sig = sig } });
    const temp: g.Place = .of(@fromBackingInt(3));
    const blocks = try a.dupe(g.BlockInfo, native_caller.blocks);
    const local: g.Place = .of(@fromBackingInt(4));
    native_caller.locals = try std.mem.concat(a, g.LocalInfo, &.{ native_caller.locals, &.{ .{ .ty = ptr, .mutable = false, .origin = origin }, .{ .ty = item, .mutable = false, .origin = origin } } });
    native_caller.statements = try a.dupe(g.Statement, &.{
        .{ .assign = .{ .place = local, .value = .{ .use = blocks[0].terminator.call.callee } } },
        .{ .assign = .{ .place = temp, .value = .{ .cast = .{ .kind = .reify_fn, .value = .{ .move = local }, .ty = ptr } } } },
    });
    native_caller.statement_origins = try a.dupe(@TypeOf(origin), &.{ origin, origin });
    blocks[0].statements.len = 2;
    blocks[0].terminator.call.callee = .{ .copy = temp };
    native_caller.blocks = blocks;
}
