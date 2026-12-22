//! How a value of a type travels: in no register, one, two, or behind an address.
//! Locals, stores, arguments and results all ask `classify`, so they cannot disagree.
const std = @import("std");
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("lower.zig");
const records = @import("records.zig");
const enums = @import("enums.zig");
const places = @import("places.zig");
const slices = @import("slices.zig");
const floats = @import("floats.zig");
const arrays = @import("arrays.zig");
const atomic = @import("atomic.zig");
const layout = @import("../layout/mod.zig");
pub const Pair = @import("wide.zig").Pair;
const C = lower.Context;
const V = ssa.ValueId;

pub const Class = enum { none, word, pair, memory };

/// Words hold a float only when the type itself is a float. Record and
/// tuple words are integer bits.
pub const Value = union(Class) { none, word: V, pair: Pair, memory: V };

/// No bytes: `()`, and `!`, which has no value that could be read or written.
pub fn empty(t: ty.Ty) bool {
    return t == ty.Ty.unit or t == ty.Ty.never;
}

pub fn classify(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) !Class {
    if (empty(t)) return .none;
    switch (ts.tag(t)) {
        .fn_def => return .none,
        .array => {
            _ = try arrays.shape(ts, table, t);
            return .memory;
        },
        .tuple => {
            return if (registerTuple(ts, table, t)) .pair else .memory;
        },
        .adt, .closure => {
            const rec = try records.lookup(table, t);
            if (rec.emptyRecord()) return .none;
            if (rec.enumeration) |e| return if (e.memory) .memory else if (e.words() == 2) .pair else .word;
            if (!rec.scalars(ts)) return .memory;
            return if (rec.fields.len == 1) .word else .pair;
        },
        else => {},
    }
    if (slices.fat(ts, table, t) or lower.wide(t)) return .pair;
    _ = try places.width(ts, t, table);
    return .word;
}

pub fn inMemory(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) !bool {
    return switch (ts.tag(t)) {
        .array, .tuple, .adt, .closure => try classify(ts, table, t) == .memory,
        else => false,
    };
}

/// Two integers or thin pointers, or the result of a checked wide operation.
pub fn registerTuple(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) bool {
    const fields = ts.items(ts.get(t).tuple.elems);
    if (fields.len != 2) return false;
    if (lower.wide(fields[0].term())) return fields[1].term() == ty.Ty.bool;
    for (fields) |field| {
        const elem = field.term();
        if (places.pointer(ts, elem)) places.thinWith(ts, elem, table) catch return false;
        if (!registerField(ts, elem, 8)) return false;
    }
    return true;
}
/// A pointer that takes 8 bytes has no metadata.
pub fn registerField(ts: ty.Types, t: ty.Ty, size: u64) bool {
    if (places.pointer(ts, t)) return size == 8;
    return if (lower.Integer.of(ts, t)) |_| true else |_| false;
}
fn threeWords(ts: ty.Types, t: ty.Ty) bool {
    return ts.tag(t) == .tuple and lower.wide(ts.items(ts.get(t).tuple.elems)[0].term());
}

pub fn read(c: *C, op: g.Operand) !Value {
    const t = try c.operandType(op);
    const class = try classify(c.ts, c.records, t);
    if (class == .none) {
        if (op == .constant and op.constant.value != .zero_sized and try lower.constants.find(c.pool, op.constant) == null) return error.GapConstant;
        return .none;
    }
    if (!composite(c.ts, t)) {
        if (class == .word) return .{ .word = try c.operand(op) };
        if (lower.wide(t)) return .{ .pair = try c.pair(op) };
        if (op == .constant) return .{ .pair = try lower.constants.literalSlice(c, op.constant) };
        return .{ .pair = try (try slices.source(c, op)).readPair(c) };
    }
    const s = switch (op) {
        .copy, .move => |p| try c.slot(p),
        .constant => |k| {
            if (class != .memory and threeWords(c.ts, t)) return error.GapWideTuple;
            const base = try lower.constants.composite(c, k);
            return if (class == .memory) .{ .memory = base } else load(c, t, base);
        },
    };
    if (class == .memory) return .{ .memory = try s.address(c) };
    if (threeWords(c.ts, t)) return error.GapWideTuple;
    if (s.projected()) return load(c, t, try s.address(c));
    const lo = try c.read(s.id);
    return if (class == .word) .{ .word = lo } else .{ .pair = .{ .lo = lo, .hi = try c.read(s.id + 1) } };
}

fn composite(ts: ty.Types, t: ty.Ty) bool {
    return switch (ts.tag(t)) {
        .adt, .closure, .tuple, .array => true,
        else => false,
    };
}

fn load(c: *C, t: ty.Ty, base: V) !Value {
    if (!composite(c.ts, t)) {
        if (slices.fat(c.ts, c.records, t) or lower.wide(t)) return .{ .pair = .{ .lo = try c.b.load64(base, 0), .hi = try c.b.load64(base, 8) } };
        return .{ .word = try (try places.Home.init(c, t, base, 0)).load(c.b) };
    }
    if (c.ts.tag(t) == .tuple) {
        const info = (try records.lookup(c.records, t)).info;
        const fields = c.ts.items(c.ts.get(t).tuple.elems);
        var parts: [2]V = undefined;
        for (fields, info.offsets, &parts) |f, off, *v| v.* = try (try places.Home.init(c, f.term(), base, @intCast(off))).load(c.b);
        return .{ .pair = .{ .lo = parts[0], .hi = parts[1] } };
    }
    const rec = try records.lookup(c.records, t);
    if (rec.enumeration) |e| {
        const v = try enums.load(c, e, base);
        return if (e.words() == 2) .{ .pair = v } else .{ .word = v.lo };
    }
    const lo = try (try records.fieldHome(c, rec, base, 0)).load(c.b);
    if (rec.fields.len == 1) return .{ .word = lo };
    return .{ .pair = .{ .lo = lo, .hi = try (try records.fieldHome(c, rec, base, 1)).load(c.b) } };
}

pub fn put(c: *C, dest: places.Slot, value: Value) !void {
    if (dest.projected() or value == .memory) return store(c, dest.t, try dest.address(c), 0, value);
    switch (value) {
        .none => {},
        .word => |v| if (records.nominal(c.ts, dest.t)) try c.write(dest.id, v) else try dest.put(c, v),
        .pair => |p| {
            try c.write(dest.id, p.lo);
            try c.write(dest.id + 1, p.hi);
        },
        .memory => unreachable,
    }
}

pub fn store(c: *C, t: ty.Ty, at: V, offset: u64, value: Value) !void {
    if (value == .none) return;
    const base = if (offset == 0) at else try c.b.add(at, try c.b.constU64(offset));
    const tag = c.ts.tag(t);
    switch (value) {
        .none => unreachable,
        .memory => |src| {
            const info = if (tag == .array) try arrays.shape(c.ts, c.records, t) else (try records.lookup(c.records, t)).info;
            if (info.class == .vector) return @import("vectors.zig").copy(c, base, src, info.size);
            return arrays.copyBytes(c, base, src, info.size);
        },
        .word => |v| {
            if (tag != .adt and tag != .closure) return (try places.Home.init(c, t, base, 0)).store(c.b, v);
            const rec = try records.lookup(c.records, t);
            if (rec.enumeration) |e| return enums.store(c, e, base, .{ .lo = v, .hi = ssa.NONE });
            return (try records.fieldHome(c, rec, base, 0)).store(c.b, v);
        },
        .pair => |p| {
            const rec = switch (tag) {
                .adt, .closure, .tuple => try records.lookup(c.records, t),
                else => {
                    try c.b.store64(base, p.lo, 0);
                    return c.b.store64(base, p.hi, 8);
                },
            };
            if (threeWords(c.ts, t)) return error.GapWideTuple;
            if (rec.enumeration) |e| return enums.store(c, e, base, p);
            for ([_]V{ p.lo, p.hi }, 0..) |v, i| {
                const home = if (tag == .tuple) try places.Home.init(c, rec.fields[i], base, @intCast(rec.info.offsets[i])) else try records.fieldHome(c, rec, base, i);
                try home.store(c.b, v);
            }
        },
    }
}

/// Fill the fields of a memory record, tuple or enum variant. Every operand is read before the first store,
/// and an operand that may overlap the destination is copied out first.
pub fn aggregate(c: *C, dest: places.Slot, ops: []const g.Operand, fields: []const ty.Ty, offsets: []const u64) !void {
    if (ops.len != fields.len or offsets.len != fields.len) return error.InvalidRecord;
    const held = try c.b.allocator.alloc(Value, ops.len);
    defer c.b.allocator.free(held);
    for (ops, fields, held) |op, t, *v| {
        if (try c.operandType(op) != t) return error.InvalidField;
        v.* = try read(c, op);
        if (v.* != .memory) continue;
        const src = switch (op) {
            .copy, .move => |p| try c.slot(p),
            .constant => continue,
        };
        if (dest.derefs == 0 and src.derefs == 0 and src.id / lower.stride != dest.id / lower.stride) continue;
        const info = if (c.ts.tag(t) == .array) try arrays.shape(c.ts, c.records, t) else (try records.lookup(c.records, t)).info;
        const temp = try reserve(c, info);
        try arrays.copyBytes(c, temp, v.memory, info.size);
        v.* = .{ .memory = temp };
    }
    const base = try dest.address(c);
    for (held, fields, offsets) |v, t, off| try store(c, t, base, off, v);
}

pub fn layoutOf(ts: ty.Types, table: ?*const records.Table, t: ty.Ty) !layout.Layout {
    if (empty(t)) return .{};
    return switch (ts.get(t)) {
        .prim => |p| layout.primitive(p),
        .fn_def => .{},
        .array => arrays.shape(ts, table, t),
        .adt, .closure => (try records.lookup(table, t)).info,
        .tuple => (try records.lookup(table, t)).info,
        else => if (slices.fat(ts, table, t)) .{ .size = 16, .alignment = 8 } else blk: {
            const n = try places.width(ts, t, table);
            break :blk .{ .size = n, .alignment = n };
        },
    };
}

/// Read one type's bytes as another type of the same size.
pub fn transmute(c: *C, dest: places.Slot, op: g.Operand) !void {
    const t = try c.operandType(op);
    const from = try layoutOf(c.ts, c.records, t);
    const to = try layoutOf(c.ts, c.records, dest.t);
    if (from.size != to.size) return error.InvalidTransmuteSize;
    const value = try read(c, op);
    const class = try classify(c.ts, c.records, dest.t);
    if (class == .none or value == .none) return;
    if (!composite(c.ts, t) and !composite(c.ts, dest.t) and value == class) return switch (value) {
        .word => |v| dest.put(c, try floats.bits(c.b, v, floats.kind(dest.t) orelse .u64)),
        else => put(c, dest, value),
    };
    const base = if (value == .memory) value.memory else blk: {
        const temp = try reserve(c, .{ .size = from.size, .alignment = @max(from.alignment, to.alignment) });
        try store(c, t, temp, 0, value);
        break :blk temp;
    };
    try put(c, dest, if (class == .memory) .{ .memory = base } else try load(c, dest.t, base));
}

fn unitType(size: u64) !ssa.IrType {
    return switch (size) {
        1 => .u8,
        2 => .u16,
        4 => .u32,
        8 => .u64,
        else => error.InvalidScalarWidth,
    };
}

/// Whether one access moves the whole value.
fn single(c: *C, t: ty.Ty, info: layout.Layout) !bool {
    return !composite(c.ts, t) and try classify(c.ts, c.records, t) == .word and info.size <= info.alignment;
}

/// The aligned accesses that together cover a volatile value.
const Units = struct {
    size: u32,
    count: u64,
    type: ssa.IrType,
    fn of(info: layout.Layout) !Units {
        const size = @min(info.alignment, 8);
        if (info.size / size > 64) return error.GapVolatileSize;
        return .{ .size = size, .count = info.size / size, .type = try unitType(size) };
    }
};

/// An ordered access is the one kind that no pass removes, repeats, splits or merges.
pub fn readVolatile(c: *C, dest: places.Slot, ptr: V) !void {
    const info = try layoutOf(c.ts, c.records, dest.t);
    if (info.size == 0) return;
    const b = c.b;
    if (try single(c, dest.t, info)) {
        const unit = try unitType(info.size);
        const v = try atomic.widen(b, unit, try b.atomicLoad(unit, ptr));
        return dest.put(c, try floats.bits(b, v, floats.kind(dest.t) orelse .u64));
    }
    const units: Units = try .of(info);
    const temp = try reserve(c, info);
    for (0..units.count) |i| {
        const at: u32 = @intCast(i * units.size);
        const v = try b.atomicLoad(units.type, try b.add(ptr, try b.constU64(at)));
        try (places.Home{ .base = temp, .offset = at, .size = @intCast(units.size) }).store(b, v);
    }
    try put(c, dest, if (try classify(c.ts, c.records, dest.t) == .memory) .{ .memory = temp } else try load(c, dest.t, temp));
}

pub fn writeVolatile(c: *C, t: ty.Ty, ptr: V, op: g.Operand) !void {
    const info = try layoutOf(c.ts, c.records, t);
    const value = try read(c, op);
    if (info.size == 0) return;
    const b = c.b;
    if (try single(c, t, info)) return b.atomicStore(try unitType(info.size), ptr, if (floats.kind(t) != null) try floats.bits(b, value.word, .u64) else value.word);
    const units: Units = try .of(info);
    const base = if (value == .memory) value.memory else blk: {
        const temp = try reserve(c, info);
        try store(c, t, temp, 0, value);
        break :blk temp;
    };
    for (0..units.count) |i| {
        const at: u32 = @intCast(i * units.size);
        const v = try (places.Home{ .base = base, .offset = at, .size = @intCast(units.size) }).load(b);
        try b.atomicStore(units.type, try b.add(ptr, try b.constU64(at)), v);
    }
}

pub fn reserve(c: *C, info: layout.Layout) !V {
    if (info.metadata != .none) return error.GapUnsizedLocal;
    if (info.size > std.math.maxInt(u24)) return error.FrameTooLarge;
    // A borrow of a zero-sized value still needs an address.
    if (info.alignment <= 16) return c.b.stackAlloc(@intCast(@max(1, info.size)), info.alignment);
    // The frame itself is only 16-byte aligned.
    const spare: u64 = info.alignment - 16;
    if (info.size + spare > std.math.maxInt(u24)) return error.FrameTooLarge;
    const raw = try c.b.stackAlloc(@intCast(@max(1, info.size) + spare), 16);
    return c.b.bitAnd(try c.b.add(raw, try c.b.constU64(info.alignment - 1)), try c.b.constU64(~@as(u64, info.alignment - 1)));
}

test "rust.code aggregates of every layout" {
    const dispatch = @import("dispatch.zig");
    const mono = @import("../mono/mod.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const traits = "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose {} #[lang=\"panic_bounds_check\"] fn bounds(i:usize,n:usize)->!{loop{}} ";
    const turn = "#[rustc_intrinsic] unsafe fn transmute<T,U>(x:T)->U; unsafe fn turn<T,U>(x:T)->U{unsafe{transmute(x)}} ";
    const shape = "enum Shape{Dot,Rect(i32,i32,bool),Ball{r:u64}} ";
    const area_fn = "fn area(s:&Shape)->i32{match s{Shape::Dot=>1,Shape::Rect(w,h,b)=>if *b {*w * *h} else {0},Shape::Ball{r}=>*r as i32}} ";
    var failed: usize = 0;
    const three = "struct P { a:u32, b:u32, c:i32 } ";
    const mixed = "struct M { a:u8, b:u64, c:u16, d:i32 } ";
    const nest = "struct T(u32,u8); struct N { t:T, q:u64, m:M } " ++ mixed;
    const make = "fn make(d:i32)->N{N{t:T(1,2),q:3,m:M{a:4,b:5,c:6,d}}} ";
    for ([_][]const u8{
        three ++ "fn make(c:i32)->P{P{a:1,b:2,c}} fn f()->i32{make(37).c}",
        three ++ "fn pass(p:P)->P{p} fn f()->i32{pass(P{a:1,b:2,c:37}).c}",
        three ++ "fn get(p:&P)->i32{p.c} fn f()->i32{let p=P{a:1,b:2,c:37}; get(&p)}",
        three ++ "fn put(p:&mut P,v:P){*p=v;} fn f()->i32{let mut p=P{a:1,b:2,c:3}; put(&mut p,P{a:1,b:2,c:37}); p.c}",
        three ++ "fn set(p:&mut P){p.c=37;} fn f()->i32{let mut p=P{a:1,b:2,c:3}; set(&mut p); p.c}",
        mixed ++ "fn f()->i32{let m=M{a:4,b:5,c:6,d:37}; let n=m; n.d}",
        nest ++ make ++ "fn f()->i32{make(37).m.d}",
        nest ++ make ++ "fn f()->i32{let n=make(37); let m=n.m; m.d}",
        nest ++ make ++ "fn get(n:&N)->i32{n.m.d} fn f()->i32{get(&make(37))}",
        nest ++ make ++ "fn put(n:&mut N,t:T){n.t=t; n.m.d=37;} fn f()->i32{let mut n=make(1); put(&mut n,T(8,9)); n.m.d}",
        // The evaluator builds the same shapes.
        three ++ "const fn make(c:i32)->P{P{a:1,b:2,c}} const K:i32=make(37).c; fn f()->i32{K}",
        nest ++ "const " ++ make ++ "const K:i32=make(37).m.d; fn f()->i32{K}",
        "const fn make(c:i32)->(u8,(u64,i32,u8)){(1,(2,c,3))} const K:i32=(make(37).1).1; fn f()->i32{K}",
        "enum E{A,B(i32)} const fn get(e:E)->i32{match e{E::A=>1,E::B(n)=>n}} const K:i32=get(E::B(37)); fn f()->i32{K}",
        // A callee that changes its argument must not reach the caller's copy.
        "struct K{a:i32,b:i32,c:i32} fn eat(mut k:K)->i32{k.c=1; k.c} fn f()->i32{let k=K{a:0,b:0,c:36}; let n=K{a:0,b:0,c:k.c}; eat(k) + n.c}",
        "fn make(c:i32)->(u32,u8,i32){(1,2,c)} fn f()->i32{make(37).2}",
        "fn make(c:i32)->(u8,(u64,i32,u8)){(1,(2,c,3))} fn f()->i32{let t=make(37); let u=t.1; u.1}",
        "fn get(t:&(u8,i32))->i32{t.1} fn f()->i32{let t=(1u8,37); get(&t)}",
        "struct A{n:u8,a:[i32;5]} fn at(a:&A,i:usize)->i32{a.a[i]} fn f()->i32{at(&A{n:1,a:[1,2,3,37,5]},3)}",
        "struct S{n:u8,p:*const i32} fn get(s:S)->i32{unsafe{*s.p}} fn f()->i32{let x=37; let p:*const i32=&x; get(S{n:1,p})}",
        "struct Z{s:*const [i32],n:i32} fn at(z:&Z)->i32{unsafe{(*z.s)[1]}} fn f()->i32{let a=[1,37]; let s:&[i32]=&a; let s:*const [i32]=s; at(&Z{s,n:0})}",
        "enum E{A,B(i32),C} fn get(e:&E)->i32{match e{E::A=>1,E::B(n)=>*n,E::C=>2}} fn f()->i32{let e=E::B(37); get(&e)}",
        "enum E{A,B(i32),C} struct H{n:u8,m:u64,e:E} fn get(h:&H)->i32{match h.e{E::A=>1,E::B(_)=>2,E::C=>37}} fn f()->i32{let mut h=H{n:1,m:2,e:E::B(3)}; h.e=E::C; get(&h)}",
        "enum E{A,B(bool)} struct H{n:u8,m:u64,e:E} fn get(h:H)->i32{match h.e{E::A=>1,E::B(b)=>if b {37} else {2}}} fn f()->i32{get(H{n:1,m:2,e:E::B(true)})}",
        "enum O{N,S(fn()->i32)} fn x()->i32{30} fn get(o:O)->i32{match o{O::N=>7,O::S(p)=>p()}} fn f()->i32{get(O::S(x))+get(O::N)}",
        shape ++ area_fn ++ "fn f()->i32{area(&Shape::Rect(5,7,true))+area(&Shape::Dot)+area(&Shape::Ball{r:1})}",
        shape ++ area_fn ++ "fn pass(s:Shape)->Shape{s} fn f()->i32{area(&pass(Shape::Rect(5,7,true)))+area(&pass(Shape::Ball{r:2}))}",
        shape ++ area_fn ++ "fn grow(s:&mut Shape){match s{Shape::Dot=>{*s=Shape::Ball{r:9};},Shape::Rect(w,_,_)=>{*w=6;},Shape::Ball{r}=>{*r=4;}}} fn f()->i32{let mut a=Shape::Rect(5,5,true); grow(&mut a); let mut b=Shape::Ball{r:1}; grow(&mut b); let mut d=Shape::Dot; grow(&mut d); area(&a)+area(&b)+area(&d)-6}",
        shape ++ "const " ++ area_fn ++ "const K:i32=area(&Shape::Rect(5,7,true))+area(&Shape::Dot)+area(&Shape::Ball{r:1}); fn f()->i32{K}",
        "enum R{Good(i32),Bad(i32)} fn go(n:i32)->R{if n>0 {R::Good(n)} else {R::Bad(n)}} fn get(r:R)->i32{match r{R::Good(n)=>n,R::Bad(n)=>n-1}} fn f()->i32{get(go(38))+get(go(0))}",
        "enum Maybe<T>{No,Yes(T)} struct P{a:u32,b:u64,c:i32} fn get(m:Maybe<P>)->i32{match m{Maybe::No=>7,Maybe::Yes(p)=>p.c}} fn f()->i32{get(Maybe::Yes(P{a:1,b:2,c:30}))+get(Maybe::No)}",
        // The tag is the bool's spare values, four bytes into the value.
        "enum W{A(u32,bool),B,C} fn get(w:W)->i32{match w{W::A(_,b)=>if b {30} else {1},W::B=>5,W::C=>2}} fn f()->i32{get(W::A(9,true))+get(W::B)+get(W::C)}",
        "enum In{X(i32),Y(u8)} enum Out{P(In),Q,S} fn get(o:&Out)->i32{match o{Out::P(In::X(n))=>*n,Out::P(In::Y(_))=>1,Out::Q=>2,Out::S=>3}} fn f()->i32{get(&Out::P(In::X(31)))+get(&Out::P(In::Y(8)))+get(&Out::Q)+get(&Out::S)}",
        "struct P{a:u32,b:u64,c:i32} enum E{A(*const P,u8),B} fn get(e:&E)->i32{match e{E::A(p,_)=>unsafe{(**p).c},E::B=>1}} fn f()->i32{let p=P{a:1,b:2,c:36}; get(&E::A(&p,3))+get(&E::B)}",
        "enum Never{} enum R{Good(i32),Bad(Never)} fn get(r:R)->i32{match r{R::Good(n)=>n,R::Bad(_)=>1}} fn f()->i32{get(R::Good(37))}",
        "enum U{A(()),B} fn get(u:U)->i32{match u{U::A(_)=>30,U::B=>7}} fn f()->i32{get(U::A(()))+get(U::B)}",
        "enum L{A([i32;3],u8),B(i64)} fn get(l:&L,i:usize)->i32{match l{L::A(a,_)=>a[i],L::B(_)=>0}} fn f()->i32{get(&L::A([1,37,3],2),1)+get(&L::B(5),0)}",
        // Only the pointer, or only the outer record, names the inner type.
        "struct In{a:u64,b:u32,c:i32} struct Out{n:u8,i:In} fn pass(o:&Out)->&Out{o} fn get(o:&Out)->i32{o.i.c} fn make(c:i32)->Out{Out{n:1,i:In{a:2,b:3,c}}} fn f()->i32{let mut a=make(1); a=make(37); get(pass(&a))}",
        "struct In{a:u64,c:i32} impl In{fn get(&self)->i32{self.c} fn set(&mut self,c:i32){self.c=c;}} struct Out{n:u64,i:In} fn go(o:&mut Out)->i32{o.i.set(37); o.i.get()} fn f()->i32{let mut o=Out{n:1,i:In{a:2,c:3}}; go(&mut o)}",
        turn ++ "struct A{x:u32,y:u32,z:u32} struct B{b:[u8;12]} fn f()->i32{let b:B=unsafe{turn(A{x:1,y:37,z:3})}; b.b[4] as i32}",
        turn ++ "struct A{x:u32,y:i32} fn f()->i32{let n:u64=unsafe{turn(A{x:1,y:37})}; let a:A=unsafe{turn(n)}; a.y+(n as i32)-1}",
        turn ++ "struct A{a:u64,b:u64} fn f()->i32{let n:u128=unsafe{turn(A{a:30,b:7})}; let a:A=unsafe{turn(n)}; (a.a+a.b) as i32}",
        turn ++ "enum M{N,S(fn()->i32)} fn x()->i32{37} fn f()->i32{let p:fn()->i32=x; let m:M=unsafe{turn(p)}; match m{M::N=>1,M::S(p)=>p()}}",
        turn ++ "fn f()->i32{let c:char=unsafe{turn(37u32)}; let b:bool=unsafe{turn(1u8)}; if b {c as i32} else {0}}",
        "fn stop()->!{loop{}} fn get(b:bool)->i32{if b {37} else {stop()}} fn f()->i32{get(true)}",
        "enum M{N,S((i32,u8))} fn stop()->!{loop{}} fn get(m:M)->(i32,u8){match m{M::S(t)=>t,M::N=>stop()}} fn f()->i32{get(M::S((37,1))).0}",
        turn ++ "struct W{n:u32,s:[i32]} fn wide(a:&[i32;3])->&W{unsafe{turn((a,2usize))}} fn last(w:&W)->i32{match &w.s {[_,x]=>*x,_=>0}} fn f()->i32{last(wide(&[1,2,37]))}",
        turn ++ "struct W{n:i32,s:[i32]} fn n(w:&W)->&i32{&w.n} fn f()->i32{let a=[37,2,3]; let w:&W=unsafe{turn((&a,2usize))}; *n(w)}",
        turn ++ "struct W{s:[i32]} struct H<'a>(&'a W); fn get(h:H)->i32{match &h.0.s {[_,x]=>*x,_=>0}} fn f()->i32{let a=[1,37]; let s:&[i32]=&a; get(H(unsafe{&*(s as *const [i32] as *const W)}))}",
        turn ++ "struct W{n:u32,s:[i32]} struct H<'a>{x:u64,y:u64,w:&'a W} fn len(w:&W)->i32{match &w.s {[_,_,x]=>*x,_=>0}} fn f()->i32{let a=[1,2,3,37]; let w:&W=unsafe{turn((&a,3usize))}; let h=H{x:1,y:2,w}; len(h.w)}",
        "enum E{A=5,B=-3,C,D=300} fn n(e:E)->i32{match e{E::A=>1,E::B=>6,E::C=>10,E::D=>20}} fn f()->i32{n(E::A)+n(E::B)+n(E::C)+n(E::D)}",
        "#[repr(i8)] enum E{A=-1,B=-128,C=127} fn n(e:&E)->i32{match e{E::A=>30,E::B=>5,E::C=>2}} fn f()->i32{n(&E::A)+n(&E::B)+n(&E::C)}",
        "#[repr(u8)] enum E{A(i32)=200,B{x:i32,y:i32}=7,C} fn n(e:E)->i32{match e{E::A(x)=>x,E::B{x,y}=>x-y,E::C=>4}} fn f()->i32{n(E::A(30))+n(E::B{x:5,y:2})+n(E::C)}",
        "const K:isize=30; enum E{A=K+1,B} enum One{A=9} fn n(e:E)->i32{match e{E::A=>1,E::B=>36}} fn o(e:One)->i32{match e{One::A=>0}} fn f()->i32{n(E::A)+n(E::B)+o(One::A)}",
        "#[repr(i8)] enum E{A=-1,B=127} enum F{A=300,B} fn f()->i32{(E::A as i32)+(E::B as i32)+(F::B as i32)-390}",
        "#[rustc_intrinsic] const fn discriminant_value<T>(x:&T)->isize; enum E{A=-5,B=42} fn v(e:&E)->isize{discriminant_value(e)} fn f()->i32{(v(&E::A)+v(&E::B)) as i32}",
        "struct P{x:i32,y:u64,z:u8} fn f()->i32{let mut i=1; let mut a=[P{x:1,y:2,z:3},P{x:4,y:5,z:6}]; a[i].x=30; i=0; a[1].z=5; a[i].x+a[1].x+(a[1].z as i32)+1}",
        "fn len(s:&str)->i32{let b:&[u8]=unsafe{&*(s as *const str as *const [u8])}; match b {[_,_,_]=>3,_=>0}} fn f()->i32{let i=1; let a=[\"ab\",\"abc\"]; let s:&[&str]=&a; len(s[i])+len(a[1])+31}",
        "fn f()->i32{let mut a=[[1,2,3],[4,5,6]]; let i=1; a[i][2]=30; let r=&mut a; r[i][0]=7; a[1][2]+a[1][0]}",
        "fn f()->i32{let x=30; let y=7; let i=0; let a=[&x,&y]; let r=&a; *a[i]+*r[1]}",
        "struct P{x:i32,y:u64,z:u8} impl Duplicable for P{} fn f()->i32{let n=2; let a=[P{x:9,y:2,z:3};4]; a[0].x+a[1].x+a[n].x+a[3].x+1}",
        "struct B{b:[u64;20],x:i32} impl Duplicable for B{} fn f()->i32{let n=2; let mut v=B{b:[3;20],x:9}; v.b[19]=1; let a=[v;4]; a[0].x+a[1].x+a[n].x+a[3].x+(a[3].b[19] as i32)}",
        "enum E{N,S(i32,u8)} fn f()->i32{let i=1; let a=[E::N,E::S(37,2)]; match &a[i] {E::S(x,_)=>*x,E::N=>0}}",
        "enum E{N,S(i32,u8)} impl Duplicable for E{} fn f()->i32{let i=1; let a=[E::N,E::S(37,2)]; match a[i] {E::S(x,_)=>x,E::N=>0}}",
        "struct P{x:i32,y:u64,z:u8} fn last(s:&[P])->i32{match s {[..,p]=>p.x,_=>0}} fn f()->i32{let a=[P{x:1,y:2,z:3},P{x:37,y:5,z:6}]; last(&a)}",
        "struct S<'a>{n:u64,k:u64,s:&'a [i32]} fn f()->i32{let v=[1,37]; let i=1; let a=[S{n:1,k:2,s:&v},S{n:3,k:4,s:&v}]; let r=&a; r[i].s[i]}",
        "fn f()->i32{let a=[(1u8,2i32),(3,37)]; let i=1; let [x,_]=[a[i],a[0]]; x.1}",
        "fn f()->i32{let mut a=[(1i32,2i32),(3,37)]; a=[a[1],a[0]]; a[0].1}",
        "enum One{A} fn get(o:&One)->i32{match o{One::A=>37}} fn f()->i32{get(&One::A)}",
        "fn pick(t:&mut (u8,i32))->&mut i32{&mut t.1} fn f()->i32{let mut t=(1u8,3); *pick(&mut t)=37; t.1}",
        "fn put(n:&mut i32){*n=37;} fn f()->i32{let mut t=(1u8,3); put(&mut t.1); t.1}",
        "fn f()->i32{let u=(); let v=u; let w=[v;2]; let x=(w[1],37); x.1}",
        "#[rustc_intrinsic] const unsafe fn offset<P,D>(p:P,d:D)->P; fn f()->i32{let a=[1,7,30]; let p:*const i32=&a[0]; unsafe{let q=offset(p,2usize); *q+*offset(q,-1isize)}}",
    }) |source| dispatch.expectSource(try std.mem.concat(arena.allocator(), u8, &.{ traits, source }), 37) catch |err| {
        std.debug.print("aggregate case {t}: {s}\n", .{ err, source });
        failed += 1;
    };
    const callable = mono.closure_fixture[0..comptime std.mem.indexOf(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++ "impl Duplicable for bool {} #[lang=\"drop\"] trait Dispose {} ";
    for ([_][]const u8{
        // A closure is a record: passed, held in a struct, captured by another.
        "fn go<F:Fn(i32)->i32>(g:F)->i32{g(36)} fn f()->i32{go(|x:i32|x+1)}",
        "fn up(x:i32)->i32{x+1} fn go<F:FnOnce(i32)->i32>(g:F)->i32{g(36)} fn f()->i32{go(up)}",
        "fn up(x:i32)->i32{x+1} fn go<F:Fn(i32)->i32>(g:F)->i32{g(36)} fn f()->i32{let p:fn(i32)->i32=up; go(p)}",
        "fn go<F:FnOnce(i32)->i32>(g:F)->i32{g(36)} fn f()->i32{let n=1; go(|x:i32|x+n)}",
        "struct P(i32,bool); fn go<F:FnOnce(i32,bool)->P>(g:F)->P{g(37,true)} fn f()->i32{go(P).0}",
        "enum E{A(i32),B} fn go<F:Fn(i32)->E>(g:F)->E{g(37)} fn f()->i32{match go(E::A){E::A(n)=>n,E::B=>0}}",
        "fn go<F:FnMut(i32)>(mut g:F){g(30)} fn once<F:FnOnce(i32)>(g:F){g(6)} fn f()->i32{let mut n=1; go(|x:i32|n=n+x); once(|x:i32|n=n+x); n}",
        "struct H<F>{n:u8,g:F} fn go<F:Fn(i32)->i32>(h:H<F>)->i32{(h.g)(30)} fn f()->i32{let a=5; let b=2; go(H{n:1,g:move |x:i32|x+a+b})}",
        "struct H<F>{n:i32,g:F} fn go<F:Fn(i32)->i32>(h:&H<F>)->i32{(h.g)(h.n)} fn f()->i32{go(&H{n:36,g:|x:i32|x+1})}",
        "fn f()->i32{let a=30; let b=1u8; let c=6u64; let g=move |x:i32|x+a+(b as i32)+(c as i32); let h=move |y:i32|g(y); h(0)}",
        "fn go<F:FnMut(i32)>(mut g:F){g(30); g(6);} fn f()->i32{let mut n=1; go(|x:i32|n=n+x); n}",
        // A function item inside a type names the item that runs, as its value does.
        "trait Up{fn up(self)->i32;} impl Up for i32{fn up(self)->i32{self+1}} struct H<F>{n:i32,g:F} fn go<F:Fn(i32)->i32>(g:F,p:(F,i32))->i32{g(p.1)} fn f()->i32{let h=H{n:0,g:<i32 as Up>::up}; go(h.g,(<i32 as Up>::up,36))}",
    }) |source| dispatch.expectProgram(callable, source, 37) catch |err| {
        std.debug.print("aggregate case {t}: {s}\n", .{ err, source });
        failed += 1;
    };
    try std.testing.expectEqual(0, failed);
}
