//! Bodies for callable items that no source text defines: a tuple constructor used as a function,
//! the `Fn` methods of closures, functions and function pointers, and the end of what a box owns. Each is a flow graph, so the
//! evaluator, both targets and the drop glue read it like any other.
const std = @import("std");
const rust = @import("../mod.zig");
const adapters = @import("dispatch.zig");
const g = rust.graph;
const ty = rust.ty;
const T = ty.Ty;
const Def = rust.ids.Def;

/// Adds the body of `key` when it is one of these. A closure's own body comes from its owner,
/// which a caller can reach later than the closure.
pub fn find(queue: anytype, key: T) anyerror!bool {
    const q = queue.q;
    const ts = queue.ts;
    if (queue.closures.items.contains(key)) return true;
    const f = ts.get(key).fn_def;
    if (f.def.crate >= q.db.crates.len) return false;
    switch (q.kind(f.def)) {
        .closure => {
            var owner = q.parent(f.def) orelse return error.GapClosureOwner;
            while (q.kind(owner) == .closure) owner = q.parent(owner) orelse return error.GapClosureOwner;
            const args = ts.items(f.args);
            const n = (try q.generics(owner)).count();
            if (n > args.len) return error.GapClosureOwner;
            _ = try queue.graph(owner, try ts.list(args[0..n]));
            if (!queue.closures.items.contains(key)) return error.GapClosureOwner;
            return true;
        },
        .fn_ => {
            if (q.langOf(f.def) != .drop_glue) return false;
            var b = try start(queue, key);
            _ = try b.local(.unit);
            const value = ts.items(f.args)[0].term();
            const self = try b.local(try ts.make(.{ .ref = .{ .ty = value, .mutability = .mut, .region = .re_erased } }));
            try b.end(.{ .drop = .{ .place = try b.project(self, .deref), .target = @fromBackingInt(1), .unwind = .unreachable_ } });
            try b.end(.return_);
            try b.finish(queue, key, 1);
            return true;
        },
        .constructor => {
            try constructor(queue, key);
            return true;
        },
        .assoc_fn => {
            const owner = q.parent(f.def) orelse return error.MissingMethodOwner;
            const lang = q.langOf(owner) orelse return false;
            if (lang == .clone) return clone(queue, key);
            if (lang == .fn_ptr_trait) return address(queue, key);
            const kind: ty.ClosureKind = switch (lang) {
                .@"fn" => .fn_,
                .fn_mut => .fn_mut,
                .fn_once => .fn_once,
                else => return false,
            };
            const args = ts.items(f.args);
            if (args.len != 2) return false;
            switch (ts.tag(args[0].term())) {
                .closure, .fn_def, .fn_ptr => {},
                else => return false,
            }
            try method(queue, key, kind, args[0].term(), args[1].term());
            return true;
        },
        else => return false,
    }
}

const Builder = struct {
    a: std.mem.Allocator,
    origin: @FieldType(g.BlockInfo, "origin"),
    locals: std.ArrayList(g.LocalInfo) = .empty,
    projections: std.ArrayList(g.Projection) = .empty,
    operands: std.ArrayList(g.Operand) = .empty,
    statements: std.ArrayList(g.Statement) = .empty,
    blocks: std.ArrayList(g.BlockInfo) = .empty,

    fn local(b: *Builder, t: T) !g.Local {
        try b.locals.append(b.a, .{ .ty = t, .mutable = true, .origin = b.origin });
        return @fromBackingInt(@intCast(b.locals.items.len - 1));
    }

    fn project(b: *Builder, l: g.Local, p: g.Projection) !g.Place {
        try b.projections.append(b.a, p);
        return .{ .local = l, .path = .{ .start = @intCast(b.projections.items.len - 1), .len = 1 } };
    }

    /// Ends a block that holds every statement since the last one.
    fn end(b: *Builder, terminator: g.Terminator) !void {
        const from = if (b.blocks.items.len == 0) 0 else blk: {
            const last = b.blocks.items[b.blocks.items.len - 1].statements;
            break :blk last.start + last.len;
        };
        try b.blocks.append(b.a, .{ .origin = b.origin, .terminator = terminator, .statements = .{ .start = from, .len = @intCast(b.statements.items.len - from) } });
    }

    fn finish(b: *Builder, queue: anytype, key: T, args: u32) !void {
        const origins = try b.a.alloc(@TypeOf(b.origin), b.statements.items.len);
        @memset(origins, b.origin);
        const body: g.Body = .{
            .phase = .lowered,
            .owner = queue.ts.get(key).fn_def.def,
            .args = args,
            .locals = b.locals.items,
            .blocks = b.blocks.items,
            .statements = b.statements.items,
            .statement_origins = origins,
            .projections = b.projections.items,
            .operands = b.operands.items,
            .targets = &.{},
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
        };
        const ts = queue.ts;
        const parts = try queue.scratch.alloc(ty.Arg, args + 1);
        for (parts[0..args], b.locals.items[1..][0..args]) |*part, info| part.* = .of(.ty, try queue.represent(info.ty, T.no_args));
        parts[args] = .of(.ty, try queue.represent(b.locals.items[0].ty, T.no_args));
        const signature = try ts.make(.{ .sig = .{ .tys = try ts.list(parts), .flags = .{}, .abi = .empty } });
        try queue.closures.items.put(queue.a, key, .{ .signature = signature, .body = try @import("../flow/drops/glue.zig").expand(queue.a, ts, queue.q, &queue.solve_cache, &body) });
    }
};

/// The vtable entry of a method that takes `self` by value: it takes a pointer and moves the value out.
/// One argument more than the method has makes its key, so no written item has the same one.
pub fn byValue(queue: anytype, item: T, source: T) !T {
    const ts = queue.ts;
    const f = ts.get(item).fn_def;
    const args = ts.items(f.args);
    const extended = try queue.scratch.alloc(ty.Arg, args.len + 1);
    @memcpy(extended[0..args.len], args);
    extended[args.len] = .of(.ty, source);
    const key = try ts.make(.{ .fn_def = .{ .def = f.def, .args = try ts.list(extended) } });
    if (queue.closures.items.contains(key)) return key;
    const written = ts.items(ts.get(try queue.concrete((try queue.q.signature(f.def)).sig, f.args)).sig.tys);
    const n: u32 = @intCast(written.len - 1);
    if (n == 0 or written[0].term() != source) return error.InvalidVtableReceiver;
    var b = try start(queue, key);
    const out = try b.local(written[n].term());
    const self = try b.local(try ts.make(.{ .ptr = .{ .ty = source, .mutability = .mut } }));
    try b.operands.append(b.a, .{ .move = try b.project(self, .deref) });
    for (written[1..n]) |t| try b.operands.append(b.a, .{ .move = .of(try b.local(t.term())) });
    const diverges = written[n].term() == T.never;
    try b.end(.{ .call = .{ .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } }, .args = .{ .start = 0, .len = n }, .dest = .of(out), .target = if (diverges) null else @fromBackingInt(1), .unwind = .unreachable_ } });
    if (!diverges) try b.end(.return_);
    try b.finish(queue, key, n);
    return key;
}

/// A `#[track_caller]` function called from here reports where the library declares the method, as in rustc.
fn start(queue: anytype, key: T) !Builder {
    return .{ .a = queue.a, .origin = adapters.definitionSite(queue.q, queue.ts.get(key).fn_def.def).origin };
}

fn constructor(queue: anytype, key: T) !void {
    const q = queue.q;
    const ts = queue.ts;
    const f = ts.get(key).fn_def;
    const parent = q.parent(f.def) orelse return error.GapConstructorOwner;
    const owner = if (q.kind(parent) == .variant) q.parent(parent) orelse return error.GapConstructorOwner else parent;
    const variant = for ((try q.adt(owner)).variants, 0..) |v, i| {
        if (v.constructor == f.def) break i;
    } else return error.GapConstructorOwner;
    const types = ts.items(ts.get(try queue.concrete((try q.signature(f.def)).sig, f.args)).sig.tys);
    const n: u32 = @intCast(types.len - 1);
    var b = try start(queue, key);
    const out = try b.local(types[n].term());
    for (types[0..n]) |t| try b.operands.append(b.a, .{ .move = .of(try b.local(t.term())) });
    try b.statements.append(b.a, .{ .assign = .{ .place = .of(out), .value = .{ .aggregate = .{
        .kind = .{ .adt = .{ .def = owner, .variant = @intCast(variant), .args = f.args } },
        .fields = .{ .start = 0, .len = n },
    } } } });
    try b.end(.return_);
    try b.finish(queue, key, n);
}

/// The methods of the function pointer trait that have no body: a pointer to code as an address, and back.
fn address(queue: anytype, key: T) !bool {
    const q = queue.q;
    const ts = queue.ts;
    const f = ts.get(key).fn_def;
    if (q.node(f.def) != .item_fn or q.node(f.def).item_fn.body != .none) return false;
    const types = ts.items(ts.get(try queue.concrete((try q.signature(f.def)).sig, f.args)).sig.tys);
    if (types.len != 2) return error.InvalidCallArguments;
    const from = types[0].term();
    const to = types[1].term();
    if ((ts.tag(from) == .fn_ptr) == (ts.tag(to) == .fn_ptr)) return error.InvalidCallArguments;
    var b = try start(queue, key);
    const out = try b.local(to);
    const value = try b.local(from);
    try b.statements.append(b.a, .{ .assign = .{ .place = .of(out), .value = .{ .cast = .{ .kind = .transmute, .ty = to, .value = .{ .move = .of(value) } } } } });
    try b.end(.return_);
    try b.finish(queue, key, 1);
    return true;
}

/// `clone` of a type whose impl the language supplies. A tuple or closure clones its fields.
fn clone(queue: anytype, key: T) !bool {
    const q = queue.q;
    const ts = queue.ts;
    const f = ts.get(key).fn_def;
    // `clone_from` has a body of its own.
    if (q.node(f.def) != .item_fn or q.node(f.def).item_fn.body != .none) return false;
    const args = ts.items(f.args);
    if (args.len != 1) return false;
    const t = args[0].term();
    const fields: []const T = switch (ts.get(t)) {
        .fn_def, .fn_ptr => &.{},
        .closure => try queue.layout.captures(t),
        .tuple => |x| blk: {
            const out = try queue.scratch.alloc(T, ts.items(x.elems).len);
            for (out, ts.items(x.elems)) |*to, elem| to.* = elem.term();
            break :blk out;
        },
        else => return false,
    };
    var b = try start(queue, key);
    const out = try b.local(t);
    const self = try b.local(try ts.make(.{ .ref = .{ .ty = t, .mutability = .not, .region = .re_erased } }));
    var table = rust.types.infer.Table.init(queue.scratch, ts);
    defer table.deinit();
    table.erased = true;
    var solver = rust.types.solve.Solver(@TypeOf(q)).init(q, &table, &queue.solve_cache, T.no_args);
    const copy = q.lang(.copy) orelse return error.GapCopyTrait;
    if ((try solver.prove(try solver.traitGoal(copy, f.args))).status == .yes) {
        const value = try b.project(self, .deref);
        // `()` and functions have no bytes to copy.
        if (t != T.unit) try b.statements.append(b.a, .{ .assign = .{ .place = .of(out), .value = .{ .use = .{ .copy = value } } } });
        try b.end(.return_);
        try b.finish(queue, key, 1);
        return true;
    }
    const values = try queue.scratch.alloc(g.Operand, fields.len);
    for (fields, values, 0..) |field, *value, i| {
        const ref = try b.local(try ts.make(.{ .ref = .{ .ty = field, .mutability = .not, .region = .re_erased } }));
        const at: u32 = @intCast(b.projections.items.len);
        try b.projections.appendSlice(b.a, &.{ .deref, .{ .field = .{ .index = @intCast(i), .ty = field } } });
        try b.statements.append(b.a, .{ .assign = .{ .place = .of(ref), .value = .{ .ref = .{ .region = .erased, .kind = .shared, .place = .{ .local = self, .path = .{ .start = at, .len = 2 } } } } } });
        const item = try ts.make(.{ .fn_def = .{ .def = f.def, .args = try ts.list(&.{.of(.ty, field)}) } });
        const new = try b.local(field);
        value.* = .{ .move = .of(new) };
        try b.operands.append(b.a, .{ .copy = .of(ref) });
        try b.end(.{ .call = .{ .callee = .{ .constant = .{ .ty = item, .value = .zero_sized } }, .args = .{ .start = @intCast(i), .len = 1 }, .dest = .of(new), .target = @fromBackingInt(@intCast(i + 1)), .unwind = .unreachable_ } });
    }
    try b.operands.appendSlice(b.a, values);
    try b.statements.append(b.a, .{ .assign = .{ .place = .of(out), .value = .{ .aggregate = .{
        .kind = if (ts.tag(t) == .tuple) .tuple else .{ .closure = .{ .def = ts.get(t).closure.def, .args = ts.get(t).closure.args } },
        .fields = .{ .start = @intCast(fields.len), .len = @intCast(fields.len) },
    } } } });
    try b.end(.return_);
    try b.finish(queue, key, 1);
    return true;
}

/// `call`, `call_mut` or `call_once` on a value: it takes the arguments as one tuple, and its callee
/// takes them one by one.
fn method(queue: anytype, key: T, wanted: ty.ClosureKind, callable: T, tuple: T) !void {
    const q = queue.q;
    const ts = queue.ts;
    const fields = switch (ts.get(tuple)) {
        .tuple => |x| ts.items(x.elems),
        else => if (tuple == T.unit) &.{} else return error.InvalidCallArguments,
    };
    const written = ts.items(ts.get(try queue.concrete((try q.signature(ts.get(key).fn_def.def)).sig, ts.get(key).fn_def.args)).sig.tys);
    if (written.len != 3) return error.InvalidCallArguments;
    var b = try start(queue, key);
    const out = try b.local(written[2].term());
    const self = try b.local(written[0].term());
    const args = try b.local(tuple);
    const value = if (wanted == .fn_once) g.Place.of(self) else try b.project(self, .deref);
    var owned = false;
    const callee: g.Operand = switch (ts.get(callable)) {
        .fn_ptr => .{ .copy = value },
        .fn_def => .{ .constant = .{ .ty = callable, .value = .zero_sized } },
        .closure => |closure| blk: {
            const target = try ts.make(.{ .fn_def = .{ .def = closure.def, .args = closure.args } });
            const kind = (try q.callable(closure.def)).kind;
            const receiver: g.Operand = if (kind == wanted) .{ .move = .of(self) } else borrow: {
                const mutable = kind == .fn_mut;
                const l = try b.local(try ts.make(.{ .ref = .{ .ty = callable, .mutability = if (mutable) .mut else .not, .region = .re_erased } }));
                try b.statements.append(b.a, .{ .assign = .{ .place = .of(l), .value = .{ .ref = .{ .region = .erased, .kind = if (mutable) .mutable else .shared, .place = value } } } });
                break :borrow .{ .move = .of(l) };
            };
            owned = wanted == .fn_once and kind != .fn_once;
            try b.operands.append(b.a, receiver);
            break :blk .{ .constant = .{ .ty = target, .value = .zero_sized } };
        },
        else => return error.InvalidCallArguments,
    };
    for (fields, 0..) |t, i| try b.operands.append(b.a, .{ .move = try b.project(args, .{ .field = .{ .index = @intCast(i), .ty = t.term() } }) });
    const diverges = written[2].term() == T.never;
    try b.end(.{ .call = .{ .callee = callee, .args = .{ .start = 0, .len = @intCast(b.operands.items.len) }, .dest = .of(out), .target = if (diverges) null else @fromBackingInt(1), .unwind = .unreachable_ } });
    if (!diverges) {
        // `call_once` owns the closure, and a body that only borrows it leaves it whole.
        if (owned) try b.end(.{ .drop = .{ .place = .of(self), .target = @fromBackingInt(2), .unwind = .unreachable_ } });
        try b.end(.return_);
    }
    try b.finish(queue, key, 2);
}

test "rust.code clone of tuples, closures and functions" {
    const dispatch = @import("../code/dispatch.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable:Dup {} #[lang="drop"] trait Dispose {fn drop(&mut self);}
        \\#[lang="clone"] trait Dup:Sized {fn clone(&self)->Self; fn clone_from(&mut self,o:&Self){*self=o.clone()}}
        \\impl Dup for i32{fn clone(&self)->i32{*self}} impl Duplicable for i32{}
        \\struct N(i32); impl Dup for N{fn clone(&self)->N{N(self.0+1)}}
        \\#[lang="fn_ptr_trait"] trait Pointer:Duplicable {fn code(self)->Address; unsafe fn back(p:Address)->Self;} struct Address(*const u8); impl Dup for Address{fn clone(&self)->Address{*self}} impl Duplicable for Address{}
        \\fn twice<T:Dup>(x:&T)->T{let y=x.clone(); y.clone()}
        \\fn g()->i32{37}
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var failed: usize = 0;
    for ([_][]const u8{
        "let t=twice(&(1i32,2i32)); t.0+t.1+34",
        // Each field runs its own `clone`, also one tuple down.
        "let t=twice(&(10i32,N(20),(N(1),2i32))); t.0+t.1.0+(t.2).0.0+(t.2).1",
        "let n=N(33); let c=move||{let m=&n; m.0}; let d=twice(&c); d()+c()-31",
        "let n=33i32; let c=move|x:i32|n+x; twice(&c)(4)",
        "let p:fn()->i32=g; twice(&p)()",
        "twice(&g)()",
        "let p:fn()->i32=g; let a=p.code(); if a.0 as usize==p as usize {let q:fn()->i32=unsafe{Pointer::back(a)}; q()} else {0}",
        "twice(&()); let mut t=(N(1),0i32); t.clone_from(&(N(35),1)); t.0.0+t.1",
    }) |case| dispatch.expectSource(try std.mem.concat(arena.allocator(), u8, &.{ prelude, "fn f()->i32{", case, "} " }), 37) catch |err| {
        std.debug.print("clone case {t}: {s}\n", .{ err, case });
        failed += 1;
    };
    try std.testing.expectEqual(0, failed);
}
