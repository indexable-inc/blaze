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
            const kind: ty.ClosureKind = switch (q.langOf(owner) orelse return false) {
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
