//! Bodies for callable items that no source text defines: a tuple constructor used as a function, the `Fn` methods of
//! closures, functions and function pointers, and the end of what a box owns. Each is a flow graph, so the evaluator,
//! both targets and the drop glue read it like any other.
const std = @import("std");
const query = @import("../types/query.zig");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const typing = @import("../types/mod.zig");
const adapters = @import("dispatch.zig");
const layouts = @import("../layout/query.zig");
const Stored = @import("../flow/stored.zig").Stored;
const T = ty.Ty;
const ArrayList = std.ArrayList;

/// A body that has no item of its own, and its type.
pub const Made = struct { body: *const Stored, signature: ty.FnShape };

/// Whether `key` is a compiler-synthesized callable lang-trait method shim (`Fn`/`FnMut`/`FnOnce` or async
/// variants for a closure, coroutine closure, function item, or function pointer).
pub fn isCallShim(q: anytype, ts: ty.Types, key: T) bool {
    const f = ts.get(key).fn_def;
    if (f.def.isMade() or q.kind(f.def) != .assoc_fn) return false;
    const owner = q.parent(f.def) orelse return false;
    switch (q.langOf(owner) orelse return false) {
        .@"fn", .fn_mut, .fn_once, .async_fn, .async_fn_mut, .async_fn_once => {},
        else => return false,
    }
    const args = ts.items(f.args);
    if (args.len != 2) return false;
    return switch (ts.tag(args[0].term())) {
        .closure, .coroutine_closure, .fn_def, .fn_ptr => true,
        else => false,
    };
}

/// `body` as a function of its own under `key`.
fn made(queue: anytype, key: T, body: g.Body, flags: ty.SigFlags) !void {
    const stored = try queue.a.create(Stored);
    // Only its own job opens it, but in a constant every call does, and a record lane leaves nothing.
    const passing = if (queue.program == null and queue.asks == null)
        if (queue.q.db.passing) |p| if (p.last()) p.until.readers.memory.of(.instance) else null else null
    else
        null;
    stored.* = try .of(queue.a, passing orelse queue.a, queue.scratch, body, &.{});
    stored.passed = passing != null;
    try queue.made.put(queue.a, key, .{
        .body = stored,
        .signature = try signature(queue, &stored.head, T.no_args, flags),
    });
    queue.origins.made.made(queue.q.reads, key);
}

/// A coroutine's own functions come with its owner's graph too: `poll` or `next`, and what ends it.
/// The name of each is that of the coroutine, with the function that it is as one argument more.
pub fn resumed(queue: anytype, key: T) anyerror!?T {
    const q = queue.q;
    const ts = queue.ts;
    const f = ts.get(key).fn_def;
    if (f.def.isMade() or f.args == T.no_args) return null;
    const entry: @FieldType(g.Frame, "entry") = switch (q.langOf(f.def) orelse return null) {
        .drop_glue => .drop,
        .poll, .next => .resume_,
        else => return null,
    };
    const params = ts.items(f.args);
    if (params[0].sort != .ty or ts.tag(params[0].term()) != .coroutine) return null;
    if (entry == .drop and params.len != 1) return error.InvalidBoxShell;
    const c = ts.get(params[0].term()).coroutine;
    const own = ts.items(c.args);
    const args = try queue.scratch.alloc(ty.Arg, own.len + 1);
    @memcpy(args[0..own.len], own);
    args[own.len] = .of(.ty, key);
    const name = try ts.make(.{ .fn_def = .{ .def = c.def, .args = try ts.list(args) } });
    if (queue.madeOf(name) != null) return name;
    const found = try machine(queue, params[0].term(), entry);
    try queue.made.put(queue.a, name, .{ .body = found, .signature = try signature(queue, &found.head, c.args, .{}) });
    queue.origins.made.made(queue.q.reads, name);
    return name;
}

/// The function `entry` of a coroutine type, in the parameters of the type's arguments.
fn machine(queue: anytype, t: T, entry: @FieldType(g.Frame, "entry")) anyerror!*const Stored {
    const ts = queue.ts;
    const c = ts.get(t).coroutine;
    var owner = c.def;
    while (queue.q.kind(owner) == .closure) owner = queue.q.parent(owner) orelse return error.GapClosureOwner;
    const args = try query.front(queue.q, ts, owner, c.args);
    const family = try queue.graph(try .complete(queue, owner, args));
    for (family.children) |*child| {
        if (child.head.owner == c.def) {
            const shape = child.head.frame orelse continue;
            if (shape.entry != entry) continue;
            const own = try receiverOf(ts, &child.head);
            if (try queue.normalized(own.args, args) != c.args) continue;
            return child;
        }
    }
    return error.GapCoroutineBody;
}

/// What `resumed` was asked for to give this name. A record can name the function before anything here has asked.
fn coroutine(queue: anytype, f: anytype) !?T {
    const ts = queue.ts;
    const args = ts.items(f.args);
    if (args.len == 0 or args[args.len - 1].sort != .ty) return null;
    const entry = args[args.len - 1].term();
    if (ts.tag(entry) != .fn_def) return null;
    const params = ts.items(ts.get(entry).fn_def.args);
    if (params.len == 0 or params[0].sort != .ty or ts.tag(params[0].term()) != .coroutine) return null;
    return if (ts.get(params[0].term()).coroutine.def == f.def and
        args.len == ts.items(ts.get(params[0].term()).coroutine.args).len + 1) entry else null;
}

/// The coroutine that a function of one takes: `&mut C`, pinned or not.
fn receiverOf(ts: ty.Types, b: *const g.Head) !@FieldType(ty.Kind, "coroutine") {
    var t = b.locals[1].ty;
    if (ts.tag(t) == .adt) t = ts.items(ts.get(t).adt.args)[0].term();
    if (ts.tag(t) != .ref or ts.tag(ts.get(t).ref.ty) != .coroutine) return error.InvalidClosureReceiver;
    return ts.get(ts.get(t).ref.ty).coroutine;
}

/// What a coroutine type is in memory.
pub fn frame(queue: anytype, t: T) anyerror!layouts.Frame {
    const ts = queue.ts;
    // A coroutine runs only in the program, so what a constant checks is no part of it.
    const program = queue.program;
    queue.program = null;
    defer queue.program = program;
    const own = (try machine(queue, t, .resume_)).head.frame.?;
    const list = ts.items(own.fields);
    const fields = try queue.a.alloc(T, list.len);
    for (list, fields) |part, *field| field.* = try queue.unrecorded(part.term(), ts.get(t).coroutine.args);
    return .{ .fields = fields, .states = own.states, .conflicts = own.conflicts };
}

/// Adds the body of `key` when it is one of these. A closure's own body comes with its owner's graph.
pub fn find(queue: anytype, key: T) anyerror!bool {
    const q = queue.q;
    const ts = queue.ts;
    if (queue.madeOf(key) != null) return true;
    const f = ts.get(key).fn_def;
    if (f.def.isMade()) return false;
    if (try coroutine(queue, f)) |entry| {
        if (try resumed(queue, entry) != key) return error.InvalidCoroutineName;
        return true;
    }
    switch (q.kind(f.def)) {
        .closure => {
            if (try extra(queue, f)) |pointer| {
                const c = try ts.make(.{ .closure = .{
                    .def = f.def,
                    .args = try ts.list(ts.items(f.args)[0 .. ts.items(f.args).len - 1]),
                } });
                if (try pointed(queue, c, pointer) != key) return error.InvalidClosurePointer;
                return true;
            }
            var owner = q.parent(f.def) orelse return error.GapClosureOwner;
            while (q.kind(owner) == .closure) owner = q.parent(owner) orelse return error.GapClosureOwner;
            const args = try query.front(q, ts, owner, f.args);
            const family = try queue.graph(try .complete(queue, owner, args));
            // The copies of an `inline for` share their closures, and only the arguments tell them apart.
            for (family.children) |*child| {
                if (child.head.owner == f.def) {
                    // The machine of the future that an async closure returns has the closure's name.
                    if (child.head.frame != null) continue;
                    if (child.head.args == 0 or child.head.locals.len <= child.head.args) {
                        return error.InvalidClosureBody;
                    }
                    const receiver = ts.get(child.head.locals[1].ty);
                    const closure = if (receiver == .ref) ts.get(receiver.ref.ty) else receiver;
                    const own = switch (closure) {
                        inline .closure, .coroutine_closure => |c| if (c.def == f.def)
                            c.args
                        else
                            return error.InvalidClosureReceiver,
                        else => return error.InvalidClosureReceiver,
                    };
                    if (try queue.concrete(own, args) != f.args) continue;
                    try queue.made.put(queue.a, key, .{
                        .body = child,
                        .signature = try signature(queue, &child.head, args, .{}),
                    });
                    queue.origins.made.made(queue.q.reads, key);
                    return true;
                }
            }
            return error.GapClosureOwner;
        },
        .fn_ => {
            if (q.langOf(f.def) != .drop_glue) return @import("splice.zig").again(queue, key);
            const args = ts.items(f.args);
            var b = try start(queue, key);
            _ = try b.local(.unit);
            const value = args[0].term();
            const self = try b.local(try ts.make(.{ .ref = .{
                .ty = value,
                .mutability = .mut,
                .region = .re_erased,
            } }));
            try b.end(.{ .drop = .{
                .place = try b.project(self, .deref),
                .target = @fromBackingInt(1),
                .unwind = b.unwind,
            } });
            try b.end(.return_);
            var table = typing.infer.Table.codegen(queue.scratch, ts);
            defer table.deinit();
            var solver = typing.solve.Solver(@TypeOf(q)).init(q, &table, &queue.solve_cache, T.no_args);
            const body = try @import("glue.zig").expand(
                queue.scratch,
                ts,
                &solver,
                &try b.body(queue, key, 1),
                if (args.len == 2) .shell else .whole,
            );
            try made(queue, key, body, .{});
            return true;
        },
        .constructor => {
            try constructor(queue, key);
            return true;
        },
        .assoc_fn => {
            if (try extra(queue, f)) |source| {
                const item = try ts.make(.{ .fn_def = .{
                    .def = f.def,
                    .args = try ts.list(ts.items(f.args)[0 .. ts.items(f.args).len - 1]),
                } });
                if ((if (source == item) try indirect(queue, item) else try byValue(queue, item, source)) != key) {
                    return error.InvalidVtableReceiver;
                }
                return true;
            }
            const owner = q.parent(f.def) orelse return error.MissingMethodOwner;
            if (q.kind(owner) == .trait and f.args != T.no_args and q.node(f.def).item_fn.body == .none) {
                const target = ts.get(ts.items(f.args)[0].term());
                if (target == .adt) {
                    if (q.recipe(owner, target.adt.def)) |op| {
                        var table = typing.infer.Table.codegen(queue.scratch, ts);
                        defer table.deinit();
                        var solver = typing.solve.Solver(@TypeOf(q)).init(q, &table, &queue.solve_cache, T.no_args);
                        const instance = try typing.select.resolveInstance(&solver, f.def, f.args);
                        if (instance.def != f.def) return false;
                        var b = try start(queue, key);
                        b.copy_fields = (try q.adt(target.adt.def)).repr.pack != null;
                        switch (op) {
                            .marker => return error.NoImplementingItem,
                            .duplicate => try @import("given_clone.zig").emit(&b, queue, key),
                            .compare => try @import("given_equal.zig").emit(&b, queue, key),
                            .hash_fields => try @import("given_hash.zig").emit(&b, queue, key),
                            .format => try @import("given_debug.zig").emit(&b, queue, key),
                        }
                        return true;
                    }
                }
            }
            const lang = q.langOf(owner) orelse return false;
            if (lang == .clone) return clone(queue, key);
            if (lang == .fn_ptr_trait) return address(queue, key);
            const kind: ty.ClosureKind = switch (lang) {
                // An `AsyncFn` call of what is no async closure returns the future that the callee returns.
                .@"fn", .async_fn => .fn_,
                .fn_mut, .async_fn_mut => .fn_mut,
                .fn_once, .async_fn_once => .fn_once,
                else => return false,
            };
            const args = ts.items(f.args);
            if (args.len != 2) return false;
            switch (ts.tag(args[0].term())) {
                .closure, .coroutine_closure, .fn_def, .fn_ptr => {},
                else => return false,
            }
            try method(queue, key, kind, args[0].term(), args[1].term());
            return true;
        },
        else => return false,
    }
}

/// The argument past the item's own, which names a body that `pointed`, `byValue` or `indirect` makes.
fn extra(queue: anytype, f: anytype) !?T {
    const args = queue.ts.items(f.args);
    return if (args.len == (try queue.q.generics(f.def)).count() + 1) args[args.len - 1].term() else null;
}

const Builder = struct {
    copy_fields: bool = false,
    a: std.mem.Allocator,
    origin: @FieldType(g.BlockInfo, "origin"),
    locals: ArrayList(g.LocalInfo) = .empty,
    projections: ArrayList(g.Projection) = .empty,
    operands: ArrayList(g.Operand) = .empty,
    statements: ArrayList(g.Statement) = .empty,
    targets: ArrayList(g.Target) = .empty,
    blocks: ArrayList(g.BlockInfo) = .empty,
    /// How a call that owes nothing on the way out unwinds. `unreachable_` where a panic aborts.
    unwind: g.Unwind,

    pub fn local(b: *Builder, t: T) !g.Local {
        try b.locals.append(b.a, .{ .ty = t, .mutable = true, .origin = b.origin });
        return @fromBackingInt(@intCast(b.locals.items.len - 1));
    }

    pub fn project(b: *Builder, l: g.Local, p: g.Projection) !g.Place {
        try b.projections.append(b.a, p);
        return .{ .local = l, .path = .{ .start = @intCast(b.projections.items.len - 1), .len = 1 } };
    }

    pub fn borrow(b: *Builder, self: g.Local, variant: ?u32, index: u32, field: T, ts: ty.Types) !g.Local {
        const ref = try b.local(try ts.make(.{ .ref = .{ .ty = field, .mutability = .not, .region = .re_erased } }));
        const at = b.projections.items.len;
        try b.projections.append(b.a, .deref);
        if (variant) |v| try b.projections.append(b.a, .{ .downcast = v });
        try b.projections.append(b.a, .{ .field = .{ .index = index, .ty = field } });
        var place: g.Place = .{
            .local = self,
            .path = .{ .start = @intCast(at), .len = @intCast(b.projections.items.len - at) },
        };
        // A packed field can be read by value but a reference needs alignment.
        if (b.copy_fields) {
            const aligned = g.Place.of(try b.local(field));
            try b.statements.append(b.a, .{ .assign = .{ .place = aligned, .value = .{ .use = .{ .copy = place } } } });
            place = aligned;
        }
        try b.statements.append(b.a, .{ .assign = .{
            .place = .of(ref),
            .value = .{ .ref = .{ .region = .erased, .kind = .shared, .place = place } },
        } });
        return ref;
    }

    /// The caller fills in the first block of each variant as it emits it.
    pub fn dispatch(b: *Builder, self: g.Local, adt: *const query.Adt) !usize {
        const base = b.targets.items.len;
        if (adt.variants.len == 0) {
            try b.end(.unreachable_);
            return base;
        }
        const tag: T = .prim(adt.repr.int orelse .isize);
        const value = g.Place.of(try b.local(tag));
        const place = try b.project(self, .deref);
        try b.statements.append(b.a, .{ .assign = .{ .place = value, .value = .{ .discriminant = place } } });
        for (0..adt.variants.len) |v| try b.targets.append(b.a, .{ .value = v, .block = undefined });
        try b.end(.{ .switch_int = .{
            .value = .{ .copy = value },
            .ty = tag,
            .targets = .{ .start = @intCast(base), .len = @intCast(adt.variants.len) },
            .otherwise = null,
            .names = .variants,
        } });
        return base;
    }

    fn receiver(b: *Builder, ts: ty.Types, t: T, place: g.Place, kind: ty.ClosureKind) !g.Operand {
        const mutable = kind == .fn_mut;
        const l = try b.local(try ts.make(.{ .ref = .{
            .ty = t,
            .mutability = if (mutable) .mut else .not,
            .region = .re_erased,
        } }));
        try b.statements.append(b.a, .{ .assign = .{
            .place = .of(l),
            .value = .{ .ref = .{ .region = .erased, .kind = if (mutable) .mutable else .shared, .place = place } },
        } });
        return .{ .move = .of(l) };
    }

    fn forward(b: *Builder, target: T, out: g.Local) !void {
        const diverges = b.locals.items[@backingInt(out)].ty == T.never;
        const args: g.Range = .{ .len = @intCast(b.operands.items.len) };
        try b.end(.{ .call = .{
            .callee = .{ .constant = .{ .ty = target, .value = .zero_sized } },
            .args = args,
            .dest = .of(out),
            .target = if (diverges) null else @fromBackingInt(1),
            .unwind = b.unwind,
        } });
        if (!diverges) try b.end(.return_);
    }

    /// Ends a block that holds every statement since the last one.
    pub fn end(b: *Builder, terminator: g.Terminator) !void {
        const from = if (b.blocks.items.len == 0) 0 else blk: {
            const last = b.blocks.items[b.blocks.items.len - 1].statements;
            break :blk last.start + last.len;
        };
        try b.blocks.append(b.a, .{
            .origin = b.origin,
            .terminator = terminator,
            .statements = .{ .start = from, .len = @intCast(b.statements.items.len - from) },
        });
    }

    /// Ends a program point that only a panic reaches: drops `l`, then goes on with the panic at `next`.
    pub fn dropUnwinding(b: *Builder, l: g.Local, next: usize) !void {
        try b.end(.{ .drop = .{ .place = .of(l), .target = @fromBackingInt(@intCast(next)), .unwind = .terminate } });
        b.blocks.items[b.blocks.items.len - 1].cleanup = true;
    }

    pub fn resumeUnwinding(b: *Builder) !void {
        try b.end(.unwind_resume);
        b.blocks.items[b.blocks.items.len - 1].cleanup = true;
    }

    pub fn finish(b: *Builder, queue: anytype, key: T, args: u32) !void {
        return b.finishAs(queue, key, args, .{});
    }

    pub fn finishAs(b: *Builder, queue: anytype, key: T, args: u32, flags: ty.SigFlags) !void {
        try made(queue, key, try b.body(queue, key, args), flags);
    }

    pub fn body(b: *Builder, queue: anytype, key: T, args: u32) !g.Body {
        return .{
            .phase = .lowered,
            .owner = queue.ts.get(key).fn_def.def,
            .args = args,
            .locals = b.locals.items,
            .blocks = b.blocks.items,
            .statements = b.statements.items,
            .statement_origins = &.{},
            .projections = b.projections.items,
            .operands = b.operands.items,
            .targets = b.targets.items,
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
        };
    }
};

fn signature(queue: anytype, b: *const g.Head, args: T, flags: ty.SigFlags) !ty.FnShape {
    const parts = try queue.scratch.alloc(ty.Arg, b.args + 1);
    for (parts[0..b.args], b.locals[1..][0..b.args]) |*part, info| {
        part.* = .of(.ty, try queue.represent(info.ty, args));
    }
    parts[b.args] = .of(.ty, try queue.represent(b.locals[0].ty, args));
    return .of(queue.ts, .{ .tys = try queue.ts.list(parts), .flags = flags, .abi = .empty });
}

/// An extra type argument distinguishes a shim from its written item.
fn shimKey(queue: anytype, item: anytype, marker: T) !T {
    const ts = queue.ts;
    const args = ts.items(item.args);
    const extended = try queue.scratch.alloc(ty.Arg, args.len + 1);
    @memcpy(extended[0..args.len], args);
    extended[args.len] = .of(.ty, marker);
    return ts.make(.{ .fn_def = .{ .def = item.def, .args = try ts.list(extended) } });
}

/// The vtable entry of a method that takes `self` by value: it takes a pointer and moves the value out.
pub fn byValue(queue: anytype, item: T, source: T) !T {
    const ts = queue.ts;
    const f = ts.get(item).fn_def;
    const key = try shimKey(queue, f, source);
    if (queue.madeOf(key) != null) return key;
    const written = ts.items(ts.get(try queue.concrete((try queue.q.signature(f.def)).sig, f.args)).sig.tys);
    const n: u32 = @intCast(written.len - 1);
    if (n == 0 or written[0].term() != source) return error.InvalidVtableReceiver;
    var b = try start(queue, key);
    const out = try b.local(written[n].term());
    const self = try b.local(try ts.make(.{ .ptr = .{ .ty = source, .mutability = .mut } }));
    try b.operands.append(b.a, .{ .move = try b.project(self, .deref) });
    for (written[1..n]) |t| try b.operands.append(b.a, .{ .move = .of(try b.local(t.term())) });
    try b.forward(item, out);
    try b.finish(queue, key, n);
    return key;
}

/// The function that a pointer to a method of an object type calls: the method has code only in the vtable, so this
/// asks it there.
pub fn indirect(queue: anytype, item: T) !T {
    const ts = queue.ts;
    const f = ts.get(item).fn_def;
    const key = try shimKey(queue, f, item);
    if (queue.madeOf(key) != null) return key;
    const sig = ts.get(try queue.concrete((try queue.q.signature(f.def)).sig, f.args)).sig;
    if (sig.flags.variadic or sig.abi != .empty) return error.GapCallableShim;
    const types = ts.items(sig.tys);
    const n: u32 = @intCast(types.len - 1);
    var b = try start(queue, key);
    const out = try b.local(types[n].term());
    for (types[0..n]) |t| try b.operands.append(b.a, .{ .move = .of(try b.local(t.term())) });
    try b.forward(item, out);
    try b.finishAs(queue, key, n, sig.flags);
    return key;
}

/// The function that a pointer to a closure without captures calls: it makes the closure and calls it.
pub fn pointed(queue: anytype, closure: T, pointer: T) !T {
    const ts = queue.ts;
    if (ts.tag(closure) != .closure or ts.tag(pointer) != .fn_ptr) return error.InvalidClosurePointer;
    if ((try queue.layout.captures(closure)).len != 0) return error.InvalidClosurePointer;
    const c = ts.get(closure).closure;
    const key = try shimKey(queue, c, pointer);
    if (queue.madeOf(key) != null) return key;
    const sig = ts.get(try @import("../types/fold.zig").called(ts, pointer)).sig;
    if (sig.flags.variadic or sig.abi != .empty) return error.InvalidClosurePointer;
    const types = ts.items(sig.tys);
    const n: u32 = @intCast(types.len - 1);
    var b = try start(queue, key);
    const out = try b.local(types[n].term());
    for (types[0..n]) |t| _ = try b.local(t.term());
    const self = try b.local(closure);
    try b.statements.append(b.a, .{ .assign = .{
        .place = .of(self),
        .value = .{ .aggregate = .{ .kind = .{ .closure = .{ .def = c.def, .args = c.args } }, .fields = .{} } },
    } });
    const kind = (try queue.q.callable(c.def)).kind;
    try b.operands.append(
        b.a,
        if (kind == .fn_once) .{ .move = .of(self) } else try b.receiver(ts, closure, .of(self), kind),
    );
    for (0..n) |i| try b.operands.append(b.a, .{ .move = .of(@fromBackingInt(@intCast(i + 1))) });
    const target = try ts.make(.{ .fn_def = .{ .def = c.def, .args = c.args } });
    try b.forward(target, out);
    try b.finishAs(queue, key, n, sig.flags);
    return key;
}

/// A `#[track_caller]` function called from here reports where the library declares the method, as in rustc.
fn start(queue: anytype, key: T) !Builder {
    return .{
        .a = queue.scratch,
        .unwind = if (queue.panic == .unwind) .resume_ else .unreachable_,
        .origin = adapters.definitionSite(queue.q, queue.ts.get(key).fn_def.def).origin,
    };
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
    try b.statements.append(b.a, .{ .assign = .{
        .place = .of(out),
        .value = .{ .cast = .{ .kind = .transmute, .ty = to, .value = .{ .move = .of(value) } } },
    } });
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
    var aggregate: g.Aggregate = .tuple;
    const fields: []const T = switch (ts.get(t)) {
        .fn_def, .fn_ptr, .arbitrary_int, .pattern => &.{},
        inline .closure, .coroutine_closure => |c| blk: {
            aggregate = .{ .closure = .{ .def = c.def, .args = c.args } };
            break :blk try queue.layout.captures(t);
        },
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
    var table = typing.infer.Table.codegen(queue.scratch, ts);
    defer table.deinit();
    var solver = typing.solve.Solver(@TypeOf(q)).init(q, &table, &queue.solve_cache, T.no_args);
    const copy = q.lang(.copy) orelse return error.GapCopyTrait;
    if ((try solver.prove(try solver.traitGoal(copy, f.args))).status == .yes) {
        const value = try b.project(self, .deref);
        // `()` and functions have no bytes to copy.
        if (t != T.unit) {
            try b.statements.append(b.a, .{ .assign = .{
                .place = .of(out),
                .value = .{ .use = .{ .copy = value } },
            } });
        }
        try b.end(.return_);
        try b.finish(queue, key, 1);
        return true;
    }
    try @import("given_clone.zig").fields(&b, queue, key, out, self, fields, null, aggregate);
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
    const written = ts.items(ts.get(try queue.concrete(
        (try q.signature(ts.get(key).fn_def.def)).sig,
        ts.get(key).fn_def.args,
    )).sig.tys);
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
        inline .closure, .coroutine_closure => |closure| blk: {
            const target = try ts.make(.{ .fn_def = .{ .def = closure.def, .args = closure.args } });
            const info = try q.callable(closure.def);
            const kind = info.kind;
            if (wanted == .fn_once) {
                if (info.moved) |def| {
                    // The closure ends with this call, so the future holds what the closure held.
                    const future = written[2].term();
                    if (ts.tag(future) != .coroutine or ts.get(future).coroutine.def != def) {
                        return error.InvalidCallArguments;
                    }
                    for (fields, 0..) |t, i| {
                        try b.operands.append(b.a, .{ .move = try b.project(args, .{ .field = .{
                            .index = @intCast(i),
                            .ty = t.term(),
                        } }) });
                    }
                    for (try queue.layout.captures(callable), 0..) |t, i| {
                        try b.operands.append(b.a, .{ .move = try b.project(self, .{ .field = .{
                            .index = @intCast(i),
                            .ty = t,
                        } }) });
                    }
                    const c = ts.get(future).coroutine;
                    try b.statements.append(b.a, .{ .assign = .{
                        .place = .of(out),
                        .value = .{ .aggregate = .{
                            .kind = .{ .coroutine = .{ .def = c.def, .args = c.args } },
                            .fields = .{ .start = 0, .len = @intCast(b.operands.items.len) },
                        } },
                    } });
                    try b.end(.return_);
                    return b.finish(queue, key, 2);
                }
            }
            const receiver: g.Operand = if (kind == wanted)
                .{ .move = .of(self) }
            else
                try b.receiver(ts, callable, value, kind);
            owned = wanted == .fn_once and kind != .fn_once;
            try b.operands.append(b.a, receiver);
            break :blk .{ .constant = .{ .ty = target, .value = .zero_sized } };
        },
        else => return error.InvalidCallArguments,
    };
    for (fields, 0..) |t, i| {
        try b.operands.append(b.a, .{ .move = try b.project(args, .{ .field = .{
            .index = @intCast(i),
            .ty = t.term(),
        } }) });
    }
    const diverges = written[2].term() == T.never;
    const landing: u32 = if (diverges) 1 else 3;
    const lands = owned and b.unwind == .resume_;
    try b.end(.{ .call = .{
        .callee = callee,
        .args = .{ .start = 0, .len = @intCast(b.operands.items.len) },
        .dest = .of(out),
        .target = if (diverges) null else @fromBackingInt(1),
        .unwind = if (lands) .{ .cleanup = @fromBackingInt(landing) } else b.unwind,
    } });
    if (!diverges) {
        // `call_once` owns the closure, and a body that only borrows it leaves it whole.
        if (owned) try b.end(.{ .drop = .{ .place = .of(self), .target = @fromBackingInt(2), .unwind = b.unwind } });
        try b.end(.return_);
    }
    if (lands) {
        try b.dropUnwinding(self, landing + 1);
        try b.resumeUnwinding();
    }
    try b.finish(queue, key, 2);
}
