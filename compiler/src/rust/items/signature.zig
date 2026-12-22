const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const query = @import("../types/query.zig");
const Context = @import("context.zig").Context;
const lower = @import("lower.zig");
const Def = ids.Def;
const Error = query.Error;

pub fn signature(q: anytype, d: Def) Error!query.Signature {
    if (q.kind(d) == .constructor) return constructor(q, d);
    var c = Context{ .regions = (try q.generics(d)).late_regions };
    switch (q.node(d)) {
        .item_fn => |f| {
            var flags = f.flags;
            if (@import("data.zig").hasAttribute(q, d, "rustc_comptime")) flags.is_const = true;
            var abi = f.abi;
            var owner = d;
            if (q.parent(d)) |parent| {
                if (q.kind(parent) == .foreign_mod) {
                    owner = parent;
                    abi = q.node(parent).item_foreign_mod.abi;
                    flags.is_extern = true;
                    flags.is_unsafe = !flags.is_safe;
                } else if (q.kind(parent) == .impl) {
                    // Without a trait to say it, `const impl` makes each of its functions const.
                    const block = q.node(parent).item_impl;
                    if (block.trait == .none and block.flags.is_const) {
                        if (f.flags.is_const) return q.fail(d, "redundant const in a const impl");
                        flags.is_const = true;
                    }
                }
            }
            var result = try function(q, d, &c, flags, try convention(q, owner, flags.is_extern, abi), f.params, f.ret);
            result.implicit = q.source(d).tree.hidden(f, try q.active(d, f.params));
            return result;
        },
        .expr_closure => |f| {
            c.regions = f.binder.len;
            c.binder = f.binder;
            // What the source leaves out, the body around the closure infers.
            const tr = &q.source(d).tree;
            if (f.ret == .none or tr.inferred(f.ret)) return (try q.callable(d)).signature;
            for (try q.active(d, f.params)) |n| {
                const written = tr.as(.param, n).ty;
                if (written == .none or tr.inferred(written)) return (try q.callable(d)).signature;
            }
            return function(q, d, &c, .{ .is_const = f.flags.is_const, .is_async = f.flags.is_async, .is_gen = f.flags.is_gen }, .empty, f.params, f.ret);
        },
        // An `async` or `gen` block. Its body says what it gives.
        .block => return (try q.callable(d)).signature,
        else => return q.fail(d, "signature of non-function"),
    }
}

pub fn pointer(q: anytype, d: Def, c: *Context, n: tree.Index) Error!ty.Ty {
    const f = q.source(d).tree.as(.ty_fn, n);
    var nested = Context{ .regions = f.binder.len, .binder = f.binder, .depth = c.depth + 1, .generics = c.generics, .holes = c.holes, .around = c, .shut = true };
    const result = try function(q, d, &nested, f.flags, try convention(q, d, f.flags.is_extern, f.abi), f.params, f.ret);
    return q.types.make(.{ .fn_ptr = .{ .regions = result.regions, .sig = result.sig } });
}

fn convention(q: anytype, d: Def, external: bool, abi: tree.OptToken) Error!ids.Symbol {
    const tok = abi.unwrap() orelse return if (external) try q.symbol("C") else .empty;
    const literal = q.text(q.source(d).tokens.text[@backingInt(tok)]);
    const start = std.mem.findScalar(u8, literal, '"') orelse return q.fail(d, "ABI literal");
    const end = std.mem.findScalarLast(u8, literal, '"') orelse return q.fail(d, "ABI literal");
    if (end <= start + 1) return q.fail(d, "E0703");
    const name = literal[start + 1 .. end];
    if (std.mem.findScalar(u8, name, '\\') != null) return q.gap(d, "escaped ABI");
    return if (std.mem.eql(u8, name, "Rust")) .empty else try q.symbol(name);
}

fn function(q: anytype, d: Def, c: *Context, flags: tree.FnFlags, abi: ids.Symbol, list: tree.List, ret: tree.Index) Error!query.Signature {
    if (flags.is_gen) return q.gap(d, "generator signature");
    const tr = &q.source(d).tree;
    const params = try q.active(d, list);
    const count = params.len - @as(usize, @intFromBool(flags.variadic));
    var buf: [16]ty.Arg = undefined;
    const args = if (count < buf.len) buf[0 .. count + 1] else try q.a.alloc(ty.Arg, count + 1);
    var has_self = false;
    c.input = true;
    for (params[0..count], 0..) |param, i| {
        const input = switch (tr.get(param)) {
            .param_self => |p| blk: {
                if (i != 0) return q.fail(d, "misplaced receiver");
                has_self = true;
                const base = try lower.lower(q, d, c, p.ty);
                if (p.by_ref == .yes) {
                    const region = try lower.lifetime(q, d, c, p.lifetime);
                    break :blk try q.types.make(.{ .ref = .{ .ty = base, .region = region, .mutability = if (p.mutability == .mut) .mut else .not } });
                }
                break :blk base;
            },
            .param => |p| blk: {
                if (p.ty == .none) return q.fail(d, "inferred closure parameter");
                break :blk try lower.lower(q, d, c, p.ty);
            },
            else => return q.fail(d, "parameter syntax"),
        };
        args[i] = .of(.ty, input);
    }
    c.input = false;
    if (ret != .none) c.output = try elidedOutput(q, d, has_self, args[0..count]);
    const result_ty = if (ret != .none) try lower.lower(q, d, c, ret) else ty.Term.unit;
    args[count] = .of(.ty, if (flags.is_async) try asyncOutput(q, d, c) else result_ty);
    return .{
        .sig = try q.types.make(.{ .sig = .{ .tys = try q.types.list(args), .flags = .{ .is_unsafe = flags.is_unsafe, .variadic = flags.variadic }, .abi = abi } }),
        .regions = c.regions,
        .constness = if (flags.is_const) .const_ else .not,
        .has_self = has_self,
        .is_async = flags.is_async,
    };
}

fn asyncOutput(q: anytype, d: Def, c: *Context) Error!ty.Ty {
    for (q.children(d)) |child| {
        if (q.kind(child) == .opaque_type and q.node(child) == .item_fn) return lower.opaqueType(q, d, c, child);
    }
    return q.fail(d, "async opaque definition");
}

fn constructor(q: anytype, d: Def) Error!query.Signature {
    const variant = q.parent(d) orelse return q.fail(d, "constructor parent");
    const adt = if (q.kind(variant) == .variant) q.parent(variant) orelse return q.fail(d, "variant parent") else variant;
    const children = q.children(variant);
    var buf: [16]ty.Arg = undefined;
    const args: []ty.Arg = if (children.len < buf.len) &buf else try q.a.alloc(ty.Arg, children.len + 1);
    var count: usize = 0;
    for (children) |child| {
        if (q.kind(child) != .field) continue;
        args[count] = .of(.ty, try q.typeOf(child));
        count += 1;
    }
    args[count] = .of(.ty, try q.types.make(.{ .adt = .{ .def = adt, .args = try q.identity(adt) } }));
    return .{ .regions = 0, .sig = try q.types.make(.{ .sig = .{ .tys = try q.types.list(args[0 .. count + 1]), .abi = .empty, .flags = .{} } }), .has_self = false, .constness = .const_ };
}

// Only lifetimes free at the outer binder count. In particular,
// fn(&'a T, for<'b> fn(&'b T, &'a T)) -> &T returns &'a T.
fn outputRegion(q: anytype, d: Def, args: []const ty.Arg) Error!?ty.Region {
    var scan = Regions{ .ts = q.types };
    defer scan.spill.deinit(q.types.allocator());
    for (args) |arg| {
        _ = scan.visit(arg.term()) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.TooDeep => return q.gap(d, "elision nesting"),
        };
        if (scan.ambiguous) return null;
    }
    return scan.only;
}

const Regions = struct {
    ts: ty.Types,
    depth: u32 = 0,
    nesting: u32 = 0,
    only: ?ty.Region = null,
    ambiguous: bool = false,
    seen: [16]u64 = undefined,
    used: usize = 0,
    spill: IdMap(u64, void) = .empty,

    pub fn visit(self: *Regions, t: ty.Term) error{ OutOfMemory, TooDeep }!ty.Term {
        if (self.ambiguous or !self.ts.flags(t).has_region) return t;
        // An alias may duplicate an entire subtree at each expansion.
        const key = (@as(u64, self.depth) << 32) | @backingInt(t);
        for (self.seen[0..self.used]) |other| if (other == key) return t;
        if (self.used < self.seen.len) {
            self.seen[self.used] = key;
            self.used += 1;
        } else if ((try self.spill.getOrPut(self.ts.allocator(), key)).found_existing) return t;
        if (self.nesting == 256) return error.TooDeep;
        self.nesting += 1;
        defer self.nesting -= 1;
        const kind = self.ts.get(t);
        switch (kind) {
            .re_param, .re_static => self.add(t),
            .re_bound => |r| if (r.depth >= self.depth) {
                self.add(try self.ts.make(.{ .re_bound = .{ .depth = r.depth - self.depth, .index = r.index } }));
            },
            .dynamic => |x| {
                self.depth += 1;
                defer self.depth -= 1;
                // `&dyn Any` says one lifetime: the `'static` comes from the trait or from no reference around it.
                if (x.region != ty.Term.re_static) _ = try self.visit(x.region);
                _ = try self.visit(x.preds);
            },
            else => {
                const enters = kind == .fn_ptr;
                self.depth += @intFromBool(enters);
                defer self.depth -= @intFromBool(enters);
                _ = try fold.mapChildren(self.ts, t, self);
            },
        }
        return t;
    }
    fn add(self: *Regions, r: ty.Region) void {
        if (self.only != null and self.only.? != r) self.ambiguous = true;
        self.only = r;
    }
};

pub const Closure = struct {
    def: Def,
    value: query.Callable,
    coroutine: ?query.Coroutine,
    pub fn before(_: void, l: Closure, r: Closure) bool {
        return l.def.raw() < r.def.raw();
    }
};

pub fn closures(q: anytype, owner: Def) Error![]const Closure {
    const above = q.db.above orelse return q.fail(owner, "body source unavailable");
    return above.closures(q, owner);
}

pub fn checked(q: anytype, d: Def) Error!query.Stored {
    const above = q.db.above orelse return q.fail(d, "body source unavailable");
    return above.checked(q, d);
}

pub fn graph(q: anytype, d: Def) Error!query.Stored {
    const above = q.db.above orelse return q.fail(d, "body source unavailable");
    return above.graph(q, d, false);
}

pub fn graphInConst(q: anytype, d: Def) Error!query.Stored {
    const above = q.db.above orelse return q.fail(d, "body source unavailable");
    return above.graph(q, d, true);
}

pub fn revealed(q: anytype, d: Def) Error!ty.Ty {
    const above = q.db.above orelse return q.fail(d, "body source unavailable");
    return above.revealed(q, d);
}

pub fn callable(q: anytype, d: Def) Error!query.Callable {
    if (@hasField(@TypeOf(q.*), "bodies")) return q.bodies.callable(d);
    return (try closure(q, d)).value;
}

pub fn coroutine(q: anytype, d: Def) Error!query.Coroutine {
    if (@hasField(@TypeOf(q.*), "bodies")) return q.bodies.coroutine(d);
    return (try closure(q, d)).coroutine orelse q.fail(d, "not a coroutine");
}

/// What a coroutine can hold while it is suspended, or why its graph could not be made.
pub const Held = struct {
    def: Def,
    types: union(enum) { known: ty.List, refused: struct { state: @import("../state.zig").State, reason: []const u8 } },
    pub fn before(_: void, l: Held, r: Held) bool {
        return l.def.raw() < r.def.raw();
    }
};

pub fn suspended(q: anytype, owner: Def) Error![]const Held {
    const above = q.db.above orelse return q.fail(owner, "body source unavailable");
    return above.held(q, owner);
}

pub fn held(q: anytype, d: Def) Error!ty.List {
    const found = try record(q, d, try q.suspended(try maker(q, d)));
    return switch (found.types) {
        .known => |list| list,
        .refused => |r| q.report(d, r.state, r.reason),
    };
}

/// The value of an opaque type, in the parameters of its own. The body that defines it is checked for this.
/// The record of a closure, or of the coroutine that an `async fn` makes, which is known by that function.
fn closure(q: anytype, d: Def) Error!Closure {
    return record(q, d, try q.closures(try maker(q, d)));
}

/// Whose body makes the closure.
fn maker(q: anytype, d: Def) Error!Def {
    var owner = d;
    while (q.kind(owner) == .closure) owner = q.parent(owner) orelse return q.fail(d, "closure owner");
    return owner;
}

fn record(q: anytype, d: Def, list: anytype) Error!@typeInfo(@TypeOf(list)).pointer.child {
    var lo: usize = 0;
    var hi = list.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        if (list[mid].def == d) return list[mid];
        if (list[mid].def.raw() < d.raw()) lo = mid + 1 else hi = mid;
    }
    return q.fail(d, "closure absent from checked body");
}

const SelfBorrow = struct {
    ts: ty.Types,
    self: ty.Ty,
    region: ?ty.Region = null,
    several: bool = false,
    nesting: u32 = 0,

    pub fn visit(w: *SelfBorrow, t: ty.Term) error{ OutOfMemory, TooDeep }!ty.Term {
        if (t == w.self or !w.ts.flags(t).has_region) return t;
        if (w.nesting == 256) return error.TooDeep;
        w.nesting += 1;
        defer w.nesting -= 1;
        switch (w.ts.get(t)) {
            .ref => |r| if (r.ty == w.self) {
                w.several = w.several or (w.region != null and w.region.? != r.region);
                w.region = r.region;
                return t;
            },
            // A region bound inside is not one of the signature's.
            .fn_ptr, .dynamic => return t,
            else => {},
        }
        return fold.mapChildren(w.ts, t, w);
    }
};

pub fn elidedOutput(q: anytype, d: Def, has_self: bool, inputs: []const ty.Arg) Error!?ty.Region {
    if (has_self) {
        // In `self: Pin<&mut Self>` it is the reference to Self that counts.
        var borrow: SelfBorrow = .{ .ts = q.types, .self = try lower.selfType(q, d) };
        _ = borrow.visit(inputs[0].term()) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.TooDeep => return q.gap(d, "elision nesting"),
        };
        if (borrow.several) return null;
        if (borrow.region) |r| return r;
        // A by-value self parameter spells no lifetimes, even if expanding
        // Self would expose regions from the enclosing impl.
        const tr = &q.source(d).tree;
        const first = (try q.active(d, q.node(d).item_fn.params))[0];
        if (tr.tag(tr.as(.param_self, first).ty) == .ty_self_implicit) return outputRegion(q, d, inputs[1..]);
    }
    return outputRegion(q, d, inputs);
}

pub fn declared(q: anytype, d: Def) Error!ty.Ty {
    const f = q.node(d).item_fn;
    if (f.ret == .none) return .unit;
    const sig = try q.signature(d);
    const terms = q.types.items(q.types.get(sig.sig).sig.tys);
    const inputs = terms[0 .. terms.len - 1];
    var c = Context{ .regions = sig.regions };
    c.output = try elidedOutput(q, d, sig.has_self, inputs);
    return lower.lower(q, d, &c, f.ret);
}

test "rust.items elision visits shared terms under each binder" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts = ty.Types{ .global = global };
    const region = try ts.make(.{ .re_bound = .{ .depth = 0, .index = 0 } });
    const reference = try ts.make(.{ .ref = .{ .ty = .bool, .region = region, .mutability = .not } });
    const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(&.{ .of(.ty, reference), .of(.ty, .unit) }), .flags = .{}, .abi = .empty } });
    const ptr = try ts.make(.{ .fn_ptr = .{ .regions = 1, .sig = sig } });
    var scan = Regions{ .ts = ts };
    defer scan.spill.deinit(t.allocator);
    _ = try scan.visit(ptr);
    try t.expect(scan.only == null);
    _ = try scan.visit(reference);
    try t.expectEqual(region, scan.only.?);
    _ = try scan.visit(.re_static);
    try t.expect(scan.ambiguous);
}
