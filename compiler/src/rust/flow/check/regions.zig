//! For a direct reference return every reaching source must outlive one
//! universal region. Solve that column of the outlives relation once, then
//! propagate failing sources through the CFG. A reassignment kills the old
//! source even when the two assignments target the same named binding.
const std = @import("std");
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const ids = @import("../../ids.zig");
const Fault = @import("../fault.zig").Fault;
const A = std.mem.Allocator;
const T = ty.Term;

const Bounds = struct {
    const Edge = struct { longer: T, next: ?usize };
    heads: std.AutoHashMapUnmanaged(T, usize) = .empty,
    edges: std.ArrayList(Edge) = .empty,
    proven: std.AutoHashMapUnmanaged(T, void) = .empty,

    fn add(self: *Bounds, a: A, longer: T, shorter: T) !void {
        const index = self.edges.items.len;
        try self.edges.append(a, .{ .longer = longer, .next = self.heads.get(shorter) });
        try self.heads.put(a, shorter, index);
    }

    fn solve(self: *Bounds, a: A, target: T, forward: bool) !void {
        var queue: std.ArrayList(T) = .empty;
        try queue.append(a, target);
        if (forward) try queue.append(a, T.re_static);
        while (queue.pop()) |r| {
            if ((try self.proven.getOrPut(a, r)).found_existing) continue;
            var edge = self.heads.get(r);
            while (edge) |i| {
                const e = self.edges.items[i];
                try queue.append(a, e.longer);
                edge = e.next;
            }
        }
    }

    fn collect(self: *Bounds, a: A, ts: ty.Types, q: anytype, owner: ids.Def) !void {
        var d = owner;
        for (0..64) |_| {
            for (try q.predicates(d)) |p| {
                switch (ts.get(p)) {
                    .outlives_region => |r| {
                        if (r.regions != 0) return error.GapBoundOutlives;
                        try self.add(a, r.a, r.b);
                    },
                    .outlives_ty => |r| {
                        if (r.regions != 0) return error.GapBoundOutlives;
                        const subject = ts.get(r.ty);
                        if (subject == .ref) try self.add(a, subject.ref.region, r.region);
                    },
                    else => {},
                }
            }
            d = q.parent(d) orelse return;
            switch (q.kind(d)) {
                .impl, .trait, .fn_, .assoc_fn => {},
                else => return,
            }
        } else return error.GapRegionParentDepth;
    }
};

// Erasure clears has_region. A nominal value can still carry a loan in a
// lifetime argument or a substituted field type.
pub const OwnedResults = struct {
    seen: std.AutoHashMapUnmanaged(T, void) = .empty,

    pub fn require(self: *OwnedResults, a: A, ts: ty.Types, t: T, depth: usize) anyerror!void {
        if (depth >= 128) return error.GapCallResultDepth;
        if (@backingInt(t) <= @backingInt(T.unit)) return;
        if ((try self.seen.getOrPut(a, t)).found_existing) return;
        const args = switch (ts.get(t)) {
            .prim, .arbitrary_int, .fn_ptr, .fn_def, .ptr => return,
            inline .pattern, .via => |v| return self.require(a, ts, v.ty, depth + 1),
            .array => |arr| return self.require(a, ts, arr.elem, depth + 1),
            .tuple => |v| v.elems,
            .adt => |v| v.args,
            else => return error.CallResultRegions,
        };
        for (ts.items(args)) |arg| switch (arg.sort) {
            .region => return error.CallResultRegions,
            .ty => try self.require(a, ts, arg.term(), depth + 1),
            .const_ => {},
        };
    }
};

const Status = enum { unseen, queued, done };
const Word = struct {
    short: u64 = 0,
    unknown: u64 = 0,
    local: u64 = 0,

    fn join(w: *Word, src: Word) bool {
        const changed = src.short & ~w.short | src.unknown & ~w.unknown | src.local & ~w.local;
        w.short |= src.short;
        w.unknown |= src.unknown;
        w.local |= src.local;
        return changed != 0;
    }
};
const Source = struct {
    short: bool = false,
    unknown: bool = false,
    local: bool = false,
};

// Early-bound regions require substitution. A shared late-bound result
// keeps every matching input alive, even when the body selects just one.
pub const Call = union(enum) { permanent, argument: g.Operand, shared: []const g.Operand };
pub const Calls = std.AutoHashMapUnmanaged(usize, Call);
pub fn callsFor(a: A, ts: ty.Types, q: anytype, b: *const g.Body) !Calls {
    var calls: Calls = .empty;
    var shared: std.ArrayList(g.Operand) = .empty;
    defer shared.deinit(a);
    for (b.blocks, 0..) |block, i| {
        if (block.terminator != .call) continue;
        const c = block.terminator.call;
        if (c.target == null or c.dest.path.len != 0 or c.callee != .constant) continue;
        const callee = ts.get(c.callee.constant.ty);
        if (callee != .fn_def) continue;
        const def = callee.fn_def.def;
        switch (q.kind(def)) {
            .fn_, .assoc_fn => {},
            else => continue,
        }
        const sig = try q.signature(def);
        const terms = ts.items(ts.get(sig.sig).sig.tys);
        if (terms.len != @as(usize, c.args.len) + 1) continue;
        const ret = ts.get(terms[c.args.len].term());
        if (ret == .param and try unrelated(ts, q, def, terms[0..c.args.len], terms[c.args.len].term())) {
            try calls.put(a, i, .permanent);
            continue;
        }
        const dest = ts.tag(b.locals[@backingInt(c.dest.local)].ty);
        if (dest != .ref and dest != .param) continue;
        // The erased signature of a generic identity has no lifetime.
        // Its instantiation can still carry the caller's loan.
        if (ret == .param and c.args.len == 1 and terms[0].term() == terms[1].term()) {
            try calls.put(a, i, .{ .argument = b.operands[c.args.start] });
            continue;
        }
        if (ret != .ref or ts.flags(ret.ref.ty).has_region) continue;
        if (ret.ref.region == T.re_static) {
            try calls.put(a, i, .permanent);
            continue;
        }
        if (ts.tag(ret.ref.region) != .re_bound) continue;
        shared.clearRetainingCapacity();
        var source: ?g.Operand = null;
        for (terms[0..c.args.len], 0..) |term, j| {
            if (!ts.flags(term.term()).has_region) continue;
            const v = ts.get(term.term());
            if (v != .ref or ts.flags(v.ref.ty).has_region) break;
            // Independent late-bound inputs cannot shorten the chosen one.
            // Early-bound inputs might have explicit outlives predicates.
            if (v.ref.region != ret.ref.region) {
                if (ts.tag(v.ref.region) != .re_bound and v.ref.region != T.re_static) break;
                continue;
            }
            if (source) |first| {
                if (ret.ref.mutability == .mut) break;
                if (shared.items.len == 0) try shared.append(a, first);
                try shared.append(a, b.operands[c.args.start + j]);
            } else source = b.operands[c.args.start + j];
        } else if (source) |op| {
            if (shared.items.len == 0) {
                try calls.put(a, i, .{ .argument = op });
            } else {
                try calls.put(a, i, .{ .shared = try a.dupe(g.Operand, shared.items) });
            }
        }
    }
    return calls;
}

/// Whether the caller chooses this result type freely, so that its lifetimes
/// owe nothing to an argument: no input names it, and no bound ties it to
/// anything else.
fn unrelated(ts: ty.Types, q: anytype, callee: ids.Def, inputs: []const ty.Arg, result: T) !bool {
    for (inputs) |input| if (try mentions(ts, input.term(), result)) return false;
    var d = callee;
    for (0..64) |_| {
        for (try q.predicates(d)) |p| {
            if (ts.get(p) == .is_trait) {
                const args = ts.items(ts.get(p).is_trait.args);
                if (args.len == 1 and args[0].term() == result) continue;
            }
            if (try mentions(ts, p, result)) return false;
        }
        d = q.parent(d) orelse return true;
        switch (q.kind(d)) {
            .impl, .trait => {},
            else => return true,
        }
    } else return error.GapRegionParentDepth;
}

fn mentions(ts: ty.Types, t: T, wanted: T) !bool {
    var search: Mentions = .{ .ts = ts, .wanted = wanted };
    _ = try search.visit(t);
    return search.found;
}

const Mentions = struct {
    ts: ty.Types,
    wanted: T,
    found: bool = false,

    pub fn visit(m: *Mentions, t: T) anyerror!T {
        if (t == m.wanted) m.found = true;
        if (m.found or !m.ts.flags(t).has_param) return t;
        return fold.mapChildren(m.ts, t, m);
    }
};

const Flow = struct {
    b: *const g.Body,
    ts: ty.Types,
    calls: Calls,
    nested: bool = false,
    target: T,
    required: []const T,
    state: []Word,
    inputs: []Word,
    status: []Status,
    queue: std.ArrayList(g.Block),

    fn input(self: *Flow, block: g.Block) []Word {
        const n = self.state.len;
        return self.inputs[@as(usize, @backingInt(block)) * n ..][0..n];
    }

    fn edge(self: *Flow, block: g.Block) void {
        const st = &self.status[@backingInt(block)];
        var changed = st.* == .unseen;
        for (self.input(block), self.state) |*to, from| {
            if (to.join(from)) changed = true;
        }
        if (changed and st.* != .queued) {
            st.* = .queued;
            self.queue.appendAssumeCapacity(block);
        }
    }

    fn bit(l: g.Local) u64 {
        return @as(u64, 1) << @truncate(@backingInt(l));
    }
    fn get(self: *Flow, l: g.Local) Source {
        const w = self.state[@backingInt(l) / 64];
        const m = bit(l);
        return .{ .short = w.short & m != 0, .unknown = w.unknown & m != 0, .local = w.local & m != 0 };
    }
    fn set(self: *Flow, l: g.Local, src: Source) void {
        const w = &self.state[@backingInt(l) / 64];
        const m = bit(l);
        inline for (.{ "short", "unknown", "local" }) |name| {
            const field = &@field(w, name);
            if (@field(src, name)) field.* |= m else field.* &= ~m;
        }
    }

    fn source(self: *Flow, value: g.Rvalue) Source {
        const unknown: Source = .{ .unknown = true };
        return switch (value) {
            .use => |v| switch (v) {
                .copy, .move => |p| if (p.path.len == 0) self.get(p.local) else unknown,
                .constant => |c| switch (c.value) {
                    .bytes, .static => .{},
                    .item => |item| if (item.promoted != null) .{} else unknown,
                    .term, .zero_sized => unknown,
                },
            },
            .ref => |r| blk: {
                const path = self.b.projection(r.place);
                if (path.len == 0 or path[0] != .deref) break :blk .{ .local = true };
                if (self.nested and path.len != 1) break :blk unknown;
                for (path[1..]) |step| if (step == .deref) break :blk unknown;
                if (self.ts.tag(self.b.locals[@backingInt(r.place.local)].ty) != .ref) break :blk unknown;
                break :blk self.get(r.place.local);
            },
            .cast => |c| if (c.kind == .unsize or c.kind == .witness) self.source(.{ .use = c.value }) else unknown,
            .thread_local, .raw_ref, .repeat, .aggregate, .checked, .unchecked, .binary, .unary, .runtime_check, .size_of, .align_of, .discriminant => unknown,
        };
    }

    fn reset(self: *Flow) void {
        @memset(self.status, .unseen);
        @memset(self.inputs, .{});
        @memset(self.state, .{});
    }

    fn run(self: *Flow) !?Fault {
        self.edge(.entry);
        while (self.queue.pop()) |id| {
            self.status[@backingInt(id)] = .done;
            @memcpy(self.state, self.input(id));
            const block = self.b.blocks[@backingInt(id)];
            const range = block.statements;
            const statements = self.b.statements[range.start..][0..range.len];
            for (statements, range.start..) |st, i| switch (st) {
                .storage_live, .storage_dead => |l| self.set(l, .{}),
                .assign => |x| {
                    if (x.place.path.len != 0) continue;
                    const dst = x.place.local;
                    if (self.ts.tag(self.b.locals[@backingInt(dst)].ty) != .ref) continue;
                    const src = self.source(x.value);
                    if (self.required[@backingInt(dst)] == self.target) {
                        if (src.unknown) return error.GapReturnProvenance;
                        if (src.local or src.short) return .{
                            .code = if (src.local) (if (dst == .ret) .escape else .dangling) else .lifetime,
                            .origin = self.b.statement_origins[i],
                        };
                    }
                    self.set(dst, src);
                },
                .copy_nonoverlapping => return error.GapIndirectRegionWrite,
                .set_discriminant, .assume, .fake_read, .ascribe, .mention => {},
            };
            // Cleanup paths cannot return normally.
            switch (block.terminator) {
                .goto => |next| self.edge(next),
                .switch_int => |sw| {
                    for (self.b.targets[sw.targets.start..][0..sw.targets.len]) |t| self.edge(t.block);
                    if (sw.otherwise) |next| self.edge(next);
                },
                .call => |c| if (c.target) |next| {
                    if (c.dest.path.len == 0) {
                        const src: Source = if (self.calls.get(@backingInt(id))) |call| switch (call) {
                            .permanent => .{},
                            .shared => |ops| blk: {
                                var joined: Source = .{ .unknown = self.nested };
                                for (ops) |op| {
                                    const v = self.source(.{ .use = op });
                                    joined.short = joined.short or v.short;
                                    joined.local = joined.local or v.local;
                                    joined.unknown = joined.unknown or v.unknown;
                                }
                                break :blk joined;
                            },
                            .argument => |op| if (self.nested) .{ .unknown = true } else self.source(.{ .use = op }),
                        } else .{ .unknown = true };
                        if (self.required[@backingInt(c.dest.local)] == self.target) {
                            if (src.unknown) return error.GapReturnCallRegions;
                            if (src.short or src.local) return .{ .code = if (src.local) (if (c.dest.local == .ret) .escape else .dangling) else .lifetime, .origin = block.origin };
                        }
                        self.set(c.dest.local, src);
                    }
                    self.edge(next);
                },
                .assert => |x| self.edge(x.target),
                .drop => |x| self.edge(x.target),
                .false_edge => |x| self.edge(x.real),
                .false_unwind => |x| self.edge(x.real),
                .return_, .unreachable_, .unwind_resume, .unwind_terminate => {},
                .yield, .tail_call, .asm_ => return error.GapReturnRegionTerminator,
            }
        }
        return null;
    }
};

fn element(ts: ty.Types, value: T) !T {
    var t = value;
    for (0..64) |_| switch (ts.get(t)) {
        inline .array, .slice => |v| t = v.elem,
        else => return t,
    };
    return error.GapRegionDepth;
}

// Each nested reference has its own outlives obligation. Once a mutable
// reference occurs, its entire pointee must also satisfy the reverse edge.
fn nestedReturns(a: A, ts: ty.Types, bounds: *Bounds, flow: *Flow, args: []const ty.Arg, output: T, required: []T) !?Fault {
    @memset(required, T.re_erased);
    flow.nested = true;
    var reverse: Bounds = .{};
    var invariant = false;
    var output_layer = output;
    const inputs = try a.alloc(T, args.len);
    for (inputs, args) |*dst, arg| dst.* = arg.term();
    for (0..64) |_| {
        const outer = ts.get(output_layer).ref;
        if (!ts.flags(outer.ty).has_region) return null;
        output_layer = try element(ts, outer.ty);
        const result = ts.get(output_layer);
        if (result != .ref or result.ref.region == T.re_erased) return error.GapNestedReturnRegion;
        if (!invariant and outer.mutability == .mut) {
            invariant = true;
            var it = bounds.heads.iterator();
            while (it.next()) |entry| {
                var edge: ?usize = entry.value_ptr.*;
                while (edge) |id| {
                    const v = bounds.edges.items[id];
                    try reverse.add(a, entry.key_ptr.*, v.longer);
                    edge = v.next;
                }
            }
        }
        flow.target = result.ref.region;
        required[0] = flow.target;
        bounds.proven.clearRetainingCapacity();
        try bounds.solve(a, flow.target, true);
        if (invariant) {
            reverse.proven.clearRetainingCapacity();
            if (flow.target != T.re_static) try reverse.solve(a, flow.target, false);
        }
        flow.reset();
        for (inputs, 1..) |*input, i| {
            const l: g.Local = @fromBackingInt(@as(u32, @intCast(i)));
            if (ts.tag(input.*) == .ref) input.* = try element(ts, ts.get(input.*).ref.ty) else input.* = T.unit;
            const from = ts.get(input.*);
            if (from != .ref or from.ref.region == T.re_erased) {
                flow.set(l, .{ .unknown = true });
                continue;
            }
            const r = from.ref.region;
            const back = !invariant or flow.target == T.re_static or reverse.proven.contains(r);
            flow.set(l, .{ .short = !bounds.proven.contains(r) or !back });
        }
        if (try flow.run()) |fault| return fault;
    }
    return error.GapRegionDepth;
}

pub fn check(a: A, ts: ty.Types, q: anytype, b: *const g.Body, calls: Calls) !?Fault {
    if (ts.tag(b.locals[0].ty) != .ref and b.annotations.len == 0) return null;
    var args: []const ty.Arg = &.{};
    const output = switch (q.kind(b.owner)) {
        .fn_, .assoc_fn => blk: {
            const sig = try q.signature(b.owner);
            const terms = ts.items(ts.get(sig.sig).sig.tys);
            if (terms.len != @as(usize, b.args) + 1) return error.GapRegionSignature;
            args = terms[0..b.args];
            break :blk terms[b.args].term();
        },
        .const_, .assoc_const, .static => try q.typeOf(b.owner),
        else => return error.GapRegionOwner,
    };
    const result = ts.get(output);
    const required = try a.alloc(T, b.locals.len);
    @memset(required, T.re_erased);
    var targets: std.AutoArrayHashMapUnmanaged(T, void) = .empty;
    if (result == .ref) {
        if (result.ref.region == T.re_erased) return error.GapRegionSignature;

        required[0] = result.ref.region;
        try targets.put(a, result.ref.region, {});
    }
    if (b.annotations.len != 0) for (b.statements) |st| {
        if (st != .ascribe) continue;
        const v = st.ascribe;
        const ann = ts.get(b.annotations[v.annotation]);
        if (v.place.path.len != 0 or ann != .ref or v.variance != .covariant) return error.GapRegionAnnotation;
        required[@backingInt(v.place.local)] = ann.ref.region;
        try targets.put(a, ann.ref.region, {});
    };
    if (targets.count() > 64) return error.GapUniversalRegionCount;
    var bounds: Bounds = .{};
    try bounds.collect(a, ts, q, b.owner);
    for (args) |arg| {
        var value = ts.get(arg.term());
        while (value == .ref) {
            const next = ts.get(try element(ts, value.ref.ty));
            if (next == .ref) try bounds.add(a, next.ref.region, value.ref.region);
            value = next;
        }
    }
    const width = (b.locals.len + 63) / 64;
    var flow = Flow{
        .b = b,
        .ts = ts,
        .required = required,
        .calls = calls,
        .target = undefined,
        .state = try a.alloc(Word, width),
        .inputs = try a.alloc(Word, try std.math.mul(usize, width, b.blocks.len)),
        .status = try a.alloc(Status, b.blocks.len),
        .queue = try .initCapacity(a, b.blocks.len),
    };
    for (targets.keys()) |target| {
        flow.target = target;
        bounds.proven.clearRetainingCapacity();
        try bounds.solve(a, target, true);
        flow.reset();
        for (args, 1..) |arg, i| {
            const v = ts.get(arg.term());
            if (v != .ref) continue;
            if (v.ref.region == T.re_erased) return error.GapRegionSignature;
            flow.set(@fromBackingInt(@as(u32, @intCast(i))), .{ .short = !bounds.proven.contains(v.ref.region) });
        }
        if (try flow.run()) |fault| return fault;
    }
    if (result == .ref and ts.flags(result.ref.ty).has_region) return nestedReturns(a, ts, &bounds, &flow, args, output, required);
    return null;
}

test "rust.flow direct universal returns through aliases and transitive constraints" {
    const Kind = @import("../../names/defs.zig").Kind;
    const Query = struct {
        sig: T,
        bounds: []const T,
        pub fn kind(_: @This(), _: ids.Def) Kind {
            return .fn_;
        }
        pub fn parent(_: @This(), _: ids.Def) ?ids.Def {
            return null;
        }
        pub fn predicates(q: @This(), _: ids.Def) ![]const T {
            return q.bounds;
        }
        pub fn signature(q: @This(), _: ids.Def) !@import("../../items/query.zig").Signature {
            return .{ .sig = q.sig, .regions = 0, .has_self = false, .constness = .not };
        }
        pub fn typeOf(_: @This(), _: ids.Def) !T {
            return error.NotStatic;
        }
    };
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts = ty.Types{ .global = try a.create(ty.Global) };
    try ts.global.init(a);
    var regions: [3]T = undefined;
    var refs: [3]ty.Arg = undefined;
    for (&regions, &refs, 0..) |*r, *v, i| {
        r.* = try ts.make(.{ .re_param = .{ .index = @intCast(i), .name = .empty } });
        v.* = .of(.ty, try ts.make(.{ .ref = .{ .region = r.*, .ty = .i32, .mutability = .not } }));
    }
    const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(&refs), .flags = .{}, .abi = .empty } });
    const bounds = [_]T{
        try ts.make(.{ .outlives_region = .{ .a = regions[0], .b = regions[1], .regions = 0 } }),
        try ts.make(.{ .outlives_region = .{ .a = regions[1], .b = regions[2], .regions = 0 } }),
    };
    const origin = @import("../../body/hir.zig").Origin{ .place = .{ .buffer = @fromBackingInt(0), .node = .none }, .token = @fromBackingInt(9) };
    const erased = try ts.make(.{ .ref = .{ .region = .re_erased, .ty = .i32, .mutability = .not } });
    const locals: [4]g.LocalInfo = @splat(.{ .ty = erased, .mutable = false, .origin = origin });
    const x = g.Place.of(@fromBackingInt(1));
    const alias = g.Place.of(@fromBackingInt(3));
    const body = g.Body{
        .phase = .built,
        .owner = .fromRaw(0),
        .args = 2,
        .locals = &locals,
        .blocks = &.{.{ .statements = .{ .len = 2 }, .terminator = .return_, .origin = origin }},
        .statements = &.{
            .{ .assign = .{ .place = alias, .value = .{ .use = .{ .copy = x } } } },
            .{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .move = alias } } } },
        },
        .statement_origins = &.{ origin, origin },
        .projections = &.{},
        .operands = &.{},
        .targets = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    for (0..3) |n| {
        const fault = try check(a, ts, Query{ .sig = sig, .bounds = bounds[0..n] }, &body, .{});
        if (n == 2) try t.expect(fault == null) else {
            try t.expect(fault.?.code == .lifetime);
            try t.expectEqual(origin, fault.?.origin);
        }
    }
}
