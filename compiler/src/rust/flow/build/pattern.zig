//! Scalar, tuple and variant decision graphs. Test before binding so a failed alternative
//! cannot initialize an arm's locals.
const nesting = @import("../../nesting.zig");
const hir = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const g = @import("../graph.zig");
const paths = @import("../paths.zig");
const adjust = @import("adjust.zig");
const Fakes = @import("fake.zig").Fakes;
const Variant = @import("facts.zig").Variant;
const patterns = @import("../../body/passes/patterns.zig");

const Subject = struct {
    t: ty.Ty,
    value: g.Operand,

    fn evaluate(s: anytype, e: hir.Expr) anyerror!Subject {
        const subject = try evaluated(s, e);
        switch (subject.value) {
            .copy, .move => |p| try s.emit(.{ .mention = p }, s.h.expr_origins[@backingInt(e)]),
            .constant => {},
        }
        return subject;
    }

    fn evaluated(s: anytype, e: hir.Expr) anyerror!Subject {
        const i = @backingInt(e);
        const t = s.t.expr_ty[i];
        if (s.t.adjust_at[i] != s.t.adjust_at[i + 1]) return error.GapAdjustedScrutinee;
        return .{ .t = t, .value = try scrutinee(s, e) };
    }

    /// Looking into an aggregate moves nothing: only a binding does.
    fn view(s: anytype, t: ty.Ty, p: g.Place) !g.Operand {
        return switch (s.ts.tag(t)) {
            .adt, .slice => .{ .move = p },
            else => s.read(t, p),
        };
    }

    fn scalar(s: anytype, t: ty.Ty) !void {
        if (s.ts.tag(t) != .prim) return error.GapNonIntegerPattern;
        switch (s.ts.get(t).prim) {
            .bool,
            .char,
            .i8,
            .i16,
            .i32,
            .i64,
            .i128,
            .isize,
            .u8,
            .u16,
            .u32,
            .u64,
            .u128,
            .usize,
            .f16,
            .f32,
            .f64,
            .f128,
            => {},
            .never, .str => return error.GapNonIntegerPattern,
        }
    }

    fn through(self: Subject, s: anytype, inner: ty.Ty, o: hir.Origin) anyerror!Subject {
        const q = try s.project(try s.stand(self.value, self.t, o), .deref);
        return .{ .t = inner, .value = try view(s, inner, q) };
    }

    // `miss` is where an error union that holds another member goes.
    fn adjusted(self: Subject, s: anytype, p: hir.Pat, miss: ?g.Block) anyerror!Subject {
        var current = self;
        for (s.t.pat_derefs[@backingInt(p)]) |ref| {
            if (s.ts.tag(ref) == .adt) {
                const place = switch (current.value) {
                    .copy, .move => |v| v,
                    .constant => return error.GapConstantProjection,
                };
                const value = try @import("../unions.zig").enter(s, place, ref, p, miss);
                current = .{ .t = s.t.pat_ty[@backingInt(p)], .value = value };
                continue;
            }
            if (s.ts.tag(ref) != .ref) return error.InvalidPatternAdjustment;
            current = try current.through(s, s.ts.get(ref).ref.ty, s.h.pat_origins[@backingInt(p)]);
        }
        return current;
    }

    const Mode = struct {
        /// A decision found that the value matches.
        tested: bool = false,
        /// The bindings have storage already.
        declared: bool = false,
    };

    fn bind(raw: Subject, s: anytype, p: hir.Pat, mode: Mode, depth: usize) anyerror!void {
        if (depth >= nesting.limit) return error.GapPatternDepth;
        const i = @backingInt(p);
        const self = try raw.adjusted(s, p, null);
        switch (s.h.pats[i]) {
            .bind => {
                const value = if (self.value == .move and s.t.pat_mode[i] == .move)
                    try s.read(self.t, self.value.move)
                else
                    self.value;
                const moved = value == .move and s.t.pat_mode[i] == .move;
                const l = s.h.pats[i].bind.local;
                const o = s.h.pat_origins[i];
                const sub = if (s.h.nested(p)) |v| if (binds(s, v)) v else null else null;
                // The guard needs no copy of its own.
                const late = value != .constant and s.t.pat_mode[i] == .move;
                const now = s.binding == .all or late == (s.binding == .take);
                if (now and !mode.declared) try s.declare(p, o);
                // The parts come first, so that `x @ P(y)` copies `y` and then moves the whole. Two that
                // cannot both have the value are met in the order of the source, and `x` stays in use.
                const clash = if (sub) |v| try clashes(s, v, if (moved) .owned else switch (s.t.pat_mode[i]) {
                    .move => .copied,
                    .ref => |mut| if (mut == .mut) .changed else .lent,
                }, 0) else false;
                if (clash and s.binding != .all) return error.GapNestedBinding;
                if (sub != null and !clash) try self.bind(s, sub.?, mode, depth + 1);
                if (s.binding == .take) {
                    if (s.looks.get(l)) |seen| {
                        // The guard may not change what it was shown, used or not.
                        try s.emit(.{ .fake_read = .{ .cause = .guard_binding, .place = .of(seen.local) } }, o);
                        _ = s.looks.remove(l);
                    }
                }
                if (s.binding == .look and late) {
                    try look(s, l, self.t, self.where().?, o);
                } else if (now) {
                    try s.initialize(p, value, o);
                    if (s.binding == .look) try look(s, l, s.t.local_ty[@backingInt(l)], .of(s.map.get(l).?), o);
                }
                if (clash) {
                    try self.bind(s, sub.?, mode, depth + 1);
                    if (now) try s.emit(.{ .fake_read = .{ .cause = .let, .place = try s.bound(l) } }, o);
                }
            },
            .ref => |r| try (try self.through(s, s.t.pat_ty[@backingInt(r.pat)], s.h.pat_origins[@backingInt(p)])).bind(
                s,
                r.pat,
                mode,
                depth + 1,
            ),
            .wild => {},
            .tuple => |r| {
                var fields = try Fields.init(s, self, r);
                while (try fields.next(s)) |field| {
                    try field.subject.bind(s, field.pat, mode, depth + 1);
                }
            },
            .range, .value => if (!mode.tested) return error.GapUntestedLetPattern,
            .or_ => |r| {
                const o = s.h.pat_origins[i];
                const alts = s.h.list(r);
                if (alts.len == 0) return error.EmptyOrPattern;
                if (!binds(s, p)) {
                    if (!mode.tested) return error.GapUntestedLetPattern;
                    return discharge(self, s, alts, o, depth + 1);
                }
                if (s.chosen.get(p)) |alt| return self.bind(s, alt, mode, depth + 1);
                if (s.binding != .all) return error.GapOrPatternGuard;
                if (!mode.declared) try declare(s, alts[0], 0);
                // The test before did not keep which alternative matched. It was one of them, so the last needs a
                // second test only to say what the others would still owe.
                const join = try s.block();
                const owes = s.facts.linear.holds(self.t);
                for (alts, 1..) |alt, n| {
                    const last = n == alts.len;
                    const next = if (last and !owes) null else try s.block();
                    if (next) |miss| {
                        const enter = try s.block();
                        try self.decide(s, alt, enter, miss, depth + 1);
                        s.start(enter);
                    }
                    try self.bind(s, alt, .{ .tested = true, .declared = true }, depth + 1);
                    s.finish(.{ .goto = join }, o);
                    if (next) |miss| s.start(miss);
                }
                if (owes) s.finish(.unreachable_, o);
                s.start(join);
            },
            .path, .tuple_struct, .struct_, .slice => {
                // A constant binds nothing.
                if (constant(s, p) != null) return;
                if (!mode.tested) try self.ascribe(s, p);
                try self.destructured(s, p);
                // The body checker proves irrefutability at let and parameter sites.
                var fields = try Fields.aggregate(s, self, p, null);
                while (try fields.next(s)) |field| try field.subject.bind(s, field.pat, mode, depth + 1);
                if (s.binding != .look) if (s.annotations.constructors.get(p)) |index|
                    try tie(s, p, index, self.t, s.h.pat_origins[i]);
            },
            .guard, .deref, .box, .rest, .never, .err => return error.GapDestructuringBinding,
        }
    }

    /// A struct pattern that names every field, or any variant pattern, ends
    /// the mark of the value itself. Its fields stay owed.
    fn destructured(self: Subject, s: anytype, p: hir.Pat) anyerror!void {
        if (s.binding == .look or self.value == .constant or !s.facts.linear.marked(self.t)) return;
        const i = @backingInt(p);
        const res = s.t.pat_resolution[i];
        if (res != .variant) return;
        const info = s.facts.variants.get(.{ .t = self.t, .index = res.variant }) orelse return;
        if (info.tag == null) switch (s.h.pats[i]) {
            .struct_ => |x| if (x.rest) return,
            .tuple_struct => |x| for (s.h.list(x.elems)) |e| {
                if (s.h.pats[@backingInt(e)] == .rest) return;
            },
            else => {},
        };
        const place = switch (self.value) {
            .copy, .move => |v| v,
            .constant => unreachable,
        };
        try s.emit(.{ .fake_read = .{ .cause = .destructure, .place = place } }, s.h.pat_origins[i]);
    }

    /// The alternatives have joined, so a mark ends only where each one that
    /// could have matched names it. Alternatives of other variants could not.
    fn discharge(self: Subject, s: anytype, alts: []const hir.Pat, o: hir.Origin, depth: usize) anyerror!void {
        if (depth >= nesting.limit) return error.GapPatternDepth;
        if (s.binding == .look or self.value == .constant or !s.facts.linear.holds(self.t)) return;
        var flat: @import("std").ArrayList(hir.Pat) = .empty;
        try flat.appendSlice(s.a, alts);
        var n: usize = 0;
        while (n < flat.items.len) switch (s.h.pats[@backingInt(flat.items[n])]) {
            .or_ => |r| {
                _ = flat.swapRemove(n);
                try flat.appendSlice(s.a, s.h.list(r));
            },
            .tuple, .path, .tuple_struct, .struct_ => if (constant(s, flat.items[n]) == null) {
                n += 1;
            } else return,
            else => return,
        };
        const std = @import("std");
        if (s.h.pats[@backingInt(flat.items[0])] != .tuple) {
            // One place takes one marker; each alternative must earn it.
            const before = s.statements.items.len;
            for (flat.items) |p| {
                const at = s.statements.items.len;
                try self.destructured(s, p);
                if (s.statements.items.len == at) {
                    s.statements.shrinkRetainingCapacity(before);
                    s.origins.shrinkRetainingCapacity(before);
                    break;
                }
            }
        }
        const Column = struct { subject: Subject, pats: std.ArrayList(hir.Pat) = .empty };
        const Group = struct { count: usize = 0, columns: std.AutoArrayHashMapUnmanaged(usize, Column) = .empty };
        var groups: std.AutoArrayHashMapUnmanaged(u32, Group) = .empty;
        for (flat.items) |p| {
            const tuple = s.h.pats[@backingInt(p)] == .tuple;
            const slot = try groups.getOrPut(s.a, if (tuple) 0 else s.t.pat_resolution[@backingInt(p)].variant);
            if (!slot.found_existing) slot.value_ptr.* = .{};
            slot.value_ptr.count += 1;
            var fields = if (tuple)
                try Fields.init(s, self, s.h.pats[@backingInt(p)].tuple)
            else
                try Fields.aggregate(s, self, p, null);
            while (try fields.next(s)) |field| {
                const column = try slot.value_ptr.columns.getOrPut(s.a, field.index);
                if (!column.found_existing) column.value_ptr.* = .{ .subject = field.subject };
                try column.value_ptr.pats.append(s.a, field.pat);
            }
        }
        for (groups.values()) |group| {
            for (group.columns.values()) |column| {
                if (column.pats.items.len == group.count) {
                    try column.subject.discharge(s, column.pats.items, o, depth + 1);
                }
            }
        }
    }

    fn equal(self: Subject, s: anytype, o: hir.Origin, e: hir.Expr, yes: g.Block, no: g.Block) anyerror!void {
        // The lifetimes that the path of a constant says are those of a value that could be here.
        if (s.annotations.of(@backingInt(e)).len != 0) {
            const c = s.named(@backingInt(e)) orelse return error.GapRegionAnnotation;
            try s.emit(
                .{ .ascribe = .{
                    .place = try s.stand(self.value, self.t, o),
                    .to = .{ .value = .{ .constant = c } },
                    .variance = .contravariant,
                } },
                o,
            );
        }
        if (s.facts.values.get(e)) |v| {
            try same(s, o, try s.stand(self.value, self.t, o), v, no, 0);
            return s.finish(.{ .goto = yes }, o);
        }
        if (patterns.textual(s.ts, self.t)) {
            const mark = s.active.items.len;
            return text(s, o, self.value, try s.operand(e), mark, yes, no);
        }
        try scalar(s, self.t);
        if (try literal(s, self.t, e)) |bits| {
            try s.branch(self.value, self.t, bits, yes, no, o);
        } else {
            try self.compare(s, o, .eq, e, yes, no);
        }
    }

    fn text(
        s: anytype,
        o: hir.Origin,
        lhs: g.Operand,
        rhs: g.Operand,
        mark: usize,
        yes: g.Block,
        no: g.Block,
    ) anyerror!void {
        const eq = s.facts.textual orelse return error.GapNonIntegerPattern;
        const flag = try s.temp(.bool, o);
        const at = @import("std").math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
        try s.operands.appendSlice(s.a, &.{ lhs, rhs });
        const next = try s.block();
        s.finish(.{ .call = .{
            .callee = .{ .constant = .{
                .ty = try s.ts.make(.{ .fn_def = .{ .def = eq.def, .args = eq.args } }),
                .value = .zero_sized,
            } },
            .args = .{ .start = at, .len = 2 },
            .dest = flag,
            .target = next,
            .unwind = s.unwind(s.active.items.len),
        } }, o);
        s.start(next);
        try settle(s, o, flag, mark, yes, no);
    }

    fn compare(
        self: Subject,
        s: anytype,
        o: hir.Origin,
        op: g.BinaryOp,
        e: hir.Expr,
        yes: g.Block,
        no: g.Block,
    ) anyerror!void {
        const mark = s.active.items.len;
        const rhs = if (try literal(s, self.t, e)) |bits| try s.integer(self.t, bits) else try s.operand(e);
        const flag = try s.temp(.bool, o);
        try s.assign(flag, .{ .binary = .{ .op = op, .lhs = self.value, .rhs = rhs } }, o);
        try settle(s, o, flag, mark, yes, no);
    }

    /// The places that `decide` tests and `bind` goes through. Emits nothing.
    fn watch(raw: Subject, s: anytype, p: hir.Pat, out: *Fakes, depth: usize) anyerror!void {
        if (depth == nesting.limit) return error.GapPatternDepth;
        const i = @backingInt(p);
        const node = s.h.pats[i];
        var self = raw;
        if (node != .bind or s.h.nested(p) != null) {
            for (s.t.pat_derefs[i]) |on| {
                const at = self.where() orelse return;
                if (s.ts.tag(on) == .ref) {
                    self = try self.through(s, s.ts.get(on).ref.ty, s.h.pat_origins[i]);
                    continue;
                }
                if (s.ts.tag(on) != .adt) return error.InvalidPatternAdjustment;
                try out.add(s, at);
                // The members that are left move into a value of their own.
                if (@import("../../types/unions.zig").position(s.ts, on, s.t.pat_ty[i]) == null) return;
                self = .{ .t = s.t.pat_ty[i], .value = try @import("../unions.zig").enter(s, at, on, p, null) };
            }
        }
        const at = self.where() orelse return;
        switch (node) {
            .wild, .rest => {},
            .bind => {
                try out.pointers(s, at);
                if (s.h.nested(p)) |sub| try self.watch(s, sub, out, depth + 1);
            },
            .value => |e| if (s.facts.values.get(e)) |v| try watchConstant(s, at, v, out, 0) else try out.add(s, at),
            .range => try out.add(s, at),
            .tuple => |r| {
                var fields = try Fields.init(s, self, r);
                while (try fields.next(s)) |field| try field.subject.watch(s, field.pat, out, depth + 1);
            },
            .or_ => |r| for (s.h.list(r)) |alt| try self.watch(s, alt, out, depth + 1),
            .ref => |r| if (self.where() != null)
                try (try self.through(s, s.t.pat_ty[@backingInt(r.pat)], s.h.pat_origins[@backingInt(p)])).watch(
                    s,
                    r.pat,
                    out,
                    depth + 1,
                ),
            .path, .tuple_struct, .struct_, .slice => {
                if (constant(s, p)) |e| {
                    return if (s.facts.values.get(e)) |v| watchConstant(s, at, v, out, 0) else out.add(s, at);
                }
                const res = s.t.pat_resolution[i];
                const tested = if (node == .slice) s.ts.tag(self.t) == .slice else res == .variant and
                    if (s.facts.variants.get(.{ .t = self.t, .index = res.variant })) |info|
                        info.tag != null
                    else
                        false;
                if (tested) try out.add(s, at);
                var fields = try Fields.aggregate(s, self, p, null);
                while (try fields.next(s)) |field| try field.subject.watch(s, field.pat, out, depth + 1);
            },
            // `decide` refuses these by name.
            .guard, .deref, .box, .never, .err => {},
        }
    }

    /// Gives each binding in `p` the type of what it would take of this value, which nothing reads.
    fn alike(raw: Subject, s: anytype, p: hir.Pat, depth: usize) anyerror!void {
        if (depth == nesting.limit) return error.GapPatternDepth;
        const i = @backingInt(p);
        const node = s.h.pats[i];
        var self = raw;
        // What a constructor's path says is already behind the references.
        if (self.t != s.t.pat_ty[i] and (node != .bind or s.h.nested(p) != null)) {
            for (s.t.pat_derefs[i]) |on| {
                // Behind anything else, what is written says nothing of the bindings.
                if (s.ts.tag(on) != .ref) return;
                self = try self.through(s, s.ts.get(on).ref.ty, s.h.pat_origins[i]);
            }
        }
        switch (node) {
            .bind => |b| {
                const l: g.Place = .of(s.map.get(b.local) orelse return error.UnboundLocal);
                try s.emit(.{ .ascribe = .{
                    .place = if (s.t.pat_mode[i] == .ref) try s.project(l, .deref) else l,
                    .to = .{ .value = .{ .move = self.where().? } },
                    .variance = .invariant,
                } }, s.h.pat_origins[i]);
                if (s.h.nested(p)) |sub| try self.alike(s, sub, depth + 1);
            },
            .tuple => |r| {
                var fields = try Fields.init(s, self, r);
                while (try fields.next(s)) |field| try field.subject.alike(s, field.pat, depth + 1);
            },
            .or_ => |r| for (s.h.list(r)) |alt| try self.alike(s, alt, depth + 1),
            .ref => |r| try (try self.through(s, s.t.pat_ty[@backingInt(r.pat)], s.h.pat_origins[i])).alike(
                s,
                r.pat,
                depth + 1,
            ),
            .path, .tuple_struct, .struct_, .slice => {
                if (constant(s, p) != null) return;
                var fields = try Fields.aggregate(s, self, p, null);
                while (try fields.next(s)) |field| try field.subject.alike(s, field.pat, depth + 1);
            },
            .wild, .rest, .value, .range, .guard, .deref, .box, .never, .err => {},
        }
    }

    fn where(self: Subject) ?g.Place {
        return switch (self.value) {
            .copy, .move => |p| p,
            .constant => null,
        };
    }

    /// The path of a constructor pattern says lifetimes too. A test says it once, for the bindings after it.
    fn ascribe(self: Subject, s: anytype, p: hir.Pat) !void {
        const index = s.annotations.constructors.get(p) orelse return;
        try s.emit(
            .{ .ascribe = .{
                .place = try s.stand(self.value, self.t, s.h.pat_origins[@backingInt(p)]),
                .to = .{ .annotation = index },
                .variance = .covariant,
            } },
            s.h.pat_origins[@backingInt(p)],
        );
    }

    fn decide(raw: Subject, s: anytype, p: hir.Pat, yes: g.Block, no: g.Block, depth: usize) anyerror!void {
        if (depth == nesting.limit) return error.GapPatternDepth;
        const i = @backingInt(p);
        const o = s.h.pat_origins[i];
        // A plain binding fails on nothing, and may move the value it takes.
        const plain = s.h.pats[i] == .bind and s.h.nested(p) == null;
        const self = if (plain) raw else try raw.adjusted(s, p, no);
        switch (s.h.pats[i]) {
            .wild => s.finish(.{ .goto = yes }, o),
            .bind => if (s.h.nested(p)) |sub|
                try self.decide(s, sub, yes, no, depth + 1)
            else
                s.finish(.{ .goto = yes }, o),
            .value => |e| try self.equal(s, o, e, yes, no),
            .range => |r| {
                try scalar(s, self.t);
                if (r.start.unwrap()) |lo| {
                    const pass = if (r.end == .none) yes else try s.block();
                    try self.compare(s, o, .ge, lo, pass, no);
                    if (r.end != .none) s.start(pass);
                } else if (r.end == .none) return error.EmptyRangePattern;
                if (r.end.unwrap()) |hi| try self.compare(s, o, if (r.closed) .le else .lt, hi, yes, no);
            },
            .tuple => |r| {
                var fields = try Fields.init(s, self, r);
                while (try fields.next(s)) |field| {
                    const pass = try s.block();
                    try field.subject.decide(s, field.pat, pass, no, depth + 1);
                    s.start(pass);
                }
                s.finish(.{ .goto = yes }, o);
            },
            .or_ => |r| {
                if (r.len == 0) return error.EmptyOrPattern;
                if (s.chosen.get(p)) |alt| return self.decide(s, alt, yes, no, depth + 1);
                for (s.h.list(r), 0..) |alt, j| {
                    const miss = if (j + 1 == r.len) no else try s.block();
                    try self.decide(s, alt, yes, miss, depth + 1);
                    if (miss != no) s.start(miss);
                }
            },
            .path, .tuple_struct, .struct_, .slice => {
                if (constant(s, p)) |e| return self.equal(s, o, e, yes, no);
                try self.ascribe(s, p);
                var fields = try Fields.aggregate(s, self, p, no);
                while (try fields.next(s)) |field| {
                    const pass = try s.block();
                    try field.subject.decide(s, field.pat, pass, no, depth + 1);
                    s.start(pass);
                }
                s.finish(.{ .goto = yes }, o);
            },
            .guard => return error.GapGuardPattern,
            .ref => |r| try (try self.through(
                s,
                s.t.pat_ty[@backingInt(r.pat)],
                s.h.pat_origins[@backingInt(p)],
            )).decide(
                s,
                r.pat,
                yes,
                no,
                depth + 1,
            ),
            .deref, .box => return error.GapPatternDeref,
            .rest, .never, .err => return error.InvalidScalarPattern,
        }
    }
};

/// Whether a type in a constant is a struct. Of an enum, `facts` may know only the variants that constants have.
fn undivided(s: anytype, t: ty.Ty) bool {
    const first = s.facts.variants.get(.{ .t = t, .index = 0 }) orelse return false;
    return first.tag == null;
}

/// What `same` tests, for a guard.
fn watchConstant(s: anytype, p: g.Place, v: ty.Term, out: *Fakes, depth: usize) anyerror!void {
    if (depth >= nesting.limit) return error.GapPatternDepth;
    try out.add(s, p);
    const k = s.ts.get(v);
    if (k != .ct_tree) return;
    const t = k.ct_tree.ty;
    const parts = s.ts.items(k.ct_tree.fields);
    switch (s.ts.get(t)) {
        // Nothing behind a shared reference can change.
        .ref => {},
        inline .array, .slice => for (parts, 0..) |item, i|
            try watchConstant(
                s,
                try s.project(p, .{ .constant_index = .{
                    .offset = @intCast(i),
                    .min_len = @intCast(parts.len),
                    .from_end = false,
                } }),
                item.term(),
                out,
                depth + 1,
            ),
        .tuple => |x| for (s.ts.items(x.elems), parts, 0..) |elem, item, i|
            try watchConstant(
                s,
                try s.project(p, .{ .field = .{ .index = @intCast(i), .ty = elem.term() } }),
                item.term(),
                out,
                depth + 1,
            ),
        .adt => {
            const whole = undivided(s, t);
            const index: u32 = if (whole) 0 else s.ts.get(parts[0].term()).ct_int.w0;
            const info = s.facts.variants.get(.{ .t = t, .index = index }) orelse return error.GapConstantPatternPart;
            const down = if (whole) p else try s.project(p, .{ .downcast = index });
            for (s.ts.items(info.elems), parts[@intFromBool(!whole)..], 0..) |elem, item, i|
                try watchConstant(
                    s,
                    try s.project(down, .{ .field = .{ .index = @intCast(i), .ty = elem.term() } }),
                    item.term(),
                    out,
                    depth + 1,
                );
        },
        else => return error.GapConstantPatternPart,
    }
}

/// Ends the temporaries of a test on both ways out.
fn settle(s: anytype, o: hir.Origin, flag: g.Place, mark: usize, yes: g.Block, no: g.Block) anyerror!void {
    const pass = try s.block();
    const fail = try s.block();
    try s.branch(.{ .copy = flag }, .bool, 1, pass, fail, o);
    s.start(pass);
    try s.deaths(mark, o);
    s.finish(.{ .goto = yes }, o);
    s.start(fail);
    try s.end(mark, o);
    s.finish(.{ .goto = no }, o);
}

/// Goes on in the current block when the value at `p` has the parts of `v`.
fn same(s: anytype, o: hir.Origin, p: g.Place, v: ty.Term, no: g.Block, depth: usize) anyerror!void {
    if (depth >= nesting.limit) return error.GapPatternDepth;
    const k = s.ts.get(v);
    // The value's own type is what `facts` knows its variants by. A field can be declared as
    // `T::Inner`, or with lifetimes.
    const t = switch (k) {
        inline .ct_int, .ct_tree => |x| x.ty,
        else => return error.GapConstantPatternPart,
    };
    if (k == .ct_int) {
        const n = k.ct_int;
        const next = try s.block();
        const bits = @as(u128, n.w0) | @as(u128, n.w1) << 32 | @as(u128, n.w2) << 64 | @as(u128, n.w3) << 96;
        const base = s.ts.bare(t);
        if (s.ts.tag(base) == .ptr) {
            // A switch takes a number.
            const mark = s.active.items.len;
            const at = try s.temp(.usize, o);
            try s.assign(at, .{ .cast = .{ .kind = .expose_address, .ty = .usize, .value = .{ .copy = p } } }, o);
            const pass = try s.block();
            const fail = try s.block();
            try s.branch(.{ .copy = at }, .usize, bits, pass, fail, o);
            s.start(fail);
            try s.deaths(mark, o);
            s.finish(.{ .goto = no }, o);
            s.start(pass);
            try s.end(mark, o);
            s.finish(.{ .goto = next }, o);
            return s.start(next);
        }
        try Subject.scalar(s, base);
        switch (s.ts.get(base).prim) {
            .f16, .f32, .f64, .f128 => {
                const mark = s.active.items.len;
                const flag = try s.temp(.bool, o);
                try s.assign(
                    flag,
                    .{ .binary = .{
                        .op = .eq,
                        .lhs = .{ .copy = p },
                        .rhs = .{ .constant = .{ .ty = t, .value = .{ .term = v } } },
                    } },
                    o,
                );
                try settle(s, o, flag, mark, next, no);
            },
            else => try s.branch(.{ .copy = p }, base, bits, next, no, o),
        }
        return s.start(next);
    }
    if (k != .ct_tree) return error.GapConstantPatternPart;
    const parts = s.ts.items(k.ct_tree.fields);
    switch (s.ts.get(t)) {
        .ref => if (s.facts.texts.get(v)) |word| {
            const next = try s.block();
            try Subject.text(
                s,
                o,
                .{ .copy = p },
                .{ .constant = .{ .ty = t, .value = .{ .bytes = .{ .text = word, .kind = .str } } } },
                s.active.items.len,
                next,
                no,
            );
            s.start(next);
        } else try same(s, o, try s.project(p, .deref), parts[0].term(), no, depth + 1),
        inline .array, .slice => |_, tag| {
            const n = @import("std").math.cast(u32, parts.len) orelse return error.GapConstantPatternPart;
            if (tag == .slice) try measure(s, o, p, .eq, n, no);
            for (parts, 0..) |item, i| {
                try same(
                    s,
                    o,
                    try s.project(p, .{ .constant_index = .{
                        .offset = @intCast(i),
                        .min_len = n,
                        .from_end = false,
                    } }),
                    item.term(),
                    no,
                    depth + 1,
                );
            }
        },
        .tuple => |x| for (s.ts.items(x.elems), parts, 0..) |elem, item, i|
            try same(
                s,
                o,
                try s.project(p, .{ .field = .{ .index = @intCast(i), .ty = elem.term() } }),
                item.term(),
                no,
                depth + 1,
            ),
        .adt => {
            const whole = undivided(s, t);
            const index: u32 = if (whole) 0 else s.ts.get(parts[0].term()).ct_int.w0;
            const info = s.facts.variants.get(.{ .t = t, .index = index }) orelse return error.GapConstantPatternPart;
            const down = try within(s, o, p, info, index, no);
            for (s.ts.items(info.elems), parts[@intFromBool(!whole)..], 0..) |elem, item, i|
                try same(
                    s,
                    o,
                    try s.project(down, .{ .field = .{ .index = @intCast(i), .ty = elem.term() } }),
                    item.term(),
                    no,
                    depth + 1,
                );
        },
        else => return error.GapConstantPatternPart,
    }
}

/// Tests the length of the slice at `p`.
fn measure(s: anytype, o: hir.Origin, p: g.Place, op: g.BinaryOp, n: u32, miss: g.Block) anyerror!void {
    const mark = s.active.items.len;
    const len = try s.temp(.usize, o);
    try s.length(len, p, o);
    const flag = try s.temp(.bool, o);
    try s.assign(flag, .{ .binary = .{ .op = op, .lhs = .{ .copy = len }, .rhs = try s.integer(.usize, n) } }, o);
    const pass = try s.block();
    const fail = try s.block();
    try s.branch(.{ .copy = flag }, .bool, 1, pass, fail, o);
    s.start(fail);
    try s.deaths(mark, o);
    s.finish(.{ .goto = miss }, o);
    s.start(pass);
    try s.end(mark, o);
}

/// What the only field of the variant in `p` is, where every way here made that variant.
pub fn payload(s: anytype, o: hir.Origin, at: g.Place, t: ty.Term, p: hir.Pat) !g.Place {
    const index = s.t.pat_resolution[@backingInt(p)].variant;
    const info = s.facts.variants.get(.{ .t = t, .index = index }) orelse return error.GapPatternLayout;
    return s.project(try within(s, o, at, info, index, null), .{ .field = .{
        .index = 0,
        .ty = s.ts.items(info.elems)[0].term(),
    } });
}

/// The fields of one variant, after the test for it when `miss` is given.
fn within(s: anytype, o: hir.Origin, p: g.Place, info: Variant, index: u32, miss: ?g.Block) anyerror!g.Place {
    const t = info.tag orelse return p;
    if (miss) |no| {
        const mark = s.active.items.len;
        const tag = try s.temp(t, o);
        try s.assign(tag, .{ .discriminant = p }, o);
        const pass = try s.block();
        const fail = try s.block();
        try s.branch(.{ .copy = tag }, t, index, pass, fail, o);
        s.blocks.items[@backingInt(s.current)].terminator.switch_int.names = .variants;
        s.start(fail);
        try s.deaths(mark, o);
        s.finish(.{ .goto = no }, o);
        s.start(pass);
        try s.end(mark, o);
    }
    return s.project(p, .{ .downcast = index });
}

const Fields = struct {
    parent: Subject,
    elems: []const ty.Arg = &.{},
    seq: ?Sequence = null,
    pats: []const hir.Pat = &.{},
    named: ?struct { def: @import("../../ids.zig").Def, fields: []const hir.FieldPat } = null,
    pos: usize = 0,
    index: usize = 0,
    rest: bool = false,

    const Field = struct { pat: hir.Pat, subject: Subject, index: usize };
    /// Array indices count from the start. Only a slice's suffix after `..` counts from the end.
    const Sequence = struct { elem: ty.Ty, min: u32, len: ?u32 };

    fn init(s: anytype, parent: Subject, r: hir.Range(hir.Pat)) !Fields {
        const kind = s.ts.get(parent.t);
        if (kind != .tuple) return error.ExpectedTuplePattern;
        return .{ .parent = parent, .elems = s.ts.items(kind.tuple.elems), .pats = s.h.list(r) };
    }

    fn aggregate(s: anytype, parent: Subject, p: hir.Pat, miss: ?g.Block) !Fields {
        const i = @backingInt(p);
        if (s.h.pats[i] == .slice) return sequence(s, parent, p, miss);
        const res = s.t.pat_resolution[i];
        if (res != .variant) return error.GapConstantPattern;
        const info = s.facts.variants.get(.{ .t = parent.t, .index = res.variant }) orelse
            return error.GapVariantPattern;
        const place = switch (parent.value) {
            .copy, .move => |v| v,
            .constant => return error.GapConstantProjection,
        };
        const down = try within(s, s.h.pat_origins[i], place, info, res.variant, miss);
        const pat = s.h.pats[i];
        var fields: Fields = .{
            .parent = .{ .t = parent.t, .value = .{ .copy = down } },
            .elems = s.ts.items(info.elems),
        };
        if (pat == .struct_) fields.named = .{ .def = info.def, .fields = s.h.list(pat.struct_.fields) };
        if (pat == .tuple_struct) fields.pats = s.h.list(pat.tuple_struct.elems);
        return fields;
    }

    fn sequence(s: anytype, parent: Subject, p: hir.Pat, miss: ?g.Block) anyerror!Fields {
        const i = @backingInt(p);
        const o = s.h.pat_origins[i];
        const pats = s.h.list(s.h.pats[i].slice);
        var rest = false;
        for (pats) |child| {
            const n = s.h.pats[@backingInt(child)];
            if (n != .rest and !(n == .bind and n.bind.sub != .none and s.h.nested(child) == null)) continue;
            rest = true;
        }
        const min: u32 = @intCast(pats.len - @intFromBool(rest));
        const k = s.ts.get(parent.t);
        const elem = switch (k) {
            .array => k.array.elem,
            .slice => k.slice.elem,
            else => return error.GapSlicePatternType,
        };
        // Array arity is already checked. For slices the length test must
        // dominate every element projection, even inside a guard.
        if (miss != null and k == .slice and (!rest or min != 0)) {
            const place = switch (parent.value) {
                .copy, .move => |v| v,
                .constant => return error.GapSlicePatternConstant,
            };
            try measure(s, o, place, if (rest) .ge else .eq, min, miss.?);
        }
        const len = paths.count(s.ts, parent.t);
        return .{ .parent = parent, .pats = pats, .seq = .{ .elem = elem, .min = min, .len = len } };
    }

    /// The element that the pattern before `pos` stands for, or the elements of `y @ ..`.
    fn element(it: *Fields, s: anytype, seq: Sequence, p: hir.Pat) anyerror!Field {
        const base = switch (it.parent.value) {
            .copy, .move => |v| v,
            .constant => return error.GapSlicePatternConstant,
        };
        const node = s.h.pats[@backingInt(p)];
        const before: u32 = @intCast(it.pos - 1);
        const after: u32 = @intCast(it.pats.len - it.pos);
        if (node == .bind and node.bind.sub != .none and s.h.nested(p) == null) {
            it.rest = true;
            const step: g.Projection = .{ .subslice = .{
                .from = before,
                .to = if (seq.len) |n| n - after else after,
                .from_end = seq.len == null,
            } };
            const t = try g.stepType(s.ts, it.parent.t, step);
            const run = try s.project(base, step);
            return .{ .pat = p, .index = before, .subject = .{ .t = t, .value = .{ .move = run } } };
        }
        const from_end = it.rest and seq.len == null;
        const offset = if (!it.rest) before else if (seq.len) |n| n - after - 1 else after + 1;
        const place = try s.project(base, .{ .constant_index = .{
            .offset = offset,
            .min_len = seq.len orelse seq.min,
            .from_end = from_end,
        } });
        return .{ .pat = p, .index = offset, .subject = .{ .t = seq.elem, .value = try s.read(seq.elem, place) } };
    }

    fn next(it: *Fields, s: anytype) anyerror!?Field {
        if (it.named) |record| {
            while (it.pos < record.fields.len) {
                const f = record.fields[it.pos];
                it.pos += 1;
                if (s.h.pats[@backingInt(f.pat)] == .wild) continue;
                const index = s.facts.field_index.get(.{ .def = record.def, .name = f.name }) orelse
                    return error.GapRecordField;
                return try it.project(s, f.pat, index);
            }
            return null;
        }
        while (it.pos < it.pats.len) {
            const p = it.pats[it.pos];
            it.pos += 1;
            const node = s.h.pats[@backingInt(p)];
            if (it.seq) |seq| {
                if (node == .rest) {
                    it.rest = true;
                    continue;
                }
                if (node == .wild) continue;
                return try it.element(s, seq, p);
            }
            if (node == .rest) {
                const tail = it.pats.len - it.pos;
                if (it.rest or tail > it.elems.len - it.index) return error.InvalidTupleRest;
                it.rest = true;
                it.index = it.elems.len - tail;
                continue;
            }
            if (it.index >= it.elems.len) return error.InvalidTupleArity;
            const i = it.index;
            it.index += 1;
            if (node == .wild) continue;
            return try it.project(s, p, i);
        }
        if (it.index != it.elems.len) return error.InvalidTupleArity;
        return null;
    }

    fn project(it: *Fields, s: anytype, p: hir.Pat, i: usize) anyerror!Field {
        const t = it.elems[i].term();
        const place = switch (it.parent.value) {
            .copy, .move => |v| v,
            .constant => return error.GapTupleConstantProjection,
        };
        const field = try s.project(place, .{ .field = .{ .index = @intCast(i), .ty = t } });
        return .{ .pat = p, .index = i, .subject = .{ .t = t, .value = try s.read(t, field) } };
    }
};

pub fn destructure(s: anytype, p: hir.Pat, v: ?g.Operand, _: hir.Origin) anyerror!void {
    const subject = Subject{ .t = s.t.pat_ty[@backingInt(p)], .value = v orelse return declare(s, p, 0) };
    try subject.bind(s, p, .{}, 0);
}

fn constant(s: anytype, p: hir.Pat) ?hir.Expr {
    return if (s.h.pats[@backingInt(p)] == .path) patterns.compared(s.h, s.t, @backingInt(p)) else null;
}

fn binds(s: anytype, p: hir.Pat) bool {
    if (s.h.pats[@backingInt(p)] == .bind) return true;
    var i: usize = 0;
    while (s.h.part(p, i)) |child| : (i += 1) if (binds(s, child)) return true;
    return false;
}

/// A guard sees what a binding will move only through a shared reference, so it can neither move
/// nor change it.
fn look(s: anytype, l: hir.Local, t: ty.Ty, from: g.Place, o: hir.Origin) !void {
    const r = try s.temp(try s.ts.make(.{ .ref = .{ .region = .re_erased, .ty = t, .mutability = .not } }), o);
    try s.assign(r, .{ .ref = .{ .region = .erased, .kind = .shared, .place = from } }, o);
    try s.looks.put(s.a, l, try s.project(r, .deref));
}

/// Whether a binding inside `p` cannot have its part while the binding around it has the whole.
fn clashes(s: anytype, p: hir.Pat, whole: enum { copied, owned, lent, changed }, depth: usize) anyerror!bool {
    if (depth >= nesting.limit) return error.GapPatternDepth;
    if (whole == .copied) return false;
    const at = @backingInt(p);
    if (s.h.pats[at] == .bind) switch (s.t.pat_mode[at]) {
        // Two moves are a use after a move already.
        .move => if (whole != .owned and !try s.copyable(s.t.local_ty[@backingInt(s.h.pats[at].bind.local)], 0))
            return true,
        .ref => |mut| if (whole != .lent or mut == .mut) return true,
    };
    var i: usize = 0;
    while (s.h.part(p, i)) |child| : (i += 1) if (try clashes(s, child, whole, depth + 1)) return true;
    return false;
}

fn declare(s: anytype, p: hir.Pat, depth: usize) anyerror!void {
    if (depth >= nesting.limit) return error.GapPatternDepth;
    const node = s.h.pats[@backingInt(p)];
    if (node == .bind) try s.declare(p, s.h.pat_origins[@backingInt(p)]);
    var i: usize = 0;
    while (s.h.part(p, i)) |child| : (i += 1) {
        try declare(s, child, depth + 1);
        if (node == .or_) return;
    }
}

/// A guard runs for each way that its pattern can match, in order: one alternative of every `|`. A `|`
/// inside an alternative that is not taken gives none.
const Ways = struct {
    digits: @import("std").ArrayList(struct { at: u32, of: u32 }) = .empty,
    used: usize = 0,
    count: usize = 0,
    /// Whether some `|` stays in one piece.
    whole: bool = false,
    /// Without a guard, only a `|` that binds needs a way for each alternative.
    guard: bool = true,

    /// Writes the current way to `s.chosen`. Says whether there is a `|` at all.
    fn choose(w: *Ways, s: anytype, p: hir.Pat) anyerror!bool {
        w.used = 0;
        w.count += 1;
        if (w.count > 1024) return error.GapOrPatternGuard;
        try w.walk(s, p, 0);
        return w.digits.items.len != 0;
    }

    fn walk(w: *Ways, s: anytype, p: hir.Pat, depth: usize) anyerror!void {
        if (depth >= nesting.limit) return error.GapPatternDepth;
        const node = s.h.pats[@backingInt(p)];
        if (node == .or_) {
            const alts = s.h.list(node.or_);
            if (!binds(s, p) and (!w.guard or try separate(s, alts))) {
                w.whole = true;
                return;
            }
            if (w.used == w.digits.items.len) try w.digits.append(s.a, .{ .at = 0, .of = @intCast(alts.len) });
            const alt = alts[w.digits.items[w.used].at];
            w.used += 1;
            try s.chosen.put(s.a, p, alt);
            return w.walk(s, alt, depth + 1);
        }
        var i: usize = 0;
        while (s.h.part(p, i)) |child| : (i += 1) try w.walk(s, child, depth + 1);
    }

    fn next(w: *Ways) bool {
        while (w.digits.items.len != 0) {
            const last = &w.digits.items[w.digits.items.len - 1];
            last.at += 1;
            if (last.at < last.of) return true;
            w.digits.items.len -= 1;
        }
        return false;
    }
};

/// The blocks in which a pattern without a guard has matched: one for each way, so that a binding knows which
/// alternative it was. Tested once, and what the other variants hold is known to be gone.
const Matched = struct {
    /// More ways than this are tested again where they bind: their number is a product.
    const most = 8;
    entries: []const g.Block,

    /// Tests `p` in the current block.
    fn decide(s: anytype, subject: Subject, p: hir.Pat, no: g.Block) anyerror!Matched {
        // Counted before any block is made: one that nothing ends is not a block.
        var count: usize = 1;
        if (binds(s, p)) {
            var ways: Ways = .{ .guard = false };
            _ = try ways.choose(s, p);
            while (ways.next()) {
                _ = try ways.choose(s, p);
                count += 1;
                if (count > most) break;
            }
            forget(s, p);
            if (count > most) count = 1;
        }
        const entries = try s.a.alloc(g.Block, count);
        for (entries) |*enter| enter.* = try s.block();
        if (count == 1) {
            try subject.decide(s, p, entries[0], no, 0);
            return .{ .entries = entries };
        }
        var ways: Ways = .{ .guard = false };
        for (entries, 1..) |enter, n| {
            _ = try ways.choose(s, p);
            const miss = if (ways.next()) try s.block() else no;
            try subject.decide(s, p, enter, miss, 0);
            if (n != count) s.start(miss);
        }
        forget(s, p);
        return .{ .entries = entries };
    }

    /// Goes on where `p` has matched, with what it binds.
    fn bind(m: Matched, s: anytype, subject: Subject, p: hir.Pat) anyerror!void {
        if (m.entries.len == 1) {
            s.start(m.entries[0]);
            return subject.bind(s, p, .{ .tested = true }, 0);
        }
        const o = s.h.pat_origins[@backingInt(p)];
        const mark = s.active.items.len;
        const join = try s.block();
        var own: []const g.Local = &.{};
        var ways: Ways = .{ .guard = false };
        for (m.entries, 0..) |enter, n| {
            _ = try ways.choose(s, p);
            s.start(enter);
            if (n == 0) {
                try declare(s, p, 0);
                own = try s.a.dupe(g.Local, s.active.items[mark..]);
            } else {
                s.active.shrinkRetainingCapacity(mark);
                for (own) |l| try s.live(l, o);
            }
            try subject.bind(s, p, .{ .tested = true, .declared = true }, 0);
            s.finish(.{ .goto = join }, o);
            _ = ways.next();
        }
        forget(s, p);
        s.start(join);
    }

    fn forget(s: anytype, p: hir.Pat) void {
        _ = s.chosen.remove(p);
        var i: usize = 0;
        while (s.h.part(p, i)) |child| : (i += 1) forget(s, child);
    }
};

/// Whether at most one of these can match: numbers and texts that differ, ranges without a common number, or variants.
fn separate(s: anytype, alts: []const hir.Pat) !bool {
    const std = @import("std");
    const Range = struct { lo: u128, hi: u128 };
    var ranges: std.ArrayList(Range) = .empty;
    var seen: @import("../../map.zig").Map(u32, void) = .empty;
    for (alts) |p| {
        const i = @backingInt(p);
        const t = s.t.pat_ty[i];
        switch (s.h.pats[i]) {
            .value => |e| {
                const node = s.h.exprs[@backingInt(e)];
                if (node == .lit) switch (node.lit) {
                    .str, .byte_str, .c_str => |v| {
                        if ((try seen.getOrPut(s.a, @backingInt(v))).found_existing) return false;
                        continue;
                    },
                    else => {},
                };
                const v = try literal(s, t, e) orelse return false;
                try ranges.append(s.a, .{ .lo = v, .hi = v });
            },
            .range => |x| {
                const lo = try literal(s, t, x.start.unwrap() orelse return false) orelse return false;
                const hi = try literal(s, t, x.end.unwrap() orelse return false) orelse return false;
                // A negative number is above the others here.
                if (lo > hi or !x.closed and lo == hi) return false;
                try ranges.append(s.a, .{ .lo = lo, .hi = if (x.closed) hi else hi - 1 });
            },
            .path, .tuple_struct, .struct_ => {
                if (constant(s, p) != null or s.t.pat_resolution[i] != .variant or divided(s, p)) return false;
                if ((try seen.getOrPut(s.a, s.t.pat_resolution[i].variant)).found_existing) return false;
            },
            else => return false,
        }
    }
    std.mem.sortUnstable(Range, ranges.items, {}, struct {
        fn less(_: void, x: Range, y: Range) bool {
            return x.lo < y.lo;
        }
    }.less);
    for (ranges.items[@min(1, ranges.items.len)..], 0..) |x, i| if (x.lo <= ranges.items[i].hi) return false;
    return true;
}

/// Whether there is a `|` in `p`.
fn divided(s: anytype, p: hir.Pat) bool {
    if (s.h.pats[@backingInt(p)] == .or_) return true;
    var i: usize = 0;
    while (s.h.part(p, i)) |child| : (i += 1) if (divided(s, child)) return true;
    return false;
}

/// Those of a number in its type, and zeros above them.
fn lowBits(ts: ty.Types, t: ty.Ty, magnitude: u128, negated: bool) !u128 {
    const k = @import("../../types/numbers.zig").integer(ts, t) orelse return error.GapNonIntegerPattern;
    return k.stored(magnitude, negated) & (@as(
        u128,
        @import("std").math.maxInt(u128),
    ) >> @intCast(128 - @as(u32, k.bits)));
}

/// The bits of a literal; null for a named constant and for a float.
fn literal(s: anytype, t: ty.Ty, e: hir.Expr) !?u128 {
    const node = s.h.exprs[@backingInt(e)];
    if (node == .unary and node.unary.op == .neg) {
        const v = s.h.exprs[@backingInt(node.unary.value)];
        if (v == .lit and v.lit == .float) return null;
        if (v != .lit or v.lit != .int) return error.GapPatternExpression;
        return try lowBits(s.ts, t, v.lit.int.value, true);
    }
    if (node == .path or node == .const_block) return null;
    if (node != .lit) return error.GapPatternExpression;
    return switch (node.lit) {
        .int => |v| try lowBits(s.ts, t, v.value, false),
        .byte => |v| v,
        .char => |v| v,
        .bool => |v| @intFromBool(v),
        .float => null,
        .str, .byte_str, .c_str => error.GapNonIntegerPattern,
    };
}

/// Goes on in the current block, with what `p` binds, when it matches and `guard` holds.
fn guarded(
    s: anytype,
    subject: Subject,
    p: hir.Pat,
    guard: hir.Expr,
    fakes: *Fakes,
    no: g.Block,
    tests: ?[]const g.Place,
) anyerror!void {
    const o = s.h.pat_origins[@backingInt(p)];
    const go = s.h.expr_origins[@backingInt(guard)];
    const mark = s.active.items.len;
    var ways: Ways = .{};
    const several = try ways.choose(s, p);
    const mode: Subject.Mode = .{ .tested = true, .declared = several };
    const body = try s.block();
    var own: []const g.Local = &.{};
    var map: @TypeOf(s.map) = .empty;
    // The locals of the guard. Each way uses the same, so that the arm finds what a `let` in the guard binds.
    var held: ?struct { from: u32, to: u32 } = null;
    while (true) {
        const more = ways.next();
        const miss = if (more) try s.block() else no;
        const enter = try s.block();
        if (tests) |flags| {
            try s.branch(.{ .copy = flags[ways.count - 1] }, .bool, 1, enter, miss, o);
        } else {
            try subject.decide(s, p, enter, miss, 0);
        }
        s.start(enter);
        if (map.count() != 0) {
            // What the guard declares, it declares again.
            s.map = try map.clone(s.a);
            for (own) |l| try s.live(l, o);
        } else if (several) {
            try declare(s, p, 0);
            own = try s.a.dupe(g.Local, s.active.items[mark..]);
            map = try s.map.clone(s.a);
        }
        // A failed guard leaves the value whole, so it looks at what a binding will take where it is, and at a
        // reference to it through another, which allows no change.
        s.binding = .look;
        if (tests == null) try subject.bind(s, p, mode, 0);
        s.binding = .all;
        // After the bindings: one that borrows for a change changes nothing yet.
        try fakes.take(s, go);
        const success = try s.block();
        const failure = try s.block();
        const before = s.active.items.len;
        const outer = s.again;
        if (held) |h| s.again = .{ .at = h.from, .end = h.to };
        const from: u32 = if (s.again) |r| r.at else @intCast(s.locals.items.len);
        try condition(s, guard, success, failure, null, 0);
        const to: u32 = if (s.again) |r| r.at else @intCast(s.locals.items.len);
        if (held) |h| {
            if (to != h.to) return error.LoweringDiffers;
            s.again = outer;
        } else held = .{ .from = from, .to = to };
        // What a `let` in the guard binds and borrows lives on in the arm.
        const kept = try s.a.dupe(g.Local, s.active.items[before..]);
        s.active.shrinkRetainingCapacity(before);
        s.start(failure);
        try s.deaths(mark, go);
        // Of alternatives that exclude each other one can match, but the language lets the guard run for each.
        s.finish(if (ways.whole) .{ .false_edge = .{ .real = miss, .imaginary = enter } } else .{ .goto = miss }, go);
        s.start(success);
        try fakes.release(s, .match_guard, go);
        s.binding = .take;
        if (tests == null) try subject.bind(s, p, mode, 0);
        s.binding = .all;
        // They end before the bindings of the pattern.
        for (kept) |l| try s.activate(l, go);
        s.finish(.{ .goto = body }, o);
        if (!more) break;
        s.active.shrinkRetainingCapacity(mark);
        s.start(miss);
        _ = try ways.choose(s, p);
    }
    s.start(body);
}

/// The value of a head survives its evaluation. A projection can still
/// point into a temporary, even through a call to Deref or Index.
const Head = struct {
    subject: Subject,
    pending: usize = 0,
    tests: []const []const g.Place = &.{},

    const Patterns = union(enum) { one: hir.Pat, arms: []const hir.Arm, iterator };

    fn evaluate(s: anytype, e: hir.Expr, short: bool, start: usize, base: ?*usize, pats: Patterns) anyerror!Head {
        if (!short or s.forever) return .{ .subject = try Subject.evaluate(s, e) };
        var subject = try Subject.evaluate(s, e);
        const o = s.h.expr_origins[@backingInt(e)];
        const place = subject.where();
        const root = try adjust.placeRoot(s, e);
        var owner: ?g.Local = null;
        var ended: @import("std").ArrayList(g.Local) = .empty;
        var extended: usize = 0;
        for (s.active.items[start..], start..) |l, i| {
            const info = &s.locals.items[@backingInt(l)];
            if (info.name != .empty or !s.drops(l) or s.facts.frees_only.contains(info.ty)) continue;
            if (place) |p| {
                // A generated iterator binding takes the result by value.
                // The other temporaries of IntoIterator still end here.
                if (p.local == l and p.path.len == 0 and pats == .iterator) continue;
                if (p.local == l or
                    (pats != .iterator and
                        root.place.buffer == info.origin.place.buffer and
                        root.place.node == info.origin.place.node))
                {
                    owner = l;
                }
            }
            info.head = .ends;
            try ended.append(s.a, l);
            if (base) |b| {
                if (i < b.*) {
                    extended += 1;
                }
            }
        }
        var pending: usize = 0;
        var tests: []const []const g.Place = &.{};
        if (owner) |l| {
            const whole = place.?.local == l and place.?.path.len == 0;
            const required = switch (pats) {
                .iterator => false,
                .one => |p| try needsOwner(s, p, whole, 0),
                .arms => |arms| for (arms) |arm| {
                    if (try needsOwner(s, arm.pat, whole, 0)) break true;
                } else false,
            };
            if (required) {
                s.locals.items[@backingInt(l)].head = .required;
                return .{ .subject = subject };
            }
            if (try s.copyable(subject.t, 0)) {
                const saved = try s.temp(subject.t, o);
                try s.assign(saved, .{ .use = .{ .copy = place.? } }, o);
                subject.value = .{ .copy = saved };
            } else {
                // Compare in place and extract only Copy bindings. Copying the
                // entire aggregate would duplicate its non-Copy fields.
                if (pats == .arms) tests = try comparisons(s, subject, pats.arms) orelse {
                    // Never let a failed guard revisit a released payload.
                    s.locals.items[@backingInt(l)].head = .required;
                    return .{ .subject = subject };
                };
                if (tests.len == 0) pending = ended.items.len;
            }
        }
        if (ended.items.len != 0) {
            // Stable on each side so both normal and unwinding drops run in
            // reverse evaluation order. No second drop remains in the scope.
            var kept = start;
            var n: usize = 0;
            for (s.active.items[start..]) |l| {
                if (n < ended.items.len and ended.items[n] == l) {
                    n += 1;
                } else {
                    s.active.items[kept] = l;
                    kept += 1;
                }
            }
            @memcpy(s.active.items[kept..], ended.items);
            if (base) |b| b.* -= extended;
            try s.endReordered(start, kept + pending, true, o);
            if (pending == 0 and tests.len == 0) if (subject.where()) |p| try s.emit(.{ .mention = p }, o);
        }
        return .{ .subject = subject, .pending = pending, .tests = tests };
    }

    /// A failed guard may need the next comparison. Save each answer
    /// while the non-Copy place is live, including each guarded alternative.
    fn comparisons(s: anytype, subject: Subject, arms: []const hir.Arm) anyerror!?[]const []const g.Place {
        var guard = false;
        for (arms) |arm| {
            if (arm.guard != .none) guard = true;
        }
        if (!guard) return &.{};
        for (arms) |arm| if (binds(s, arm.pat) and !try unconditional(s, arm.pat, 0)) return null;
        const tests = try s.a.alloc([]const g.Place, arms.len);
        for (arms, tests) |arm, *answers| {
            const o = s.h.pat_origins[@backingInt(arm.pat)];
            if (binds(s, arm.pat)) try subject.bind(s, arm.pat, .{ .tested = true }, 0);
            var flags: @import("std").ArrayList(g.Place) = .empty;
            var ways: Ways = .{};
            while (true) {
                if (arm.guard != .none) _ = try ways.choose(s, arm.pat);
                const flag = try s.temp(.bool, o);
                try flags.append(s.a, flag);
                const yes = try s.block();
                const no = try s.block();
                const next = try s.block();
                try subject.decide(s, arm.pat, yes, no, 0);
                s.start(yes);
                try s.assign(flag, .{ .use = try s.integer(.bool, 1) }, o);
                s.finish(.{ .goto = next }, o);
                s.start(no);
                try s.assign(flag, .{ .use = try s.integer(.bool, 0) }, o);
                s.finish(.{ .goto = next }, o);
                s.start(next);
                if (!ways.next()) break;
            }
            answers.* = flags.items;
        }
        return tests;
    }

    /// A tuple or struct field can be copied before testing its siblings.
    /// An enum payload or slice element needs its tag or length test first.
    fn unconditional(s: anytype, p: hir.Pat, depth: usize) anyerror!bool {
        if (depth >= nesting.limit) return error.GapPatternDepth;
        const i = @backingInt(p);
        if (s.t.pat_derefs[i].len != 0) return false;
        switch (s.h.pats[i]) {
            .bind => |b| if (s.t.pat_mode[i] != .move or !try s.copyable(s.t.local_ty[@backingInt(b.local)], 0))
                return false,
            .tuple_struct, .struct_ => if (!undivided(s, s.t.pat_ty[i])) return false,
            .tuple, .value, .range, .wild, .rest => {},
            .path, .ref, .slice, .or_, .guard, .deref, .box, .never, .err => return false,
        }
        var j: usize = 0;
        while (s.h.part(p, j)) |child| : (j += 1) if (!try unconditional(s, child, depth + 1)) return false;
        return true;
    }

    fn needsOwner(s: anytype, p: hir.Pat, whole: bool, depth: usize) anyerror!bool {
        if (depth >= nesting.limit) return error.GapPatternDepth;
        const i = @backingInt(p);
        if (s.h.pats[i] == .bind) {
            if (s.t.pat_mode[i] == .ref or
                (!whole and !try s.copyable(s.t.local_ty[@backingInt(s.h.pats[i].bind.local)], 0)))
            {
                return true;
            }
        }
        var j: usize = 0;
        while (s.h.part(p, j)) |child| : (j += 1) if (try needsOwner(s, child, whole, depth + 1)) return true;
        return false;
    }
};

pub fn match(s: anytype, e: hir.Expr, d: g.Place) anyerror!void {
    const i = @backingInt(e);
    const m = s.h.exprs[i].match;
    const o = s.h.expr_origins[i];
    const short = s.h.editionAt(o) == .blaze2027 and
        ((m.source == .match and !s.h.isPatternTest(e)) or (m.source == .for_ and m.arms.len == 1));
    const outer = if (short) s.open() else null;
    const head = try Head.evaluate(
        s,
        m.value,
        short,
        s.active.items.len,
        null,
        if (m.source == .for_) .iterator else .{ .arms = s.h.list(m.arms) },
    );
    const subject = head.subject;
    const scope = s.open();
    const rest: []const g.Local = if (head.pending == 0)
        &.{}
    else
        try s.a.dupe(g.Local, s.active.items[scope.base - head.pending ..]);
    var fakes: Fakes = .{};
    for (s.h.list(m.arms)) |arm| {
        if (head.tests.len != 0) break;
        if (arm.guard == .none) continue;
        for (s.h.list(m.arms)) |every| try subject.watch(s, every.pat, &fakes, 0);
        break;
    }
    const join = try s.block();
    for (s.h.list(m.arms), 0..) |arm, index| {
        const next = try s.block();
        const arm_mark = s.active.items.len;
        const tests = if (head.tests.len == 0) null else head.tests[index];
        if (arm.guard.unwrap()) |guard| {
            try guarded(s, subject, arm.pat, guard, &fakes, next, tests);
        } else if (tests) |flags| {
            const enter = try s.block();
            try s.branch(.{ .copy = flags[0] }, .bool, 1, enter, next, o);
            s.start(enter);
        } else {
            try (try Matched.decide(s, subject, arm.pat, next)).bind(s, subject, arm.pat);
        }
        if (head.pending != 0) try s.endBelow(arm_mark, arm_mark - head.pending, o);
        try s.into(arm.body, d);
        try s.end(arm_mark - head.pending, o);
        for (rest) |l| try s.activate(l, o);
        s.written = null;
        s.finish(.{ .goto = join }, o);
        s.start(next);
    }
    // Exhaustiveness is a precondition of fault-free typed bodies.
    s.finish(.unreachable_, o);
    s.start(join);
    s.active.items.len -= head.pending;
    try s.close(.{ .waiting = scope.waiting, .base = scope.base - head.pending }, o);
    if (outer) |x| try s.close(x, o);
}

pub fn scrutinee(s: anytype, e: hir.Expr) anyerror!g.Operand {
    const i = @backingInt(e);
    if ((s.h.exprs[i] != .lit or s.facts.promoted.base.contains(e)) and s.t.adjust_at[i] == s.t.adjust_at[i + 1]) {
        return Subject.view(s, s.t.expr_ty[i], try adjust.initial(s, e));
    }
    return s.operand(e);
}

pub fn conditional(s: anytype, e: hir.Expr, d: g.Place) anyerror!void {
    const i = @backingInt(e);
    const v = s.h.exprs[i].if_;
    const o = s.h.expr_origins[i];
    const yes = try s.block();
    const no = try s.block();
    const join = try s.block();
    const mark = s.active.items.len;
    const legacy = s.h.longTemporaries(o);
    var keep = mark;
    try condition(s, v.cond, yes, no, if (legacy) &keep else null, 0);
    s.start(yes);
    try s.into(v.then, d);
    // Earlier editions keep what the scrutinee made in the enclosing statement.
    try s.end(keep, o);
    s.finish(.{ .goto = join }, o);
    s.start(no);
    try s.optional(v.else_, d, o);
    try s.end(keep, o);
    s.finish(.{ .goto = join }, o);
    s.start(join);
}

fn condition(s: anytype, e: hir.Expr, yes: g.Block, no: g.Block, legacy: ?*usize, depth: usize) anyerror!void {
    if (depth >= nesting.limit) return error.GapConditionDepth;
    const i = @backingInt(e);
    const o = s.h.expr_origins[i];
    const mark = s.active.items.len;
    // Branch before the boolean join so the false edge keeps both comparisons.
    if (s.h.exprs[i] == .binary and s.h.exprs[i].binary.op == .or_ and legacy == null) {
        const pair = s.h.exprs[i].binary;
        const more = try s.block();
        try condition(s, pair.lhs, yes, more, null, depth + 1);
        s.start(more);
        return condition(s, pair.rhs, yes, no, null, depth + 1);
    }
    if (s.h.exprs[i] == .binary and s.h.exprs[i].binary.op == .and_ and legacy == null) {
        const pair = s.h.exprs[i].binary;
        const more = try s.block();
        const failed = try s.block();
        try condition(s, pair.lhs, more, no, null, depth + 1);
        s.start(failed);
        try s.deaths(mark, o);
        s.finish(.{ .goto = no }, o);
        s.start(more);
        return condition(s, pair.rhs, yes, failed, null, depth + 1);
    }
    if (s.h.exprs[i] == .let_) {
        const l = s.h.exprs[i].let_;
        const head = try Head.evaluate(s, l.value, s.h.editionAt(o) == .blaze2027, mark, null, .{ .one = l.pat });
        const subject = head.subject;
        const failure = try s.block();
        const matched = try Matched.decide(s, subject, l.pat, failure);
        s.start(failure);
        if (legacy) |keep| {
            keep.* = s.active.items.len;
        } else try s.deaths(mark, o);
        s.finish(.{ .goto = no }, o);
        const before = s.active.items.len;
        try matched.bind(s, subject, l.pat);
        if (head.pending != 0) try s.endBelow(before, before - head.pending, o);
        s.finish(.{ .goto = yes }, o);
    } else {
        s.root = e;
        const cond = try s.operand(e);
        if (s.active.items.len == mark) return s.branch(cond, .bool, 1, yes, no, o);
        const pass = try s.block();
        const fail = try s.block();
        try s.branch(cond, .bool, 1, pass, fail, o);
        s.start(pass);
        try s.deaths(mark, o);
        s.finish(.{ .goto = yes }, o);
        s.start(fail);
        try s.end(mark, o);
        s.finish(.{ .goto = no }, o);
    }
}

/// What each binding in `p` takes has exactly its part of the type `t` that the source wrote.
pub fn tie(s: anytype, p: hir.Pat, annotation: u32, t: ty.Ty, o: hir.Origin) anyerror!void {
    if (!binds(s, p)) return;
    // Nothing ever lives here: a place to take the parts of the type from.
    const like: g.Place = .of(try s.local(t, false, .empty, o));
    try s.emit(.{ .ascribe = .{ .place = like, .to = .{ .annotation = annotation }, .variance = .invariant } }, o);
    return (Subject{ .t = t, .value = .{ .move = like } }).alike(s, p, 0);
}

pub fn letElse(s: anytype, p: hir.Pat, value: hir.Expr, other: hir.Expr, o: hir.Origin, short: bool) anyerror!void {
    const mark = s.active.items.len;
    try @import("adjust.zig").extends(s, p, value);
    var base = s.active.items.len;
    const subject = (try Head.evaluate(s, value, short, mark, &base, .{ .one = p })).subject;
    try s.given(p, subject.value, subject.t, o);
    const failure = try s.block();
    const matched = try Matched.decide(s, subject, p, failure);
    s.start(failure);
    const saved = try s.a.dupe(@TypeOf(s.active.items[0]), s.active.items[mark..]);
    try s.end(mark, o);
    try s.into(other, try s.temp(s.result(other), o));
    try s.end(mark, o);
    try s.active.appendSlice(s.a, saved);
    s.finish(.unreachable_, o);
    const before = s.active.items.len;
    try matched.bind(s, subject, p);
    try s.tied(p, o);
    // The other temporaries end with the statement, before what comes after it.
    try s.endBelow(before, base, o);
}
