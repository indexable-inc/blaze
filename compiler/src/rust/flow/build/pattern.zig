//! Scalar, tuple and variant decision graphs. Test before binding so a failed alternative
//! cannot initialize an arm's locals.
const hir = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const g = @import("../graph.zig");
const adjust = @import("adjust.zig");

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
            .bool, .char, .i8, .i16, .i32, .i64, .i128, .isize, .u8, .u16, .u32, .u64, .u128, .usize => {},
            .f16, .f32, .f64, .f128, .never, .str => return error.GapNonIntegerPattern,
        }
    }

    fn through(self: Subject, s: anytype, inner: ty.Ty) anyerror!Subject {
        const p = switch (self.value) {
            .copy, .move => |v| v,
            .constant => return error.GapPatternConstantDeref,
        };
        const q = try s.project(p, .deref);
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
            current = try current.through(s, s.ts.get(ref).ref.ty);
        }
        return current;
    }
    fn bind(raw: Subject, s: anytype, p: hir.Pat, tested: bool, depth: usize) anyerror!void {
        if (depth >= 128) return error.GapPatternDepth;
        const i = @backingInt(p);
        const self = try raw.adjusted(s, p, null);
        switch (s.h.pats[i]) {
            .bind => {
                const value = if (self.value == .move and s.t.pat_mode[i] == .move) try s.read(self.t, self.value.move) else self.value;
                try s.bind(p, value, s.h.pat_origins[i]);
            },
            .ref => |r| try (try self.through(s, s.t.pat_ty[@backingInt(r.pat)])).bind(s, r.pat, tested, depth + 1),
            .wild => {},
            .tuple => |r| {
                var fields = try Fields.init(s, self, r);
                while (try fields.next(s)) |field| {
                    try field.subject.bind(s, field.pat, tested, depth + 1);
                }
            },
            .range, .value => if (!tested) return error.GapUntestedLetPattern,
            .or_ => |r| {
                if (!tested) return error.GapUntestedLetPattern;
                try discharge(self, s, s.h.list(r), s.h.pat_origins[i], depth + 1);
            },
            .path, .tuple_struct, .struct_, .slice => {
                try self.destructured(s, p);
                // The body checker proves irrefutability at let and parameter sites.
                var fields = try Fields.aggregate(s, self, p, null);
                while (try fields.next(s)) |field| try field.subject.bind(s, field.pat, tested, depth + 1);
            },
            .guard, .deref, .box, .rest, .never, .err => return error.GapDestructuringBinding,
        }
    }

    /// A struct pattern that names every field, or any variant pattern, ends
    /// the mark of the value itself. Its fields stay owed.
    fn destructured(self: Subject, s: anytype, p: hir.Pat) anyerror!void {
        if (self.value == .constant or !s.facts.linear.marked(self.t)) return;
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
        if (depth >= 128) return error.GapPatternDepth;
        if (self.value == .constant or !s.facts.linear.holds(self.t)) return;
        var flat: @import("std").ArrayList(hir.Pat) = .empty;
        try flat.appendSlice(s.a, alts);
        var n: usize = 0;
        while (n < flat.items.len) switch (s.h.pats[@backingInt(flat.items[n])]) {
            .or_ => |r| {
                _ = flat.swapRemove(n);
                try flat.appendSlice(s.a, s.h.list(r));
            },
            .tuple, .path, .tuple_struct, .struct_ => n += 1,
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
            var fields = if (tuple) try Fields.init(s, self, s.h.pats[@backingInt(p)].tuple) else try Fields.aggregate(s, self, p, null);
            while (try fields.next(s)) |field| {
                const column = try slot.value_ptr.columns.getOrPut(s.a, field.index);
                if (!column.found_existing) column.value_ptr.* = .{ .subject = field.subject };
                try column.value_ptr.pats.append(s.a, field.pat);
            }
        }
        for (groups.values()) |group| for (group.columns.values()) |column| {
            if (column.pats.items.len == group.count) try column.subject.discharge(s, column.pats.items, o, depth + 1);
        };
    }

    fn compare(self: Subject, s: anytype, o: hir.Origin, op: g.BinaryOp, e: hir.Expr, yes: g.Block, no: g.Block) anyerror!void {
        const bits = try literal(s, e);
        const mark = s.active.items.len;
        const flag = try s.temp(.bool, o);
        try s.assign(flag, .{ .binary = .{ .op = op, .lhs = self.value, .rhs = try s.integer(self.t, bits) } }, o);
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

    fn decide(raw: Subject, s: anytype, p: hir.Pat, yes: g.Block, no: g.Block, depth: usize, alternative: bool) anyerror!void {
        if (depth == 128) return error.GapPatternDepth;
        const i = @backingInt(p);
        const o = s.h.pat_origins[i];
        // A plain binding fails on nothing, and may move the value it takes.
        const plain = s.h.pats[i] == .bind and s.h.pats[i].bind.sub == .none;
        const self = if (plain) raw else try raw.adjusted(s, p, no);
        switch (s.h.pats[i]) {
            .wild => s.finish(.{ .goto = yes }, o),
            .bind => |b| {
                if (alternative) return error.GapOrPatternBinding;
                if (b.sub != .none) return error.GapNestedBinding;
                s.finish(.{ .goto = yes }, o);
            },
            .value => |e| {
                try scalar(s, self.t);
                try s.branch(self.value, self.t, try literal(s, e), yes, no, o);
            },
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
                    try field.subject.decide(s, field.pat, pass, no, depth + 1, alternative);
                    s.start(pass);
                }
                s.finish(.{ .goto = yes }, o);
            },
            .or_ => |r| {
                if (r.len == 0) return error.EmptyOrPattern;
                for (s.h.list(r), 0..) |alt, j| {
                    const miss = if (j + 1 == r.len) no else try s.block();
                    try self.decide(s, alt, yes, miss, depth + 1, true);
                    if (miss != no) s.start(miss);
                }
            },
            .path, .tuple_struct, .struct_, .slice => {
                var fields = try Fields.aggregate(s, self, p, no);
                while (try fields.next(s)) |field| {
                    const pass = try s.block();
                    try field.subject.decide(s, field.pat, pass, no, depth + 1, alternative);
                    s.start(pass);
                }
                s.finish(.{ .goto = yes }, o);
            },
            .guard => return error.GapGuardPattern,
            .ref => |r| try (try self.through(s, s.t.pat_ty[@backingInt(r.pat)])).decide(s, r.pat, yes, no, depth + 1, alternative),
            .deref, .box => return error.GapPatternDeref,
            .rest, .never, .err => return error.InvalidScalarPattern,
        }
    }
};

const Fields = struct {
    parent: Subject,
    elems: []const ty.Arg = &.{},
    seq: ?struct { elem: ty.Ty, min: u32 } = null,
    pats: []const hir.Pat = &.{},
    named: ?struct { def: @import("../../ids.zig").Def, fields: []const hir.FieldPat } = null,
    pos: usize = 0,
    index: usize = 0,
    rest: bool = false,

    const Field = struct { pat: hir.Pat, subject: Subject, index: usize };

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
        const info = s.facts.variants.get(.{ .t = parent.t, .index = res.variant }) orelse return error.GapVariantPattern;
        const place = switch (parent.value) {
            .copy, .move => |v| v,
            .constant => return error.GapConstantProjection,
        };
        if (miss != null and info.tag != null) {
            const o = s.h.pat_origins[i];
            const mark = s.active.items.len;
            const tag = try s.temp(info.tag.?, o);
            try s.assign(tag, .{ .discriminant = place }, o);
            const enter = try s.block();
            const fail = try s.block();
            try s.branch(.{ .copy = tag }, info.tag.?, res.variant, enter, fail, o);
            s.blocks.items[@backingInt(s.current)].terminator.switch_int.names = .variants;
            s.start(fail);
            try s.deaths(mark, o);
            s.finish(.{ .goto = miss.? }, o);
            s.start(enter);
            try s.end(mark, o);
        }
        const down = if (info.tag != null) try s.project(place, .{ .downcast = res.variant }) else place;
        const pat = s.h.pats[i];
        var fields: Fields = .{ .parent = .{ .t = parent.t, .value = .{ .copy = down } }, .elems = s.ts.items(info.elems) };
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
            if (n == .bind and n.bind.sub != .none) return error.GapBoundSliceRest;
            if (n == .rest) rest = true;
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
            var ptr = switch (parent.value) {
                .copy, .move => |v| v,
                .constant => return error.GapSlicePatternConstant,
            };
            if (ptr.path.len == 0) return error.GapSlicePatternPlace;
            ptr.path.len -= 1;
            if (s.projections.items[ptr.path.start + ptr.path.len] != .deref) return error.GapUnsizedField;
            const mark = s.active.items.len;
            const len = try s.temp(.usize, o);
            try s.assign(len, .{ .unary = .{ .op = .ptr_metadata, .value = .{ .copy = ptr } } }, o);
            const flag = try s.temp(.bool, o);
            try s.assign(flag, .{ .binary = .{ .op = if (rest) .ge else .eq, .lhs = .{ .copy = len }, .rhs = try s.integer(.usize, min) } }, o);
            const pass = try s.block();
            const fail = try s.block();
            try s.branch(.{ .copy = flag }, .bool, 1, pass, fail, o);
            s.start(fail);
            try s.deaths(mark, o);
            s.finish(.{ .goto = miss.? }, o);
            s.start(pass);
            try s.end(mark, o);
        }
        return .{ .parent = parent, .pats = pats, .seq = .{ .elem = elem, .min = min } };
    }

    fn next(it: *Fields, s: anytype) anyerror!?Field {
        if (it.named) |record| {
            while (it.pos < record.fields.len) {
                const f = record.fields[it.pos];
                it.pos += 1;
                if (s.h.pats[@backingInt(f.pat)] == .wild) continue;
                const index = s.facts.field_index.get(.{ .def = record.def, .name = f.name }) orelse return error.GapRecordField;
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
                const base = switch (it.parent.value) {
                    .copy, .move => |v| v,
                    .constant => return error.GapSlicePatternConstant,
                };
                const offset = if (it.rest) it.pats.len - it.pos + 1 else it.pos - 1;
                const field = try s.project(base, .{ .constant_index = .{ .offset = @intCast(offset), .min_len = seq.min, .from_end = it.rest } });
                return .{ .pat = p, .index = offset, .subject = .{ .t = seq.elem, .value = try s.read(seq.elem, field) } };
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

pub fn destructure(s: anytype, p: hir.Pat, v: g.Operand, _: hir.Origin) anyerror!void {
    const subject = Subject{ .t = s.t.pat_ty[@backingInt(p)], .value = v };
    try subject.bind(s, p, false, 0);
}

fn literal(s: anytype, e: hir.Expr) !u128 {
    const node = s.h.exprs[@backingInt(e)];
    if (node != .lit) return error.GapPatternExpression;
    return switch (node.lit) {
        .int => |v| v.value,
        .byte => |v| v,
        .char => |v| v,
        .bool => |v| @intFromBool(v),
        .float, .str, .byte_str, .c_str => error.GapNonIntegerPattern,
    };
}

pub fn match(s: anytype, e: hir.Expr, d: g.Place) anyerror!void {
    const i = @backingInt(e);
    const m = s.h.exprs[i].match;
    const o = s.h.expr_origins[i];
    const mark = s.active.items.len;
    const subject = try Subject.evaluate(s, m.value);
    const join = try s.block();
    for (s.h.list(m.arms)) |arm| {
        const enter = try s.block();
        const next = try s.block();
        const arm_mark = s.active.items.len;
        try subject.decide(s, arm.pat, enter, next, 0, false);
        s.start(enter);
        const bound = s.statements.items.len;
        try subject.bind(s, arm.pat, true, 0);
        if (arm.guard.unwrap()) |guard| {
            // A failed guard must leave the value whole.
            for (s.statements.items[bound..]) |x| if (x == .assign and x.assign.value == .use and x.assign.value.use == .move) return error.GapGuardedMove;
            const go = s.h.expr_origins[@backingInt(guard)];
            const success = try s.block();
            const failure = try s.block();
            const before = s.active.items.len;
            try s.branch(try s.operand(guard), .bool, 1, success, failure, go);
            s.start(failure);
            try s.deaths(arm_mark, go);
            s.finish(.{ .goto = next }, go);
            s.start(success);
            try s.end(before, go);
        }
        try s.into(arm.body, d);
        try s.end(arm_mark, o);
        s.finish(.{ .goto = join }, o);
        s.start(next);
    }
    // Exhaustiveness is a precondition of fault-free typed bodies.
    s.finish(.unreachable_, o);
    s.start(join);
    try s.end(mark, o);
}

pub fn scrutinee(s: anytype, e: hir.Expr) anyerror!g.Operand {
    const i = @backingInt(e);
    if (s.h.exprs[i] != .lit and s.t.adjust_at[i] == s.t.adjust_at[i + 1]) return Subject.view(s, s.t.expr_ty[i], try adjust.initial(s, e));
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
    const legacy = s.edition != .rust2024 and s.edition != .blaze;
    var keep = mark;
    try condition(s, v.cond, yes, no, if (legacy) &keep else null, 0);
    s.start(yes);
    try s.into(v.then, d);
    try s.end(keep, o);
    try s.deaths(mark, o);
    s.finish(.{ .goto = join }, o);
    s.start(no);
    try s.optional(v.else_, d, o);
    try s.end(mark, o);
    s.finish(.{ .goto = join }, o);
    s.start(join);
}
fn condition(s: anytype, e: hir.Expr, yes: g.Block, no: g.Block, legacy: ?*usize, depth: usize) anyerror!void {
    if (depth >= 256) return error.GapConditionDepth;
    const i = @backingInt(e);
    const o = s.h.expr_origins[i];
    const mark = s.active.items.len;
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
        const subject = try Subject.evaluate(s, l.value);
        const enter = try s.block();
        const failure = try s.block();
        try subject.decide(s, l.pat, enter, failure, 0, false);
        s.start(failure);
        if (legacy) |keep| {
            keep.* = s.active.items.len;
        } else try s.deaths(mark, o);
        s.finish(.{ .goto = no }, o);
        s.start(enter);
        try subject.bind(s, l.pat, true, 0);
        s.finish(.{ .goto = yes }, o);
    } else {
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

pub fn letElse(s: anytype, p: hir.Pat, value: hir.Expr, other: hir.Expr, o: hir.Origin) anyerror!void {
    const mark = s.active.items.len;
    const subject = try Subject.evaluate(s, value);
    const enter = try s.block();
    const failure = try s.block();
    try subject.decide(s, p, enter, failure, 0, false);
    s.start(failure);
    const saved = try s.a.dupe(@TypeOf(s.active.items[0]), s.active.items[mark..]);
    try s.end(mark, o);
    try s.into(other, try s.temp(.unit, o));
    try s.end(mark, o);
    try s.active.appendSlice(s.a, saved);
    s.finish(.unreachable_, o);
    s.start(enter);
    try subject.bind(s, p, true, 0);
}

test "rust.flow tuple bindings retain both locals and select the declared fields" {
    const std = @import("std");
    const rust = @import("../../mod.zig");
    const t = std.testing;
    const Input = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return "fn f(pair:(u8,bool))->u8 {let (x,y)=pair; if y{x}else{0}}";
        }
    };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Input.read, .edition = .rust2024 });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const checked = try rust.body.check(a, ts, &q, &h, .rust2024);
    try t.expectEqual(0, checked.faults.len);
    var cache: rust.flow.Cache = .{};
    const result = try rust.flow.runWithItems(a, ts, &q, &cache, &h, &checked, .prim(.u8), .rust2024, true);
    try t.expect(result == .body);
    var fields: usize = 0;
    for (result.body.statements) |stmt| {
        if (stmt != .assign or stmt.assign.value != .use or stmt.assign.value.use != .copy) continue;
        const path = result.body.projection(stmt.assign.value.use.copy);
        if (path.len == 0) continue;
        try t.expectEqual(1, path.len);
        try t.expectEqual(fields, path[0].field.index);
        try t.expectEqual(if (fields == 0) ty.Ty.prim(.u8) else ty.Ty.bool, path[0].field.ty);
        fields += 1;
    }
    try t.expectEqual(2, fields);
}

test "rust.flow for head and question mark branch through language items" {
    const std = @import("std");
    const rust = @import("../../mod.zig");
    const t = std.testing;
    const Input = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\fn walk(x:u32){for y in x {if y==0 {continue;} break;}}
            \\fn route(x:u32)->(u8,u8){(try { x? },0)}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {}
            \\enum Step { #[lang="Some"] More(u32), #[lang="None"] End }
            \\#[lang="into_iter"] fn start(x:u32)->u32{x}
            \\#[lang="next"] fn advance(x:&mut u32)->Step{loop{}}
            \\enum Route { #[lang="Continue"] Value(u32), #[lang="Break"] Stop(u32) }
            \\#[lang="branch"] fn split(x:u32)->Route {loop{}}
            \\#[lang="from_output"] fn finish(x:u32)->u8 {loop{}}
            \\#[lang="from_residual"] fn failure(x:u32)->u8 {loop{}}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Input.read, .edition = .rust2024 });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    for (names.children(names.table.root)[0..2], [_]usize{ 2, 3 }) |owner, expected| {
        const h = try rust.body.lower(a, &names, owner, symbols);
        const checked = try rust.body.check(a, ts, &q, &h, .rust2024);
        try t.expectEqual(0, checked.faults.len);
        const sig = try q.signature(owner);
        const terms = ts.items(ts.get(sig.sig).sig.tys);
        var cache: rust.flow.Cache = .{};
        const result = try rust.flow.runWithItems(a, ts, &q, &cache, &h, &checked, terms[terms.len - 1].term(), .rust2024, true);
        try t.expect(result == .body);
        var calls: usize = 0;
        for (result.body.blocks) |block| {
            if (block.terminator == .call) calls += 1;
        }
        try t.expectEqual(expected, calls);
        for (result.body.statements) |stmt| {
            if (stmt == .assign and stmt.assign.value == .discriminant) break;
        } else return error.MissingDiscriminant;
    }
}
