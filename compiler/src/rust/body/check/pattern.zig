//! Pattern expectations flow from the scrutinee. An inherited shared
//! borrow stays shared through any number of mutable references.
const std = @import("std");
const nesting = @import("../../nesting.zig");
const IdMap = @import("../../map.zig").Map;
const h = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const eq = @import("../../types/relate.zig").eq;
const unions = @import("../../types/unions.zig");
const T = ty.Term;
const Mode = typed.BindingMode;

fn report(c: anytype, p: h.Pat, code: typed.Code, found: T, expected: T) @TypeOf(c.*).Refused {
    return c.report(c.b.pat_origins[@backingInt(p)], code, found, expected);
}

fn expect(c: anytype, p: h.Pat, found: T, expected: T) !void {
    if (!try eq(&c.table, found, expected)) return report(c, p, .mismatched_types, found, expected);
}

fn adjusts(b: *const h.Body, node: h.PatNode) bool {
    return switch (node) {
        .tuple, .tuple_struct, .slice, .struct_, .range, .path => true,
        .value => |e| switch (b.exprs[@backingInt(e)]) {
            .lit => |l| switch (l) {
                .str, .byte_str, .c_str => false,
                .int, .float, .char, .byte, .bool => true,
            },
            .unary => true,
            else => unreachable, // A value pattern is a literal, negated or not.
        },
        .wild, .bind, .guard, .rest, .ref, .deref, .box, .or_, .never, .err => false,
    };
}

fn reference(c: anytype, t: T, m: ty.Mutability) !T {
    return c.ts.make(.{ .ref = .{ .ty = t, .region = .re_erased, .mutability = m } });
}

pub fn pattern(c: anytype, p: h.Pat, input: T, mode: Mode) anyerror!void {
    return visit(c, p, input, mode, 0);
}

/// The pattern that takes the place `e` apart. `ref mut` borrows from it to change it.
pub fn scrutinee(c: anytype, p: h.Pat, e: h.Expr, input: T, look: h.Look) anyerror!void {
    const outer = c.ref_mut;
    defer c.ref_mut = outer;
    c.ref_mut = look == .changes;
    try pattern(c, p, input, switch (look) {
        .moves => .move,
        .looks => .{ .ref = .not },
        .changes => .{ .ref = .mut },
    });
    if (c.ref_mut) try @import("operator.zig").mutateValue(c, e);
}

fn visit(c: anytype, p: h.Pat, input: T, inherited: Mode, depth: u32) anyerror!void {
    if (depth >= nesting.limit) return error.PatternDepth;
    const index = @backingInt(p);
    const node = c.b.pats[index];
    if (node == .path) {
        if (node.path.value.unwrap()) |e| {
            if (try isConstant(c, e, node.path.path)) return constant(c, p, input, e);
            c.expr_ty[@backingInt(e)] = .unit;
            c.resolution[@backingInt(e)] = .builtin;
        }
    }
    // Only these say nothing about the type that they match.
    const open = node == .wild or node == .bind or node == .rest or node == .or_ or node == .guard;
    var t = if (open) c.table.shallow(input) else try calls.known(c, input);
    var mode = inherited;
    if (adjusts(c.b, node) and c.ts.tag(t) == .ref) {
        if (c.assigned) return report(c, p, .mismatched_types, t, .err);
        var chain: std.ArrayList(T) = .empty;
        while (c.ts.tag(t) == .ref) {
            if (chain.items.len >= 256) return error.PatternDerefDepth;
            try chain.append(c.a, t);
            const r = c.ts.get(t).ref;
            if (mode == .move or r.mutability == .not) mode = .{ .ref = r.mutability };
            t = try calls.known(c, r.ty);
        }
        c.pat_derefs[index] = chain.items;
    }
    if (c.ts.tag(t) == .adt and c.q.lang(.error_union) == c.ts.field(t, .adt, .def)) {
        c.union_patterns = true;
        if (try named(c, p)) |path| {
            const to = try target(c, p, t, path);
            if (unions.memberOf(c.ts, t, to.owner)) |held| {
                c.pat_derefs[index] = try std.mem.concat(c.a, T, &.{ c.pat_derefs[index], &.{t} });
                t = held;
            }
        }
    }
    c.pat_ty[index] = t;
    c.pat_resolution[index] = .builtin;
    c.pat_mode[index] = .move;
    const edition = c.b.editionAt(c.b.pat_origins[index]);
    const strict = edition == .rust2024 or edition.isBlaze();
    switch (node) {
        .wild => {},
        .bind => |x| {
            if (x.mode.by_ref and x.mode.is_mut) return error.MutableReferenceBinding;
            if (strict and mode == .ref and (x.mode.by_ref or x.mode.is_mut)) return report(c, p, .other, t, .err);
            const binding: Mode = if (x.mode.by_ref)
                .{ .ref = if (x.mode.ref_mut) .mut else .not }
            else if (x.mode.is_mut)
                .move
            else
                mode;
            if (x.mode.by_ref and x.mode.ref_mut) c.ref_mut = true;
            const bound = if (binding == .ref) try reference(c, t, binding.ref) else t;
            const local = &c.local_ty[@backingInt(x.local)];
            if (local.* != ty.Term.err) try expect(c, p, bound, local.*);
            local.* = bound;
            if (c.lambda.scope) |scope| try scope.locals.put(c.a, x.local, {});
            c.pat_resolution[index] = .{ .local = x.local };
            c.pat_mode[index] = binding;
            if (x.sub.unwrap()) |sub| {
                if (c.b.pats[@backingInt(sub)] == .rest and c.pat_ty[@backingInt(sub)] != T.err) return;
                try visit(c, sub, t, mode, depth + 1);
            }
        },
        .ref => |r| {
            if (strict and mode == .ref) return report(c, p, .other, t, .err);
            const inner = try c.fresh(.general);
            try expect(c, p, t, try reference(c, inner, r.mutability));
            try visit(c, r.pat, inner, .move, depth + 1);
        },
        .tuple => |r| try tuple(c, p, t, mode, c.b.list(r), depth + 1),
        .or_ => |r| for (c.b.list(r)) |child| try visit(c, child, t, mode, depth + 1),
        .value => |e| {
            const saved = c.const_context;
            defer c.const_context = saved;
            c.const_context = .const_;
            _ = try c.expr(e, t);
        },
        .range => |r| {
            if (!ordered(c, t)) return report(c, p, .unordered_range, t, .err);
            for ([_]h.Opt(h.Expr){ r.start, r.end }) |end| {
                const e = end.unwrap() orelse continue;
                // An end of another type is refused already.
                if (try c.expr(e, t) == T.err) continue;
                // Before the first end, the type can be open.
                if (!ordered(c, t)) return c.fault(e, .unordered_range, t, .err);
                if (try unknown(c, e)) |code| return c.fault(e, code, t, .err);
            }
        },
        .guard => |g| {
            try visit(c, g.pat, t, mode, depth + 1);
            _ = try c.expr(g.cond, .bool);
        },
        .never => if (t != ty.Term.never) return error.UninhabitedPattern,
        .rest => return error.UnexpectedPatternRest,
        .path => |x| try constructor(c, p, t, mode, x.path, depth + 1),
        .deref => return error.DerefPattern,
        .box => return error.BoxPattern,
        .slice => |r| try sequence(c, p, t, mode, c.b.list(r), depth + 1),
        .tuple_struct => |x| try constructor(c, p, t, mode, x.path, depth + 1),
        .struct_ => |x| try constructor(c, p, t, mode, x.path, depth + 1),
        .err => return error.InvalidPattern,
    }
}

fn tuple(c: anytype, p: h.Pat, t: T, mode: Mode, children: []const h.Pat, depth: u32) anyerror!void {
    const labels = c.b.pats[@backingInt(p)].tuple.labels;
    if (c.ts.tag(t) == .tuple and c.ts.get(t).tuple.names != labels) {
        const names = c.ts.get(t).tuple.names;
        if (comptime @hasField(@TypeOf(c.*), "choices")) {
            if (names != .empty) {
                if (c.choices) |choices| {
                    const place = c.b.pat_origins[@backingInt(p)].place;
                    if (choices.rest_fields.getPtr(place)) |fields| {
                        if (fields.* == .empty) {
                            fields.* = names;
                            return error.RelowerBody;
                        }
                    }
                }
            }
        }
        return report(c, p, .mismatched_types, t, .err);
    }
    var rest: ?usize = null;
    for (children, 0..) |child, i| {
        if (c.b.pats[@backingInt(child)] == .rest) {
            if (rest != null) return error.MultiplePatternRests;
            rest = i;
        }
    }
    const elems = if (c.ts.tag(t) == .tuple) c.ts.items(c.ts.field(t, .tuple, .elems)) else blk: {
        if (rest != null) return error.UnknownTupleArity;
        const args = try c.a.alloc(ty.Arg, children.len);
        for (args) |*arg| arg.* = .of(.ty, try c.fresh(.general));
        const wanted = try c.ts.make(.{ .tuple = .{ .elems = try c.ts.list(args), .names = labels } });
        try expect(c, p, t, wanted);
        break :blk args;
    };
    const required = children.len - @intFromBool(rest != null);
    if (elems.len < required or (rest == null and elems.len != required)) {
        return report(c, p, .mismatched_types, t, .err);
    }
    var next: usize = 0;
    for (children, 0..) |child, i| {
        if (rest == i) {
            const id = @backingInt(child);
            c.pat_ty[id] = .unit;
            c.pat_resolution[id] = .builtin;
            c.pat_mode[id] = .move;
            next += elems.len - required;
            continue;
        }
        try visit(c, child, elems[next].term(), mode, depth);
        next += 1;
    }
}

const Def = @import("../../ids.zig").Def;
const associated = @import("associated.zig");
const calls = @import("calls.zig");
const visible = @import("../visibility.zig").visible;
const fieldType = @import("mod.zig").fieldType;

// The constructor a pattern tests first, through any `x @`.
fn named(c: anytype, pat: h.Pat) !?*const h.Path {
    var p = pat;
    for (0..256) |_| switch (c.b.pats[@backingInt(p)]) {
        inline .path, .tuple_struct, .struct_ => |x| return x.path,
        .bind => |x| p = x.sub.unwrap() orelse return null,
        else => return null,
    };
    return error.PatternDepth;
}

/// Whether a path without fields names a constant. A variant hides an associated constant. `Self::Column::Id`: an
/// associated type names the enum. A constructor or a constant right below the base is found without one.
fn throughType(path: *const h.Path) bool {
    return path.rest.len > 1 and path.base != .lang and path.base != .expected;
}

fn isConstant(c: anytype, e: h.Expr, path: *const h.Path) !bool {
    const owner: Def = if (throughType(path)) blk: {
        const t = c.ts.get((try associated.before(c, e, path)).ty);
        break :blk if (t == .adt) t.adt.def else return true;
    } else switch (path.base) {
        .res => |r| switch (r) {
            .def => |d| switch (c.q.kind(d)) {
                .const_, .assoc_const, .param_const, .trait, .param_type, .param_impl => return true,
                .enum_, .struct_, .union_ => d,
                .type_alias => blk: {
                    var t = try c.q.typeOf(d);
                    if (c.ts.tag(t) == .alias) {
                        t = try calls.normalized(c, try fold.subst(c.ts, t, try calls.freshArgs(c, d)));
                    }
                    break :blk if (c.ts.tag(t) == .adt) c.ts.field(t, .adt, .def) else return true;
                },
                else => return false,
            },
            .self_type, .self_constructor => |d| blk: {
                if (c.q.kind(d) != .impl) return true;
                const t = c.ts.get(try associated.selfType(c, d));
                break :blk if (t == .adt) t.adt.def else return true;
            },
            .prim => return true,
            else => return false,
        },
        .ty => |node| blk: {
            const t = c.ts.get(try calls.normalized(c, try c.lowered(node, null)));
            break :blk if (t == .adt) t.adt.def else return true;
        },
        .qualified => return true,
        .lang, .expected => return false,
    };
    if (path.rest.len == 0) return false;
    return (try c.q.adt(owner)).kind != .enum_ or try variantIndex(c, owner, path.rest[path.rest.len - 1]) == null;
}

/// Whether a range can have values of this type, as far as it is known.
fn ordered(c: anytype, t: T) bool {
    const value = c.table.shallow(t);
    return switch (@import("ops.zig").class(c.ts, value)) {
        .signed, .unsigned, .float, .char => true,
        .bool => false,
        .other => switch (c.ts.tag(value)) {
            .infer, .arbitrary_int, .alias, .pattern, .err => true,
            else => false,
        },
    };
}

/// Why a pattern cannot have the value of `e`, if `e` is a name. Only that of a constant is known when it is compiled.
fn unknown(c: anytype, e: h.Expr) !?typed.Code {
    switch (c.b.exprs[@backingInt(e)]) {
        .lit => return null,
        // What is no `-` in front of a number is a local whose name stands for what it points to.
        .unary => |x| return if (x.op == .neg) null else .runtime_pattern,
        else => {},
    }
    return switch (c.resolution[@backingInt(e)]) {
        .item => |x| switch (c.q.kind(x.def)) {
            .const_, .assoc_const => null,
            .fn_, .assoc_fn => .function_pattern,
            .static => .runtime_pattern,
            else => error.PatternKind,
        },
        .const_param => .open_constant,
        .local => .runtime_pattern,
        .builtin, .field, .variant, .offset => error.PatternResolution,
    };
}

/// No implicit dereference applies: a constant can itself be a reference.
fn constant(c: anytype, p: h.Pat, input: T, e: h.Expr) !void {
    const i = @backingInt(p);
    const t = try calls.known(c, input);
    c.pat_ty[i] = t;
    c.pat_mode[i] = .move;
    const found = try c.hinted(e, t);
    if (try unknown(c, e)) |code| {
        // As in rustc, a parameter of another type is refused for that, and references do not count.
        if (code == .open_constant) {
            var inner = t;
            while (c.ts.tag(inner) == .ref) inner = c.table.shallow(c.ts.field(inner, .ref, .ty));
            if (!try eq(&c.table, inner, found)) return report(c, p, .mismatched_types, found, inner);
        }
        return c.fault(e, code, t, .err);
    }
    try expect(c, p, found, t);
    c.pat_resolution[i] = c.resolution[@backingInt(e)];
    // Matching compares structure, so the type has to promise that `==` does too.
    if (c.ts.tag(c.table.shallow(found)) != .adt) return;
    const marker = c.q.lang(.structural_peq) orelse return error.MissingLangItem;
    const goal = try c.ts.traitGoal(marker, try c.ts.list(&.{.of(.ty, found)}));
    try c.pending.append(c.a, .{ .at = e, .pred = goal });
}

fn variantIndex(c: anytype, owner: Def, name: @import("../../ids.zig").Symbol) !?u32 {
    if (!(try c.indexed.getOrPut(c.a, owner)).found_existing) {
        for ((try c.q.adt(owner)).variants, 0..) |v, j| {
            try c.field_index.put(c.a, .{ .owner = owner, .name = c.q.name(v.def) }, @intCast(j));
        }
    }
    return c.field_index.get(.{ .owner = owner, .name = name });
}

/// `raw` is `fixed` with the lifetimes that the source gives.
const Target = struct { variant: Def, owner: Def, fixed: ?T, raw: ?T, projected: bool = false };

fn target(c: anytype, p: h.Pat, t: T, path: *const h.Path) !Target {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "parent") or !@hasDecl(@TypeOf(c.q.*), "name")) {
        return error.ConstructorFacts;
    }
    const q = c.q;
    var fixed: ?T = null;
    var raw: ?T = null;
    // `E::<u8>::V::<u8>`: only one of the two can have them.
    if (path.args.len > 1) return report(c, p, .other, t, .err);
    if (c.b.pats[@backingInt(p)] == .struct_ and path.rest.len == 1 and path.base == .res) {
        const at = if (c.depth != 0) c.stack[c.depth - 1] else c.b.value;
        if (try associated.record(c, at, path)) |found| {
            const owner = c.ts.field(found.ty, .adt, .def);
            if (q.kind(owner) == .enum_) return error.PatternVariant;
            return .{ .owner = owner, .variant = owner, .fixed = found.ty, .raw = found.raw, .projected = true };
        }
    }
    const d: Def = if (throughType(path)) blk: {
        const node = c.b.pats[@backingInt(p)];
        // Only a feature lets fields follow a path that starts with `<`.
        if (node != .path and path.base == .qualified) return error.QualifiedPattern;
        const at = if (node == .path) node.path.value.unwrap() else null;
        const found = try associated.before(c, at orelse if (c.depth != 0) c.stack[c.depth - 1] else c.b.value, path);
        if (c.ts.tag(found.ty) != .adt) return error.PatternKind;
        fixed = found.ty;
        raw = found.raw;
        break :blk c.ts.field(found.ty, .adt, .def);
    } else switch (path.base) {
        .res => |r| switch (r) {
            .def => |item| if (q.kind(item) != .type_alias) item else blk: {
                const args = try calls.freshArgs(c, item);
                if (path.args.len != 0 and path.args[0].on_owner != (path.rest.len != 0)) {
                    return report(c, p, .other, t, .err);
                }
                const said = if (path.args.len != 0) try associated.explicit(c, p, item, args, &path.args[0]) else args;
                raw = try fold.subst(c.ts, try q.typeOf(item), said);
                const aliased = try calls.normalized(
                    c,
                    try c.table.resolve(try fold.substErase(c.ts, try q.typeOf(item), args)),
                );
                if (c.ts.tag(aliased) != .adt) return error.PatternKind;
                fixed = aliased;
                break :blk c.ts.field(aliased, .adt, .def);
            },
            .self_type, .self_constructor => |item| blk: {
                if (q.kind(item) != .impl) return error.AbstractSelfPattern;
                raw = try q.typeOf(item);
                const self = try associated.selfType(c, item);
                if (c.ts.tag(self) != .adt) return error.NonAdtSelfPattern;
                fixed = self;
                break :blk c.ts.field(self, .adt, .def);
            },
            else => return error.PatternResolution,
        },
        .lang => |item| try @import("../../types/query.zig").named(q, item),
        .expected => blk: {
            fixed = try @import("expected.zig").adt(c, c.b.pat_origins[@backingInt(p)], path.rest, t);
            break :blk c.ts.field(fixed.?, .adt, .def);
        },
        // `<$path>::Variant` in a macro.
        .ty => |node| blk: {
            var root = c.b.owner;
            while (c.q.parent(root)) |up| root = up;
            if (c.b.pats[@backingInt(p)] != .path and !try c.q.enables(root, "more_qualified_paths")) {
                return report(c, p, .other, t, .err);
            }
            const self = try calls.known(c, try c.written(node, .{ .pat = p }));
            if (c.ts.tag(self) != .adt) return error.PatternKind;
            fixed = self;
            break :blk c.ts.field(self, .adt, .def);
        },
        .qualified => return error.QualifiedPattern,
    };
    const aliased = path.base == .res and path.base.res == .def and q.kind(path.base.res.def) == .type_alias;
    if (path.args.len != 0 and fixed != null and !aliased) return report(c, p, .other, t, .err);
    const variant = if (q.kind(d) == .constructor) q.parent(d) orelse return error.ConstructorParent else d;
    const owner = switch (q.kind(variant)) {
        .variant => q.parent(variant) orelse return error.VariantParent,
        .struct_, .union_, .enum_ => variant,
        else => return error.PatternKind,
    };
    return .{ .variant = variant, .owner = owner, .fixed = fixed, .raw = raw };
}

fn constructor(c: anytype, p: h.Pat, t: T, mode: Mode, path: *const h.Path, depth: u32) anyerror!void {
    const q = c.q;
    const to = try target(c, p, t, path);
    const owner = to.owner;
    const variant = to.variant;
    const fixed = to.fixed;
    const adt = try q.adt(owner);
    const args = if (fixed) |v| c.ts.field(v, .adt, .args) else try calls.freshArgs(c, owner);
    const wanted = try c.ts.make(.{ .adt = .{ .def = owner, .args = args } });
    const raw = to.raw orelse
        if (path.args.len != 0)
            try c.ts.make(.{ .adt = .{
                .def = owner,
                .args = try associated.explicit(c, p, owner, args, &path.args[0]),
            } })
        else
            null;
    if (raw) |said| try c.annotate(said, .{ .constructor = p });
    // Whatever made a value of a known type owes that the type is well formed. No flow graph names
    // the types that a pattern only passes through, so nobody could pay it here.
    const made = c.ts.tag(c.table.shallow(t)) == .adt;
    try expect(c, p, t, wanted);
    const owed = c.table.owed.items.len;
    const goals = c.pending.items.len;
    try calls.bounds(c, c.b.value, owner, args);
    if (made) forgive(c, owed, goals);
    const i: u32 = if (adt.kind == .enum_) blk: {
        const name = if (path.rest.len != 0 and variant == owner)
            path.rest[path.rest.len - 1]
        else if (path.rest.len == 0 and variant != owner)
            q.name(variant)
        else
            return error.EnumPatternPath;
        break :blk try variantIndex(c, owner, name) orelse return error.PatternVariant;
    } else if (path.rest.len == 0 or to.projected) 0 else return error.AssociatedPattern;
    const v = adt.variants[i];
    c.pat_resolution[@backingInt(p)] = .{ .variant = i };
    const foreign = adt.kind == .struct_ and adt.flags.non_exhaustive and owner.crate != c.b.owner.crate;
    switch (c.b.pats[@backingInt(p)]) {
        .path => if (v.shape != .unit or foreign) return error.UnitPatternShape,
        .tuple_struct => |x| {
            if (v.shape != .tuple or foreign) return error.TuplePatternShape;
            const children = c.b.list(x.elems);
            var rest: ?usize = null;
            for (children, 0..) |child, j| {
                if (c.b.pats[@backingInt(child)] != .rest) continue;
                if (rest != null) return error.MultiplePatternRests;
                rest = j;
            }
            const required = children.len - @intFromBool(rest != null);
            if (required > v.fields.len or (rest == null and required != v.fields.len)) return error.TuplePatternArity;
            if (adt.kind == .struct_) {
                for (v.fields) |f| {
                    if (!try visible(q, f, c.b.owner)) return report(c, p, .private_constructor, t, .err);
                }
            }
            var next: usize = 0;
            for (children, 0..) |child, j| {
                if (rest == j) {
                    c.pat_ty[@backingInt(child)] = .unit;
                    next += v.fields.len - required;
                    continue;
                }
                try visit(c, child, try part(c, v.fields[next], args, made), mode, depth);
                next += 1;
            }
        },
        .struct_ => |x| {
            if (foreign and !x.rest) return error.NonExhaustiveRecordPattern;
            if (adt.kind == .union_ and (x.rest or x.fields.len != 1)) return report(c, p, .other, t, .err);
            _ = try @import("mod.zig").indexFields(c, v.def, v.fields);
            var seen: IdMap(u32, void) = .empty;
            defer seen.deinit(c.a);
            for (c.b.list(x.fields), c.b.field_inits.len + x.fields.start..) |field, label| {
                const j = try @import("mod.zig").fieldIndex(c, v.def, v.fields, field.name) orelse
                    return error.UnknownPatternField;
                if ((try seen.getOrPut(c.a, j)).found_existing) return error.DuplicatePatternField;
                const f = v.fields[j];
                if (adt.kind != .enum_ and !try visible(q, f, c.b.owner)) return report(c, p, .private_member, t, .err);
                try visit(c, field.pat, try part(c, f, args, made), mode, depth);
                c.label_indices[label] = j;
            }
            if (adt.kind != .union_ and !x.rest and x.fields.len != v.fields.len) return error.MissingPatternFields;
        },
        else => unreachable,
    }
}

/// The type of a field. In a well-formed type its projections hold, and flow asks again for a field that it reads.
fn part(c: anytype, field: Def, args: T, made: bool) !T {
    const owed = c.table.owed.items.len;
    const goals = c.pending.items.len;
    defer if (made) forgive(c, owed, goals);
    return fieldType(c, field, args);
}

fn forgive(c: anytype, owed: usize, goals: usize) void {
    c.table.owed.shrinkRetainingCapacity(owed);
    for (c.pending.items[goals..]) |*g| g.owes = false;
}

fn sequence(c: anytype, p: h.Pat, t: T, mode: Mode, children: []const h.Pat, depth: u32) anyerror!void {
    var rest: ?h.Pat = null;
    var inner: ?h.Pat = null;
    for (children) |child| {
        const node = c.b.pats[@backingInt(child)];
        const sub = if (node == .bind) node.bind.sub.unwrap() orelse continue else child;
        if (c.b.pats[@backingInt(sub)] != .rest) continue;
        if (rest != null) return error.MultiplePatternRests;
        rest = child;
        inner = sub;
    }
    const required = children.len - @intFromBool(rest != null);
    var middle = t;
    const elem = switch (c.ts.get(t)) {
        .slice => |s| s.elem,
        .array => |arr| blk: {
            var length = try c.table.resolve(arr.len);
            if (c.ts.tag(length) == .ct_infer) {
                try calls.solve(c, false);
                length = try c.table.resolve(length);
            }
            // `let [a, b] = x.next_chunk()?`: the pattern says how many there are.
            if (c.ts.tag(length) == .ct_infer and rest == null) {
                const count = try c.ts.make(.{ .ct_int = .{
                    .ty = .usize,
                    .w0 = @intCast(required),
                    .w1 = 0,
                    .w2 = 0,
                    .w3 = 0,
                } });
                if (!try eq(&c.table, length, count)) return error.ArrayPatternLength;
                length = count;
            }
            const n = c.ts.get(try @import("opaque.zig").declared(c, length));
            if (n == .ct_param and rest == null) return report(c, p, .mismatched_types, t, .err);
            if (n == .ct_infer or n == .ct_param) return report(c, p, .array_pattern_open, t, .err);
            if (n != .ct_int) return error.SymbolicArrayPattern;
            var size = n.ct_int;
            if (size.w1 | size.w2 | size.w3 != 0) return error.LargeArrayPattern;
            if (rest == null and required != size.w0) return report(c, p, .array_pattern_length, t, .err);
            if (required > size.w0) return report(c, p, .array_pattern_minimum, t, .err);
            if (rest != null) {
                size.w0 -= @intCast(required);
                middle = try c.ts.make(.{ .array = .{ .len = try c.ts.make(.{ .ct_int = size }), .elem = arr.elem } });
            }
            break :blk arr.elem;
        },
        // `let [a, b] = x.try_into()?`: a pattern that must match every value can only be an array's.
        .infer => blk: {
            if (!c.irrefutable or rest != null) return error.UnknownSlicePattern;
            const count = try c.ts.make(.{ .ct_int = .{
                .ty = .usize,
                .w0 = @intCast(required),
                .w1 = 0,
                .w2 = 0,
                .w3 = 0,
            } });
            const each = try c.fresh(.general);
            try expect(c, p, t, try c.ts.make(.{ .array = .{ .len = count, .elem = each } }));
            break :blk each;
        },
        .alias => return error.UnresolvedSlicePattern,
        else => return report(c, p, .expected_sequence, t, .err),
    };
    for (children) |child| {
        if (rest == child) {
            c.pat_ty[@backingInt(inner.?)] = middle;
            if (child != inner.?) try visit(c, child, middle, mode, depth);
        } else try visit(c, child, elem, mode, depth);
    }
}
