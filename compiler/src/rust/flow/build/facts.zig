//! Resolve each concrete nominal type once, before emitting storage edges.
const std = @import("std");
const nesting = @import("../../nesting.zig");
const IdMap = @import("../../map.zig").Map;
const types = @import("../../types/mod.zig");
const ty = @import("../../types/ty.zig");
const typed = @import("../../body/typed.zig");
const hir = @import("../../body/hir.zig");
const ids = @import("../../ids.zig");
const g = @import("../graph.zig");
const linear = @import("../linear.zig");
const patterns = @import("../../body/passes/patterns.zig");
const math = std.math;
const mem = std.mem;
const Allocator = std.mem.Allocator;
const meta = std.meta;
pub const Behavior = enum { copy, move, drop };
pub const Variant = struct { def: ids.Def, tag: ?ty.Ty, elems: ty.List };
/// `bare`: every field of the type is a parameter itself or mentions none, so
/// the type is covariant.
pub const Constructor = struct {
    index: u32,
    count: usize,
    owner: ids.Def,
    overlay: bool,
    bare: bool,
    /// A variant's declared value: `after` more than the constant `value`, or than nothing.
    value: ?ids.Def,
    after: u32,
};
pub const Destructors = IdMap(ty.Ty, void);
/// The generic body proves loans except for teardowns introduced by substitution.
pub const Part = enum {
    whole,
    /// The same proof for one instance, whose `inline for` has a copy for each member. Only that says what the members
    /// are.
    unrolled,
    /// The graph of an instance whose generic body has its proof. What its types owe is still checked.
    instance,
    /// The graph with every condition of the contracts in it, to see which the body proves.
    clauses,

    // Substitution can introduce downstream types. Use the same visibility
    // for their ownership facts and the loans of their teardown calls.
    pub fn tableFor(part: Part, a: Allocator, ts: ty.Types, owner: ids.Def) types.infer.Table {
        var table = switch (part) {
            .whole, .clauses => types.infer.Table.init(a, ts, owner.owner()),
            .instance, .unrolled => types.infer.Table.codegen(a, ts),
        };
        table.erased = true;
        return table;
    }
};
pub const Facts = struct {
    pub const Linear = linear.Facts;
    pub const Ending = struct { err: ty.Ty, finish: ty.Ty, abandon: ty.Ty, result: ty.Ty, context: ?ty.Ty };
    contexts: Destructors = .empty,
    contracts: @import("../contracts.zig").Answer = .{},
    contract_panic: ?ids.Def = null,
    /// Where each condition on the result is in the graph, for who asks.
    clauses: ?*std.ArrayList(@import("../range/prove.zig").Clause) = null,
    /// What the program says when it stops, by condition.
    contract_messages: []const ids.Symbol = &.{},
    cache: ?*types.solve.Cache = null,
    endings: IdMap(ty.Ty, Ending) = .empty,
    end_parts: @import("../../types/ending.zig").Parts = .{},
    end_receiver: ids.Def = ids.Def.none,
    end_mode: enum { ordinary, finish, abandon } = .ordinary,
    destructors: Destructors = .empty,
    /// Subset of .drop whose only observable work is freeing storage.
    frees_only: Destructors = .empty,
    classify_frees: bool = false,
    deref: [2]?ids.Def = .{ null, null },
    projected: IdMap(ids.Def, ty.Mutability) = .empty,
    /// The body is this coroutine. It runs on the tuple of what the coroutine captured, so its parts
    /// end one by one there, while outside only the state says what a coroutine still holds.
    coroutine: ?struct { kind: @import("../../types/query.zig").Coroutine.Kind, ty: ty.Ty } = null,
    context: ?ty.Ty = null,
    /// What the source says about types, for the body and its closures. Null where nobody collected them.
    annotations: ?@import("adjust.zig").Annotations = null,
    /// See `check/loans.zig`.
    args: ty.List = .no_args,
    paid: ?*@import("../check/constrain.zig").Paid = null,
    /// Prove also what mentions no lifetime.
    thorough: bool = false,
    session: bool = false,
    needs: ?*@import("../check/constrain.zig").Needs = null,
    part: Part = .whole,
    mutable: []const bool = &.{},
    pin: ?ids.Def = null,
    formats: @import("format.zig").Plans = .{},
    linear: linear.Facts = .{},
    /// By expression: the constant for each field that `..` can fill.
    defaults: IdMap(usize, []const ?g.Operand) = .empty,
    /// By expression: the types of the fields that `..base` can fill.
    updates: IdMap(usize, []const ty.Ty) = .empty,
    constructors: IdMap(ids.Def, Constructor) = .empty,
    field_index: IdMap(struct { def: ids.Def, name: ids.Symbol }, u32) = .empty,
    /// The type of an enum's discriminant, for each enum matched or cast.
    tags: IdMap(ty.Ty, ty.Ty) = .empty,
    variants: IdMap(struct { t: ty.Ty, index: u32 }, Variant) = .empty,
    drop_fields: IdMap(ty.Ty, ty.List) = .empty,
    behavior: IdMap(ty.Ty, Behavior) = .empty,
    /// Copyable types whose proof ignored a lifetime: `impl Copy for S<'static>` copies only some
    /// values. The lifetime checker proves each copy, so what is used once has to move.
    guarded: IdMap(ty.Ty, void) = .empty,
    /// Types that nothing proves `Sized`. Their values have no temporary.
    unsized: IdMap(ty.Ty, void) = .empty,
    statics: IdMap(ids.Def, struct { mutability: ty.Mutability, thread: bool }) = .empty,
    constants: IdMap(ids.Def, void) = .empty,
    /// Expressions whose value is made once and lives forever.
    promoted: @import("promote.zig").Roots = .{},
    /// Borrowed expressions whose temporaries the value of a constant or static keeps.
    lasting: IdMap(hir.Expr, void) = .empty,
    /// The body's own generic arguments, which a `const` block inside it shares.
    generics: ty.List = .no_args,
    /// The bounds of the body that can say something of a type without parameters.
    closed_env: ty.List = .no_args,
    /// The `const` operands of inline assembly.
    assembly: IdMap(ids.Def, @FieldType(g.Asm.Operand, "const_")) = .empty,
    literals: IdMap(usize, @import("../literal.zig").Call) = .empty,
    floats: IdMap(ids.Symbol, []const u8) = .empty,
    /// What a pattern compares with, part by part, by its expression.
    values: IdMap(hir.Expr, ty.Term) = .empty,
    offset_of: ?ids.Def = null,
    /// The strings among those parts, by the reference to them.
    texts: IdMap(ty.Term, ids.Symbol) = .empty,
    /// Compares two strings.
    textual: ?@FieldType(typed.Resolution, "item") = null,
    closures: IdMap(ids.Def, usize) = .empty,
    unions: @import("../unions.zig").Facts = .{},
    missing_index: bool = false,
    missing_copy: bool = false,
    missing_drop: bool = false,

    /// From here on these are passed by value, and the copies share the tables: a write through one frees or
    /// breaks what the others read. A safe build stops at it. Who has more to learn starts from `apart`.
    fn settle(f: *Facts) void {
        inline for (@typeInfo(Facts).@"struct".field_names) |name| {
            const F = @TypeOf(@field(f, name));
            if (@typeInfo(F) == .@"struct" and @hasDecl(F, "lockPointers")) @field(f, name).lockPointers();
        }
    }

    /// Tables of its own, for the same solver answers.
    pub fn apart(f: *const Facts) Facts {
        return .{
            .cache = f.cache,
            .missing_index = f.missing_index,
            .missing_copy = f.missing_copy,
            .missing_drop = f.missing_drop,
        };
    }

    /// Parts that are initialized, moved and dropped one by one.
    pub fn parts(f: *const Facts, ts: ty.Types, t: ty.Ty) ?ty.List {
        return if (ts.tag(t) == .tuple) ts.get(t).tuple.elems else f.drop_fields.get(t);
    }

    pub fn unknown(f: *const Facts, ts: ty.Types, t: ty.Ty) anyerror {
        const flags = ts.flags(t);
        return switch (ts.tag(t)) {
            .adt => if (f.missing_index)
                error.GapDropImplIndex
            else if (f.missing_copy)
                error.GapCopyLangItem
            else if (f.missing_drop)
                error.GapDropLangItem
            else if (flags.has_unevaluated)
                error.GapUnevaluatedAdt
            else if (flags.has_alias)
                error.GapAdtProjection
            else if (flags.has_param)
                error.GapGenericCopyProof
            else
                error.GapNominalOwnership,
            .alias => switch (ts.get(t).alias.kind) {
                .opaque_ => error.GapOpaqueOwnership,
                .projection => error.GapProjectionOwnership,
                .inherent => error.GapInherentOwnership,
                .free => error.GapAliasOwnership,
            },
            .slice, .dynamic, .foreign => error.GapUnsizedOwnership,
            .pattern => error.GapPatternOwnership,
            .param => error.GapParameterOwnership,
            .closure, .coroutine_closure => error.GapCaptureOwnership,
            else => error.GapCopyAndDropQuery,
        };
    }

    /// A parameter, a projection that nothing resolves, an opaque type, or a type
    /// made of them: what the bounds do not prove copyable moves, and may owe a drop.
    fn abstract(f: *Facts, solver: anytype, v: ty.Ty) !?Behavior {
        const copy = solver.q.lang(.copy) orelse return null;
        const debts = solver.table.owed.items.len;
        return switch ((try solver.require(copy, v)).status) {
            .yes => {
                if (solver.table.owed.items.len != debts) try f.guarded.put(solver.table.a, v, {});
                return .copy;
            },
            .no => .drop,
            // Only the hidden type could still be copyable, and this body may not use that.
            .ambiguous => if (try namesOpaque(solver.table.a, solver.ts, v)) .drop else null,
            .overflow => null,
        };
    }

    /// What a nominal type that is not `Copy` owes when its arguments are still
    /// open. An impl of `Drop` covers every argument, so its presence decides.
    fn generic(f: *Facts, solver: anytype, v: ty.Ty, depth: usize) anyerror!Behavior {
        const ts = solver.ts;
        const info = try solver.q.adt(ts.get(v).adt.def);
        if (info.flags.manually_drop) return .move;
        if (info.flags.owned_box) return .drop;
        var impls = solver.q.implsOf(solver.table.home, solver.q.lang(.drop).?, .of(ts, v));
        if (impls.next() != null) {
            try f.destructors.put(solver.table.a, v, {});
            return .drop;
        }
        return switch (info.kind) {
            .struct_ => try f.divide(solver, v, try fields(solver, v, info), depth) orelse .drop,
            .enum_ => for (info.variants) |row| {
                for (row.fields) |field| {
                    if ((try f.classify(solver, try held(solver, field, ts.get(v).adt.args), depth + 1) orelse
                        .drop) == .drop)
                    {
                        break;
                    }
                } else continue;
                break .drop;
            } else .move,
            // The language drops no field of a union.
            .union_ => .move,
        };
    }

    const held = @import("../../types/ending.zig").held;

    /// The types of the fields of a struct.
    fn fields(solver: anytype, v: ty.Ty, info: anytype) !ty.List {
        const list = info.variants[0].fields;
        const elems = try solver.table.a.alloc(ty.Arg, list.len);
        for (list, elems) |field, *elem| elem.* = .of(.ty, try held(solver, field, solver.ts.get(v).adt.args));
        return solver.ts.list(elems);
    }

    /// Records the fields that end one by one, and returns the most that one owes.
    fn divide(f: *Facts, solver: anytype, v: ty.Ty, elems: ty.List, depth: usize) anyerror!?Behavior {
        var most: Behavior = .move;
        for (solver.ts.items(elems)) |elem| {
            const mode = try f.classify(solver, elem.term(), depth + 1) orelse return null;
            if (@backingInt(mode) > @backingInt(most)) most = mode;
        }
        if (most == .drop or (comptime @hasField(meta.Child(@TypeOf(solver.q)), "db")) and solver.q.db.obligations) {
            try f.drop_fields.put(solver.table.a, v, elems);
        }
        return most;
    }

    /// A nominal type without parameters owes the same in every body, so its row in `Cache.ends` says it once.
    fn nominal(f: *Facts, solver: anytype, v: ty.Ty, depth: usize) anyerror!?Behavior {
        const Ends = types.solve.Ends;
        const cache = solver.cache;
        const key = @as(u64, @backingInt(f.closed_env)) << 32 | @backingInt(v);
        const row = if (cache.ends.get(key)) |known| known: {
            cache.met(solver.q, .ends, Ends.at(key));
            break :known known;
        } else made: {
            const making: types.solve.Making = .start(solver.q, cache);
            defer making.end();
            const made = try ending(solver, v);
            const local = v.isLocal() or f.closed_env.isLocal() or if (made.fields) |list| list.isLocal() else false;
            if (!local) {
                cache.ends.put(key, made);
                cache.made(solver.q, .ends, Ends.at(key));
            }
            break :made made;
        };
        if (row.guarded) try f.guarded.put(solver.table.a, v, {});
        if (row.destructor) try f.destructors.put(solver.table.a, v, {});
        if (row.fields) |list| _ = try f.divide(solver, v, list, depth) orelse return null;
        return if (row.copy) .copy else if (row.drop) .drop else .move;
    }

    fn ending(solver: anytype, v: ty.Ty) anyerror!types.solve.Ends.Row {
        const ts = solver.ts;
        const args = try ts.list(&.{.of(.ty, v)});
        // What finding the type itself owes is not counted: the body's own check has that.
        const debts = solver.table.owed.items.len;
        if (try solver.selectImpl(solver.q.lang(.copy).?, args)) |inst| {
            // `impl<T: Copy> Copy for Pair<T, T>`: both have one lifetime.
            const all = (try solver.q.impl(inst.def)).trait.?.any_lifetimes or
                !@import("../../types/outlives.zig").mentions(ts, v);
            return .{ .copy = true, .guarded = !all or solver.table.owed.items.len != debts };
        }
        const drop = try types.select.needsDrop(solver, v);
        // A struct that owes a teardown for a field ends field by field too.
        const owes = comptime @hasField(meta.Child(@TypeOf(solver.q)), "db");
        if (!drop and !(owes and solver.q.db.obligations)) return .{ .copy = false };
        const info = try solver.q.adt(ts.get(v).adt.def);
        if (drop and !info.flags.owned_box and try solver.selectImpl(solver.q.lang(.drop).?, args) != null) {
            return .{ .copy = false, .drop = true, .destructor = true };
        }
        const divided = info.kind == .struct_ and !info.flags.owned_box and !info.flags.manually_drop;
        return .{ .copy = false, .drop = drop, .fields = if (divided) try fields(solver, v, info) else null };
    }

    fn number(f: *Facts, a: Allocator, q: anytype, def: ids.Def, name: ids.Symbol) !void {
        const i = @import("../../body/check/mod.zig").numbered(q.text(name), math.maxInt(u32)) orelse return;
        try f.field_index.put(a, .{ .def = def, .name = name }, i);
    }

    fn variant(f: *Facts, solver: anytype, value: ty.Ty, index: u32) anyerror!void {
        const a = solver.table.a;
        const ts = solver.ts;
        const q = solver.q;
        const k = ts.get(value);
        if (k != .adt) return error.GapVariantType;
        const slot = try f.variants.getOrPut(a, .{ .t = value, .index = index });
        if (slot.found_existing) return;
        const info = try q.adt(k.adt.def);
        if (index >= info.variants.len) return error.GapVariantPattern;
        const tag = try f.tags.getOrPut(a, value);
        if (!tag.found_existing) tag.value_ptr.* = .prim(info.repr.int orelse .isize);
        const row = info.variants[index];
        if (row.shape == .record) {
            for (row.fields, 0..) |field, i| {
                try f.field_index.put(a, .{ .def = row.def, .name = q.name(field) }, @intCast(i));
            }
        }
        const elems = try a.alloc(ty.Arg, row.fields.len);
        for (row.fields, elems) |field, *elem| {
            const ft = try held(solver, field, k.adt.args);
            _ = try f.classify(solver, ft, 0);
            elem.* = .of(.ty, ft);
        }
        slot.value_ptr.* = .{
            .def = row.def,
            .tag = if (info.kind == .enum_) tag.value_ptr.* else null,
            .elems = try ts.list(elems),
        };
    }

    /// The variants that the parts of a constant have.
    fn spelled(f: *Facts, solver: anytype, v: ty.Term, depth: usize) anyerror!void {
        if (depth >= nesting.limit) return error.GapPatternDepth;
        const ts = solver.ts;
        if (ts.tag(v) != .ct_tree) return;
        const x = ts.get(v).ct_tree;
        var items = ts.items(x.fields);
        if (patterns.textual(ts, x.ty)) {
            const bytes = ts.items(ts.get(items[0].term()).ct_tree.fields);
            const text = try solver.table.a.alloc(u8, bytes.len);
            for (bytes, text) |b, *c| c.* = @intCast(ts.get(b.term()).ct_int.w0);
            if (f.textual == null) f.textual = try @import("../../body/check/operator.zig").textual(ts, solver.q);
            return f.texts.put(solver.table.a, v, try solver.q.symbol(text));
        }
        if (ts.tag(x.ty) == .adt) {
            const enumeration = (try solver.q.adt(ts.get(x.ty).adt.def)).kind == .enum_;
            try f.variant(solver, x.ty, if (enumeration) ts.get(items[0].term()).ct_int.w0 else 0);
            if (enumeration) items = items[1..];
        }
        for (items) |part| try f.spelled(solver, part.term(), depth + 1);
    }

    fn tested(f: *Facts, solver: anytype, h: *const hir.Body, t: *const typed.Typed, i: usize) anyerror!void {
        const ts = solver.ts;
        const p = t.pat_ty[i];
        if (ts.tag(p) == .prim) return;
        const e = switch (h.pats[i]) {
            .value => |e| e,
            .path => patterns.compared(h, t, i) orelse return,
            else => return,
        };
        if (patterns.textual(ts, p)) {
            if (f.textual == null) f.textual = try @import("../../body/check/operator.zig").textual(ts, solver.q);
            return;
        }
        const node = h.exprs[@backingInt(e)];
        const v = if (node == .lit) blk: {
            if (node.lit != .byte_str or ts.tag(p) != .ref) return;
            const text = solver.q.text(node.lit.byte_str);
            const bytes = try solver.table.a.alloc(ty.Arg, text.len);
            for (text, bytes) |c, *arg| {
                arg.* = .of(
                    .const_,
                    try ts.make(.{ .ct_int = .{ .ty = .prim(.u8), .w0 = c, .w1 = 0, .w2 = 0, .w3 = 0 } }),
                );
            }
            const all = try ts.make(.{ .ct_tree = .{ .ty = ts.get(p).ref.ty, .fields = try ts.list(bytes) } });
            break :blk try ts.make(.{ .ct_tree = .{ .ty = p, .fields = try ts.list(&.{.of(.const_, all)}) } });
        } else try patterns.Constants.value(ts, h, t, solver.q, e) orelse return error.GapOpenConstantPattern;
        try f.values.put(solver.table.a, e, v);
        try f.spelled(solver, v, 0);
    }

    // A body can mention types whose storage it never owns. Leave incomplete
    // queries absent so only a use that needs their behavior reports a gap.
    /// A type that copies when this part of it does.
    fn within(f: *Facts, solver: anytype, whole: ty.Ty, t: ty.Ty, depth: usize) anyerror!?Behavior {
        const mode = try f.classify(solver, t, depth + 1);
        if (f.guarded.contains(t)) try f.guarded.put(solver.table.a, whole, {});
        return mode;
    }

    fn quiet(f: *Facts, solver: anytype, v: ty.Ty, depth: usize) anyerror!bool {
        const mode = try f.classify(solver, v, depth + 1) orelse return false;
        return mode != .drop or f.frees_only.contains(v);
    }

    /// Number of owned type arguments before the allocator. Zero for
    /// strings, which have neither type arguments nor an allocator argument.
    fn ownedArgs(q: anytype, def: ids.Def, global: ids.Def) ?usize {
        const name = q.text(q.name(def));
        if (def.crate == global.crate) {
            if (q.lang(.String) == def or mem.eql(u8, name, "CString")) return 0;
            if (q.lang(.owned_box) == def) return 1;
            for ([_][]const u8{ "Vec", "VecDeque", "BTreeSet", "BinaryHeap", "LinkedList" }) |item| {
                if (mem.eql(u8, name, item)) return 1;
            }
            if (mem.eql(u8, name, "BTreeMap")) return 2;
        }
        // Hash tables own their hash builder too.
        if (q.lang(.termination)) |std_item| {
            if (def.crate == std_item.crate) {
                if (mem.eql(u8, name, "HashMap")) return 3;
                if (mem.eql(u8, name, "HashSet")) return 2;
            }
        }
        return null;
    }

    /// A toolchain container owns its elements even where its fields are raw pointers.
    fn freesOnly(f: *Facts, solver: anytype, v: ty.Ty, depth: usize) anyerror!bool {
        const ts = solver.ts;
        if (ts.flags(v).has_param or ts.flags(v).has_alias) return false;
        const k = ts.get(v);
        if (k == .array) return f.quiet(solver, k.array.elem, depth);
        if (k == .slice) return f.quiet(solver, k.slice.elem, depth);
        if (k == .adt) {
            const q = solver.q;
            const def = k.adt.def;
            if (q.lang(.global_alloc_ty)) |global| {
                if (ownedArgs(q, def, global)) |n| {
                    const args = ts.items(k.adt.args);
                    if (n == 0) return args.len == 0;
                    if (args.len != n + 1 or args[n].sort != .ty) return false;
                    const allocator = ts.get(args[n].term());
                    if (allocator != .adt or allocator.adt.def != global) return false;
                    for (args[0..n]) |arg| {
                        if (arg.sort != .ty or !try f.quiet(solver, arg.term(), depth)) return false;
                    }
                    return true;
                }
            }
            if (f.destructors.contains(v)) return false;
            const info = try q.adt(def);
            if (info.kind == .enum_) {
                for (info.variants) |variant_info| {
                    for (variant_info.fields) |field| {
                        if (!try f.quiet(solver, try held(solver, field, k.adt.args), depth)) return false;
                    }
                }
                return true;
            }
        }
        const parts_list = f.parts(ts, v) orelse return false;
        for (ts.items(parts_list)) |field| {
            if (!try f.quiet(solver, field.term(), depth)) return false;
        }
        return true;
    }

    // Keep edition-specific destruction out of the shared Drop cache.
    fn endValue(f: *Facts, solver: anytype, v: ty.Ty, err: ty.Ty) !void {
        const q = solver.q;
        const ts = solver.ts;
        const finish = q.lang(.end_fn) orelse return error.MissingLangItem;
        const abandon = q.lang(.abandon) orelse return error.MissingLangItem;
        const args = try ts.list(&.{.of(.ty, v)});
        const sig = try types.fold.substErase(ts, (try q.signature(finish)).sig, args);
        const terms = ts.items(ts.field(sig, .sig, .tys));
        if (terms.len != 2 and terms.len != 3) return error.GapOperatorSignature;
        var result = terms[terms.len - 1].term();
        if ((try solver.normalize(&result)).status != .yes) return error.GapOperatorSignature;
        var context: ?ty.Ty = null;
        if (terms.len == 3) {
            var wanted = terms[1].term();
            if ((try solver.normalize(&wanted)).status != .yes) return error.GapOperatorSignature;
            const other = try types.fold.substErase(ts, (try q.signature(abandon)).sig, args);
            const inputs = ts.items(ts.field(other, .sig, .tys));
            if (inputs.len != 3 or inputs[2].term() != ty.Ty.unit) return error.GapOperatorSignature;
            var release = inputs[1].term();
            if ((try solver.normalize(&release)).status != .yes or release != wanted) return error.GapOperatorSignature;
            context = wanted;
            if (wanted != ty.Ty.unit) try f.contexts.put(solver.table.a, v, {});
        }
        try f.endings.put(solver.table.a, v, .{
            .context = context,
            .err = err,
            .finish = try ts.make(.{ .fn_def = .{ .def = finish, .args = args } }),
            .abandon = try ts.make(.{ .fn_def = .{ .def = abandon, .args = args } }),
            .result = result,
        });
        try f.destructors.put(solver.table.a, v, {});
    }

    pub fn classify(f: *Facts, solver: anytype, v: ty.Ty, depth: usize) anyerror!?Behavior {
        if (f.behavior.get(v)) |mode| return mode;
        if (depth >= 64) return null;
        const ts = solver.ts;
        if (comptime @hasField(meta.Child(@TypeOf(solver.q)), "db")) {
            if (f.end_mode != .ordinary and !f.missing_index) {
                const row = try f.end_parts.get(solver, v, depth);
                if (row.direct) {
                    try f.endValue(solver, v, row.errors[0]);
                    try f.behavior.put(solver.table.a, v, .drop);
                    return .drop;
                }
                if (row.errors.len != 0 and ts.tag(v) == .adt) {
                    const info = try solver.q.adt(ts.get(v).adt.def);
                    for (info.variants) |variant_info| {
                        for (variant_info.fields) |field| {
                            const ft = try held(solver, field, ts.get(v).adt.args);
                            _ = try f.classify(solver, ft, depth + 1) orelse return null;
                        }
                    }
                    if (info.kind == .struct_) try f.drop_fields.put(solver.table.a, v, try fields(solver, v, info));
                    try f.behavior.put(solver.table.a, v, .drop);
                    return .drop;
                }
            }
        }
        const mode: Behavior = switch (ts.get(v)) {
            .prim => |p| if (p == .str) blk: {
                try f.unsized.put(solver.table.a, v, {});
                break :blk .move;
            } else .copy,
            .arbitrary_int, .fn_def, .fn_ptr, .ptr => .copy,
            // The bound can come through a supertrait.
            .param => blk: {
                if (solver.q.lang(.sized)) |sized| {
                    if ((try solver.require(sized, v)).status != .yes) try f.unsized.put(solver.table.a, v, {});
                }
                break :blk if (solver.q.lang(.copy) == null) .drop else try f.abstract(solver, v) orelse return null;
            },
            .ref => |r| if (r.mutability == .mut) .move else .copy,
            // Only its vtable knows what it owns.
            .dynamic => blk: {
                try f.unsized.put(solver.table.a, v, {});
                break :blk .drop;
            },
            .slice => |slice| blk: {
                const elem = try f.classify(solver, slice.elem, depth + 1) orelse return null;
                try f.unsized.put(solver.table.a, v, {});
                break :blk if (elem == .drop) .drop else .move;
            },
            .pattern => |p| try f.within(solver, v, p.ty, depth) orelse return null,
            .tuple => |tuple| blk: {
                var result: Behavior = .copy;
                var complete = true;
                for (ts.items(tuple.elems)) |item| {
                    const field = try f.within(solver, v, item.term(), depth) orelse {
                        complete = false;
                        continue;
                    };
                    if (@backingInt(field) > @backingInt(result)) result = field;
                }
                if (!complete) return null;
                break :blk result;
            },
            // Captures by reference are references, so the types say all there is to know.
            inline .closure, .coroutine_closure => |closure| blk: {
                const captures = try types.fold.erase(
                    ts,
                    try types.fold.subst(ts, (try solver.closure(closure.def)).captures, closure.args),
                );
                var result: Behavior = .copy;
                for (ts.items(captures)) |capture| {
                    const field = try f.within(solver, v, capture.term(), depth) orelse return null;
                    if (@backingInt(field) > @backingInt(result)) result = field;
                }
                if (result == .drop) try f.drop_fields.put(solver.table.a, v, captures);
                break :blk result;
            },
            .coroutine => .drop,
            .array => |array| blk: {
                const elem = try f.within(solver, v, array.elem, depth) orelse return null;
                if (elem != .drop) break :blk elem;
                const len = ts.get(array.len);
                if (len == .ct_param) break :blk .drop;
                if (ts.flags(array.len).has_unevaluated or ts.flags(array.len).has_alias) {
                    var concrete = v;
                    if ((try solver.normalize(&concrete)).status == .yes and concrete != v) {
                        break :blk try f.classify(solver, concrete, depth + 1) orelse return null;
                    }
                }
                if (len != .ct_int) return null;
                const n = len.ct_int;
                break :blk if (n.w0 | n.w1 | n.w2 | n.w3 == 0) .move else .drop;
            },
            .alias => |alias| blk: {
                if (alias.kind == .inherent) return null;
                var concrete = v;
                if ((try solver.normalize(&concrete)).status != .yes) return null;
                if (concrete != v) break :blk try f.within(solver, v, concrete, depth) orelse return null;
                switch (alias.kind) {
                    .projection => if (!ts.flags(v).has_param and !try namesOpaque(solver.table.a, ts, v)) return null,
                    .opaque_ => {},
                    .inherent, .free => return null,
                }
                break :blk try f.abstract(solver, v) orelse return null;
            },
            .adt => blk: {
                if (f.missing_index) return null;
                const flags = ts.flags(v);
                if (flags.has_infer or flags.has_placeholder or flags.has_err) return null;
                if (flags.has_alias) {
                    var normalized = v;
                    if ((try solver.normalize(&normalized)).status != .yes) return null;
                    if (normalized != v) break :blk try f.within(solver, v, normalized, depth) orelse return null;
                }
                if (flags.has_unevaluated) return null;
                if (solver.q.lang(.copy) == null or solver.q.lang(.drop) == null) return null;
                if (flags.has_param or flags.has_alias) {
                    const mode = try f.abstract(solver, v) orelse return null;
                    break :blk if (mode == .drop) try f.generic(solver, v, depth) else mode;
                }
                break :blk try f.nominal(solver, v, depth) orelse return null;
            },
            else => return null,
        };
        try f.behavior.put(solver.table.a, v, mode);
        // A recursive owner seen again before this proof finishes stays scoped.
        if (comptime @hasField(meta.Child(@TypeOf(solver.q)), "db")) {
            if (f.classify_frees and mode == .drop and !f.endings.contains(v) and try f.freesOnly(solver, v, depth))
                try f.frees_only.put(solver.table.a, v, {});
        }
        return mode;
    }
};

fn namesOpaque(a: Allocator, ts: ty.Types, t: ty.Ty) !bool {
    var walk: struct {
        ts: ty.Types,
        a: Allocator,
        seen: IdMap(ty.Ty, void) = .empty,
        found: bool = false,

        pub fn visit(w: *@This(), v: ty.Ty) anyerror!ty.Ty {
            if (w.found or !w.ts.flags(v).has_alias or (try w.seen.getOrPut(w.a, v)).found_existing) return v;
            const k = w.ts.get(v);
            if (k == .alias and k.alias.kind == .opaque_) {
                w.found = true;
            } else {
                _ = try types.fold.mapChildren(w.ts, v, w);
            }
            return v;
        }
    } = .{ .ts = ts, .a = a };
    _ = try walk.visit(t);
    return walk.found;
}

// Only an explicit positive bound licenses a copy before monomorphization.
// Region erasure must not turn a lifetime-specific bound into a blanket one.
pub fn copyBounds(facts: *Facts, a: Allocator, ts: ty.Types, q: anytype, owner: ids.Def) !ty.List {
    var copies: std.ArrayList(ty.Term) = .empty;
    const bounds = try @import("../../types/given.zig").of(a, ts, q, owner, &copies);
    for (copies.items) |t| try facts.behavior.put(a, t, .copy);
    // `T: Iterator<Item = String>` may have more to say of `String` through the bounds of `Item`.
    for (ts.items(bounds)) |pred| {
        const flags = ts.flags(pred.term());
        if (!flags.has_param or flags.has_alias or ts.tag(pred.term()) == .is_projection) facts.closed_env = bounds;
    }
    return bounds;
}

pub fn collect(
    a: Allocator,
    ts: ty.Types,
    queries: anytype,
    cache: *types.solve.Cache,
    hir_body: *const hir.Body,
    typed_body: *const typed.Typed,
    output: ty.Ty,
    part: Part,
) !Facts {
    var facts: Facts = .{
        .part = part,
        .cache = cache,
        .args = typed_body.args,
        .missing_index = !queries.db.indexed,
        .missing_copy = queries.lang(.copy) == null,
        .missing_drop = queries.lang(.drop) == null,
        .offset_of = queries.lang(.offset_of),
    };
    if (comptime @TypeOf(queries) == *@import("../../items/mod.zig").CrateDatabase.Worker) {
        if (hir_body.hasContracts() and part != .clauses) {
            facts.contracts = (try @import("../contracts.zig").ask(queries, hir_body.owner)).*;
        }
    }
    if (hir_body.contracts.len != 0) {
        const messages = try a.alloc(ids.Symbol, hir_body.contracts.len);
        for (hir_body.contracts, messages, 0..) |clause, *message, index| {
            message.* = .empty;
            if (!clause.native or facts.contracts.proved(index)) continue;
            facts.contract_panic = queries.lang(.panic);
            message.* = try queries.symbol(try std.fmt.allocPrint(a, "contract failed in {s}: {s}", .{
                queries.text(queries.name(hir_body.owner)),
                queries.text(clause.text),
            }));
        }
        facts.contract_messages = messages;
    }
    if (queries.db.indexed) {
        if (queries.lang(.end)) |tr| {
            // A Rust crate seeing only the blanket End for Drop keeps the
            // ordinary cached path. An End-only owner needs abandon at every exit.
            if (hir_body.edition == .blaze2027) {
                facts.end_mode = .finish;
            } else {
                var impls = queries.implsOf(if (part == .whole) hir_body.owner.owner() else null, tr, .any);
                while (impls.next()) |d| {
                    if (ts.tag((try queries.impl(d)).self) != .adt) continue;
                    facts.end_mode = .abandon;
                    break;
                }
            }
            if (queries.parent(hir_body.owner)) |p| {
                if (queries.kind(p) == .impl) {
                    if ((try queries.impl(p)).trait) |implemented| {
                        if (implemented.def == tr) {
                            facts.end_receiver = hir_body.owner;
                        }
                    }
                }
            }
        }
    }
    facts.classify_frees = hir_body.edition == .blaze2027;
    if (!facts.classify_frees) {
        for (hir_body.foreign) |token| {
            if (token.edition == .blaze2027) {
                facts.classify_frees = true;
                break;
            }
        }
    }
    var table = part.tableFor(a, ts, hir_body.owner);
    var solver = types.solve.Solver(@TypeOf(queries)).init(queries, &table, cache, .no_args);
    const columns = [_][]const ty.Ty{ &.{output}, typed_body.local_ty, typed_body.expr_ty, typed_body.pat_ty };
    scan: for (columns) |col| {
        for (col) |v| {
            if (ts.flags(v).has_param) {
                solver.env = try copyBounds(&facts, a, ts, queries, hir_body.owner);
                break :scan;
            }
        }
    }
    // Reflection keys are zero-sized tokens. Their synthetic parameters
    // have no Sized or Copy entries in the owner's declared bounds.
    if (hir_body.unrolled != 0) {
        for (hir_body.exprs) |node| {
            if (node != .inline_for) continue;
            const key = typed_body.pat_ty[@backingInt(node.inline_for.pat)];
            if (ts.tag(key) == .param) try facts.behavior.put(a, key, .copy);
        }
    }
    // The solver has to ask the closure's own item: in an instance, a type can hold the same closure
    // with other arguments, as a `map` of a `map` does.
    for (typed_body.closures, 0..) |closure, index| try facts.closures.put(a, closure.def, index);
    for (columns) |col| {
        for (col) |v| {
            _ = try facts.classify(&solver, v, 0);
        }
    }
    for (typed_body.closures) |*closure| {
        for (closure.captures) |capture| _ = try facts.classify(&solver, capture.ty, 0);
        if (closure.coroutine != null) {
            _ = try facts.classify(&solver, try @import("future.zig").state(a, ts, closure.captures), 0);
        }
        for (closure.task) |task| {
            for (task.captures) |capture| _ = try facts.classify(&solver, capture.ty, 0);
            _ = try facts.classify(&solver, try @import("future.zig").state(a, ts, task.captures), 0);
        }
    }
    // A returned carrier can come straight from another call. Its success
    // payload may have no expression of its own in this body.
    if (facts.end_mode == .finish and facts.endings.count() != 0) {
        if (try @import("../try_exit.zig").collect(&solver, output)) |tr| {
            _ = try facts.classify(&solver, tr.success, 0);
        }
    }
    facts.annotations = .{};
    try facts.annotations.?.collect(a, hir_body, typed_body);
    if (typed_body.closures.len != 0) {
        const mutable = try a.alloc(bool, hir_body.locals.len);
        @memset(mutable, false);
        for (hir_body.pats) |p| {
            if (p == .bind) {
                mutable[@backingInt(p.bind.local)] = p.bind.mode.is_mut;
            }
        }
        facts.mutable = mutable;
    }
    for (hir_body.exprs, 0..) |node, i| {
        if (node == .format) {
            const plan = try facts.formats.collect(a, ts, queries, typed_body, i, node.format);
            _ = try facts.classify(&solver, plan.array, 0);
        }
    }
    for (typed_body.adjusts) |adj| {
        if (adj.kind != .deref) continue;
        const mut = adj.kind.deref orelse continue;
        const slot = &facts.deref[@backingInt(mut)];
        if (slot.* == null) slot.* = try @import("../../types/deref.zig").method(ts, queries, mut);
    }
    for (hir_body.exprs, typed_body.resolution) |node, res| {
        if (node != .call or res != .item or queries.kind(res.item.def) != .assoc_fn) continue;
        const args = ts.items(res.item.args);
        if (args.len != 2 or args[1].sort != .ty or ts.tag(args[1].term()) != .tuple) continue;
        _ = try facts.classify(&solver, args[1].term(), 0);
    }
    var indexed: IdMap(ids.Def, void) = .empty;
    for (hir_body.exprs, typed_body.expr_ty, typed_body.resolution, 0..) |node, value, res, i| {
        if (res != .item) continue;
        if (res.item.literal != .none) {
            const ft = try ts.make(.{ .fn_def = .{ .def = res.item.def, .args = res.item.args } });
            const call = try @import("../literal.zig").Call.init(ts, queries, ft);
            _ = try facts.classify(&solver, call.input, 0);
            _ = try facts.classify(&solver, call.output, 0);
            try facts.literals.put(a, i, call);
            continue;
        }
        if (node == .index or (node == .unary and node.unary.op == .deref)) {
            const slot = try facts.projected.getOrPut(a, res.item.def);
            if (slot.found_existing) continue;
            const sig = try queries.signature(res.item.def);
            const terms = ts.items(ts.get(sig.sig).sig.tys);
            if (terms.len < 2) return error.GapOperatorSignature;
            const out = ts.get(terms[terms.len - 1].term());
            if (out != .ref) return error.GapOperatorResult;
            slot.value_ptr.* = out.ref.mutability;
            continue;
        }
        if (node != .struct_ and node != .path) continue;
        const owner = if (node == .struct_) blk: {
            const record_type = ts.get(value);
            if (record_type != .adt) return error.GapRecordType;
            if (node.struct_.base == .value) {
                const fields = (try queries.adt(record_type.adt.def)).variants[0].fields;
                const row = try a.alloc(ty.Ty, fields.len);
                for (fields, row) |field, *ft| {
                    ft.* = try types.fold.erase(
                        ts,
                        try types.fold.subst(ts, try queries.typeOf(field), record_type.adt.args),
                    );
                    if (ts.flags(ft.*).has_alias) _ = try solver.normalize(ft);
                    _ = try facts.classify(&solver, ft.*, 0);
                }
                try facts.updates.put(a, i, row);
            }
            if (node.struct_.base == .rest) {
                const fields = (try queries.adt(record_type.adt.def)).variants[0].fields;
                const row = try a.alloc(?g.Operand, fields.len);
                for (fields, row) |field, *operand| {
                    operand.* = if (try @import("../../body/check/expected.zig").default(queries, field)) |d|
                        .{ .constant = .{
                            .ty = try types.fold.erase(
                                ts,
                                try types.fold.subst(ts, try queries.typeOf(field), record_type.adt.args),
                            ),
                            .value = .{ .item = .{ .def = d, .args = record_type.adt.args } },
                        } }
                    else
                        null;
                }
                try facts.defaults.put(a, i, row);
            }
            break :blk record_type.adt.def;
        } else blk: {
            if (queries.kind(res.item.def) != .constructor) continue;
            const parent = queries.parent(res.item.def) orelse return error.GapConstructorOwner;
            break :blk if (queries.kind(parent) == .variant)
                queries.parent(parent) orelse return error.GapConstructorOwner
            else
                parent;
        };
        // The fields of a tuple struct have no names of their own, so a literal's numbers are read here.
        if (node == .struct_) {
            for (hir_body.list(node.struct_.fields)) |f| try facts.number(a, queries, res.item.def, f.name);
        }
        if ((try indexed.getOrPut(a, owner)).found_existing) continue;
        const info = try queries.adt(owner);
        const bare = for (info.variants) |v| {
            const plain = for (v.fields) |field| {
                const f = try queries.typeOf(field);
                if (ts.flags(f).has_param and ts.tag(f) != .param) break false;
            } else true;
            if (!plain) break false;
        } else true;
        var start: ?ids.Def = null;
        var after: u32 = 0;
        for (info.variants, 0..) |v, n| {
            if (v.discriminant == .explicit) {
                start = v.discriminant.explicit;
                after = 0;
            }
            const entry: Constructor = .{
                .index = @intCast(n),
                .count = v.fields.len,
                .owner = owner,
                .overlay = info.kind == .union_,
                .bare = bare,
                .value = start,
                .after = after,
            };
            after += 1;
            try facts.constructors.put(a, v.def, entry);
            if (v.constructor) |ctor| try facts.constructors.put(a, ctor, entry);
            if (v.shape == .record) {
                for (v.fields, 0..) |field, j| {
                    try facts.field_index.put(a, .{ .def = v.def, .name = queries.name(field) }, @intCast(j));
                }
            }
        }
    }
    for (typed_body.pat_derefs) |chain| {
        for (try facts.unions.collect(a, queries, &solver, chain)) |arg| {
            _ = try facts.classify(&solver, arg.term(), 0);
        }
    }
    for (hir_body.exprs) |node| {
        if (node != .cast) continue;
        const from = typed_body.expr_ty[@backingInt(node.cast.value)];
        if (ts.tag(from) != .adt) continue;
        const info = try queries.adt(ts.get(from).adt.def);
        if (info.kind == .enum_) try facts.tags.put(a, from, .prim(info.repr.int orelse .isize));
    }
    for (typed_body.pat_resolution, typed_body.pat_ty, 0..) |res, value, i| {
        if (res == .variant) {
            try facts.variant(&solver, value, res.variant);
            const pat = hir_body.pats[i];
            if (pat == .struct_) {
                for (hir_body.list(pat.struct_.fields)) |f| {
                    try facts.number(
                        a,
                        queries,
                        facts.variants.get(.{ .t = value, .index = res.variant }).?.def,
                        f.name,
                    );
                }
            }
        } else try facts.tested(&solver, hir_body, typed_body, i);
    }
    for (typed_body.adjusts) |adj| _ = try facts.classify(&solver, adj.target, 0);
    for (hir_body.exprs) |node| {
        if (node == .const_block or node == .asm_) {
            facts.generics = try types.fold.erase(ts, try queries.identity(hir_body.owner));
            break;
        }
    }
    for (hir_body.exprs) |node| {
        if (node == .asm_) {
            for (node.asm_.operands) |operand| {
                if (operand != .const_) continue;
                const d = operand.const_;
                try facts.assembly.put(a, d, switch (queries.kind(d)) {
                    .param_const => .{ .term = try queries.param(d) },
                    .anon_const => .{ .item = .{ .def = d, .args = facts.generics } },
                    .const_ => .{ .item = .{ .def = d, .args = .no_args } },
                    else => return error.InvalidConstant,
                });
            }
        }
    }
    for (hir_body.exprs) |node| {
        if (node == .lit and node.lit == .float) {
            const sym = node.lit.float.text;
            const entry = try facts.floats.getOrPut(a, sym);
            if (!entry.found_existing) entry.value_ptr.* = queries.text(sym);
        }
    }
    for (typed_body.resolution) |r| {
        if (r == .item) switch (queries.kind(r.item.def)) {
            .static => {
                const node = queries.node(r.item.def);
                if (node != .item_static) return error.GapStaticOrigin;
                const thread = @import("../../items/data.zig").hasAttribute(queries, r.item.def, .thread_local);
                try facts.statics.put(a, r.item.def, .{
                    .mutability = if (node.item_static.flags.is_mut) .mut else .not,
                    .thread = thread,
                });
            },
            .anon_const, .const_, .assoc_const => try facts.constants.put(a, r.item.def, {}),
            else => {},
        };
    }
    switch (queries.kind(hir_body.owner)) {
        .static, .const_, .assoc_const, .anon_const => try keep(&facts, a, hir_body, typed_body, hir_body.value, 0),
        else => {},
    }
    try @import("promote.zig").collect(&facts, &solver, hir_body, typed_body);
    facts.linear = try .collect(&solver, &facts, typed_body.resolution, hir_body.owner, output, typed_body.local_ty);
    facts.settle();
    return facts;
}

/// Finds the borrows that a `let` would extend to its own scope. A constant's value has no scope.
fn keep(
    facts: *Facts,
    a: Allocator,
    h: *const hir.Body,
    t: *const typed.Typed,
    e: hir.Expr,
    depth: usize,
) anyerror!void {
    if (depth >= nesting.limit) return error.GapExpressionDepth;
    const list = switch (h.exprs[@backingInt(e)]) {
        .borrow => |b| {
            var base = b.value;
            for (0..nesting.limit) |_| {
                try facts.lasting.put(a, base, {});
                base = switch (h.exprs[@backingInt(base)]) {
                    .field => |f| f.value,
                    .index => |x| x.value,
                    .unary => |u| if (u.op == .deref) u.value else break,
                    else => break,
                };
            } else return error.GapExpressionDepth;
            return keep(facts, a, h, t, b.value, depth + 1);
        },
        .cast => |c| return keep(facts, a, h, t, c.value, depth + 1),
        .block => |b| return if (b.tail.unwrap()) |tail| keep(facts, a, h, t, tail, depth + 1),
        .if_ => |x| {
            try keep(facts, a, h, t, x.then, depth + 1);
            return if (x.else_.unwrap()) |other| keep(facts, a, h, t, other, depth + 1);
        },
        .match => |m| {
            for (h.list(m.arms)) |arm| try keep(facts, a, h, t, arm.body, depth + 1);
            return;
        },
        .array, .tuple => |r| h.list(r),
        .call => |c| if (t.resolution[@backingInt(c.callee)] == .item and
            facts.constructors.contains(t.resolution[@backingInt(c.callee)].item.def)) h.list(c.args) else return,
        .struct_ => |x| {
            for (h.list(x.fields)) |f| try keep(facts, a, h, t, f.value, depth + 1);
            return;
        },
        else => return,
    };
    for (list) |x| try keep(facts, a, h, t, x, depth + 1);
}

pub fn arguments(s: anytype, exprs: []const hir.Expr) anyerror!g.Range {
    return evaluate(s, exprs, null, &.{});
}

pub fn operands(s: anytype, r: hir.Range(hir.Expr), receiver: ?hir.Expr) anyerror!g.Range {
    return evaluate(s, s.h.list(r), receiver, writtenOrder(s, r));
}

fn writtenOrder(s: anytype, r: hir.Range(hir.Expr)) []const u32 {
    if (r.labels == .empty) return &.{};
    return s.h.extra[r.start + r.len ..][0..r.len];
}

/// The operands of `call`, then the ones it takes from its scope.
pub fn taking(s: anytype, call: hir.Expr, r: hir.Range(hir.Expr), receiver: ?hir.Expr) anyerror!g.Range {
    const rows = @import("../../body/check/given.zig").of(s.t.given, call);
    if (rows.len == 0) return operands(s, r, receiver);
    const all = try s.a.alloc(hir.Expr, r.len + rows.len);
    @memcpy(all[0..r.len], s.h.list(r));
    for (all[r.len..], rows) |*value, row| value.* = row.value;
    return evaluate(s, all, receiver, writtenOrder(s, r));
}

/// A closure takes its arguments as they are written. A method of the
/// `Fn` family takes them in one tuple.
pub fn indirect(
    s: anytype,
    callee: hir.Expr,
    args: hir.Range(hir.Expr),
    res: typed.Resolution,
    o: hir.Origin,
) anyerror!struct { g.Operand, g.Range } {
    if (res != .item) return error.GapIndirectCall;
    const item = res.item;
    const ft = try s.ts.make(.{ .fn_def = .{ .def = item.def, .args = item.args } });
    const method: g.Operand = .{ .constant = .{ .ty = ft, .value = .zero_sized } };
    // The callee's type cannot tell: an instance knows which closure a parameter stands for.
    const receiver = s.ts.get(s.result(callee));
    const value = if (receiver == .ref) s.ts.get(receiver.ref.ty) else receiver;
    switch (value) {
        inline .closure, .coroutine_closure => |v| if (v.def == item.def)
            return .{ method, try operands(s, args, callee) },
        else => {},
    }
    const at = math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    _ = try s.operands.addManyAsSlice(s.a, 2);
    const self = try s.queued(callee);
    const input = s.ts.items(item.args)[1].term();
    const packed_args: g.Operand = if (input == ty.Ty.unit)
        .{ .constant = .{ .ty = .unit, .value = .zero_sized } }
    else blk: {
        const fields = try operands(s, args, null);
        const tuple = try s.temp(input, o);
        try s.assign(tuple, .{ .aggregate = .{ .kind = .tuple, .fields = fields } }, o);
        try s.taken(tuple.local);
        break :blk try s.read(input, tuple);
    };
    s.operands.items[at..][0..2].* = .{ self, packed_args };
    return .{ method, .{ .start = at, .len = 2 } };
}

fn evaluate(s: anytype, exprs: []const hir.Expr, receiver: ?hir.Expr, order: []const u32) anyerror!g.Range {
    const at = math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    const count = try math.add(u32, @intCast(exprs.len), @intFromBool(receiver != null));
    _ = try s.operands.addManyAsSlice(s.a, count);
    if (receiver) |e| {
        const v = try s.queued(e);
        s.operands.items[at] = v;
    }
    const start = at + @as(usize, @intFromBool(receiver != null));
    for (0..exprs.len) |written| {
        const index = if (written < order.len) order[written] else written;
        const v = try s.queued(exprs[index]);
        s.operands.items[start + index] = v;
    }
    return .{ .start = at, .len = count };
}

pub fn construct(s: anytype, i: usize, dest: g.Place) anyerror!bool {
    const node = s.h.exprs[i];
    const index = if (node == .call) @backingInt(node.call.callee) else i;
    const res = s.t.resolution[index];
    if (res != .item) return false;
    const item = res.item.def;
    const ctor = s.facts.constructors.get(item) orelse return false;
    // A value that `Deref` makes callable.
    if (node == .call and s.ts.tag(s.t.expr_ty[index]) != .fn_def) return false;
    const t = s.ts.get(s.t.expr_ty[i]);
    if (t != .adt) return false;
    if (t.adt.def != ctor.owner) return error.GapConstructorOwner;
    var active: ?u32 = null;
    const fields: g.Range = switch (node) {
        .path => .{},
        .call => blk: {
            if (s.h.exprs[index] != .path or s.t.adjust_at[index] != s.t.adjust_at[index + 1]) {
                return error.GapAdjustedConstructor;
            }
            break :blk try operands(s, node.call.args, null);
        },
        .struct_ => |x| blk: {
            if (ctor.overlay) {
                const list = s.h.list(x.fields);
                if (list.len != 1 or x.base != .none) return error.InvalidUnion;
                active = s.facts.field_index.get(.{ .def = item, .name = list[0].name }) orelse
                    return error.GapRecordField;
                const value = try s.operand(list[0].value);
                try s.operands.append(s.a, value);
                break :blk .{ .start = @intCast(s.operands.items.len - 1), .len = 1 };
            }
            const at = math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
            const count: u32 = if (x.base != .none) @intCast(ctor.count) else x.fields.len;
            _ = try math.add(u32, at, count);
            const slots = try s.operands.addManyAsSlice(s.a, count);
            if (x.base == .rest) {
                for (s.facts.defaults.get(i) orelse return error.MissingDefaultFields, slots) |op, *slot| {
                    if (op) |v| slot.* = v;
                }
            }
            // Evaluate in source order, but lay out operands in declaration order.
            for (s.h.list(x.fields)) |field| {
                const j = s.facts.field_index.get(.{ .def = item, .name = field.name }) orelse
                    return error.GapRecordField;
                if (j >= count) return error.InvalidRecordField;
                const value = try s.queued(field.value);
                s.operands.items[at + j] = value;
            }
            if (x.base == .value) {
                const row = s.facts.updates.get(i) orelse return error.GapRecordUpdate;
                const written = try s.a.alloc(bool, row.len);
                @memset(written, false);
                for (s.h.list(x.fields)) |field| {
                    written[s.facts.field_index.get(.{ .def = item, .name = field.name }).?] = true;
                }
                const base = try @import("adjust.zig").borrowed(s, x.base.value);
                for (row, written, 0..) |ft, done, j| {
                    if (!done) {
                        const value = try s.read(
                            ft,
                            try s.project(base, .{ .field = .{ .index = @intCast(j), .ty = ft } }),
                        );
                        s.operands.items[at + j] = value;
                    }
                }
            }
            break :blk .{ .start = at, .len = count };
        },
        else => return false,
    };
    if (active == null and fields.len != ctor.count) return error.GapConstructorArity;
    const kind: g.Aggregate = .{ .adt = .{
        .def = ctor.owner,
        .args = t.adt.args,
        .variant = ctor.index,
        .active_field = active,
        .written = s.annotations.of(index),
    } };
    try s.assign(dest, .{ .aggregate = .{ .kind = kind, .fields = fields } }, s.h.expr_origins[i]);
    try s.gave(s.operands.items[fields.start..][0..fields.len]);
    return true;
}

pub fn projectedPlace(s: anytype, i: usize, exprs: []const hir.Expr) anyerror!g.Place {
    const item = s.t.resolution[i].item;
    const mut = s.facts.projected.get(item.def) orelse return error.GapOperatorSignature;
    const reference = try s.ts.make(.{ .ref = .{ .region = .re_erased, .mutability = mut, .ty = s.t.expr_ty[i] } });
    const result = try s.temp(reference, s.h.expr_origins[i]);
    const waiting = s.waiting;
    try s.dispatch(i, result, try arguments(s, exprs));
    try s.release(waiting, s.h.expr_origins[i]);
    return s.project(result, .deref);
}
