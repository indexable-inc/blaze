//! Most compiler intrinsics already have a graph form. Rewriting the call once
//! here gives native code and the constant evaluator the same meaning, with no
//! instance to demand. The rest are operations of the back end.
//! `#[rustc_intrinsic]` decides; the name only selects among such items.
const std = @import("std");
const rust = @import("../mod.zig");
const g = rust.graph;
const T = rust.ty.Term;
const Def = rust.ids.Def;
const bits = @import("bits.zig");
const machine_ops = @import("../code/intrinsics.zig");
const atomic = machine_ops.atomic;
const vectors = @import("vectors.zig");

pub const Rule = union(enum) {
    bits: bits.Op,
    vector: vectors.Op,
    binary: g.BinaryOp,
    unchecked: g.BinaryOp,
    checked: g.BinaryOp,
    /// A compile-time number about the type argument.
    fact: enum { size, alignment, drops, variant, variant_value },
    /// The same about the value a pointer names.
    value_fact: enum { size, alignment },
    check: @FieldType(g.Rvalue, "runtime_check"),
    read,
    write,
    transmute,
    use,
    skip,
    inhabited,
    discriminant,
    metadata,
    raw_ptr,
    element,
    copy,
    /// Its library body swaps in chunks, for targets without a typed swap.
    swap,
    assume,
    unreachable_,
    abort,
    caller_location,
    distance,
    /// An enum of one signed byte: -1, 0 or 1.
    three_way,
    volatile_load,
    volatile_store,
    unaligned_volatile_load,
    unaligned_volatile_store,
    /// Fills or copies a counted range.
    transfer: machine_ops.transfer.Spec,
    /// The type argument decides whether `min` and `max` are signed.
    atomic: atomic.Kind,
    /// Calls one of two functions with the first argument spread out.
    select_eval,
    /// A C library function with this name takes the same arguments.
    symbol: []const u8,
};

const rules = std.StaticStringMap(Rule).initComptime(.{
    .{ "rotate_left", Rule{ .bits = .rotate_left } },
    .{ "rotate_right", Rule{ .bits = .rotate_right } },
    .{ "ctpop", Rule{ .bits = .count_ones } },
    .{ "ctlz", Rule{ .bits = .leading_zeros } },
    .{ "ctlz_nonzero", Rule{ .bits = .leading_zeros } },
    .{ "cttz", Rule{ .bits = .trailing_zeros } },
    .{ "cttz_nonzero", Rule{ .bits = .trailing_zeros } },
    .{ "bswap", Rule{ .bits = .swap_bytes } },
    .{ "bitreverse", Rule{ .bits = .reverse_bits } },
    .{ "saturating_add", Rule{ .bits = .saturating_add } },
    .{ "saturating_sub", Rule{ .bits = .saturating_sub } },
    .{ "wrapping_add", Rule{ .binary = .add } },
    .{ "wrapping_sub", Rule{ .binary = .sub } },
    .{ "wrapping_mul", Rule{ .binary = .mul } },
    .{ "unchecked_add", Rule{ .unchecked = .add } },
    .{ "unchecked_sub", Rule{ .unchecked = .sub } },
    .{ "unchecked_mul", Rule{ .unchecked = .mul } },
    .{ "unchecked_shl", Rule{ .unchecked = .shl } },
    .{ "unchecked_shr", Rule{ .unchecked = .shr } },
    .{ "unchecked_div", Rule{ .binary = .div } },
    .{ "unchecked_rem", Rule{ .binary = .rem } },
    .{ "exact_div", Rule{ .binary = .div } },
    .{ "add_with_overflow", Rule{ .checked = .add } },
    .{ "sub_with_overflow", Rule{ .checked = .sub } },
    .{ "mul_with_overflow", Rule{ .checked = .mul } },
    .{ "offset", Rule{ .binary = .offset } },
    .{ "size_of", Rule{ .fact = .size } },
    .{ "align_of", Rule{ .fact = .alignment } },
    .{ "size_of_val", Rule{ .value_fact = .size } },
    .{ "align_of_val", Rule{ .value_fact = .alignment } },
    .{ "needs_drop", Rule{ .fact = .drops } },
    .{ "blaze_variant_index", Rule{ .fact = .variant } },
    .{ "blaze_variant_discriminant", Rule{ .fact = .variant_value } },
    .{ "ub_checks", Rule{ .check = .ub } },
    .{ "contract_checks", Rule{ .check = .contracts } },
    .{ "overflow_checks", Rule{ .check = .overflow } },
    .{ "read_via_copy", .read },
    .{ "write_via_move", .write },
    .{ "transmute", .transmute },
    .{ "transmute_unchecked", .transmute },
    .{ "black_box", .use },
    .{ "forget", .skip },
    .{ "cold_path", .skip },
    .{ "assert_inhabited", .inhabited },
    .{ "discriminant_value", .discriminant },
    .{ "ptr_metadata", .metadata },
    .{ "aggregate_raw_ptr", .raw_ptr },
    .{ "slice_get_unchecked", .element },
    .{ "copy_nonoverlapping", .copy },
    .{ "typed_swap_nonoverlapping", .swap },
    .{ "assume", .assume },
    .{ "unreachable", .unreachable_ },
    .{ "abort_immediate", .abort },
    .{ "const_eval_select", .select_eval },
    .{ "caller_location", .caller_location },
    .{ "ptr_offset_from", .distance },
    .{ "ptr_offset_from_unsigned", .distance },
    .{ "volatile_load", .volatile_load },
    .{ "volatile_store", .volatile_store },
    .{ "unaligned_volatile_load", .unaligned_volatile_load },
    .{ "unaligned_volatile_store", .unaligned_volatile_store },
    .{ "copy", Rule{ .transfer = .{ .kind = .move, .source_first = true } } },
    .{ "write_bytes", Rule{ .transfer = .{ .kind = .fill } } },
    .{ "volatile_set_memory", Rule{ .transfer = .{ .kind = .fill, .@"volatile" = true } } },
    .{ "volatile_copy_memory", Rule{ .transfer = .{ .kind = .move, .@"volatile" = true } } },
    .{ "volatile_copy_nonoverlapping_memory", Rule{ .transfer = .{ .kind = .copy, .@"volatile" = true } } },
    .{ "atomic_load", Rule{ .atomic = .load } },
    .{ "atomic_store", Rule{ .atomic = .store } },
    .{ "atomic_xchg", Rule{ .atomic = .exchange } },
    .{ "atomic_xadd", Rule{ .atomic = .add } },
    .{ "atomic_xsub", Rule{ .atomic = .sub } },
    .{ "atomic_and", Rule{ .atomic = .bit_and } },
    .{ "atomic_nand", Rule{ .atomic = .nand } },
    .{ "atomic_or", Rule{ .atomic = .bit_or } },
    .{ "atomic_xor", Rule{ .atomic = .bit_xor } },
    .{ "atomic_max", Rule{ .atomic = .max } },
    .{ "atomic_umax", Rule{ .atomic = .max } },
    .{ "atomic_min", Rule{ .atomic = .min } },
    .{ "atomic_umin", Rule{ .atomic = .min } },
    .{ "atomic_cxchg", Rule{ .atomic = .compare_exchange } },
    .{ "atomic_cxchgweak", Rule{ .atomic = .compare_exchange } },
    .{ "atomic_fence", Rule{ .atomic = .fence } },
    .{ "atomic_singlethreadfence", Rule{ .atomic = .compiler_fence } },
    .{ "three_way_compare", .three_way },
    .{ "compare_bytes", Rule{ .symbol = "memcmp" } },
    .{ "arith_offset", Rule{ .binary = .offset } },
    .{ "simd_add", Rule{ .vector = .{ .binary = .add } } },
    .{ "simd_sub", Rule{ .vector = .{ .binary = .sub } } },
    .{ "simd_mul", Rule{ .vector = .{ .binary = .mul } } },
    .{ "simd_div", Rule{ .vector = .{ .binary = .div } } },
    .{ "simd_rem", Rule{ .vector = .{ .binary = .rem } } },
    .{ "simd_shl", Rule{ .vector = .{ .binary = .shl } } },
    .{ "simd_shr", Rule{ .vector = .{ .binary = .shr } } },
    .{ "simd_and", Rule{ .vector = .{ .binary = .bit_and } } },
    .{ "simd_or", Rule{ .vector = .{ .binary = .bit_or } } },
    .{ "simd_xor", Rule{ .vector = .{ .binary = .bit_xor } } },
    .{ "simd_eq", Rule{ .vector = .{ .compare = .eq } } },
    .{ "simd_ne", Rule{ .vector = .{ .compare = .ne } } },
    .{ "simd_lt", Rule{ .vector = .{ .compare = .lt } } },
    .{ "simd_le", Rule{ .vector = .{ .compare = .le } } },
    .{ "simd_gt", Rule{ .vector = .{ .compare = .gt } } },
    .{ "simd_ge", Rule{ .vector = .{ .compare = .ge } } },
    .{ "simd_bswap", Rule{ .vector = .{ .bits = .swap_bytes } } },
    .{ "simd_bitreverse", Rule{ .vector = .{ .bits = .reverse_bits } } },
    .{ "simd_ctlz", Rule{ .vector = .{ .bits = .leading_zeros } } },
    .{ "simd_cttz", Rule{ .vector = .{ .bits = .trailing_zeros } } },
    .{ "simd_ctpop", Rule{ .vector = .{ .bits = .count_ones } } },
    .{ "simd_saturating_add", Rule{ .vector = .{ .bits = .saturating_add } } },
    .{ "simd_saturating_sub", Rule{ .vector = .{ .bits = .saturating_sub } } },
    .{ "simd_neg", Rule{ .vector = .neg } },
    .{ "simd_fabs", Rule{ .vector = .abs } },
    .{ "simd_cast", Rule{ .vector = .cast } },
    .{ "simd_as", Rule{ .vector = .cast } },
    .{ "simd_shuffle", Rule{ .vector = .shuffle } },
    .{ "simd_splat", Rule{ .vector = .splat } },
    .{ "simd_extract", Rule{ .vector = .extract } },
    .{ "simd_extract_dyn", Rule{ .vector = .extract } },
    .{ "simd_insert", Rule{ .vector = .insert } },
    .{ "simd_insert_dyn", Rule{ .vector = .insert } },
    .{ "simd_select", Rule{ .vector = .select } },
    .{ "simd_bitmask", Rule{ .vector = .bitmask } },
    .{ "simd_reduce_add_ordered", Rule{ .vector = .{ .fold = .add_ordered } } },
    .{ "simd_reduce_mul_ordered", Rule{ .vector = .{ .fold = .mul_ordered } } },
    .{ "simd_reduce_add_unordered", Rule{ .vector = .{ .fold = .add } } },
    .{ "simd_reduce_mul_unordered", Rule{ .vector = .{ .fold = .mul } } },
    .{ "simd_reduce_and", Rule{ .vector = .{ .fold = .bit_and } } },
    .{ "simd_reduce_or", Rule{ .vector = .{ .fold = .bit_or } } },
    .{ "simd_reduce_xor", Rule{ .vector = .{ .fold = .bit_xor } } },
    .{ "simd_reduce_min", Rule{ .vector = .{ .fold = .min } } },
    .{ "simd_reduce_max", Rule{ .vector = .{ .fold = .max } } },
    .{ "simd_reduce_all", Rule{ .vector = .{ .fold = .all } } },
    .{ "simd_reduce_any", Rule{ .vector = .{ .fold = .any } } },
});

/// Null means an ordinary function, including an intrinsic whose library body is its definition.
pub fn find(q: anytype, d: Def) !?Rule {
    if (q.kind(d) != .fn_ or !@import("../items/data.zig").hasAttribute(q, d, "rustc_intrinsic")) return null;
    if (rules.get(q.text(q.name(d)))) |rule| return rule;
    if (q.node(d) == .item_fn and q.node(d).item_fn.body != .none) return null;
    return error.GapIntrinsic;
}

/// The back end's own operation for this item, if a rewrite does not cover it.
pub fn machine(queue: anytype, rule: Rule, key: T) !?machine_ops.Binding {
    const ts = queue.ts;
    const op: machine_ops.Op = switch (rule) {
        .atomic => |kind| {
            try available(queue, kind, key);
            return .{ .atomic = try ordered(ts, kind, key) };
        },
        .vector => |v| return if (try vectors.native(queue, v, key)) |op| .{ .vector = op } else null,
        .caller_location => .caller_location,
        .distance => .pointer_distance,
        .volatile_load => .volatile_load,
        .volatile_store => .volatile_store,
        .unaligned_volatile_load => .unaligned_volatile_load,
        .unaligned_volatile_store => .unaligned_volatile_store,
        .transfer => |spec| return .{ .transfer = spec },
        .bits => |b| if (!try bits.wideRotation(ts, b, ts.items(ts.get(key).fn_def.args)[0].term())) return null else if (b == .rotate_left) .rotate_left else .rotate_right,
        else => return null,
    };
    return .{ .simple = op };
}

/// An x86-64 processor without `cmpxchg16b` has no instruction for sixteen bytes.
fn available(queue: anytype, kind: atomic.Kind, key: T) !void {
    const callee = queue.ts.get(key).fn_def;
    if (kind == .fence or kind == .compiler_fence or !rust.code.wide(queue.ts.items(callee.args)[0].term())) return;
    for (queue.q.db.crates[callee.def.crate].options.cfg.values) |v| {
        if (std.mem.eql(u8, v.key, "target_has_atomic") and std.mem.eql(u8, v.value, "128")) return;
    }
    return error.GapAtomicWidth;
}

/// The orders stand among the generic arguments as `AtomicOrdering` values: success, then failure.
fn ordered(ts: rust.ty.Types, kind: atomic.Kind, key: T) !atomic.Spec {
    // The declaration order of the library's `AtomicOrdering`, which the language fixes.
    const orders = [_]atomic.Order{ .relaxed, .release, .acquire, .acq_rel, .seq_cst };
    var found: [2]atomic.Order = undefined;
    var n: usize = 0;
    for (ts.items(ts.get(key).fn_def.args)) |arg| {
        if (ts.tag(arg.term()) != .ct_tree) continue;
        const variant = ts.items(ts.get(arg.term()).ct_tree.fields);
        if (variant.len != 1 or ts.tag(variant[0].term()) != .ct_int) return error.InvalidAtomicOrder;
        const i = ts.get(variant[0].term()).ct_int.w0;
        if (n == found.len or i >= orders.len) return error.InvalidAtomicOrder;
        found[n] = orders[i];
        n += 1;
    }
    if (n != @as(usize, if (kind == .compare_exchange) 2 else 1)) return error.InvalidAtomicOrder;
    return .{ .kind = kind, .order = found[0], .failure = if (n == 2) found[1] else null };
}

fn constant(ts: rust.ty.Types, t: T, n: u128) !T {
    return ts.make(.{ .ct_int = .{ .ty = t, .w0 = @truncate(n), .w1 = @truncate(n >> 32), .w2 = @truncate(n >> 64), .w3 = @truncate(n >> 96) } });
}

fn number(ts: rust.ty.Types, t: T, n: u64) !g.Rvalue {
    const term = try constant(ts, t, n);
    return .{ .use = .{ .constant = .{ .ty = t, .value = .{ .term = term } } } };
}

const Call = @FieldType(g.Terminator, "call");

/// Edits one lowered instance. Its columns are copied on the first intrinsic,
/// and every edited block moves its statements to the end of the new column.
pub const Rewrite = struct {
    a: std.mem.Allocator,
    ts: rust.ty.Types,
    b: *g.Body,
    blocks: []g.BlockInfo,
    started: bool = false,
    locals: std.ArrayList(g.LocalInfo) = .empty,
    statements: std.ArrayList(g.Statement) = .empty,
    origins: std.ArrayList(@import("../body/hir.zig").Origin) = .empty,
    projections: std.ArrayList(g.Projection) = .empty,
    operands: std.ArrayList(g.Operand) = .empty,

    const columns = .{ .{ "locals", "locals" }, .{ "statements", "statements" }, .{ "origins", "statement_origins" }, .{ "projections", "projections" }, .{ "operands", "operands" } };

    fn start(r: *Rewrite) !void {
        if (r.started) return;
        r.started = true;
        inline for (columns) |c| try @field(r, c[0]).appendSlice(r.a, @field(r.b, c[1]));
    }

    pub fn finish(r: *Rewrite) void {
        if (r.started) inline for (columns) |c| {
            @field(r.b, c[1]) = @field(r, c[0]).items;
        };
    }

    pub fn typeOf(r: *Rewrite, op: g.Operand) !T {
        return g.operandType(r.ts, r.locals.items, r.projections.items, op);
    }

    fn placeType(r: *Rewrite, p: g.Place) !T {
        return g.placeType(r.ts, r.locals.items, r.projections.items, p);
    }

    pub fn extend(r: *Rewrite, p: g.Place, steps: []const g.Projection) !g.Place {
        const at: u32 = @intCast(r.projections.items.len);
        try r.projections.ensureUnusedCapacity(r.a, p.path.len + steps.len);
        r.projections.appendSliceAssumeCapacity(r.projections.items[p.path.start..][0..p.path.len]);
        r.projections.appendSliceAssumeCapacity(steps);
        return .{ .local = p.local, .path = .{ .start = at, .len = p.path.len + @as(u32, @intCast(steps.len)) } };
    }

    /// The operand's own place, or a new local that holds a constant.
    pub fn home(r: *Rewrite, block: *g.BlockInfo, op: g.Operand) !g.Place {
        if (op != .constant) return if (op == .copy) op.copy else op.move;
        return r.temporary(block, op.constant.ty, .{ .use = op });
    }

    pub fn temporary(r: *Rewrite, block: *g.BlockInfo, t: T, value: g.Rvalue) !g.Place {
        const p: g.Place = .of(@fromBackingInt(@intCast(r.locals.items.len)));
        try r.locals.append(r.a, .{ .ty = t, .mutable = false, .origin = block.origin });
        try r.push(block, .{ .assign = .{ .place = p, .value = value } });
        return p;
    }

    pub fn integer(r: *Rewrite, t: T, n: u128) !T {
        return constant(r.ts, t, n);
    }

    pub fn push(r: *Rewrite, block: *g.BlockInfo, st: g.Statement) !void {
        const old = block.statements;
        if (old.start + old.len != r.statements.items.len) {
            const at: u32 = @intCast(r.statements.items.len);
            try r.statements.ensureUnusedCapacity(r.a, old.len + 1);
            try r.origins.ensureUnusedCapacity(r.a, old.len + 1);
            r.statements.appendSliceAssumeCapacity(r.statements.items[old.start..][0..old.len]);
            r.origins.appendSliceAssumeCapacity(r.origins.items[old.start..][0..old.len]);
            block.statements.start = at;
        }
        try r.statements.append(r.a, st);
        try r.origins.append(r.a, block.origin);
        block.statements.len += 1;
    }

    pub fn call(r: *Rewrite, queue: anytype, index: usize, rule: Rule) !void {
        try r.start();
        const block = &r.blocks[index];
        const c: Call = block.terminator.call;
        const args = try r.a.dupe(g.Operand, try rust.code.range(g.Operand, r.operands.items, c.args));
        defer r.a.free(args);
        const generics = r.ts.items(r.ts.get(c.callee.constant.ty).fn_def.args);
        if (rule == .unreachable_) {
            block.terminator = .unreachable_;
            return;
        }
        if (rule == .abort) {
            block.terminator = .unwind_terminate;
            return;
        }
        if (rule == .select_eval) return r.select(queue, block, c, args);
        const dest = try r.placeType(c.dest);
        const arity: usize = switch (rule) {
            .unreachable_, .abort, .select_eval, .symbol, .caller_location, .distance, .volatile_load, .volatile_store, .unaligned_volatile_load, .unaligned_volatile_store, .transfer, .atomic => return error.InvalidIntrinsic,
            inline .bits, .vector => |op| op.arity(),
            .fact, .check, .inhabited => 0,
            .skip => args.len,
            .read, .transmute, .use, .value_fact, .discriminant, .metadata, .assume => 1,
            .binary, .unchecked, .checked, .write, .raw_ptr, .element, .swap, .three_way => 2,
            .copy => 3,
        };
        if (args.len != arity) return error.CallArity;
        const value: ?g.Rvalue = switch (rule) {
            .unreachable_, .abort, .select_eval, .symbol, .caller_location, .distance, .volatile_load, .volatile_store, .unaligned_volatile_load, .unaligned_volatile_store, .transfer, .atomic => unreachable,
            .vector => |op| {
                try vectors.lower(r, queue, block, op, args, c.dest, dest);
                return r.jump(block, c);
            },
            .bits => |op| try bits.lower(r, block, op, args, generics[0].term(), dest),
            .binary => |op| .{ .binary = .{ .op = op, .lhs = args[0], .rhs = args[1] } },
            .unchecked => |op| .{ .unchecked = .{ .op = op, .lhs = args[0], .rhs = args[1] } },
            .checked => |op| .{ .checked = .{ .op = op, .lhs = args[0], .rhs = args[1] } },
            .fact => |kind| try r.fact(queue, kind, generics[0].term(), dest),
            .value_fact => |kind| try r.valueFact(queue, block, if (kind == .size) .size else .alignment, args[0], generics[0].term(), dest),
            // Constant evaluation always looks for undefined behaviour. The run tier has every check off.
            .check => |kind| try number(r.ts, .bool, if (queue.program == null) 0 else if (kind == .ub) 1 else return error.GapConstantCheck),
            .three_way => blk: {
                var sides: [2]g.Operand = undefined;
                for (&sides, [_]g.BinaryOp{ .gt, .lt }) |*side, op| {
                    const flag = try r.temporary(block, .bool, .{ .binary = .{ .op = op, .lhs = args[0], .rhs = args[1] } });
                    side.* = .{ .copy = try r.temporary(block, .prim(.i8), .{ .cast = .{ .kind = .int_to_int, .ty = .prim(.i8), .value = .{ .copy = flag } } }) };
                }
                const sign = try r.temporary(block, .prim(.i8), .{ .binary = .{ .op = .sub, .lhs = sides[0], .rhs = sides[1] } });
                break :blk try r.transmute(queue, .{ .copy = sign }, dest);
            },
            .use => .{ .use = args[0] },
            .transmute => try r.transmute(queue, args[0], dest),
            .read => .{ .use = .{ .copy = try r.extend(try r.home(block, args[0]), &.{.deref}) } },
            .write => {
                if (try r.typeOf(args[1]) != T.unit)
                    try r.push(block, .{ .assign = .{ .place = try r.extend(try r.home(block, args[0]), &.{.deref}), .value = .{ .use = args[1] } } });
                return r.jump(block, c);
            },
            .skip => null,
            .inhabited => blk: {
                if ((try queue.layout.get(generics[0].term())).uninhabited) return error.GapInvalidValuePanic;
                break :blk null;
            },
            .discriminant => blk: {
                const place = try r.extend(try r.home(block, args[0]), &.{.deref});
                const t = try r.placeType(place);
                const tagged = r.ts.tag(t) == .adt and (try queue.q.adt(r.ts.get(t).adt.def)).kind == .enum_;
                break :blk if (tagged) .{ .discriminant = place } else try number(r.ts, dest, 0);
            },
            .metadata => .{ .unary = .{ .op = .ptr_metadata, .value = args[0] } },
            .raw_ptr => blk: {
                if (r.ts.tag(dest) != .ptr) return error.GapRawPointerKind;
                const p = r.ts.get(dest).ptr;
                if (try r.typeOf(args[1]) == T.unit) break :blk .{ .cast = .{ .kind = .ptr_to_ptr, .value = args[0], .ty = dest } };
                break :blk .{ .aggregate = .{ .kind = .{ .raw_ptr = .{ .pointee = p.ty, .mutability = p.mutability } }, .fields = c.args } };
            },
            .element => blk: {
                var at = try r.home(block, args[1]);
                if (at.path.len != 0) at = try r.temporary(block, try r.placeType(at), .{ .use = args[1] });
                const place = try r.extend(try r.home(block, args[0]), &.{ .deref, .{ .index = at.local } });
                break :blk switch (r.ts.get(dest)) {
                    .ref => |x| .{ .ref = .{ .region = .erased, .kind = if (x.mutability == .mut) .mutable else .shared, .place = place } },
                    .ptr => |x| .{ .raw_ref = .{ .mutability = x.mutability, .place = place } },
                    else => return error.GapElementPointer,
                };
            },
            .copy => {
                try r.push(block, .{ .copy_nonoverlapping = .{ .from = args[0], .to = args[1], .count = args[2] } });
                return r.jump(block, c);
            },
            .swap => {
                var places: [2]g.Place = undefined;
                var held: [2]g.Place = undefined;
                for (&places, &held, args) |*p, *old, arg| {
                    p.* = try r.extend(try r.home(block, arg), &.{.deref});
                    if (generics[0].term() != T.unit) old.* = try r.temporary(block, try r.placeType(p.*), .{ .use = .{ .copy = p.* } });
                }
                if (generics[0].term() != T.unit) for (places, 0..) |p, i|
                    try r.push(block, .{ .assign = .{ .place = p, .value = .{ .use = .{ .move = held[1 - i] } } } });
                return r.jump(block, c);
            },
            .assume => {
                try r.push(block, .{ .assume = args[0] });
                return r.jump(block, c);
            },
        };
        // `()` has no storage, so there is nothing to write.
        if (value) |v| if (dest != T.unit) try r.push(block, .{ .assign = .{ .place = c.dest, .value = v } });
        return r.jump(block, c);
    }

    /// Integers of one width and pointers with one kind of metadata keep their
    /// bits under a plain cast, which both engines already lower.
    fn transmute(r: *Rewrite, queue: anytype, value: g.Operand, dest: T) !g.Rvalue {
        const src = try r.typeOf(value);
        if (src == dest) return .{ .use = value };
        const from = try queue.layout.get(src);
        const to = try queue.layout.get(dest);
        if (from.metadata != .none or to.metadata != .none) return error.UnsizedLayoutQuery;
        if (from.size != to.size) return error.InvalidTransmuteSize;
        const kind: g.CastKind = if (isInteger(r.ts, src) and isInteger(r.ts, dest))
            .int_to_int
        else if (try r.metadata(queue, src)) |x|
            if (try r.metadata(queue, dest)) |y| if (x == y) .ptr_to_ptr else .transmute else .transmute
        else
            .transmute;
        return .{ .cast = .{ .kind = kind, .value = value, .ty = dest } };
    }

    fn isInteger(ts: rust.ty.Types, t: T) bool {
        if (ts.tag(t) != .prim) return false;
        return switch (ts.get(t).prim) {
            .u8, .u16, .u32, .u64, .u128, .usize, .i8, .i16, .i32, .i64, .i128, .isize => true,
            .bool, .char, .str, .never, .f16, .f32, .f64, .f128 => false,
        };
    }

    fn metadata(r: *Rewrite, queue: anytype, t: T) !?@FieldType(rust.layout.Layout, "metadata") {
        const pointee = switch (r.ts.get(t)) {
            inline .ref, .ptr => |x| x.ty,
            else => return null,
        };
        return (try queue.layout.get(pointee)).metadata;
    }

    fn jump(_: *Rewrite, block: *g.BlockInfo, c: Call) !void {
        block.terminator = .{ .goto = c.target orelse return error.InvalidDivergingCall };
    }

    fn fact(r: *Rewrite, queue: anytype, kind: @FieldType(Rule, "fact"), t: T, dest: T) !g.Rvalue {
        if (kind == .drops) {
            var table = rust.types.infer.Table.init(r.a, r.ts);
            defer table.deinit();
            var solver = rust.types.solve.Solver(@TypeOf(queue.q)).init(queue.q, &table, &queue.solve_cache, T.no_args);
            return number(r.ts, dest, @intFromBool(try @import("../flow/drops/glue.zig").needsDrop(&solver, t)));
        }
        if (kind == .variant or kind == .variant_value) {
            const v = try @import("../types/members.zig").variant(r.ts, queue.q, t, .blaze_variant_representing_type) orelse return error.InvalidIntrinsic;
            if (kind == .variant_value) for ((try queue.q.adt(r.ts.get(v.base).adt.def)).variants) |x| {
                if (x.discriminant == .explicit) return error.GapExplicitDiscriminant;
            };
            return number(r.ts, dest, v.index);
        }
        const l = try queue.layout.get(t);
        if (l.metadata != .none) return error.UnsizedLayoutQuery;
        return number(r.ts, dest, if (kind == .size) l.size else l.alignment);
    }

    fn valueFact(r: *Rewrite, queue: anytype, block: *g.BlockInfo, kind: @FieldType(Rule, "fact"), pointer: g.Operand, t: T, dest: T) !g.Rvalue {
        const l = try queue.layout.get(t);
        if (l.metadata == .none) return r.fact(queue, kind, t, dest);
        const elem: T = switch (r.ts.get(t)) {
            .slice => |x| x.elem,
            .prim => |x| if (x == .str) try r.ts.make(.{ .prim = .u8 }) else return error.InvalidIntrinsic,
            // A trait object keeps both in its vtable; a record adds its tail to its head.
            else => return error.GapUnsizedValueLayout,
        };
        const each = try r.fact(queue, kind, elem, dest);
        if (kind == .alignment) return each;
        const len = try r.temporary(block, dest, .{ .unary = .{ .op = .ptr_metadata, .value = pointer } });
        // The size of a value that exists fits in isize.
        return .{ .unchecked = .{ .op = .mul, .lhs = .{ .copy = len }, .rhs = each.use } };
    }

    fn select(r: *Rewrite, queue: anytype, block: *g.BlockInfo, c: Call, args: []const g.Operand) !void {
        if (args.len != 3) return error.CallArity;
        const callee = args[branch(queue)];
        if (callee != .constant or r.ts.tag(callee.constant.ty) != .fn_def) return error.GapSelectedClosure;
        const tuple = try r.typeOf(args[0]);
        if (r.ts.tag(tuple) != .tuple) return error.InvalidIntrinsic;
        const fields = r.ts.items(r.ts.get(tuple).tuple.elems);
        const first: u32 = @intCast(r.operands.items.len);
        for (fields, 0..) |f, i| {
            const place = try r.extend(try r.home(block, args[0]), &.{.{ .field = .{ .index = @intCast(i), .ty = f.term() } }});
            try r.operands.append(r.a, if (args[0] == .copy) .{ .copy = place } else .{ .move = place });
        }
        var direct = c;
        direct.callee = callee;
        direct.args = .{ .start = first, .len = @intCast(fields.len) };
        block.terminator = .{ .call = direct };
    }

    /// The argument that holds the function this mode calls.
    pub fn branch(queue: anytype) usize {
        return if (queue.program == null) 2 else 1;
    }
};

test "rust.code fills, overlapping copies and volatile accesses" {
    const dispatch = @import("../code/dispatch.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="panic_bounds_check"] const fn bounds(i:usize,n:usize)->!{loop{}}
        \\#[rustc_intrinsic] const unsafe fn write_bytes<T>(d:*mut T,v:u8,n:usize);
        \\#[rustc_intrinsic] const unsafe fn copy<T>(s:*const T,d:*mut T,n:usize);
        \\#[rustc_intrinsic] const unsafe fn volatile_set_memory<T>(d:*mut T,v:u8,n:usize);
        \\#[rustc_intrinsic] const unsafe fn volatile_copy_memory<T>(d:*mut T,s:*const T,n:usize);
        \\#[rustc_intrinsic] const unsafe fn volatile_copy_nonoverlapping_memory<T>(d:*mut T,s:*const T,n:usize);
        \\#[rustc_intrinsic] const unsafe fn volatile_load<T>(s:*const T)->T;
        \\#[rustc_intrinsic] const unsafe fn volatile_store<T>(d:*mut T,v:T);
        \\#[rustc_intrinsic] const unsafe fn unaligned_volatile_load<T>(s:*const T)->T;
        \\#[rustc_intrinsic] const unsafe fn unaligned_volatile_store<T>(d:*mut T,v:T);
        \\struct Pair(u64,u8,u16);
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    for ([_][]const u8{
        // A word, a tail and what lies on both sides.
        "let mut a=[1u8;13]; write_bytes(&raw mut a[1],7,11); a[0] as i32+a[1] as i32+a[8] as i32+a[9] as i32+a[11] as i32+a[12] as i32+7",
        "let mut a=[9u16;5]; write_bytes(&raw mut a[0],1,4); write_bytes(&raw mut a[0],5,0); if a[0]==257&&a[3]==257&&a[4]==9 {37} else {0}",
        "let mut a=Pair(1,2,3); write_bytes(&raw mut a,0xff,1); if a.0==18446744073709551615&&a.1==255&&a.2==65535 {37} else {0}",
        "let mut u=(); write_bytes(&raw mut u,1,9); copy(&raw const u,&raw mut u,9); 37",
        "let mut a=[1u32,2,3,4,5]; let p=&raw mut a[0]; copy(p as *const u32,&raw mut a[1],4); if a[0]==1&&a[1]==1&&a[2]==2&&a[4]==4 {37} else {0}",
        "let mut a=[1u32,2,3,4,5]; copy(&raw const a[1],&raw mut a[0],4); copy(&raw const a[0],&raw mut a[3],0); if a[0]==2&&a[3]==5&&a[4]==5 {37} else {0}",
        "let mut a=[1u16,2,3,4]; volatile_copy_memory(&raw mut a[1],&raw const a[0],3); volatile_set_memory(&raw mut a[0],2,1); if a[0]==514&&a[1]==1&&a[3]==3 {37} else {0}",
        "let a=[1u64,2]; let mut b=[0u64;2]; volatile_copy_nonoverlapping_memory(&raw mut b[0],&raw const a[0],2); b[1] as i32+35",
        "let mut a=[0u8;24]; let p=&raw mut a[3]; unaligned_volatile_store(p as *mut u32,70000); unaligned_volatile_store(&raw mut a[7] as *mut u64,1<<40); if a[2]==0&&a[3]==112&&a[12]==1&&unaligned_volatile_load(p as *const u32)==70000&&unaligned_volatile_load(&raw const a[7] as *const u64)==1<<40 {37} else {0}",
        // More units than are written out one by one.
        "let mut a=[1u32;100]; let mut b=a; b[99]=36; volatile_store(&raw mut a,b); let c=volatile_load(&raw const a); (c[0]+c[99]) as i32",
        "let mut x=1u128<<100; volatile_store(&raw mut x,1u128<<90|37); let y=volatile_load(&raw const x); if (y>>90) as i32==1 {y as i32} else {0}",
    }) |case| {
        dispatch.expectSource(try std.mem.concat(a, u8, &.{ prelude, "const fn run()->i32{unsafe{", case, "}} const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}}" }), 37) catch |err| {
            std.debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try std.testing.expectEqual(0, failed);
}

test "rust.code atomics of every width and pointers, and addresses as numbers" {
    const dispatch = @import("../code/dispatch.zig");
    const prelude =
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {} #[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
        \\enum O{Relaxed,Release,Acquire,AcqRel,SeqCst}
        \\#[rustc_intrinsic] unsafe fn atomic_load<T,const R:O,const V:bool>(p:*const T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_store<T,const R:O,const V:bool>(p:*mut T,v:T);
        \\#[rustc_intrinsic] unsafe fn atomic_xchg<T,const R:O>(p:*mut T,v:T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_cxchg<T,const R:O,const F:O>(p:*mut T,o:T,v:T)->(T,bool);
        \\#[rustc_intrinsic] unsafe fn atomic_cxchgweak<T,const R:O,const F:O>(p:*mut T,o:T,v:T)->(T,bool);
        \\#[rustc_intrinsic] unsafe fn atomic_xadd<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_xsub<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_and<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_nand<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_or<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_xor<T,U,const R:O>(p:*mut T,v:U)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_max<T,const R:O>(p:*mut T,v:T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_min<T,const R:O>(p:*mut T,v:T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_umax<T,const R:O>(p:*mut T,v:T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_umin<T,const R:O>(p:*mut T,v:T)->T;
        \\#[rustc_intrinsic] unsafe fn atomic_fence<const R:O>();
        \\#[rustc_intrinsic] unsafe fn atomic_singlethreadfence<const R:O>();
        \\#[rustc_intrinsic] const unsafe fn arith_offset<T>(p:*const T,n:isize)->*const T;
        \\
    ;
    var failed: usize = 0;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const u8{
        "let mut x=5u8; let p=&raw mut x; atomic_store::<_,{O::Release},false>(p,250u8); let o=atomic_xadd::<_,u8,{O::AcqRel}>(p,9u8); if o==250 {atomic_load::<_,{O::Acquire},false>(p) as i32+34} else {0}",
        "let mut x=-7i64; let p=&raw mut x; atomic_max::<_,{O::SeqCst}>(p,3i64); atomic_min::<_,{O::Relaxed}>(p,-40i64); atomic_xsub::<_,i64,{O::Release}>(p,-77i64); atomic_load::<_,{O::SeqCst},true>(p) as i32",
        "let mut x=0xffffu16; let p=&raw mut x; let a=atomic_umin::<_,{O::Acquire}>(p,40u16); let b=atomic_umax::<_,{O::Acquire}>(p,33u16); if a==0xffff && b==40 {x as i32-3} else {0}",
        "let mut x=0b1100u32; let p=&raw mut x; atomic_and::<_,u32,{O::AcqRel}>(p,0b0110u32); atomic_or::<_,u32,{O::AcqRel}>(p,0b1u32); atomic_xor::<_,u32,{O::AcqRel}>(p,0b100000u32); let o=atomic_nand::<_,u32,{O::AcqRel}>(p,0u32); if x== !0 {o as i32} else {0}",
        "let mut x=30usize; let p=&raw mut x; let (o,y)=atomic_cxchg::<_,{O::AcqRel},{O::Acquire}>(p,30usize,36usize); let (n,z)=atomic_cxchg::<_,{O::SeqCst},{O::Relaxed}>(p,30usize,99usize); atomic_fence::<{O::SeqCst}>(); atomic_singlethreadfence::<{O::Release}>(); if y && !z && o==30 {n as i32+1} else {0}",
        // A pointer is exchanged as one, and counted in bytes.
        "let mut a=[36i32,37]; let mut p=&raw mut a[0]; let q=&raw mut p; let mut d=0i32; let old=atomic_xadd::<*mut i32,usize,{O::AcqRel}>(q,4usize); let r=atomic_load::<*mut i32,{O::Acquire},false>(q); let v=*old+*r; atomic_store::<*mut i32,{O::Release},false>(q,&raw mut d); atomic_xchg::<*mut i32,{O::AcqRel}>(q,r); loop{ let (_,y)=atomic_cxchgweak::<*mut i32,{O::AcqRel},{O::Relaxed}>(q,r,old); if y {break} } v-*p",
        // Sixteen bytes: a carry, both signs, and a pair that differs in one half.
        "let mut x=(1u128<<64)-1; let p=&raw mut x; let o=atomic_xadd::<_,u128,{O::AcqRel}>(p,5u128); atomic_xsub::<_,u128,{O::AcqRel}>(p,1u128<<64); atomic_or::<_,u128,{O::Relaxed}>(p,1u128<<100); let v=atomic_load::<_,{O::Acquire},false>(p); if o==(1u128<<64)-1 && v==(1u128<<100|4) {v as i32+33} else {0}",
        "let mut x=-1i128; let p=&raw mut x; let a=atomic_max::<_,{O::SeqCst}>(p,3i128<<70); let b=atomic_min::<_,{O::SeqCst}>(p,-5i128); let c=atomic_xchg::<_,{O::SeqCst}>(p,40i128); let d=atomic_nand::<_,i128,{O::SeqCst}>(p,0i128); if a== -1 && b==3i128<<70 && x== -1 {(c+d) as i32+2} else {0}",
        "let mut x=5u128; let p=&raw mut x; atomic_store::<_,{O::SeqCst},false>(p,7u128<<64|5); let (o,y)=atomic_cxchg::<_,{O::AcqRel},{O::Acquire}>(p,5u128,1u128); let (n,z)=atomic_cxchgweak::<_,{O::AcqRel},{O::Acquire}>(p,7u128<<64|5,30u128); let m=atomic_umax::<_,{O::Relaxed}>(p,9u128); atomic_umin::<_,{O::Relaxed}>(p,1u128<<90); atomic_xor::<_,u128,{O::Relaxed}>(p,1u128<<64|1); atomic_and::<_,u128,{O::Relaxed}>(p,!(1u128<<64)); if y || !z || o!=n || o!=(7u128<<64|5) || m!=30 {0} else {x as i32+6}",
        "let a=[1u32,2,3,37]; let p=arith_offset(&raw const a[0],100); *arith_offset(p,-97) as i32",
        "let a=[1u16,37]; let n=&raw const a[0] as usize; let p=(n+2) as *const u16; let w=n as u128+2; let q=(&raw const a[0] as u128+2==w) as i32; *p as i32+q-1",
        "fn g()->i32{37} let f:fn()->i32=g; let n=f as usize; if n!=0 && n as u8==f as u8 {f()} else {0}",
        "let p=37usize as *const u8; let q=-1i8 as *const u8; let w=(1u128<<64|5) as *const u8; if q as usize==!0 && w as usize==5 {arith_offset(p,5) as usize as i32-5} else {0}",
    }) |case| {
        dispatch.expectSource(try std.mem.concat(a, u8, &.{ prelude, "fn f()->i32{unsafe{", case, "}} " }), 37) catch |err| {
            std.debug.print("case {t}: {s}\n", .{ err, case });
            failed += 1;
        };
    }
    try std.testing.expectEqual(0, failed);
    // A target that declares no sixteen byte atomics gets no instruction for them.
    const mono = @import("mod.zig");
    var product: mono.Product = .{};
    const wide = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{unsafe{let x=5u128; atomic_load::<_,{O::Acquire},false>(&raw const x) as i32}}";
    try std.testing.expectError(error.GapAtomicWidth, mono.single(a, try std.mem.concat(a, u8, &.{ mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?], prelude, wide }), null, &product));

    // Neither a lost update nor half of one: every call sees another count.
    product = .{ .cfg = &.{.{ .key = "target_has_atomic", .value = "128" }} };
    const add = "static mut N:u128=0; #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{unsafe{let p=&raw mut N; let o=atomic_xadd::<_,u128,{O::AcqRel}>(p,1u128<<64|1); let v=atomic_load::<_,{O::Acquire},false>(p); if (o>>64) as u64==o as u64 && (v>>64) as u64==v as u64 {o as i32} else {-1}}}";
    try mono.single(a, try std.mem.concat(a, u8, &.{ mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?], prelude, add }), null, &product);
    var code = try @import("../code/native_test.zig").publish(a, &product.module);
    defer code.deinit();
    const Shared = struct {
        run: *const fn () callconv(.c) i32,
        sum: std.atomic.Value(i64) = .init(0),
        torn: std.atomic.Value(u32) = .init(0),
        fn work(x: *@This()) void {
            for (0..20_000) |_| {
                const n = x.run();
                if (n < 0) _ = x.torn.fetchAdd(1, .monotonic) else _ = x.sum.fetchAdd(n, .monotonic);
            }
        }
    };
    var shared: Shared = .{ .run = try code.getFn(*const fn () callconv(.c) i32, 0) };
    var threads: [4]std.Thread = undefined;
    for (&threads) |*t| t.* = try std.Thread.spawn(.{}, Shared.work, .{&shared});
    for (threads) |t| t.join();
    try std.testing.expectEqual(0, shared.torn.load(.monotonic));
    try std.testing.expectEqual(80_000 * 79_999 / 2, shared.sum.load(.monotonic));
}

test "rust.code three way comparison gives the ordering enum" {
    const dispatch = @import("../code/dispatch.zig");
    try dispatch.expectSource(
        \\#[lang="copy"] trait Duplicable {} #[lang="drop"] trait Dispose {}
        \\#[repr(i8)] enum Order{Less=-1,Equal=0,Greater=1}
        \\#[rustc_intrinsic] const fn three_way_compare<T>(x:T,y:T)->Order;
        \\const fn digit(o:Order)->i32{match o {Order::Less=>1,Order::Equal=>2,Order::Greater=>3}}
        \\const fn all<T:Duplicable>(x:T,y:T)->i32{digit(three_way_compare(x,y))*100+digit(three_way_compare(y,x))*10+digit(three_way_compare(x,x))}
        \\const fn run()->i32{
        \\  if all(-1i8,1i8)!=132 {return 1} if all(200u8,3u8)!=312 {return 2} if all(-5i64,-4i64)!=132 {return 3}
        \\  if all(1u128<<100,5u128)!=312 {return 4} if all(-1i128,0i128)!=132 {return 5} if all('a','b')!=132 {return 6} if all(true,false)!=312 {return 7}
        \\  37 }
        \\const K:i32=run(); fn f()->i32{if K==37 {run()} else {K+1000}}
    , 37);
}
