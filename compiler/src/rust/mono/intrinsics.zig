//! Most compiler intrinsics already have a graph form. Rewriting the call once
//! here gives native code and the constant evaluator the same meaning, with no
//! instance to demand. The rest are operations of the back end.
//! `#[rustc_intrinsic]` decides; the name only selects among such items.
const std = @import("std");
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");
const ids = @import("../ids.zig");
const code = @import("../code/lower.zig");
const layouts = @import("../layout/mod.zig");
const slices = @import("../code/slices.zig");
const types = @import("../types/mod.zig");
const g = @import("../flow/graph.zig");
const T = ty.Term;
const Def = ids.Def;
const bits = @import("bits.zig");
const machine_ops = @import("../code/intrinsics.zig");
const atomic = machine_ops.atomic;
const vectors = @import("vectors.zig");
const ArrayList = std.ArrayList;

pub const Rule = union(enum) {
    bits: bits.Op,
    vector: vectors.Op,
    binary: g.BinaryOp,
    unchecked: g.BinaryOp,
    checked: g.BinaryOp,
    /// A compile-time number about the type argument.
    fact: enum { size, alignment, drops, variant, variant_value, variants },
    /// The same about the value a pointer names, which a wide pointer decides at run time.
    value_fact: @import("../code/measure.zig").Fact,
    /// Where a field of a variant of the type argument starts.
    field_offset,
    /// The same, read from the vtable of an object.
    table_fact: @import("../code/measure.zig").Fact,
    check: @FieldType(g.Rvalue, "runtime_check"),
    read,
    write,
    transmute,
    use,
    skip,
    /// Fills a box that has no value yet, and returns it.
    box_write,
    /// Clears bits of an address.
    mask,
    /// Calls a function and says whether a panic was caught. Where a panic aborts, none ever is.
    catch_panic,
    /// Panics when the type cannot hold the value: no value at all, or a filled one.
    valid: enum { inhabited, zero, one },
    type_id,
    reflection: machine_ops.Reflection,
    type_name,
    code_of: @import("quote.zig").Form,
    code_digest,
    /// How a program and a module that it loads describe the type of its entry.
    module_type,
    code_run,
    /// The caller promises that the integer can hold the value.
    float_to_int,
    int_to_int,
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
    va_arg,
    barrier: @import("../../ir/ssa/mod.zig").Barrier.Kind,
    /// Another operation of one processor.
    vendor,
    distance,
    pointer_equal,
    raw_equal,
    /// Only of 32 and 64 bits. The library's bodies for the others call the C library.
    square_root,
    /// An enum of one signed byte: -1, 0 or 1.
    three_way,
    volatile_load,
    volatile_store,
    unaligned_volatile_load,
    unaligned_volatile_store,
    /// Fills or copies a counted range.
    transfer: machine_ops.transfer.Spec,
    /// Only while a constant is evaluated. A program that runs calls the library's body.
    heap: machine_ops.heap.Op,
    /// The same.
    float: machine_ops.float_calls.Op,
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
    .{ "offset", Rule{ .unchecked = .offset } },
    .{ "size_of", Rule{ .fact = .size } },
    .{ "align_of", Rule{ .fact = .alignment } },
    .{ "size_of_val", Rule{ .value_fact = .size } },
    .{ "align_of_val", Rule{ .value_fact = .alignment } },
    .{ "vtable_size", Rule{ .table_fact = .size } },
    .{ "vtable_align", Rule{ .table_fact = .alignment } },
    .{ "needs_drop", Rule{ .fact = .drops } },
    .{ "blaze_variant_index", Rule{ .fact = .variant } },
    .{ "blaze_variant_discriminant", Rule{ .fact = .variant_value } },
    .{ "variant_count", Rule{ .fact = .variants } },
    .{ "offset_of", .field_offset },
    .{ "ub_checks", Rule{ .check = .ub } },
    .{ "overflow_checks", Rule{ .check = .overflow } },
    .{ "read_via_copy", .read },
    .{ "write_via_move", .write },
    // Only the cache could tell the two apart.
    .{ "nontemporal_store", .write },
    .{ "write_box_via_move", .box_write },
    .{ "ptr_mask", .mask },
    .{ "catch_unwind", .catch_panic },
    .{ "transmute", .transmute },
    .{ "transmute_unchecked", .transmute },
    .{ "black_box", .use },
    .{ "forget", .skip },
    .{ "cold_path", .skip },
    .{ "assert_inhabited", Rule{ .valid = .inhabited } },
    .{ "assert_zero_valid", Rule{ .valid = .zero } },
    .{ "assert_mem_uninitialized_valid", Rule{ .valid = .one } },
    .{ "type_id", .type_id },
    .{ "blaze_type_name_of", Rule{ .reflection = .diagnostic_name } },
    .{ "type_id_variants", Rule{ .reflection = .variants } },
    .{ "type_id_variant_name", Rule{ .reflection = .variant_name } },
    .{ "type_id_fields", Rule{ .reflection = .fields } },
    .{ "type_id_field_representing_type", Rule{ .reflection = .field_id } },
    .{ "field_representing_type_actual_type_id", Rule{ .reflection = .actual } },
    .{ "field_representing_type_name", Rule{ .reflection = .field_name } },
    .{ "field_representing_type_offset", Rule{ .reflection = .offset } },
    .{ "type_id_element_ty", Rule{ .reflection = .element } },
    .{ "type_id_points_to", Rule{ .reflection = .pointee } },
    .{ "type_id_generics", Rule{ .reflection = .generics } },
    .{ "type_id_function_ptr", Rule{ .reflection = .function } },
    .{ "type_id_type_of", Rule{ .reflection = .info } },
    .{ "type_id_size_of", Rule{ .reflection = .size } },
    .{ "type_id_is_signed", Rule{ .reflection = .signed } },
    .{ "type_id_vtable", Rule{ .reflection = .vtable } },
    .{ "type_name", .type_name },
    .{ "blaze_code_of", Rule{ .code_of = .typed } },
    .{ "blaze_source_of", Rule{ .code_of = .source } },
    .{ "blaze_function_digest", Rule{ .code_of = .function_digest } },
    .{ "blaze_code_digest", .code_digest },
    .{ "blaze_text_template", Rule{ .code_of = .template } },
    .{ "blaze_module_type", .module_type },
    .{ "blaze_code_run", .code_run },
    .{ "float_to_int_unchecked", .float_to_int },
    .{ "blaze_int_cast", .int_to_int },
    // Exact IEEE results are among those that the algebraic and the fast ones allow.
    .{ "fadd_algebraic", Rule{ .binary = .add } },
    .{ "fsub_algebraic", Rule{ .binary = .sub } },
    .{ "fmul_algebraic", Rule{ .binary = .mul } },
    .{ "fdiv_algebraic", Rule{ .binary = .div } },
    .{ "frem_algebraic", Rule{ .binary = .rem } },
    .{ "fadd_fast", Rule{ .binary = .add } },
    .{ "fsub_fast", Rule{ .binary = .sub } },
    .{ "fmul_fast", Rule{ .binary = .mul } },
    .{ "fdiv_fast", Rule{ .binary = .div } },
    .{ "frem_fast", Rule{ .binary = .rem } },
    .{ "discriminant_value", .discriminant },
    .{ "ptr_metadata", .metadata },
    .{ "aggregate_raw_ptr", .raw_ptr },
    .{ "slice_get_unchecked", .element },
    .{ "copy_nonoverlapping", .copy },
    .{ "typed_swap_nonoverlapping", .swap },
    .{ "assume", .assume },
    .{ "unreachable", .unreachable_ },
    .{ "abort_immediate", .abort },
    .{ @import("../flow/questions.zig").chooser, .select_eval },
    .{ "caller_location", .caller_location },
    // Core implements va_copy by duplicating VaList and va_end as a no-op.
    .{ "va_arg", .va_arg },
    .{ "const_allocate", Rule{ .heap = .allocate } },
    .{ "const_deallocate", Rule{ .heap = .deallocate } },
    .{ "const_make_global", Rule{ .heap = .make_global } },
    .{ "sqrt", .square_root },
    .{ "fabs", Rule{ .float = .fabs } },
    .{ "floor", Rule{ .float = .floor } },
    .{ "ceil", Rule{ .float = .ceil } },
    .{ "trunc", Rule{ .float = .trunc } },
    .{ "round", Rule{ .float = .round } },
    .{ "round_ties_even", Rule{ .float = .round_ties_even } },
    .{ "fma", Rule{ .float = .fma } },
    .{ "fmuladd", Rule{ .float = .fmuladd } },
    .{ "ptr_offset_from", .distance },
    .{ "ptr_offset_from_unsigned", .distance },
    .{ "ptr_guaranteed_cmp", .pointer_equal },
    .{ "raw_eq", .raw_equal },
    .{ "volatile_load", .volatile_load },
    .{ "volatile_store", .volatile_store },
    .{ "unaligned_volatile_load", .unaligned_volatile_load },
    .{ "unaligned_volatile_store", .unaligned_volatile_store },
    .{ "copy", Rule{ .transfer = .{ .kind = .move, .source_first = true } } },
    .{ "copy_into_room", Rule{ .transfer = .{ .kind = .copy, .source_first = true, .room = true } } },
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
    .{ "breakpoint", Rule{ .barrier = .breakpoint } },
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
    .{ "simd_trunc", Rule{ .vector = .{ .round = .trunc } } },
    .{ "simd_floor", Rule{ .vector = .{ .round = .floor } } },
    .{ "simd_ceil", Rule{ .vector = .{ .round = .ceil } } },
    .{ "simd_round", Rule{ .vector = .{ .round = .away } } },
    .{ "simd_round_ties_even", Rule{ .vector = .{ .round = .even } } },
    .{ "simd_minimum_number_nsz", Rule{ .vector = .{ .number = .min } } },
    .{ "simd_maximum_number_nsz", Rule{ .vector = .{ .number = .max } } },
    .{ "simd_fsqrt", Rule{ .vector = .sqrt } },
    .{ "simd_fma", Rule{ .vector = .{ .fused = .exact } } },
    .{ "simd_relaxed_fma", Rule{ .vector = .{ .fused = .relaxed } } },
    .{ "simd_funnel_shl", Rule{ .vector = .{ .funnel = .left } } },
    .{ "simd_funnel_shr", Rule{ .vector = .{ .funnel = .right } } },
    .{ "simd_cast", Rule{ .vector = .cast } },
    .{ "simd_as", Rule{ .vector = .cast } },
    .{ "simd_shuffle", Rule{ .vector = .shuffle } },
    .{ "simd_splat", Rule{ .vector = .splat } },
    .{ "simd_extract", Rule{ .vector = .extract } },
    .{ "simd_extract_dyn", Rule{ .vector = .extract } },
    .{ "simd_insert", Rule{ .vector = .insert } },
    .{ "simd_insert_dyn", Rule{ .vector = .insert } },
    .{ "simd_select", Rule{ .vector = .select } },
    .{ "simd_select_bitmask", Rule{ .vector = .select_bits } },
    .{ "simd_masked_load", Rule{ .vector = .{ .memory = .masked_load } } },
    .{ "simd_masked_store", Rule{ .vector = .{ .memory = .masked_store } } },
    .{ "simd_gather", Rule{ .vector = .{ .memory = .gather } } },
    .{ "simd_scatter", Rule{ .vector = .{ .memory = .scatter } } },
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

/// Operations of one processor, which its vendor's headers and the library declare under these link names.
const barriers = std.StaticStringMap(Rule).initComptime(rows: {
    const Barrier = @import("../../ir/ssa/mod.zig").Barrier;
    var out: []const struct { []const u8, Rule } = &.{};
    for (Barrier.rows) |row| {
        if (row.link) |link| {
            out = out ++ .{.{ link, Rule{ .barrier = row.kind } }};
        }
    }
    break :rows out;
});

/// These join and split vectors whose size only the processor knows.
const scalable = std.StaticStringMap(void).initComptime(.{
    .{"sve_tuple_create2"}, .{"sve_tuple_create3"}, .{"sve_tuple_create4"}, .{"sve_tuple_get"},
    .{"sve_tuple_set"},
});

/// Null means an ordinary function, including an intrinsic whose library body is its definition.
pub fn find(q: anytype, d: Def) !?Rule {
    if (q.kind(d) == .fn_) {
        if (q.parent(d)) |owner| {
            if (q.kind(owner) == .foreign_mod and
                std.mem.eql(u8, q.text(q.types.get((try q.signature(d)).sig).sig.abi), "llvm-intrinsic"))
                return barriers.get(try @import("dispatch.zig").linkName(q, d)) orelse .vendor;
        }
    }
    if (q.kind(d) != .fn_ or !@import("../items/data.zig").hasAttribute(q, d, .rustc_intrinsic)) return null;
    if (rules.get(q.text(q.name(d)))) |rule| return rule;
    if (q.node(d) == .item_fn and q.node(d).item_fn.body != .none) return null;
    if (scalable.has(q.text(q.name(d)))) return error.GapScalableVector;
    return error.GapIntrinsic;
}

/// The back end's own operation for this item, if a rewrite does not cover it for a call in the body of `caller`.
pub fn machine(queue: anytype, rule: Rule, key: T, caller: ?ids.Def) !?machine_ops.Binding {
    const ts = queue.ts;
    const op: machine_ops.Op = switch (rule) {
        .atomic => |kind| {
            try available(queue, kind, key);
            return .{ .atomic = try ordered(ts, kind, key) };
        },
        .vector => |v| return if (try vectors.native(queue, v, key, caller)) |op| .{ .vector = op } else null,
        .caller_location => .caller_location,
        .va_arg => .va_arg,
        .catch_panic => if (queue.panic == .unwind) blk: {
            try queue.personality(0);
            break :blk .catch_panic;
        } else return null,
        .barrier => |kind| return .{ .barrier = kind },
        .distance => .pointer_distance,
        .pointer_equal => .pointer_equal,
        .raw_equal => .raw_equal,
        .square_root => .square_root,
        .table_fact => |fact| if (fact == .size) .vtable_size else .vtable_alignment,
        .volatile_load => .volatile_load,
        .volatile_store => .volatile_store,
        .unaligned_volatile_load => .unaligned_volatile_load,
        .unaligned_volatile_store => .unaligned_volatile_store,
        .transfer => |spec| return .{ .transfer = spec },
        .reflection => |op| return if (queue.program != null) .{ .reflection = op } else error.NonConstCall,
        .heap => |op| return .{ .heap = op },
        .float => |op| return .{ .float = op },
        .value_fact => |fact| switch (try queue.layout.metadata(ts.items(ts.get(key).fn_def.args)[0].term())) {
            .none => return null,
            .length, .vtable => if (fact == .size) .value_size else .value_alignment,
            // Nothing says how large a foreign type is.
            .foreign => return error.GapUnsizedValueLayout,
        },
        .bits => |b| if (!try bits.wideRotation(ts, b, ts.items(ts.get(key).fn_def.args)[0].term()))
            return null
        else if (b == .rotate_left)
            .rotate_left
        else
            .rotate_right,
        else => return null,
    };
    return .{ .simple = op };
}

/// An x86-64 processor without `cmpxchg16b` has no instruction for sixteen bytes. The library's function of
/// that name swaps them on every such target, and its caller promises that the processor can.
fn available(queue: anytype, kind: atomic.Kind, key: T) !void {
    const callee = queue.ts.get(key).fn_def;
    if (kind == .fence or
        kind == .compiler_fence or
        kind == .compare_exchange or
        !code.wide(queue.ts, queue.ts.items(callee.args)[0].term()))
    {
        return;
    }
    if (!queue.q.db.crates.inReuseKey()[callee.def.crate].options.wide_atomics) return error.GapAtomicWidth;
}

/// The orders stand among the generic arguments as `AtomicOrdering` values: success, then failure.
fn ordered(ts: ty.Types, kind: atomic.Kind, key: T) !atomic.Spec {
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

fn number(ts: ty.Types, t: T, n: u64) !g.Rvalue {
    const term = try numbers.integerTerm(ts, t, n);
    return .{ .use = .{ .constant = .{ .ty = t, .value = .{ .term = term } } } };
}

/// The value of an argument that is a constant.
fn argument(ts: ty.Types, op: g.Operand) !u32 {
    if (op != .constant or op.constant.value != .term or ts.tag(op.constant.value.term) != .ct_int) {
        return error.InvalidIntrinsic;
    }
    return ts.get(op.constant.value.term).ct_int.w0;
}

/// For messages. `type_name.zig` has the text that a program sees.
pub fn typeName(queue: anytype, t: T) ![]const u8 {
    var text: std.Io.Writer.Allocating = .init(queue.scratch);
    types.show.writePaths(&text.writer, queue.ts, queue.q, t) catch return error.OutOfMemory;
    return text.written();
}

const Call = @FieldType(g.Terminator, "call");

/// Edits one lowered instance. Its columns are copied on the first intrinsic,
/// and every edited block moves its statements to the end of the new column.
pub const Rewrite = struct {
    a: std.mem.Allocator,
    ts: ty.Types,
    b: *g.Body,
    blocks: []g.BlockInfo,
    /// Of the instance, in the chain of calls that asked for it.
    depth: u32,
    /// Whose body it is.
    owner: ids.Def,
    started: bool = false,
    locals: ArrayList(g.LocalInfo) = .empty,
    statements: ArrayList(g.Statement) = .empty,
    projections: ArrayList(g.Projection) = .empty,
    operands: ArrayList(g.Operand) = .empty,

    const columns = .{
        .{ "locals", "locals" },     .{ "statements", "statements" }, .{ "projections", "projections" },
        .{ "operands", "operands" },
    };

    pub fn start(r: *Rewrite) !void {
        if (r.started) return;
        r.started = true;
        inline for (columns) |c| try @field(r, c[0]).appendSlice(r.a, @field(r.b, c[1]));
    }

    pub fn finish(r: *Rewrite) void {
        if (r.started) {
            inline for (columns) |c| {
                @field(r.b, c[1]) = @field(r, c[0]).items;
            }
        }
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

    pub fn temporary(r: *Rewrite, block: *g.BlockInfo, t: T, value: ?g.Rvalue) !g.Place {
        const p: g.Place = .of(@fromBackingInt(@intCast(r.locals.items.len)));
        try r.locals.append(r.a, .{ .ty = t, .mutable = false, .origin = block.origin });
        if (value) |v| try r.push(block, .{ .assign = .{ .place = p, .value = v } });
        return p;
    }

    pub fn integer(r: *Rewrite, t: T, n: u128) !T {
        return numbers.integerTerm(r.ts, t, n);
    }

    pub fn push(r: *Rewrite, block: *g.BlockInfo, st: g.Statement) !void {
        const old = block.statements;
        if (old.start + old.len != r.statements.items.len) {
            const at: u32 = @intCast(r.statements.items.len);
            try r.statements.ensureUnusedCapacity(r.a, old.len + 1);
            r.statements.appendSliceAssumeCapacity(r.statements.items[old.start..][0..old.len]);
            block.statements.start = at;
        }
        try r.statements.append(r.a, st);
        block.statements.len += 1;
    }

    /// A destructor gets a reference, so a value that a packed struct keeps unaligned moves out first.
    pub fn drop(r: *Rewrite, queue: anytype, block: *g.BlockInfo) !void {
        const d = &block.terminator.drop;
        const steps = if (r.started) r.projections.items else r.b.projections;
        const locals = if (r.started) r.locals.items else r.b.locals;
        var t = locals[@backingInt(d.place.local)].ty;
        var most: ?u32 = null;
        for (try code.range(g.Projection, steps, d.place.path)) |step| {
            if (step == .deref) most = null;
            if (step == .field and code.records_api.nominal(r.ts, t)) {
                if ((try code.records_api.lookup(&queue.records, t)).pack) |n| {
                    most = @min(n, most orelse n);
                }
            }
            t = try g.stepType(r.ts, t, step);
        }
        const packs = most orelse return;
        if ((try code.values.layoutOf(r.ts, &queue.records, t)).alignment <= packs) return;
        try r.start();
        d.place = try r.temporary(block, t, .{ .use = .{ .move = d.place } });
    }

    pub fn call(r: *Rewrite, queue: anytype, index: usize, rule: Rule) !void {
        // The evaluator has no processor.
        if (rule == .vendor) {
            return if (queue.program == null)
                @import("vendor.zig").call(queue, r, index, r.depth)
            else
                error.GapVendorIntrinsic;
        }
        try r.start();
        const block = &r.blocks[index];
        const c: Call = block.terminator.call;
        const args = try r.a.dupe(g.Operand, try code.range(g.Operand, r.operands.items, c.args));
        defer r.a.free(args);
        const generics = r.ts.items(r.ts.get(c.callee.constant.ty).fn_def.args);
        if (rule == .unreachable_) {
            // The source claims it. In a program that ends like a proof, a match would leave out the test before it.
            block.terminator = if (queue.program == null) .unwind_terminate else .unreachable_;
            return;
        }
        if (rule == .abort) {
            block.terminator = .unwind_terminate;
            return;
        }
        if (rule == .select_eval) return r.select(queue, block, c, args);
        const dest = try r.placeType(c.dest);
        const arity: usize = switch (rule) {
            .unreachable_,
            .abort,
            .select_eval,
            .symbol,
            .caller_location,
            .va_arg,
            .distance,
            .pointer_equal,
            .raw_equal,
            .square_root,
            .table_fact,
            .volatile_load,
            .volatile_store,
            .unaligned_volatile_load,
            .unaligned_volatile_store,
            .transfer,
            .heap,
            .float,
            .reflection,
            .atomic,
            .barrier,
            .vendor,
            => return error.InvalidIntrinsic,
            inline .bits, .vector => |op| op.arity(),
            .fact, .check, .valid, .type_id, .type_name, .code_of, .code_digest, .module_type => 0,
            .skip => args.len,
            .read, .transmute, .use, .value_fact, .discriminant, .metadata, .assume, .float_to_int, .int_to_int => 1,
            .code_run,
            .binary,
            .unchecked,
            .checked,
            .write,
            .raw_ptr,
            .element,
            .swap,
            .three_way,
            .field_offset,
            .box_write,
            .mask,
            => 2,
            .copy, .catch_panic => 3,
        };
        if (args.len != arity) return error.CallArity;
        const value: ?g.Rvalue = switch (rule) {
            .unreachable_,
            .abort,
            .select_eval,
            .symbol,
            .caller_location,
            .va_arg,
            .distance,
            .pointer_equal,
            .raw_equal,
            .square_root,
            .table_fact,
            .volatile_load,
            .volatile_store,
            .unaligned_volatile_load,
            .unaligned_volatile_store,
            .transfer,
            .heap,
            .float,
            .reflection,
            .atomic,
            .barrier,
            .vendor,
            => unreachable,
            .vector => |op| {
                try vectors.lower(r, queue, block, op, args, c.dest, dest);
                return r.jump(block, c);
            },
            .bits => |op| try bits.lower(r, block, op, args, generics[0].term(), dest),
            .binary => |op| .{ .binary = .{ .op = op, .lhs = args[0], .rhs = args[1] } },
            .unchecked => |op| .{ .unchecked = .{ .op = op, .lhs = args[0], .rhs = args[1] } },
            .checked => |op| .{ .checked = .{ .op = op, .lhs = args[0], .rhs = args[1] } },
            .fact => |kind| try r.fact(queue, kind, generics[0].term(), dest),
            .field_offset => try number(r.ts, dest, try r.fieldOffset(queue, generics[0].term(), args)),
            .value_fact => |kind| try r.fact(queue, if (kind == .size) .size else .alignment, generics[0].term(), dest),
            // A constant has one value whatever the options of a crate, so there every check is on. A program is built
            // in the development profile, which checks overflow. Checks for undefined behavior stay off in it.
            .check => |kind| try number(r.ts, .bool, @intFromBool(queue.program != null or kind == .overflow)),
            .three_way => blk: {
                var sides: [2]g.Operand = undefined;
                for (&sides, [_]g.BinaryOp{ .gt, .lt }) |*side, op| {
                    const flag = try r.temporary(block, .bool, .{ .binary = .{
                        .op = op,
                        .lhs = args[0],
                        .rhs = args[1],
                    } });
                    side.* = .{ .copy = try r.temporary(block, .prim(.i8), .{ .cast = .{
                        .kind = .int_to_int,
                        .ty = .prim(.i8),
                        .value = .{ .copy = flag },
                    } }) };
                }
                const sign = try r.temporary(block, .prim(.i8), .{ .binary = .{
                    .op = .sub,
                    .lhs = sides[0],
                    .rhs = sides[1],
                } });
                break :blk try r.transmute(queue, .{ .copy = sign }, dest);
            },
            .use => .{ .use = args[0] },
            .transmute => try r.transmute(queue, args[0], dest),
            .read => .{ .use = .{ .copy = try r.extend(try r.home(block, args[0]), &.{.deref}) } },
            .write => {
                if (try r.typeOf(args[1]) != T.unit)
                    try r.push(block, .{ .assign = .{
                        .place = try r.extend(try r.home(block, args[0]), &.{.deref}),
                        .value = .{ .use = args[1] },
                    } });
                return r.jump(block, c);
            },
            .skip => null,
            .valid => |need| {
                const t = generics[0].term();
                const inhabited = !(try queue.layout.get(t)).uninhabited;
                const ok = inhabited and
                    (need == .inhabited or
                        try @import("../layout/initial.zig").allows(
                            &queue.layout,
                            t,
                            if (need == .zero) .zero else .one,
                        ));
                if (ok) return r.jump(block, c);
                const name = try typeName(queue, t);
                const text = try if (!inhabited)
                    std.fmt.allocPrint(r.a, "attempted to instantiate uninhabited type `{s}`", .{name})
                else if (need == .zero)
                    std.fmt.allocPrint(r.a, "attempted to zero-initialize type `{s}`, which is invalid", .{name})
                else
                    std.fmt.allocPrint(r.a, "attempted to leave type `{s}` uninitialized, which is invalid", .{name});
                return r.panic(queue, block, c, text);
            },
            .type_id => blk: {
                const wide: T = .prim(.u128);
                const n = try numbers.integerTerm(r.ts, wide, try queue.typeId(generics[0].term()));
                break :blk try r.transmute(queue, .{ .constant = .{ .ty = wide, .value = .{ .term = n } } }, dest);
            },
            .type_name => .{ .use = try queue.string(
                try @import("type_name.zig").of(queue, generics[0].term()),
                dest,
            ) },
            .code_of => |form| if (generics.len == 1 and generics[0].sort == .ty)
                .{ .use = try queue.string(try @import("quote.zig").of(queue, generics[0].term(), form), dest) }
            else
                return error.InvalidIntrinsic,
            .code_digest => blk: {
                if (generics.len != 1 or generics[0].sort != .ty or r.ts.tag(dest) != .array) {
                    return error.InvalidIntrinsic;
                }
                const digest = try @import("code_digest.zig").of(queue, generics[0].term());
                const fields: g.Range = .{ .start = @intCast(r.operands.items.len), .len = digest.len };
                for (digest) |byte| {
                    try r.operands.append(r.a, .{ .constant = .{
                        .ty = .prim(.u8),
                        .value = .{ .term = try numbers.integerTerm(r.ts, .prim(.u8), byte) },
                    } });
                }
                break :blk .{ .aggregate = .{ .kind = .{ .array = .prim(.u8) }, .fields = fields } };
            },
            .module_type => if (generics.len == 1 and generics[0].sort == .ty)
                .{ .use = try queue.string(
                    try @import("module.zig").describe(queue, generics[0].term(), "the entry"),
                    dest,
                ) }
            else
                return error.InvalidIntrinsic,
            .code_run => return @import("splice.zig").run(
                queue,
                r.owner,
                block.origin,
                &block.terminator.call.callee.constant.ty,
                r.depth,
            ),
            inline .float_to_int, .int_to_int => |_, kind| .{ .cast = .{
                .kind = @field(g.CastKind, @tagName(kind)),
                .value = args[0],
                .ty = dest,
            } },
            .box_write => blk: {
                const t = generics[0].term();
                if (t == T.unit) break :blk .{ .use = args[0] };
                const box = try r.home(block, args[0]);
                const ptr = try r.ts.make(.{ .ptr = .{ .ty = t, .mutability = .mut } });
                const at = try r.temporary(block, ptr, try r.transmute(queue, .{ .copy = box }, ptr));
                try r.push(block, .{ .assign = .{
                    .place = try r.extend(at, &.{.deref}),
                    .value = .{ .use = args[1] },
                } });
                break :blk .{ .use = .{ .move = box } };
            },
            .mask => blk: {
                const address = try r.temporary(block, .usize, .{ .cast = .{
                    .kind = .expose_address,
                    .value = args[0],
                    .ty = .usize,
                } });
                const kept = try r.temporary(block, .usize, .{ .binary = .{
                    .op = .bit_and,
                    .lhs = .{ .copy = address },
                    .rhs = args[1],
                } });
                break :blk .{ .cast = .{ .kind = .with_exposed_provenance, .value = .{ .copy = kept }, .ty = dest } };
            },
            .catch_panic => {
                std.debug.assert(queue.panic == .abort);
                if (dest != T.bool) return error.InvalidIntrinsic;
                const run = try r.home(block, args[0]);
                const first: u32 = @intCast(r.operands.items.len);
                try r.operands.append(r.a, args[1]);
                try r.push(block, .{ .assign = .{ .place = c.dest, .value = try number(r.ts, .bool, 0) } });
                const nothing = try r.temporary(block, T.unit, null);
                block.terminator = .{ .call = .{
                    .callee = .{ .copy = run },
                    .args = .{ .start = first, .len = 1 },
                    .dest = nothing,
                    .target = c.target,
                    .unwind = c.unwind,
                } };
                return;
            },
            .discriminant => blk: {
                const place = try r.extend(try r.home(block, args[0]), &.{.deref});
                const t = try r.placeType(place);
                const tagged = r.ts.tag(t) == .adt and (try queue.q.adt(r.ts.get(t).adt.def)).kind == .enum_;
                break :blk if (tagged) .{ .discriminant = place } else try number(r.ts, dest, 0);
            },
            .metadata => blk: {
                const plain: g.Rvalue = .{ .unary = .{ .op = .ptr_metadata, .value = args[0] } };
                if (try r.metadata(queue, try r.typeOf(args[0])) != .vtable) break :blk plain;
                const word = try r.temporary(block, try slices.vtableWord(r.ts), plain);
                break :blk try r.transmute(queue, .{ .copy = word }, dest);
            },
            .raw_ptr => blk: {
                if (r.ts.tag(dest) != .ptr) return error.GapRawPointerKind;
                const p = r.ts.get(dest).ptr;
                if (try r.typeOf(args[1]) == T.unit) {
                    break :blk .{ .cast = .{ .kind = .ptr_to_ptr, .value = args[0], .ty = dest } };
                }
                var fields = c.args;
                if (try r.metadata(queue, dest) == .vtable) {
                    const t = try slices.vtableWord(r.ts);
                    const word = try r.temporary(block, t, try r.transmute(queue, args[1], t));
                    fields = .{ .start = @intCast(r.operands.items.len), .len = 2 };
                    try r.operands.appendSlice(r.a, &.{ args[0], .{ .copy = word } });
                }
                break :blk .{ .aggregate = .{
                    .kind = .{ .raw_ptr = .{ .pointee = p.ty, .mutability = p.mutability } },
                    .fields = fields,
                } };
            },
            .element => blk: {
                var at = try r.home(block, args[1]);
                if (at.path.len != 0) at = try r.temporary(block, try r.placeType(at), .{ .use = args[1] });
                const place = try r.extend(try r.home(block, args[0]), &.{ .deref, .{ .index = at.local } });
                break :blk switch (r.ts.get(dest)) {
                    .ref => |x| .{ .ref = .{
                        .region = .erased,
                        .kind = if (x.mutability == .mut) .mutable else .shared,
                        .place = place,
                    } },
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
                    if (generics[0].term() != T.unit) {
                        old.* = try r.temporary(block, try r.placeType(p.*), .{ .use = .{ .copy = p.* } });
                    }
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
    /// bits under a plain cast, which both engines already lower. A cast between objects can move to
    /// another table, and a transmute never does.
    pub fn transmute(r: *Rewrite, queue: anytype, value: g.Operand, dest: T) !g.Rvalue {
        const src = try r.typeOf(value);
        if (src == dest) return .{ .use = value };
        const from = try queue.layout.get(src);
        const to = try queue.layout.get(dest);
        if (from.metadata != .none or to.metadata != .none) return error.UnsizedLayoutQuery;
        if (from.size != to.size) return error.InvalidTransmuteSize;
        const kind: g.CastKind = if (isInteger(r.ts, src) and isInteger(r.ts, dest))
            .int_to_int
        else if (try r.metadata(queue, src)) |x|
            if (try r.metadata(queue, dest)) |y|
                if (x == y and x != .vtable) .ptr_to_ptr else .transmute
            else
                .transmute
        else
            .transmute;
        return .{ .cast = .{ .kind = kind, .value = value, .ty = dest } };
    }

    fn isInteger(ts: ty.Types, t: T) bool {
        if (ts.tag(t) != .prim) return false;
        return switch (ts.get(t).prim) {
            .u8, .u16, .u32, .u64, .u128, .usize, .i8, .i16, .i32, .i64, .i128, .isize => true,
            .bool, .char, .str, .never, .f16, .f32, .f64, .f128 => false,
        };
    }

    fn metadata(r: *Rewrite, queue: anytype, t: T) !?@FieldType(layouts.Layout, "metadata") {
        const pointee = switch (r.ts.get(t)) {
            inline .ref, .ptr => |x| x.ty,
            else => return null,
        };
        return try queue.layout.metadata(pointee);
    }

    fn panic(r: *Rewrite, queue: anytype, block: *g.BlockInfo, c: Call, text: []const u8) !void {
        const hook = queue.q.lang(.panic_nounwind) orelse return error.GapPanicRuntime;
        const key = try r.ts.make(.{ .fn_def = .{ .def = hook, .args = T.no_args } });
        if (queue.program == null) try queue.demand(key, r.depth + 1);
        const message = try r.ts.make(.{ .ref = .{ .ty = .prim(.str), .mutability = .not, .region = .re_erased } });
        const first: u32 = @intCast(r.operands.items.len);
        try r.operands.append(r.a, try queue.string(text, message));
        const never = try r.temporary(block, T.never, null);
        block.terminator = .{ .call = .{
            .callee = .{ .constant = .{ .ty = key, .value = .zero_sized } },
            .args = .{ .start = first, .len = 1 },
            .dest = never,
            .target = null,
            .unwind = c.unwind,
        } };
    }

    /// Nothing follows a call whose result is of a type without values.
    fn jump(_: *Rewrite, block: *g.BlockInfo, c: Call) !void {
        block.terminator = if (c.target) |t| .{ .goto = t } else .unreachable_;
    }

    fn fieldOffset(r: *Rewrite, queue: anytype, t: T, args: []const g.Operand) !u64 {
        // The compiler writes these calls, with the numbers in place.
        const variant = try argument(r.ts, args[0]);
        const field = try argument(r.ts, args[1]);
        return fieldStart(r.ts, queue, t, variant, field);
    }

    fn fact(r: *Rewrite, queue: anytype, kind: @FieldType(Rule, "fact"), t: T, dest: T) !g.Rvalue {
        if (kind == .drops) {
            var table = types.infer.Table.codegen(r.a, r.ts);
            defer table.deinit();
            var solver = types.solve.Solver(@TypeOf(queue.q)).init(queue.q, &table, &queue.solve_cache, T.no_args);
            return number(r.ts, dest, @intFromBool(try types.select.needsDrop(&solver, t)));
        }
        if (kind == .variants) {
            return number(
                r.ts,
                dest,
                if (r.ts.tag(t) == .adt) (try queue.q.adt(r.ts.get(t).adt.def)).variants.len else 0,
            );
        }
        if (kind == .variant or kind == .variant_value) {
            const v = try @import("../types/members.zig").variant(
                r.ts,
                queue.q,
                t,
                .blaze_variant_representing_type,
            ) orelse return error.InvalidIntrinsic;
            if (kind == .variant_value) {
                for ((try queue.q.adt(r.ts.get(v.base).adt.def)).variants) |x| {
                    if (x.discriminant == .explicit) return error.GapExplicitDiscriminant;
                }
            }
            return number(r.ts, dest, v.index);
        }
        const l = try queue.layout.get(t);
        if (l.metadata != .none) return error.UnsizedLayoutQuery;
        return number(r.ts, dest, if (kind == .size) l.size else l.alignment);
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
            const place = try r.extend(
                try r.home(block, args[0]),
                &.{.{ .field = .{ .index = @intCast(i), .ty = f.term() } }},
            );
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

pub fn fieldStart(ts: ty.Types, queue: anytype, t: T, variant: u32, field: u32) !u64 {
    const whole = try queue.layout.get(t);
    const kind = if (ts.tag(t) == .adt) (try queue.q.adt(ts.get(t).adt.def)).kind else .struct_;
    if (kind == .union_) return 0;
    const offsets = if (kind == .enum_)
        (if (variant < whole.variants.len) whole.variants[variant].offsets else return error.InvalidIntrinsic)
    else
        whole.offsets;
    // A vector lists no places: its only field starts at zero.
    if (offsets.len == 0 and field == 0) return 0;
    return if (field < offsets.len) offsets[field] else error.InvalidIntrinsic;
}
