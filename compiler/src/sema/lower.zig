//! Real Rust Flat-SoA AST (`front/parser.zig`) -> Braun Single-Pass SSA (`ir/ssa.zig`) Lowering.
//!
//! Item-granularity demand-driven lowering & monomorphization:
//! - Only functions, methods, trait defaults, blanket impls, closures, and runtime helpers
//!   transitively reachable from entry roots are lowered into SSA!
//! - Zero-cost monomorphized closures (stack environment structs, zero heap allocs).
//! - Data-carrying tagged-union enums, `Option<T>`, `Result<T, E>`, `?` try operator,
//!   combinators (`.map`, `.map_or`, `.and_then`, `.unwrap`, `.expect`, `.unwrap_or`, `.ok`),
//!   recursive patterns (`pat_range`, `pat_or`, `ref` binding, `&b` deref, `Ok(true)`/`Ok(false)`),
//!   derived `PartialEq`/`Clone`, `Index<Match>`, `std::slice::from_ref`, `std::str::from_utf8`,
//!   `str::parse::<u32>`, `usize::checked_add`, `memchr::memchr`, and native `SYS_mmap`-backed `Vec<u8>`.

const lower_traits = @import("lower/traits.zig");
const lower_stdlib = @import("lower/stdlib.zig");
const demand_lower = @import("lower/demand_lower.zig");
const lower_expr = @import("lower/expr.zig");
const lower_methods = @import("lower/methods.zig");
const lower_call = @import("lower/call.zig");
const lower_iter = @import("lower/iter.zig");

pub const lookupIndexImpl = lower_traits.lookupIndexImpl;
pub const fixedAliasSelf = lower_traits.fixedAliasSelf;
pub const implReceiverSubst = lower_traits.implReceiverSubst;
pub const resolveFnSpec = lower_traits.resolveFnSpec;
pub fn ensureMonoFn(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    item_id: ItemId,
    self_ty_in: TypeId,
    type_args_in: [4]TypeId,
) !FnId {
    return ensureMonoFnWithConsts(gpa, ws, res, tctx, out, item_id, self_ty_in, type_args_in, @splat(0));
}
pub const isRawPointer = lower_traits.isRawPointer;
pub fn ensureMonoFnWithConsts(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    item_id: ItemId,
    self_ty_in: TypeId,
    type_args_in: [4]TypeId,
    const_args_in: [4]u64,
) !FnId {
    for (type_args_in, const_args_in) |ty, c| {
        if (ty != typeck.TY_ERROR or c != 0) return lower_traits.ensureMonoFnWithConsts(gpa, ws, res, tctx, out, item_id, self_ty_in, type_args_in, const_args_in);
    }
    const key = (@as(u64, item_id) << 32) | self_ty_in;
    if (out.fast_mono_cache.get(key)) |id| return id;
    const id = try lower_traits.ensureMonoFnWithConsts(gpa, ws, res, tctx, out, item_id, self_ty_in, type_args_in, const_args_in);
    try out.fast_mono_cache.put(gpa, key, id);
    return id;
}
pub const ensureClosureFn = lower_traits.ensureClosureFn;

pub const ensureVecReserveFn = lower_stdlib.ensureVecReserveFn;
pub const ensureVecPushFn = lower_stdlib.ensureVecPushFn;
pub const ensureVecExtendFn = lower_stdlib.ensureVecExtendFn;
pub const ensureBytesEqFn = lower_stdlib.ensureBytesEqFn;
pub const ensureValidateUtf8Fn = lower_stdlib.ensureValidateUtf8Fn;
pub const appendRuntimeHelper = lower_stdlib.appendRuntimeHelper;

pub const std = @import("std");
pub const Allocator = std.mem.Allocator;
pub const cas = @import("../cas.zig");
pub const lexer = @import("../front/lexer.zig");
pub const parser = @import("../front/parser.zig");
pub const ssa = @import("../ir/ssa.zig");
pub const workspace = @import("workspace.zig");
pub const resolve = @import("resolve.zig");
pub const typeck = @import("typeck.zig");
pub const runtime_helpers = @import("runtime_helpers.zig");
pub const macro = @import("../front/macro.zig");

pub const SymId = cas.SymId;
pub const ItemId = resolve.ItemId;
pub const FileId = workspace.FileId;
pub const NodeIndex = parser.NodeIndex;
pub const TypeId = typeck.TypeId;
pub const ValueId = ssa.ValueId;
pub const BlockId = ssa.BlockId;
pub const FnId = ssa.FnId;
pub const VarId = ssa.VarId;
pub const IrType = ssa.IrType;
pub const Op = ssa.Op;
pub const NONE = ssa.NONE;

pub const LowerMode = enum {
    native,
    sfi,
};

pub const Diagnostic = typeck.Diagnostic;
pub const writeJsonDiagnostic = typeck.writeJsonDiagnostic;

pub const LowerOptions = struct {
    collect_errors: u32 = 1,
    json_errors: bool = false,
    test_mode: bool = false,
    /// Substring of a qualified test name. Append '$' to anchor the suffix
    /// when a longer test sharing the same prefix fails during lowering.
    test_filter: ?[]const u8 = null,
    test_panic_addr: u64 = 0,
    mode: LowerMode = .native,
    /// When true, emits a `_blaze_entry` wrapper function that calls `main()` and
    /// exits cleanly via Darwin `SYS_exit` (syscall 1) for standalone Mach-O executables.
    emit_macho_entry: bool = false,
    /// When true, prints file/function/symbol context to stderr on lowering error.
    print_error: bool = false,
};

pub const LowerError = error{
    UnsupportedConstruct,
    UnknownFunction,
    UnknownVariable,
    TooManyParams,
    InvalidLiteral,
    NoFunctionsToLower,
    OutOfMemory,
};

pub const MonoKey = struct {
    item_id: ItemId,
    self_ty: TypeId,
    type_args: [4]TypeId = @splat(typeck.TY_ERROR),
    const_args: [4]u64 = @splat(0),
};

pub const ClosureAbi = enum { environment, function_pointer };

pub const ClosureCallKey = struct {
    abi: ClosureAbi,
    closure_id: u32,
    arg_tys: [4]TypeId = @splat(typeck.TY_ERROR),
    ret_ty: TypeId = typeck.TY_VOID,
};

pub const MonoParamSpec = struct {
    name: SymId,
    ty: TypeId,
    is_self: bool,
    self_is_ref: bool,
    pat_node: NodeIndex = parser.null_node,
};

pub const WorkKind = enum(u8) {
    fn_item = 0,
    closure = 1,
    runtime_helper = 2,
};

pub const MonoFnSpec = struct {
    kind: WorkKind,
    item_id: ItemId,
    file_id: FileId,
    self_ty: TypeId,
    subst: typeck.TypeSubst = .{},
    closure_id: u32 = NONE,
    params: [max_params]MonoParamSpec = undefined,
    param_len: u8 = 0,
    ret_ty: TypeId = typeck.TY_VOID,
};

pub const CaptureField = struct {
    name: SymId,
    ty: TypeId,
    field_offset: u32,
    /// True if env stores a pointer (`*mut T`) to the outer variable's stack slot.
    by_slot_ptr: bool,
    /// Captured pair, stored directly or by slot pointer.
    is_pair: bool,
};

pub fn substWithUses(base: typeck.TypeSubst, aliases: *const resolve.UseAliases) typeck.TypeSubst {
    var subst = base;
    if (aliases.items.len != 0) subst.aliases = aliases;
    return subst;
}

pub const ClosureRecord = struct {
    parse_target: ?TypeId = null,
    bound_inputs: [max_params]TypeId = @splat(typeck.TY_ERROR),
    bound_output: TypeId = typeck.TY_ERROR,
    macro_ast: ?*const parser.Ast = null,
    file_id: FileId,
    scope: resolve.ScopeId = 0,
    node: NodeIndex,
    self_ty: TypeId,
    subst: typeck.TypeSubst,
    env_struct_ty: TypeId,
    closure_ty: TypeId,
    captures: std.ArrayListUnmanaged(CaptureField) = .empty,
    use_aliases: resolve.UseAliases = .empty,
    local_glob_enums: std.ArrayListUnmanaged(TypeId) = .empty,

    pub fn deinit(self: *ClosureRecord, gpa: Allocator) void {
        self.captures.deinit(gpa);
        self.use_aliases.deinit(gpa);
        self.local_glob_enums.deinit(gpa);
    }
};

// Logical words include pair halves and hidden return storage. Only the
// physical prefix and overflow pointer reach SSA and the SFI call ABI.
pub const max_params = 64;
pub const max_ssa_params = 64;
pub const pack_index = 7;

pub const FnAbi = struct {
    item_id: ItemId,
    fn_id: FnId,
    has_sret: bool,
    ret_ty: TypeId,
    ssa_param_count: u8,
    ssa_ret_type: IrType,

    pub fn physicalCount(self: FnAbi) u8 {
        return @min(self.ssa_param_count, pack_index + 1);
    }

    pub fn needsPack(self: FnAbi) bool {
        return self.ssa_param_count > self.physicalCount();
    }

    pub fn incoming(self: FnAbi, b: *ssa.SsaBuilder) ![max_ssa_params]ValueId {
        var values: [max_ssa_params]ValueId = undefined;
        for (0..self.physicalCount()) |i| values[i] = try b.param(@intCast(i));
        if (self.needsPack()) {
            const pack = values[pack_index];
            for (values[pack_index..self.ssa_param_count], 0..) |*value, i| {
                value.* = try b.load64(pack, @intCast(i * 8));
            }
        }
        return values;
    }
};

pub const LoweredTest = struct {
    fn_id: FnId,
    /// Borrowed from ResolveResult.
    name: []const u8,
    should_panic: bool,
    ignored: bool,
};

pub const Helper = enum { volatile8, volatile32, volatile64, path_separator, thread_sleep, thread_yield, spawn_process, wait_process, env_var, utf8_error, str_boundary, replace_str, chars, lowercase, repeat, vec_reserve_elem, capture, file_open, fd_is_terminal, file_metadata, buf_read, fd_read_to_end, fs_read, fs_write, fd_write_all, fs_metadata, fs_symlink_metadata, fs_canonicalize, fs_read_dir, fmt_u64, fmt_i64, bstr_escape, bstr_unescape, memrchr, memchr_count, udiv128, box_alloc, box_free, args_next, f64_exp };

pub const VtableKey = struct { concrete_ty: TypeId, trait_ty: TypeId };

pub const StructuralOp = enum { clone, eq, debug, drop };

const BodyScanSlice = struct { slot_start: u32, slot_len: u32, mut_start: u32, mut_len: u32 };
pub const LoweredModule = struct {
    pub const VtableSlotKey = struct { trait_item: ItemId, slot: u32 };
    pub const LazyVtable = struct {
        trait_item: ItemId,
        concrete_ty: TypeId,
        rodata_start: u32,
        items_start: u32,
        items_len: u32,
    };

    pub const static_capacity = 1024 * 1024;
    pub const StaticSlot = struct { offset: u32, initializer: ?TypeId = null };
    array_methods_start: usize = 0,
    body_scan_cache: std.AutoHashMapUnmanaged(ItemId, BodyScanSlice) = .empty,
    body_scan_syms: std.ArrayListUnmanaged(SymId) = .empty,
    fast_mono_cache: std.AutoHashMapUnmanaged(u64, FnId) = .empty,
    diagnostics: std.ArrayListUnmanaged(Diagnostic) = .empty,
    diag_strings: std.ArrayListUnmanaged([]u8) = .empty,
    reported_single: bool = false,

    into_iter_items: std.AutoHashMapUnmanaged(struct { file: FileId, node: NodeIndex }, ItemId) = .empty,

    macro_asts: std.ArrayListUnmanaged(*parser.Ast) = .empty,
    lazy_vtables: std.ArrayListUnmanaged(LazyVtable) = .empty,
    lazy_vtable_items: std.ArrayListUnmanaged(ItemId) = .empty,
    live_vtable_slots: std.AutoHashMapUnmanaged(VtableSlotKey, void) = .empty,
    vtable_cache: std.AutoHashMapUnmanaged(VtableKey, u32) = .empty,
    test_fns: std.ArrayListUnmanaged(LoweredTest) = .empty,
    helpers: std.EnumArray(Helper, ?FnId) = .initFill(null),
    char_tables: ?struct { pages: u32, data: u32 } = null,
    module: ssa.Module = .{},
    main_fn: ?FnId = null,
    entry_fn: ?FnId = null,
    fn_by_name: std.AutoHashMapUnmanaged(SymId, FnId) = .empty,
    fn_by_item: std.AutoHashMapUnmanaged(ItemId, FnId) = .empty,
    fn_abis: std.ArrayListUnmanaged(FnAbi) = .empty,
    fn_specs: std.ArrayListUnmanaged(MonoFnSpec) = .empty,

    // Demand-driven monomorphization & runtime helper caches
    mono_map: std.AutoHashMapUnmanaged(MonoKey, FnId) = .empty,
    structural_fns: std.AutoHashMapUnmanaged(struct { op: StructuralOp, ty: TypeId }, FnId) = .empty,
    closure_fn_map: std.AutoHashMapUnmanaged(ClosureCallKey, FnId) = .empty,
    closures: std.ArrayListUnmanaged(ClosureRecord) = .empty,
    work_queue: std.ArrayListUnmanaged(FnId) = .empty,

    // Global word 24 points to a zero-filled arena shared by all statics.
    static_offsets: std.AutoHashMapUnmanaged(ItemId, StaticSlot) = .empty,
    static_getter_fns: std.AutoHashMapUnmanaged(ItemId, FnId) = .empty,
    image_buf: std.ArrayListUnmanaged(u8) = .empty,
    const_rodata_cache: std.AutoHashMapUnmanaged(demand_lower.ConstRodataKey, demand_lower.ConstRodataVal) = .empty,
    static_end: u32 = 0,
    vec_reserve_fn: ?FnId = null,
    vec_push_fn: ?FnId = null,
    vec_extend_fn: ?FnId = null,
    args_iter_ty: ?TypeId = null,
    args_os_iter_ty: ?TypeId = null,
    byte_matches_ty: ?TypeId = null,
    bytes_eq_fn: ?FnId = null,
    validate_utf8_fn: ?FnId = null,

    pub fn addDiagnostic(self: *LoweredModule, gpa: Allocator, diag: Diagnostic) Allocator.Error!void {
        var owned = diag;
        const start = self.diag_strings.items.len;
        errdefer {
            for (self.diag_strings.items[start..]) |bytes| gpa.free(bytes);
            self.diag_strings.shrinkRetainingCapacity(start);
        }
        inline for (.{ "kind", "symbol", "file", "fn_name", "message" }) |field| {
            const bytes = @field(diag, field);
            if (bytes.len != 0) {
                try self.diag_strings.ensureUnusedCapacity(gpa, 1);
                const copy = try gpa.dupe(u8, bytes);
                self.diag_strings.appendAssumeCapacity(copy);
                @field(owned, field) = copy;
            }
        }
        try self.diagnostics.append(gpa, owned);
    }

    pub fn deinit(self: *LoweredModule, gpa: Allocator) void {
        for (self.diag_strings.items) |bytes| gpa.free(bytes);
        self.diag_strings.deinit(gpa);
        self.diagnostics.deinit(gpa);
        self.static_offsets.deinit(gpa);
        self.static_getter_fns.deinit(gpa);
        self.image_buf.deinit(gpa);
        self.const_rodata_cache.deinit(gpa);
        self.vtable_cache.deinit(gpa);
        self.lazy_vtables.deinit(gpa);
        self.lazy_vtable_items.deinit(gpa);
        self.live_vtable_slots.deinit(gpa);
        self.module.deinit(gpa);
        for (self.macro_asts.items) |tree| {
            tree.deinit(gpa);
            gpa.destroy(tree);
        }
        self.macro_asts.deinit(gpa);
        self.test_fns.deinit(gpa);
        self.fn_by_name.deinit(gpa);
        self.fn_by_item.deinit(gpa);
        self.fn_abis.deinit(gpa);
        self.fn_specs.deinit(gpa);
        self.into_iter_items.deinit(gpa);
        self.mono_map.deinit(gpa);
        self.structural_fns.deinit(gpa);
        self.closure_fn_map.deinit(gpa);
        for (self.closures.items) |*c| c.deinit(gpa);
        self.closures.deinit(gpa);
        self.body_scan_cache.deinit(gpa);
        self.body_scan_syms.deinit(gpa);
        self.fast_mono_cache.deinit(gpa);
        self.work_queue.deinit(gpa);
    }

    pub fn findFn(self: *const LoweredModule, ws: *const workspace.Workspace, name: []const u8) ?FnId {
        const sym = ws.interner.lookup(name) orelse return null;
        return self.fn_by_name.get(sym);
    }
};

pub const ValKind = enum {
    void_val,
    scalar,
    agg_ptr,
    slice,
    int128,
    dyn_obj,
};

pub const PendingStride = union(enum) { reserve: ValueId, clone: ValueId };

pub const Val = struct {
    kind: ValKind,
    ty: TypeId,
    val: ValueId = NONE,
    len: ValueId = NONE,
    pending_stride: ?PendingStride = null,
    lazy_payload_ref: bool = false,
};

pub const LocalKind = enum {
    scalar_var,
    scalar_slot,
    agg_slot,
    slice_var,
    slice_slot,
    int128_var,
    int128_slot,
    dyn_var,
    dyn_slot,
};

pub fn isPairKind(kind: ValKind) bool {
    return kind == .slice or kind == .int128 or kind == .dyn_obj;
}

pub fn isPairType(tc: *const typeck.TypeContext, ty: TypeId) bool {
    return tc.isFatSlice(ty) or tc.isDstRef(ty) or tc.isInt128(ty) or tc.isFatDyn(ty);
}

pub fn pairKind(tc: *const typeck.TypeContext, ty: TypeId) ValKind {
    if (tc.isInt128(ty)) return .int128;
    if (tc.isFatDyn(ty)) return .dyn_obj;
    return .slice;
}

pub fn pairLocal(tc: *const typeck.TypeContext, ty: TypeId, slot: bool) LocalKind {
    if (tc.isInt128(ty)) return if (slot) .int128_slot else .int128_var;
    if (tc.isFatDyn(ty)) return if (slot) .dyn_slot else .dyn_var;
    return if (slot) .slice_slot else .slice_var;
}

pub const LocalBinding = struct {
    immutable_val: ValueId = NONE,
    immutable_len: ValueId = NONE,
    iterator_handle: ?ValueId = null,
    name: SymId,
    kind: LocalKind,
    ty: TypeId,
    /// `.scalar_var`: Braun `VarId`. `.scalar_slot`/`.agg_slot`/`.slice_slot`: stack ptr `ValueId`. `.slice_var`: ptr `VarId`.
    slot_a: u32,
    /// `.slice_var`: len `VarId`.
    slot_b: u32 = NONE,
    pending_stride: ?PendingStride = null,
};

pub const LoopCtx = struct {
    label: []const u8 = "",
    continue_blk: BlockId,
    break_blk: BlockId,
    break_var: ?VarId,
    break_len_var: ?VarId = null,
    break_kind: ValKind = .void_val,
    break_ty: TypeId,
    has_break_val: bool,
};

/// Demand-driven lowering from root (`main()` or root-crate non-generic fns when library/SFI).
pub fn lowerWorkspace(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    opts: LowerOptions,
) !LoweredModule {
    var reported = false;
    var effective = opts;
    if (opts.json_errors or opts.collect_errors > 1) effective.print_error = false;
    return lowerWorkspaceImpl(gpa, ws, res, tctx, effective, &reported) catch |err| {
        if (opts.json_errors and !reported)
            std.debug.print("{f}\n", .{std.json.fmt(Diagnostic{ .kind = @errorName(err) }, .{})});
        return err;
    };
}

fn lowerWorkspaceImpl(
    gpa: Allocator,
    ws: *workspace.Workspace,
    original: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    opts: LowerOptions,
    reported: *bool,
) !LoweredModule {
    const arena = try gpa.create(BuilderArena);
    defer gpa.destroy(arena);
    arena.init(gpa);
    defer arena.deinit();
    var scratch = FnScratch{ .arena = arena };
    defer scratch.deinit(gpa);
    var out: LoweredModule = .{};
    errdefer out.deinit(gpa);
    errdefer reported.* = out.reported_single;

    var local = original.*;
    out.array_methods_start = original.items.len;
    try lower_traits.registerArrays(gpa, ws, &local);
    defer if (local.items.len != original.items.len) local.items.deinit(gpa);
    const res = &local;
    const kinds = res.items.items(.kind);
    const names = res.items.items(.name);
    const file_ids = res.items.items(.file_id);
    const ast_nodes = res.items.items(.ast_node);
    // Preserve distinct impls for T, &T and &mut T under the same nominal owner.
    if (ws.interner.lookup("into_iter")) |method| {
        for (names, 0..) |name, i| {
            if (name == method and kinds[i] == .method_def)
                try out.into_iter_items.put(gpa, .{ .file = file_ids[i], .node = ast_nodes[i] }, @intCast(i));
        }
    }

    // 1. Discover `main` in root crate (crate 0), preferring crate 0 root file.
    var main_item: ?ItemId = null;
    for (res.topo_order.items) |item_id| {
        if (kinds[item_id] != .fn_def) continue;
        const fi = file_ids[item_id];
        const ast = &ws.files.items(.ast)[fi];
        if (ast.fnInfo(ast_nodes[item_id]).body == parser.null_node) continue;
        if (std.mem.eql(u8, ws.interner.get(names[item_id]), "main")) {
            const is_root = (ws.crates.len > 0 and ws.crates.items(.root_file)[0] == fi);
            if (main_item == null or is_root) {
                main_item = item_id;
            }
        }
    }

    if (opts.test_mode) {
        for (res.test_items.items) |entry| {
            if (entry.ignored) continue;
            if (opts.test_filter) |filter| {
                if (std.mem.endsWith(u8, filter, "$")) {
                    if (!std.mem.endsWith(u8, entry.qualified_name, filter[0 .. filter.len - 1])) continue;
                } else if (std.mem.indexOf(u8, entry.qualified_name, filter) == null) continue;
            }
            const id = try ensureMonoFn(gpa, ws, res, tctx, &out, entry.item_id, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
            try out.test_fns.append(gpa, .{ .fn_id = id, .name = entry.qualified_name, .should_panic = entry.should_panic, .ignored = false });
        }
        if (out.test_fns.items.len == 0) return out;
    } else if (main_item) |mi| {
        const main_fn_id = try ensureMonoFn(gpa, ws, res, tctx, &out, mi, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
        out.main_fn = main_fn_id;
    } else {
        // Library / SFI snippet without `main`: enqueue non-generic top-level functions in crate 0.
        for (res.topo_order.items) |item_id| {
            if (kinds[item_id] != .fn_def) continue;
            const fi = file_ids[item_id];
            if (ws.files.items(.crate_id)[fi] != 0) continue;
            const node = ast_nodes[item_id];
            if (ws.files.items(.ast)[fi].fnInfo(node).body == parser.null_node) continue;
            const gparams = try typeck.extractFnGenericParams(gpa, ws, fi, node);
            if (gparams.len > 0) continue;
            if (tctx.fn_sigs.get(item_id)) |sig| {
                if (sig.inputs.len != 0) continue;
            }
            _ = try ensureMonoFn(gpa, ws, res, tctx, &out, item_id, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
        }
    }

    if (out.work_queue.items.len == 0) return error.NoFunctionsToLower;

    // 2. Drain demand-driven work queue (FIFO) until transitive closure of reachable items is lowered!
    if (kinds.len >= 1024) {
        const capacity: u32 = @intCast(@min(kinds.len / 8, 4096));
        try out.fn_by_item.ensureTotalCapacity(gpa, capacity);
        try out.fn_by_name.ensureTotalCapacity(gpa, capacity);
    }
    var q_idx: usize = 0;
    while (q_idx < out.work_queue.items.len) : (q_idx += 1) {
        defer arena.reset();
        const fn_id = out.work_queue.items[q_idx];
        const spec = out.fn_specs.items[fn_id];
        const abi = out.fn_abis.items[fn_id];
        const result = switch (spec.kind) {
            .fn_item => lowerFunctionBody(gpa, ws, res, tctx, &out, spec, abi, opts, &scratch),
            .closure => lowerClosureBody(gpa, ws, res, tctx, &out, spec, abi, opts, &scratch),
            .runtime_helper => continue,
        };
        result catch |err| {
            if (err == error.OutOfMemory) return err;
            const path = ws.interner.get(ws.files.items(.path)[spec.file_id]);
            const name = if (spec.kind == .closure) "closure" else ws.interner.get(names[spec.item_id]);
            if (opts.collect_errors <= 1) {
                if (opts.print_error and !opts.json_errors)
                    std.debug.print("blaze: lower error {s} in {s}::{s}\n", .{ @errorName(err), path, name });
                return err;
            }
            if (out.diagnostics.items.len >= opts.collect_errors) continue;
            try out.addDiagnostic(gpa, .{ .kind = @errorName(err), .file = path, .fn_name = name, .line = 1, .col = 1 });
            continue;
        };
        out.module.functions.items[fn_id] = try finishBuilderFromArena(&scratch.builder, gpa);
    }
    if (out.diagnostics.items.len != 0) return out;

    // Like run mode, the test harness supplies the input path as argv[0].
    const test_path = if (out.test_fns.items.len != 0 and (out.args_iter_ty != null or out.args_os_iter_ty != null)) blk: {
        const root = ws.crates.items(.root_file)[0];
        if (root == NONE) return error.UnsupportedConstruct;
        const path = ws.interner.get(ws.files.items(.path)[root]);
        const offset = try out.module.addRodata(gpa, path);
        _ = try out.module.addRodata(gpa, "\x00");
        break :blk TestPath{ .offset = offset, .len = @intCast(path.len + 1) };
    } else null;
    for (out.test_fns.items) |*test_fn| {
        const abi = out.fn_abis.items[test_fn.fn_id];
        if (!abi.has_sret and test_path == null) continue;
        const wrapper = try emitTestEntry(gpa, tctx, abi, opts, test_path);
        test_fn.fn_id = try appendRuntimeHelper(gpa, &out, wrapper, 0, .void);
    }
    // 3. Optionally emit standalone Mach-O `_blaze_entry` wrapper calling `main()` + Darwin `SYS_exit`.
    if (opts.emit_macho_entry) {
        if (out.main_fn) |main_id| {
            const main_abi = out.fn_abis.items[main_id];
            const entry_fn = try emitMachoEntryWrapper(gpa, tctx, main_id, main_abi);
            out.entry_fn = try out.module.addFunction(gpa, entry_fn);
        }
    } else {
        out.entry_fn = out.main_fn;
    }

    return out;
}

pub fn computeFnAbiFromSpec(tctx: *const typeck.TypeContext, item_id: ItemId, fn_id: FnId, spec: *const MonoFnSpec) !FnAbi {
    const ret_ty = spec.ret_ty;
    const has_sret = tctx.isAggregate(ret_ty) or isPairType(tctx, ret_ty);
    var pcount: u8 = if (has_sret) 1 else 0;
    for (spec.params[0..spec.param_len]) |p| {
        if (p.ty == typeck.TY_VOID) continue;
        if (isPairType(tctx, p.ty)) {
            pcount += 2;
        } else {
            pcount += 1;
        }
    }
    if (pcount > max_ssa_params) return error.TooManyParams;
    const ssa_ret: IrType = if (has_sret or ret_ty == typeck.TY_VOID or ret_ty == typeck.TY_NEVER)
        .void
    else if (isPtrType(tctx, ret_ty))
        .ptr
    else
        .u64;

    return .{
        .item_id = item_id,
        .fn_id = fn_id,
        .has_sret = has_sret,
        .ret_ty = ret_ty,
        .ssa_param_count = pcount,
        .ssa_ret_type = ssa_ret,
    };
}

pub fn isPtrType(tctx: *const typeck.TypeContext, ty: TypeId) bool {
    if (ty >= tctx.types.len) return false;
    return switch (tctx.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .box_ty => !isPairType(tctx, ty),
        else => false,
    };
}

pub const TestPath = struct { offset: u32, len: u32 };

// The JIT invokes a void callback without parameters. A Result-returning
// Rust test requires a hidden return buffer and must fail when it returns Err.
pub fn emitTestEntry(gpa: Allocator, tctx: *typeck.TypeContext, abi: FnAbi, opts: LowerOptions, path: ?TestPath) !ssa.Function {
    if (abi.ssa_param_count != @intFromBool(abi.has_sret)) return error.UnsupportedConstruct;
    var b = try ssa.SsaBuilder.init(gpa, "_blaze_test_entry", &.{}, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    if (path) |p| {
        const argv = try b.stackAlloc(24, 8);
        try b.store64(argv, try b.strPtr(p.offset, p.len), 0);
        try b.store64(argv, try b.constU64(0), 8);
        try b.store64(argv, try b.constU64(0), 16); // empty envp
        const globals = try b.globalAddr(0);
        try b.store64(globals, try b.constU64(1), 0);
        try b.store64(globals, argv, 8);
    }
    if (!abi.has_sret) {
        _ = try b.call(abi.fn_id, abi.ssa_ret_type, &.{});
        try b.ret(null);
        return b.finish();
    }
    if (tctx.types.items(.tag)[abi.ret_ty] != .result_ty) return error.UnsupportedConstruct;
    const layout = tctx.layoutOf(abi.ret_ty);
    const slot = try b.stackAlloc(layout.size, layout.@"align");
    _ = try b.call(abi.fn_id, .void, &.{slot});
    const failed = try b.createBlock();
    const passed = try b.createBlock();
    try b.branch(try b.load64(slot, 0), failed, passed);
    b.switchToBlock(failed);
    try b.sealBlock(failed);
    try emitExit(&b, opts, .void, try b.constU64(101));
    b.switchToBlock(passed);
    try b.sealBlock(passed);
    try b.ret(null);
    return b.finish();
}

pub fn emitExit(b: *ssa.SsaBuilder, opts: LowerOptions, ret: IrType, exit_code: ValueId) !void {
    if (opts.mode == .sfi) {
        // Loads are not side-effect roots in SSA. Keep the guard read live
        // through a terminator, including in functions with no return value.
        const status = if (ret == .void) null else try b.bitOr(exit_code, try b.constU64(0xDEAD_0000_0000_0000));
        const guard = try b.sfiLoad64(try b.constU64(0xFFFF_FFF8));
        const zero = try b.createBlock();
        const nonzero = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, guard, try b.constU64(0)), zero, nonzero);
        b.switchToBlock(zero);
        try b.sealBlock(zero);
        try b.ret(status);
        b.switchToBlock(nonzero);
        try b.sealBlock(nonzero);
        return b.ret(status);
    }
    if (opts.test_panic_addr != 0) {
        const target = try b.constTyped(.ptr, opts.test_panic_addr);
        _ = try b.callIndirect(target, .void, &.{exit_code});
    } else if (opts.mode == .native) {
        _ = try b.syscall(1, &.{exit_code});
    }
    try b.ret(if (ret == .void) null else try b.constU64(0));
}

pub fn emitMachoEntryWrapper(gpa: Allocator, tctx: *typeck.TypeContext, main_id: FnId, main_abi: FnAbi) !ssa.Function {
    const expected_params: u8 = if (main_abi.has_sret) 1 else 0;
    if (main_abi.ssa_param_count != expected_params) return error.UnsupportedConstruct;
    // Darwin LC_MAIN passes `x0 = argc`, `x1 = argv`. Capture into `__DATA,__bss` slots 0 & 8!
    var b = try ssa.SsaBuilder.init(gpa, "_blaze_entry", &.{ .u64, .ptr }, .u64);
    defer b.deinit();

    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);

    const argc = try b.param(0);
    const argv = try b.param(1);
    const g = try b.globalAddr(0);
    try b.store64(g, argc, 0);
    try b.store64(g, argv, 8);

    const exit_code = if (main_abi.has_sret) blk: {
        const layout = tctx.layoutOf(main_abi.ret_ty);
        const sret_slot = try b.stackAlloc(@max(layout.size, 8), @max(layout.@"align", 8));
        _ = try b.call(main_id, .void, &.{sret_slot});
        if (tctx.types.items(.tag)[main_abi.ret_ty] == .result_ty) {
            const zero = try b.constU64(0);
            const failed = try b.cmp(.cmp_ne, try b.load64(sret_slot, 0), zero);
            break :blk try b.select(.u64, failed, try b.constU64(1), zero);
        }
        break :blk try b.constU64(0);
    } else if (main_abi.ssa_ret_type == .void) blk: {
        _ = try b.call(main_id, .void, &.{});
        break :blk try b.constU64(0);
    } else blk: {
        break :blk try b.call(main_id, main_abi.ssa_ret_type, &.{});
    };
    _ = try b.syscall(1, &.{exit_code}); // Darwin SYS_exit = 1
    try b.ret(exit_code);
    return b.finish();
}

// ============================================================================
// Function & Closure Body Lowerer
// ============================================================================

const BuilderArena = struct {
    slab: [128 * 1024]u8 align(16),
    fba: std.heap.FixedBufferAllocator,
    overflow: std.heap.ArenaAllocator,
    used_overflow: bool,

    fn init(self: *BuilderArena, gpa: Allocator) void {
        self.fba = std.heap.FixedBufferAllocator.init(&self.slab);
        self.overflow = std.heap.ArenaAllocator.init(gpa);
        self.used_overflow = false;
    }

    fn deinit(self: *BuilderArena) void {
        self.overflow.deinit();
    }

    fn reset(self: *BuilderArena) void {
        self.fba.reset();
        if (self.used_overflow) {
            _ = self.overflow.reset(.{ .retain_with_limit = 256 * 1024 });
            self.used_overflow = false;
        }
    }

    fn allocator(self: *BuilderArena) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free } };
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: std.mem.Alignment, ra: usize) ?[*]u8 {
        const self: *BuilderArena = @ptrCast(@alignCast(ctx));
        if (self.fba.allocator().rawAlloc(len, alignment, ra)) |ptr| return ptr;
        self.used_overflow = true;
        return self.overflow.allocator().rawAlloc(len, alignment, ra);
    }

    inline fn owner(ctx: *anyopaque, buf: []u8) Allocator {
        const self: *BuilderArena = @ptrCast(@alignCast(ctx));
        return if (self.fba.ownsPtr(buf.ptr)) self.fba.allocator() else self.overflow.allocator();
    }

    fn resize(ctx: *anyopaque, buf: []u8, alignment: std.mem.Alignment, len: usize, ra: usize) bool {
        return owner(ctx, buf).rawResize(buf, alignment, len, ra);
    }

    fn remap(ctx: *anyopaque, buf: []u8, alignment: std.mem.Alignment, len: usize, ra: usize) ?[*]u8 {
        return owner(ctx, buf).rawRemap(buf, alignment, len, ra);
    }

    fn free(ctx: *anyopaque, buf: []u8, alignment: std.mem.Alignment, ra: usize) void {
        owner(ctx, buf).rawFree(buf, alignment, ra);
    }
};

pub fn finishBuilderFromArena(b: *ssa.SsaBuilder, gpa: Allocator) !ssa.Function {
    // Switching to the current block flushes pending stores on the scratch allocator.
    b.switchToBlock(b.current_block);
    for (0..b.blocks.items.len) |i| {
        if (!b.blocks.items[i].sealed) try b.sealBlock(@intCast(i));
    }
    // finish now only needs independent temporaries and durable output storage.
    const saved = b.allocator;
    b.allocator = gpa;
    defer b.allocator = saved;
    return b.finish();
}

const FnScratch = struct {
    arena: *BuilderArena,
    builder: ssa.SsaBuilder = undefined,
    lists: FnLists = .{},

    fn exchange(self: *FnScratch, lowerer: *FnLowerer) void {
        std.mem.swap(ssa.SsaBuilder, &self.builder, &lowerer.b);
        self.lists.exchange(lowerer);
    }

    fn deinit(self: *FnScratch, gpa: Allocator) void {
        self.lists.deinit(gpa);
    }
};

const FnLists = struct {
    node_stack: @FieldType(FnLowerer, "node_stack") = .empty,
    locals: @FieldType(FnLowerer, "locals") = .empty,
    use_aliases: @FieldType(FnLowerer, "use_aliases") = .empty,
    local_glob_enums: @FieldType(FnLowerer, "local_glob_enums") = .empty,
    loops: @FieldType(FnLowerer, "loops") = .empty,
    held_locks: @FieldType(FnLowerer, "held_locks") = .empty,
    iterators: @FieldType(FnLowerer, "iterators") = .empty,
    adapters: @FieldType(FnLowerer, "adapters") = .empty,
    mutated_locals: std.AutoHashMapUnmanaged(SymId, void) = .empty,
    slot_locals: @FieldType(FnLowerer, "slot_locals") = .empty,

    fn exchange(self: *FnLists, lowerer: *FnLowerer) void {
        inline for (comptime std.meta.fieldNames(FnLists)) |field_name| {
            std.mem.swap(@FieldType(FnLists, field_name), &@field(self, field_name), &@field(lowerer, field_name));
            @field(self, field_name).clearRetainingCapacity();
        }
    }

    fn deinit(self: *FnLists, gpa: Allocator) void {
        inline for (comptime std.meta.fieldNames(FnLists)) |field_name|
            @field(self, field_name).deinit(gpa);
    }
};

pub const FnLowerer = struct {
    pub const ConstFrame = struct {
        item: ItemId,
        previous: ?*const ConstFrame,
    };

    thread_scope: ?*ThreadScope = null,
    active_const: ?*const ConstFrame = null,
    table_arena: ?ValueId = null,
    // Only accept locks whose lexical release point is known.
    lock_binding: NodeIndex = parser.null_node,
    lock_probe: NodeIndex = parser.null_node,
    held_locks: std.ArrayListUnmanaged(struct { slot: ValueId, delta: ValueId = NONE, atomic: bool = false, depth: usize, binding: ?usize, file_offset: ?u32 = null, drop_item: ?ItemId = null, drop_ty: TypeId = typeck.TY_VOID }) = .empty,
    reported_location: bool = false,
    iterators: std.AutoHashMapUnmanaged(ValueId, IterSpec) = .empty,
    adapters: std.ArrayListUnmanaged(Adapter) = .empty,
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    opts: LowerOptions,
    // TY_ERROR also denotes an uninferred payload. Only propagate poison after
    // this function has actually recovered a diagnostic.
    recovering: bool = false,

    file_id: FileId,
    scope: resolve.ScopeId = 0,
    item_id: ItemId,
    closure_body: NodeIndex = parser.null_node,
    self_ty: TypeId,
    subst: typeck.TypeSubst,
    abi: FnAbi,

    b: ssa.SsaBuilder,
    alloca_blk: BlockId,
    body_entry: BlockId,
    sret_ptr: ValueId = NONE,
    next_var_id: VarId = 0,

    locals: std.ArrayListUnmanaged(LocalBinding) = .empty,
    local_glob_enums: std.ArrayListUnmanaged(TypeId) = .empty,
    use_aliases: resolve.UseAliases = .empty,
    macro_ast: ?*const parser.Ast = null,
    inline_exit: ?*InlineExit = null,
    iterator_caller: ?*IteratorFrame = null,
    loops: std.ArrayListUnmanaged(LoopCtx) = .empty,
    node_stack: std.ArrayListUnmanaged(NodeIndex) = .empty,
    /// Captured and explicitly borrowed locals need stable stack addresses.
    mutated_locals: std.AutoHashMapUnmanaged(SymId, void) = .empty,
    slot_locals: std.AutoHashMapUnmanaged(SymId, void) = .empty,

    last_err_kind: ?[]const u8 = null,
    last_err_symbol: ?[]const u8 = null,
    last_err_node: NodeIndex = parser.null_node,
    last_err_msg: ?[]const u8 = null,

    pub fn noteError(self: *FnLowerer, kind: []const u8, symbol: []const u8, node: NodeIndex, msg: []const u8) void {
        if (self.last_err_kind != null) return;
        self.last_err_kind = kind;
        self.last_err_symbol = symbol;
        self.last_err_node = node;
        self.last_err_msg = msg;
    }

    pub fn clearNotedError(self: *FnLowerer) void {
        self.last_err_kind = null;
        self.last_err_symbol = null;
        self.last_err_node = parser.null_node;
        self.last_err_msg = null;
    }

    pub fn poisonVal(self: *FnLowerer) Allocator.Error!Val {
        const z = if (self.isTerminated()) NONE else try self.b.constU64(0);
        return .{ .kind = .scalar, .ty = typeck.TY_ERROR, .val = z };
    }

    fn diagnostic(self: *FnLowerer, err: anyerror, fallback_node: NodeIndex) Diagnostic {
        const node = if (self.last_err_node != parser.null_node) self.last_err_node else fallback_node;
        const nodes = self.ast().nodes;
        const starts = self.lexed().tokens.items(.start);
        const tok = if (node < nodes.len) nodes.items(.main_tok)[node] else NONE;
        const before = self.src()[0..if (tok < starts.len) starts[tok] else 0];
        const start = if (std.mem.lastIndexOfScalar(u8, before, '\n')) |i| i + 1 else 0;
        return .{
            .kind = self.last_err_kind orelse @errorName(err),
            .symbol = self.last_err_symbol orelse if (node < nodes.len) @tagName(nodes.items(.tag)[node]) else "",
            .file = self.ws.interner.get(self.ws.files.items(.path)[self.file_id]),
            .fn_name = if (self.item_id < self.res.items.len) self.ws.interner.get(self.res.items.items(.name)[self.item_id]) else "closure",
            .line = @intCast(1 + std.mem.countScalar(u8, before, '\n')),
            .col = @intCast(before.len - start + 1),
            .message = self.last_err_msg orelse "",
        };
    }

    pub fn recordSingleError(self: *FnLowerer, err: anyerror, fallback_node: NodeIndex) void {
        if (!self.opts.json_errors or self.opts.collect_errors > 1 or self.out.reported_single) return;
        std.debug.print("{f}\n", .{std.json.fmt(self.diagnostic(err, fallback_node), .{})});
        self.out.reported_single = true;
    }

    pub fn recordRecoveredError(self: *FnLowerer, err: anyerror, fallback_node: NodeIndex) Allocator.Error!bool {
        self.recordSingleError(err, fallback_node);
        if (err == error.OutOfMemory or self.opts.collect_errors <= 1 or self.out.diagnostics.items.len >= self.opts.collect_errors) return false;
        const diag = self.diagnostic(err, fallback_node);
        self.clearNotedError();
        try self.out.addDiagnostic(self.gpa, diag);
        self.recovering = true;
        return true;
    }

    pub fn deinit(self: *FnLowerer) void {
        self.b.deinit();
        inline for (comptime std.meta.fieldNames(FnLists)) |field_name|
            @field(self, field_name).deinit(self.gpa);
    }

    pub inline fn ast(self: *const FnLowerer) *const parser.Ast {
        return self.macro_ast orelse &self.ws.files.items(.ast)[self.file_id];
    }

    pub inline fn lexed(self: *const FnLowerer) *const lexer.LexResult {
        return &self.ws.files.items(.lexed)[self.file_id];
    }

    pub inline fn src(self: *const FnLowerer) []const u8 {
        return self.ws.files.items(.src)[self.file_id];
    }

    pub inline fn tokSlice(self: *const FnLowerer, tok: u32) []const u8 {
        return resolve.tokText(self.src(), self.lexed(), tok);
    }

    // Report the innermost failing node while its macro AST and file are active.
    pub fn reportLocation(self: *FnLowerer, node: NodeIndex) void {
        if (!self.opts.print_error or self.reported_location or node == parser.null_node) return;
        const nodes = self.ast().nodes;
        const tok = nodes.items(.main_tok)[node];
        const starts = self.lexed().tokens.items(.start);
        if (tok >= starts.len) return;
        const before = self.src()[0..starts[tok]];
        const line = 1 + std.mem.countScalar(u8, before, '\n');
        const start = if (std.mem.lastIndexOfScalar(u8, before, '\n')) |i| i + 1 else 0;
        const path = self.ws.interner.get(self.ws.files.items(.path)[self.file_id]);
        std.debug.print("{s}:{d}:{d}: {s} at `{s}`\n", .{
            path, line, before.len - start + 1, @tagName(nodes.items(.tag)[node]), self.tokSlice(tok),
        });
        self.reported_location = true;
    }

    pub inline fn isTerminated(self: *const FnLowerer) bool {
        return self.b.blocks.items[self.b.current_block].terminated;
    }

    pub fn allocVarId(self: *FnLowerer) VarId {
        const id = self.next_var_id;
        self.next_var_id += 1;
        return id;
    }

    /// Emits a `stack_alloc` into block 0 (`alloca_blk`) so it strictly dominates every
    /// instruction in the function and never grows the stack inside loops.
    pub fn emitEntryAlloca(self: *FnLowerer, size_bytes: u32, alignment: u32) !ValueId {
        const saved = self.b.current_block;
        self.b.switchToBlock(self.alloca_blk);
        const slot = try self.b.stackAlloc(@max(size_bytes, 8), @max(alignment, 8));
        self.b.switchToBlock(saved);
        return slot;
    }

    pub fn lookupLocal(self: *const FnLowerer, name: SymId) ?LocalBinding {
        const index = self.localIndex(name) orelse return null;
        return self.locals.items[index];
    }

    pub fn localIndex(self: *const FnLowerer, name: SymId) ?usize {
        var i = self.locals.items.len;
        while (i > 0) {
            i -= 1;
            if (self.locals.items[i].name == name) return i;
        }
        return null;
    }

    pub fn localSubst(self: *const FnLowerer) typeck.TypeSubst {
        return substWithUses(self.subst, &self.use_aliases);
    }

    pub fn lookupBlockUse(self: *const FnLowerer, sym: SymId) ?ItemId {
        return self.localSubst().lookupBlockUse(sym);
    }

    pub fn isUnitStruct(self: *const FnLowerer, item: ItemId) bool {
        if (self.res.items.items(.kind)[item] != .struct_def) return false;
        const fi = self.res.items.items(.file_id)[item];
        const node = self.res.items.items(.ast_node)[item];
        return self.ws.files.items(.ast)[fi].unit_structs.contains(node);
    }

    pub fn lookupScopedConst(self: *const FnLowerer, sym: SymId) ?ItemId {
        if (self.lookupBlockUse(sym)) |id| {
            const k = self.res.items.items(.kind)[id];
            return if (k == .const_def or k == .static_def) id else null;
        }
        if (self.scope != 0) {
            if (self.res.lookupInScope(self.scope, sym)) |id| {
                const k = self.res.items.items(.kind)[id];
                if (k == .const_def or k == .static_def) return id;
                if (self.isUnitStruct(id)) return null;
            }
        }
        if (self.file_id < self.res.file_scopes.items.len) {
            const fscope = self.res.file_scopes.items[self.file_id];
            if (self.res.lookupInScope(fscope, sym)) |id| {
                const k = self.res.items.items(.kind)[id];
                if (k == .const_def or k == .static_def) return id;
                if (self.isUnitStruct(id)) return null;
            }
        }
        return self.res.lookupConst(sym);
    }

    pub fn lookupScopedEnumVariant(self: *const FnLowerer, sym: SymId) ?struct { enum_ty: TypeId, vloc: typeck.EnumVariantLoc } {
        if (self.lookupBlockUse(sym)) |item| {
            if (self.isUnitStruct(item)) return null;
        }
        var i = self.local_glob_enums.items.len;
        while (i > 0) {
            i -= 1;
            const ty = self.local_glob_enums.items[i];
            if (self.tctx.lookupEnumVariant(ty, sym)) |loc| return .{ .enum_ty = ty, .vloc = loc };
        }
        const scopes_to_check = [_]resolve.ScopeId{
            self.scope,
            if (self.file_id < self.res.file_scopes.items.len) self.res.file_scopes.items[self.file_id] else 0,
        };
        for (scopes_to_check) |sc| {
            if (sc == 0) continue;
            if (self.res.lookupInScope(sc, sym)) |item| {
                if (self.isUnitStruct(item)) return null;
            }
            for (self.res.enumGlobsInScope(sc)) |enum_item| {
                const ety = self.tctx.item_to_type.get(enum_item) orelse continue;
                if (self.tctx.lookupEnumVariant(ety, sym)) |vloc| {
                    return .{ .enum_ty = ety, .vloc = vloc };
                }
            }
        }
        return null;
    }

    pub fn maskToWidth(self: *FnLowerer, val: ValueId, ty: TypeId) !ValueId {
        return switch (ty) {
            typeck.TY_BOOL => self.b.bitAnd(val, try self.b.constU64(1)),
            typeck.TY_U8 => self.b.bitAnd(val, try self.b.constU64(0xFF)),
            typeck.TY_U16 => self.b.bitAnd(val, try self.b.constU64(0xFFFF)),
            typeck.TY_U32 => self.b.bitAnd(val, try self.b.constU64(0xFFFF_FFFF)),
            else => val,
        };
    }

    pub fn signExtendFromType(self: *FnLowerer, val: ValueId, src_ty: TypeId) !ValueId {
        return switch (src_ty) {
            typeck.TY_I8, typeck.TY_ORDERING => blk: {
                const sh = try self.b.constU64(56);
                break :blk try self.b.asr(try self.b.shl(val, sh), sh);
            },
            typeck.TY_I16 => blk: {
                const sh = try self.b.constU64(48);
                break :blk try self.b.asr(try self.b.shl(val, sh), sh);
            },
            typeck.TY_I32 => blk: {
                const sh = try self.b.constU64(32);
                break :blk try self.b.asr(try self.b.shl(val, sh), sh);
            },
            else => val,
        };
    }

    fn rememberBinding(self: *FnLowerer, value: ValueId, len: ValueId) void {
        const loc = &self.locals.items[self.locals.items.len - 1];
        if (value == NONE or (loc.kind != .scalar_var and len == NONE) or self.mutated_locals.contains(loc.name)) return;
        loc.immutable_val = value;
        loc.immutable_len = len;
    }

    pub fn readLocal(self: *FnLowerer, loc: LocalBinding) !Val {
        if (loc.iterator_handle) |ptr| return .{ .kind = .scalar, .ty = loc.ty, .val = ptr };
        if (loc.ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = loc.ty };
        return switch (loc.kind) {
            .scalar_var => if (loc.immutable_val != NONE) .{ .kind = .scalar, .ty = loc.ty, .val = loc.immutable_val } else .{
                .kind = .scalar,
                .ty = loc.ty,
                .val = try self.b.readVar(loc.slot_a, self.b.current_block),
            },
            .scalar_slot => .{
                .kind = .scalar,
                .ty = loc.ty,
                .val = try self.b.load64(loc.slot_a, 0),
            },
            .agg_slot => .{
                .kind = .agg_ptr,
                .ty = loc.ty,
                .val = loc.slot_a,
                .pending_stride = loc.pending_stride,
            },
            .slice_var, .dyn_var, .int128_var => if (loc.immutable_val != NONE and loc.immutable_len != NONE) .{ .kind = pairKind(self.tctx, loc.ty), .ty = loc.ty, .val = loc.immutable_val, .len = loc.immutable_len } else .{
                .kind = pairKind(self.tctx, loc.ty),
                .ty = loc.ty,
                .val = try self.b.readVar(loc.slot_a, self.b.current_block),
                .len = try self.b.readVar(loc.slot_b, self.b.current_block),
            },
            .slice_slot, .dyn_slot, .int128_slot => .{
                .kind = pairKind(self.tctx, loc.ty),
                .ty = loc.ty,
                .val = try self.b.load64(loc.slot_a, 0),
                .len = try self.b.load64(loc.slot_a, 8),
            },
        };
    }

    // Follow thin references until the target or a built-in unsizing step.
    // Each user-defined step can return a pointer unrelated to the receiver.
    pub fn coerceReference(self: *FnLowerer, input: Val, ty: TypeId) anyerror!Val {
        if (self.recovering and input.ty == typeck.TY_ERROR) return self.poisonVal();
        if (input.ty == ty) return input;
        if (ty >= self.tctx.types.len or self.tctx.isFatDyn(ty)) return input;
        const target = self.tctx.types.items(.tag)[ty];
        const mutable = target == .ref_mut;
        if (!mutable and target != .ref_imm and ty != typeck.TY_SLICE_U8) return input;

        var v = input;
        var steps: usize = 0;
        while (v.ty != ty and (v.kind == .scalar or v.kind == .slice)) {
            const source = self.tctx.types.items(.tag)[v.ty];
            if (mutable and (source == .ref_imm or v.ty == typeck.TY_SLICE_U8))
                return error.UnsupportedConstruct;
            if (v.kind == .slice) break;
            if (source != .ref_imm and source != .ref_mut) break;
            const inner = self.tctx.derefType(v.ty);
            if (self.tctx.isManuallyDrop(inner) and self.tctx.derefType(ty) != inner) {
                v.ty = try self.tctx.internRef(self.gpa, self.tctx.types.items(.a)[inner], mutable);
                continue;
            }
            // Only unresolved zero-length arrays can acquire an element type
            // here. Rebuild the dangling pointer with the target alignment.
            if (self.tctx.types.items(.tag)[inner] == .array and self.tctx.types.items(.b)[inner] == 0 and
                self.tctx.types.items(.a)[inner] == typeck.TY_ERROR)
            {
                const dst = self.tctx.derefType(ty);
                const elem = self.arrayElemHint(ty);
                if (elem != typeck.TY_ERROR and dst != typeck.TY_STR and
                    (self.tctx.isFatSlice(ty) or (self.tctx.types.items(.tag)[dst] == .array and self.tctx.types.items(.b)[dst] == 0)))
                {
                    const data = try self.b.constU64(self.tctx.layoutOf(elem).@"align");
                    if (self.tctx.isFatSlice(ty))
                        return .{ .kind = .slice, .ty = ty, .val = data, .len = try self.b.constU64(0) };
                    return .{ .kind = .scalar, .ty = ty, .val = data };
                }
            }
            if (self.tctx.isDstRef(ty) and self.tctx.types.items(.tag)[inner] == .struct_ty) {
                const dst = self.tctx.derefType(ty);
                if (receiverItem(self.tctx, inner) != receiverItem(self.tctx, dst)) return error.UnsupportedConstruct;
                const tail = self.tctx.sliceTail(dst) orelse return error.UnsupportedConstruct;
                for (0..tail.index) |i| {
                    const src_field = self.tctx.lookupStructFieldByIndex(inner, @intCast(i)) orelse return error.UnsupportedConstruct;
                    const dst_field = self.tctx.lookupStructFieldByIndex(dst, @intCast(i)) orelse return error.UnsupportedConstruct;
                    if (src_field.ty != dst_field.ty or src_field.offset != dst_field.offset) return error.UnsupportedConstruct;
                }
                const array = self.tctx.lookupStructFieldByIndex(inner, tail.index) orelse return error.UnsupportedConstruct;
                if (array.offset != tail.offset or self.tctx.types.items(.tag)[array.ty] != .array or
                    self.tctx.types.items(.a)[array.ty] != self.tctx.types.items(.a)[tail.ty]) return error.UnsupportedConstruct;
                return .{ .kind = .slice, .ty = ty, .val = v.val, .len = try self.b.constU64(self.tctx.types.items(.b)[array.ty]) };
            }
            if (inner == self.tctx.derefType(ty) and ty != typeck.TY_SLICE_U8) {
                v.ty = ty;
                return v;
            }
            switch (self.tctx.types.items(.tag)[inner]) {
                .array, .vec_ty, .string_ty, .cow_ty => {
                    if (mutable and self.tctx.types.items(.tag)[inner] == .cow_ty)
                        return error.UnsupportedConstruct;
                    break;
                },
                .struct_ty, .box_ty, .ref_imm, .ref_mut => {},
                else => break,
            }
            if (steps == 8) return error.UnsupportedConstruct;
            v = try self.derefPayload(v.val, inner, mutable);
            steps += 1;
        }
        if (steps != 0 and v.ty != ty and !self.tctx.isFatSlice(ty)) return error.UnsupportedConstruct;
        return v;
    }

    pub fn coercePair(self: *FnLowerer, original: Val, ty: TypeId) anyerror!Val {
        if (original.ty == ty and original.kind == .scalar and isSimpleScalarPrim(ty)) return original;
        if (self.recovering and original.ty == typeck.TY_ERROR) return self.poisonVal();
        const v = try self.coerceReference(original, ty);
        if (v.kind == .void_val or v.ty == ty and isPairKind(v.kind)) return v;
        // Consume local adapters while their closure bindings are still in scope.
        if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .vec_ty and
            self.tctx.types.items(.b)[ty] == 1 and (self.iterators.contains(v.val) or self.storedIterator(v.ty) != null))
            return self.iteratorArgument(v, self.bufferElem(ty));
        const function_pointer = ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .fn_ptr and
            self.tctx.types.items(.tag)[v.ty] == .closure_ty;
        if (function_pointer or (self.tctx.isFatDyn(ty) and self.tctx.types.items(.tag)[self.tctx.derefType(ty)] == .dyn_callable)) {
            const source_kind = self.tctx.types.items(.tag)[v.ty];
            const target_kind = self.tctx.types.items(.tag)[ty];
            if (!function_pointer and source_kind != target_kind and !(target_kind == .ref_imm and source_kind == .ref_mut)) return error.UnsupportedConstruct;
            if (target_kind == .box_ty and self.tctx.types.items(.b)[v.ty] != self.tctx.types.items(.b)[ty])
                return error.UnsupportedConstruct;
            const source_tag = self.tctx.types.items(.tag)[self.tctx.derefType(v.ty)];
            if (source_tag == .dyn_callable) {
                // A handle and a boxed Fn can share an ABI without sharing a nominal type.
                const source_sym = self.tctx.dynTraitSym(v.ty) orelse return error.UnsupportedConstruct;
                const target_sym = self.tctx.dynTraitSym(ty) orelse return error.UnsupportedConstruct;
                if (source_sym != target_sym and
                    (std.mem.eql(u8, self.ws.interner.get(source_sym), typeck.TypeContext.join_handle_name) or
                        std.mem.eql(u8, self.ws.interner.get(target_sym), typeck.TypeContext.join_handle_name)))
                    return error.UnsupportedConstruct;
                if (v.kind != .dyn_obj) return error.UnsupportedConstruct;
                const rows = self.tctx.types.items(.a);
                if (rows[self.tctx.derefType(v.ty)] != rows[self.tctx.derefType(ty)]) return error.UnsupportedConstruct;
                return .{ .kind = .dyn_obj, .ty = ty, .val = v.val, .len = v.len };
            }
            const signature = if (function_pointer) ty else self.tctx.types.items(.a)[self.tctx.derefType(ty)];
            if (source_tag == .fn_ptr and (source_kind == .ref_imm or source_kind == .ref_mut)) {
                if (self.tctx.derefType(v.ty) != signature) return error.UnsupportedConstruct;
                // A null environment requests the ordinary function ABI.
                return .{ .kind = .dyn_obj, .ty = ty, .val = try self.b.constU64(0), .len = try self.b.load64(v.val, 0) };
            }
            if (source_tag != .closure_ty) return error.UnsupportedConstruct;
            const start = self.tctx.types.items(.a)[signature];
            const count = self.tctx.types.items(.b)[signature];
            if (count >= max_params) return error.TooManyParams;
            var inputs: [max_params]TypeId = undefined;
            @memcpy(inputs[0..count], self.tctx.extra_types.items[start + 1 .. start + 1 + count]);
            const closure_id = self.tctx.types.items(.a)[self.tctx.derefType(v.ty)];
            const record = self.out.closures.items[closure_id];
            const syntax = record.macro_ast orelse &self.ws.files.items(.ast)[record.file_id];
            if (syntax.closureInfo(record.node).param_count != count) return error.UnsupportedConstruct;
            const target = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, closure_id, inputs[0..count], self.tctx.extra_types.items[start], if (function_pointer) .function_pointer else .environment);
            const first: usize = @intFromBool(!function_pointer);
            for (inputs[0..count], first..) |input, i| {
                if (self.out.fn_specs.items[target].params[i].ty != input) return error.UnsupportedConstruct;
            }
            if (function_pointer) return .{ .kind = .scalar, .ty = ty, .val = try self.b.fnPtr(target) };
            return .{ .kind = .dyn_obj, .ty = ty, .val = v.val, .len = try self.b.fnPtr(target) };
        }
        if (v.kind == .slice and self.tctx.isFatSlice(ty)) {
            // Unsizing belongs at each element store. Reinterpreting an
            // existing slice cannot change its stride or its vtable slots.
            const expected = self.tctx.sliceElemType(ty) orelse return error.UnsupportedConstruct;
            const actual = self.tctx.sliceElemType(v.ty) orelse return error.UnsupportedConstruct;
            if (self.tctx.isFatSlice(expected) != self.tctx.isFatSlice(actual)) return error.UnsupportedConstruct;
            if ((self.tctx.isFatDyn(expected) or self.tctx.isFatDyn(actual)) and expected != actual)
                return error.UnsupportedConstruct;
            return v;
        }
        // A borrowed aggregate occupies one pointer slot. Copying the first
        // word of its payload into that slot would turn data into an address.
        if (v.kind == .agg_ptr and ty < self.tctx.types.len and !self.tctx.isFatDyn(ty) and
            (self.tctx.types.items(.tag)[ty] == .ref_imm or self.tctx.types.items(.tag)[ty] == .ref_mut) and
            self.tctx.derefType(ty) == v.ty)
            return .{ .kind = .scalar, .ty = ty, .val = v.val };
        if (self.tctx.isFatSlice(ty) and (v.kind == .scalar or v.kind == .agg_ptr)) {
            const inner = self.tctx.derefType(v.ty);
            // A reference to a slice descriptor already points at the pair.
            if (inner != v.ty and inner == ty and v.kind == .scalar) return self.emitLoadTyped(v.val, 0, ty);
            if (inner < self.tctx.types.len and (self.tctx.types.items(.tag)[inner] == .array or
                self.tctx.types.items(.tag)[inner] == .vec_ty or self.tctx.types.items(.tag)[inner] == .string_ty or
                self.tctx.types.items(.tag)[inner] == .cow_ty))
            {
                var view = try self.coerceToByteSlice(v);
                if (self.tctx.sliceElemType(ty) != self.tctx.sliceElemType(view.ty) or
                    (self.tctx.derefType(ty) == typeck.TY_STR and self.tctx.types.items(.tag)[inner] != .string_ty and
                        self.tctx.derefType(view.ty) != typeck.TY_STR)) return error.UnsupportedConstruct;
                view.ty = ty;
                return view;
            }
        }
        if (self.tctx.isInt128(ty)) return self.widen(v, ty);
        if (self.tctx.isFatDyn(ty)) return self.coerceToDynTrait(v, ty);
        return v;
    }

    pub fn bindVal(self: *FnLowerer, name: SymId, input: Val, declared_ty: TypeId) !void {
        if (self.recovering and input.ty == typeck.TY_ERROR) {
            if (name == .empty) return;
            const vid = self.allocVarId();
            const z = try self.poisonVal();
            try self.b.writeVar(vid, self.b.current_block, z.val);
            try self.locals.append(self.gpa, .{ .name = name, .kind = .scalar_var, .ty = typeck.TY_ERROR, .slot_a = vid });
            return;
        }
        const val = try self.coercePair(input, declared_ty);
        if (name == .empty) return;
        const eff_ty = if (declared_ty != typeck.TY_ERROR and declared_ty != typeck.TY_VOID) declared_ty else val.ty;
        const needs_slot = self.slot_locals.contains(name) or self.tctx.types.items(.tag)[eff_ty] == .box_ty;

        switch (val.kind) {
            .slice, .int128, .dyn_obj => {
                if (needs_slot) {
                    const slot = try self.emitEntryAlloca(16, 8);
                    try self.b.store64(slot, val.val, 0);
                    try self.b.store64(slot, val.len, 8);
                    try self.locals.append(self.gpa, .{
                        .name = name,
                        .kind = pairLocal(self.tctx, eff_ty, true),
                        .ty = eff_ty,
                        .slot_a = slot,
                    });
                } else {
                    const pv = self.allocVarId();
                    const lv = self.allocVarId();
                    try self.b.writeVar(pv, self.b.current_block, val.val);
                    try self.b.writeVar(lv, self.b.current_block, val.len);
                    try self.locals.append(self.gpa, .{
                        .name = name,
                        .kind = pairLocal(self.tctx, eff_ty, false),
                        .ty = eff_ty,
                        .slot_a = pv,
                        .slot_b = lv,
                    });
                    self.rememberBinding(val.val, val.len);
                }
            },
            .agg_ptr => {
                // Copy aggregate into a dedicated local stack slot so mutations don't alias temporaries,
                // unless `val.val` is already an unowned fresh temporary `stack_alloc` (NRVO copy elision).
                const layout = self.tctx.layoutOf(eff_ty);
                const can_elide = blk: {
                    if (val.val >= self.b.insts.len) break :blk false;
                    if (self.b.insts.items(.op)[val.val] != .stack_alloc) break :blk false;
                    if (self.b.insts.items(.lhs)[val.val] < layout.size) break :blk false;
                    for (self.locals.items) |loc| {
                        if (loc.slot_a == val.val or loc.slot_b == val.val) break :blk false;
                    }
                    break :blk true;
                };
                const slot = if (can_elide) val.val else blk: {
                    const s = try self.emitEntryAlloca(layout.size, layout.@"align");
                    try self.emitStoreTyped(s, 0, eff_ty, val);
                    break :blk s;
                };
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = .agg_slot,
                    .ty = eff_ty,
                    .slot_a = slot,
                    .pending_stride = val.pending_stride,
                });
            },
            .scalar => {
                if (needs_slot) {
                    const slot = try self.emitEntryAlloca(8, 8);
                    try self.b.store64(slot, val.val, 0);
                    try self.locals.append(self.gpa, .{
                        .name = name,
                        .kind = .scalar_slot,
                        .ty = eff_ty,
                        .slot_a = slot,
                    });
                } else {
                    const vid = self.allocVarId();
                    try self.b.writeVar(vid, self.b.current_block, val.val);
                    try self.locals.append(self.gpa, .{
                        .name = name,
                        .kind = .scalar_var,
                        .ty = eff_ty,
                        .slot_a = vid,
                    });
                    self.rememberBinding(val.val, NONE);
                }
                // A load or loop phi has a different SSA id than the borrowed cursor.
                if (self.iterators.contains(val.val)) self.locals.items[self.locals.items.len - 1].iterator_handle = val.val;
            },
            .void_val => {
                const vid = self.allocVarId();
                const z = try self.b.constU64(0);
                try self.b.writeVar(vid, self.b.current_block, z);
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = .scalar_var,
                    .ty = eff_ty,
                    .slot_a = vid,
                });
            },
        }
    }

    pub fn emitCopyBytes(self: *FnLowerer, dst_ptr: ValueId, src_ptr: ValueId, size_bytes: u32) !void {
        var off: u32 = 0;
        if (size_bytes > 128 and self.b.current_block != self.alloca_blk) {
            off = size_bytes & ~@as(u32, 7);
            const b = &self.b;
            const loop = try b.createBlock();
            const done = try b.createBlock();
            const cursor = self.allocVarId();
            const end = try b.constU64(off);
            const step = try b.constU64(8);
            try b.writeVar(cursor, b.current_block, try b.constU64(0));
            try b.jump(loop);
            b.switchToBlock(loop);
            const index = try b.readVar(cursor, loop);
            const word = try b.load64(try b.gep(src_ptr, index, 1), 0);
            try b.store64(try b.gep(dst_ptr, index, 1), word, 0);
            const next = try b.add(index, step);
            try b.writeVar(cursor, loop, next);
            try b.branch(try b.cmp(.cmp_ult, next, end), loop, done);
            try b.sealBlock(loop);
            b.switchToBlock(done);
            try b.sealBlock(done);
        }
        while (size_bytes - off >= 8) : (off += 8) {
            const w = try self.b.load64(src_ptr, off);
            try self.b.store64(dst_ptr, w, off);
        }
        while (size_bytes - off >= 4) : (off += 4) {
            const w = try self.b.load32(src_ptr, off);
            try self.b.store32(dst_ptr, w, off);
        }
        while (off < size_bytes) : (off += 1) {
            const w = try self.b.load8(src_ptr, off);
            try self.b.store8(dst_ptr, w, off);
        }
    }

    inline fn scalarSize(ty: TypeId) u32 {
        return switch (ty) {
            typeck.TY_BOOL, typeck.TY_U8, typeck.TY_I8 => 1,
            typeck.TY_U16, typeck.TY_I16 => 2,
            typeck.TY_U32, typeck.TY_I32, typeck.TY_CHAR, typeck.TY_F32 => 4,
            typeck.TY_U64, typeck.TY_I64, typeck.TY_USIZE, typeck.TY_ISIZE, typeck.TY_F64 => 8,
            else => 0,
        };
    }

    inline fn isSimpleScalarPrim(ty: TypeId) bool {
        return scalarSize(ty) != 0;
    }

    pub fn emitLoadTyped(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId) !Val {
        if (isSimpleScalarPrim(ty)) {
            const v = try self.loadScalar(ptr, offset, ty, scalarSize(ty));
            return .{ .kind = .scalar, .ty = ty, .val = try self.signExtendFromType(v, ty) };
        }
        if (isPairType(self.tctx, ty)) {
            const p = try self.b.load64(ptr, offset);
            const l = try self.b.load64(ptr, offset + 8);
            return .{ .kind = pairKind(self.tctx, ty), .ty = ty, .val = p, .len = l };
        }
        if (self.tctx.isAggregate(ty)) {
            const sub_ptr = if (offset == 0) ptr else blk: {
                const off_v = try self.b.constU64(offset);
                break :blk try self.b.gep(ptr, off_v, 1);
            };
            return .{ .kind = .agg_ptr, .ty = ty, .val = sub_ptr };
        }
        const v = try self.loadScalar(ptr, offset, ty, self.tctx.layoutOf(ty).size);
        const scalar_ty = if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .enum_ty)
            self.tctx.enums.items(.unit_ty)[self.tctx.types.items(.a)[ty]]
        else
            ty;
        const extended = if (self.tctx.isSigned(scalar_ty)) try self.signExtendFromType(v, scalar_ty) else v;
        return .{ .kind = .scalar, .ty = ty, .val = extended };
    }

    inline fn loadScalar(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId, size: u32) !ValueId {
        return switch (size) {
            0 => try self.b.constU64(0),
            1 => try self.b.load8(ptr, offset),
            2 => blk: {
                const b0 = try self.b.load8(ptr, offset);
                const b1 = try self.b.load8(ptr, offset + 1);
                const s8 = try self.b.constU64(8);
                break :blk try self.b.bitOr(b0, try self.b.shl(b1, s8));
            },
            4 => if (ty == typeck.TY_F32) try self.expandF32(try self.b.load32(ptr, offset)) else try self.b.load32(ptr, offset),
            else => try self.b.load64(ptr, offset),
        };
    }

    // A typed aggregate load still points into the source. Preserve its bytes
    // before a subsequent store can overwrite them.
    pub fn emitSnapshot(self: *FnLowerer, ptr: ValueId, ty: TypeId) !Val {
        var value = try self.emitLoadTyped(ptr, 0, ty);
        if (value.kind == .agg_ptr) {
            const layout = self.tctx.layoutOf(ty);
            value.val = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
            try self.emitCopyBytes(value.val, ptr, layout.size);
        }
        return value;
    }

    pub fn emitStoreTyped(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId, input: Val) !void {
        if (input.kind == .scalar and input.ty == ty and isSimpleScalarPrim(ty)) return self.storeScalar(ptr, offset, ty, input.val, scalarSize(ty));
        const val = try self.coercePair(input, ty);
        if (isPairKind(val.kind)) {
            try self.b.store64(ptr, val.val, offset);
            try self.b.store64(ptr, val.len, offset + 8);
            return;
        }
        if (val.kind == .agg_ptr) {
            // Never copy the leading bytes of an aggregate into a pointer slot.
            if (isPtrType(self.tctx, ty) or isPairType(self.tctx, ty)) return error.UnsupportedConstruct;
            const layout = self.tctx.layoutOf(ty);
            const dst = if (offset == 0) ptr else blk: {
                const off_v = try self.b.constU64(offset);
                break :blk try self.b.gep(ptr, off_v, 1);
            };
            if (offset == 0 and ty == val.ty) {
                if (self.iterators.get(val.val)) |spec| try self.iterators.put(self.gpa, dst, spec);
            }
            if (dst == val.val) return;
            for (self.held_locks.items) |held| {
                if (held.slot == dst) {
                    if (held.file_offset) |off| try runtime_helpers.closeOwned(&self.b, dst, off);
                }
            }
            try self.emitCopyBytes(dst, val.val, layout.size);
            // Invalidate the moved descriptor only on the executed edge.
            for (self.held_locks.items) |held| {
                if (held.slot == val.val) {
                    if (held.file_offset) |off| try self.b.store64(val.val, try self.b.constU64(std.math.maxInt(u64)), off);
                }
            }
            return;
        }
        return self.storeScalar(ptr, offset, ty, try self.toScalar(val), self.tctx.layoutOf(ty).size);
    }

    inline fn storeScalar(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId, v: ValueId, size: u32) !void {
        switch (size) {
            0 => {},
            1 => try self.b.store8(ptr, v, offset),
            2 => {
                try self.b.store8(ptr, v, offset);
                const s8 = try self.b.constU64(8);
                try self.b.store8(ptr, try self.b.lsr(v, s8), offset + 1);
            },
            4 => try self.b.store32(ptr, if (ty == typeck.TY_F32) try self.packF32(v) else v, offset),
            else => try self.b.store64(ptr, v, offset),
        }
    }

    pub fn toScalar(self: *FnLowerer, v: Val) !ValueId {
        return switch (v.kind) {
            .scalar, .agg_ptr, .slice, .int128, .dyn_obj => v.val,
            .void_val => self.b.constU64(0),
        };
    }

    pub fn helper(self: *FnLowerer, which: Helper) anyerror!FnId {
        if (self.out.helpers.get(which)) |id| return id;
        const func = try switch (which) {
            .vec_reserve_elem => runtime_helpers.emitVecReserveElem(self.gpa, try self.helper(.box_alloc), try self.helper(.box_free)),
            .capture => runtime_helpers.emitCapture(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
            .fs_read => runtime_helpers.emitFsRead(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
            .fs_write => runtime_helpers.emitFsWrite(self.gpa),
            .file_open => runtime_helpers.emitFileOpen(self.gpa),
            .fd_is_terminal => runtime_helpers.emitFdIsTerminal(self.gpa),
            .path_separator => runtime_helpers.emitPathSeparator(self.gpa),
            .volatile8 => runtime_helpers.emitVolatileCopy(self.gpa, 1),
            .volatile32 => runtime_helpers.emitVolatileCopy(self.gpa, 4),
            .volatile64 => runtime_helpers.emitVolatileCopy(self.gpa, 8),
            .thread_sleep => runtime_helpers.emitThreadSleep(self.gpa),
            .thread_yield => runtime_helpers.emitThreadYield(self.gpa),
            .buf_read => runtime_helpers.emitBufRead(self.gpa, try ensureVecExtendFn(self.gpa, self.out), try ensureValidateUtf8Fn(self.gpa, self.out)),
            .fd_read_to_end => runtime_helpers.emitFdReadToEnd(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
            .fd_write_all => runtime_helpers.emitFdWriteAll(self.gpa),
            .fs_metadata => runtime_helpers.emitFsMetadata(self.gpa, .path),
            .fs_symlink_metadata => runtime_helpers.emitFsMetadata(self.gpa, .link),
            .file_metadata => runtime_helpers.emitFsMetadata(self.gpa, .fd),
            .fs_canonicalize => runtime_helpers.emitFsCanonicalize(self.gpa, try ensureVecExtendFn(self.gpa, self.out)),
            .fs_read_dir => runtime_helpers.emitFsReadDir(self.gpa, try self.helper(.vec_reserve_elem), try ensureVecReserveFn(self.gpa, self.out)),
            .fmt_u64 => runtime_helpers.emitFmtU64(self.gpa, try ensureVecPushFn(self.gpa, self.out)),
            .fmt_i64 => runtime_helpers.emitFmtI64(self.gpa, try self.helper(.fmt_u64), try ensureVecPushFn(self.gpa, self.out)),
            .utf8_error => runtime_helpers.emitUtf8Error(self.gpa),
            .env_var => runtime_helpers.emitEnvVar(self.gpa, try ensureVecExtendFn(self.gpa, self.out)),
            .str_boundary => runtime_helpers.emitStrBoundary(self.gpa),
            .replace_str => runtime_helpers.emitReplace(self.gpa, try ensureVecExtendFn(self.gpa, self.out), try ensureBytesEqFn(self.gpa, self.out)),
            .chars => runtime_helpers.emitStrChars(self.gpa, try self.helper(.vec_reserve_elem)),
            .lowercase => runtime_helpers.emitStrLowercase(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
            .repeat => runtime_helpers.emitStrRepeat(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
            .bstr_escape => runtime_helpers.emitBstrEscape(self.gpa, try ensureVecPushFn(self.gpa, self.out)),
            .bstr_unescape => runtime_helpers.emitBstrUnescape(self.gpa, try ensureVecPushFn(self.gpa, self.out)),
            .memrchr => runtime_helpers.emitMemrchr(self.gpa),
            .memchr_count => runtime_helpers.emitMemchrCount(self.gpa),
            .udiv128 => runtime_helpers.emitUdiv128(self.gpa),
            .box_alloc => runtime_helpers.emitBoxAlloc(self.gpa),
            .box_free => runtime_helpers.emitBoxFree(self.gpa),
            .f64_exp => runtime_helpers.emitF64Exp(self.gpa),
            .spawn_process => runtime_helpers.emitSpawn(self.gpa),
            .wait_process => runtime_helpers.emitWait(self.gpa),
            .args_next => runtime_helpers.emitArgsNext(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
        };
        const id = try appendRuntimeHelper(self.gpa, self.out, func, func.param_count, func.ret_type);
        self.out.helpers.set(which, id);
        return id;
    }

    pub fn emitTrap(self: *FnLowerer, exit_code: u64) !void {
        if (self.isTerminated()) return;
        const b = &self.b;
        const code = try b.constU64(exit_code);
        if (self.opts.mode == .native) {
            const top = try b.globalAddr(runtime_helpers.CATCH_TOP_OFF);
            const frame = try b.load64(top, 0);
            const caught = try b.createBlock();
            const abort = try b.createBlock();
            try b.branch(try b.cmp(.cmp_ne, frame, try b.constU64(0)), caught, abort);
            b.switchToBlock(caught);
            try b.sealBlock(caught);
            try b.store64(frame, code, 8);
            try b.store64(top, try b.load64(frame, 0), 0);
            try b.store64(try b.globalAddr(runtime_helpers.PANICKING_OFF), try b.constU64(1), 0);
            const sym = try self.out.module.internExternSym(self.gpa, "_longjmp");
            _ = try b.callIndirect(try b.externAddr(sym), .void, &.{ try b.add(frame, try b.constU64(16)), try b.constU64(1) });
            try b.jump(abort);
            b.switchToBlock(abort);
            try b.sealBlock(abort);
        }
        try emitExit(b, self.opts, self.abi.ssa_ret_type, code);
    }

    pub fn emitBoundsCheck(self: *FnLowerer, cond_ok: ValueId) !void {
        // Fold compile-time-known constant-true bounds checks (e.g. `arr[0]` on `[u64; 5]`)
        // to zero branches/blocks, keeping hot crypto/numeric functions straight-line for inlining & SROA.
        if (cond_ok < self.b.insts.len) {
            const inst = self.b.insts.get(cond_ok);
            if (inst.op == .const_u64 and inst.constVal() != 0) return;
            if (inst.op == .cmp_ult or inst.op == .cmp_ule or inst.op == .cmp_eq or inst.op == .cmp_ne) {
                if (inst.lhs < self.b.insts.len and inst.rhs < self.b.insts.len) {
                    const l = self.b.insts.get(inst.lhs);
                    const r = self.b.insts.get(inst.rhs);
                    if (l.op == .const_u64 and r.op == .const_u64) {
                        const lv = l.constVal();
                        const rv = r.constVal();
                        const ok = switch (inst.op) {
                            .cmp_ult => lv < rv,
                            .cmp_ule => lv <= rv,
                            .cmp_eq => lv == rv,
                            .cmp_ne => lv != rv,
                            else => false,
                        };
                        if (ok) return;
                    }
                }
            }
        }
        const ok_blk = try self.b.createBlock();
        const oob_blk = try self.b.createBlock();
        try self.b.branch(cond_ok, ok_blk, oob_blk);

        self.b.switchToBlock(oob_blk);
        try self.b.sealBlock(oob_blk);
        try self.emitTrap(101);

        self.b.switchToBlock(ok_blk);
        try self.b.sealBlock(ok_blk);
    }

    // Cleanup flags live in memory so a conditional move affects only the
    // executed edge. Forget also relinquishes descriptor and lock ownership.
    pub fn consumeLocal(self: *FnLowerer, node: NodeIndex, action: enum { move, forget }) !void {
        if (self.held_locks.items.len == 0 or node == parser.null_node or self.isTerminated()) return;
        const a = self.ast();
        var place = node;
        while (a.nodes.items(.tag)[place] == .expr_paren) place = a.nodes.items(.lhs)[place];
        const sym = try self.localPathSym(place);
        if (sym == .empty) return;
        const index = self.localIndex(sym) orelse return;
        for (self.held_locks.items) |held| {
            if (held.binding != index or (action == .move and held.drop_ty == typeck.TY_VOID)) continue;
            if (held.file_offset) |off| {
                try self.b.store64(held.slot, try self.b.constU64(std.math.maxInt(u64)), off);
            } else {
                try self.b.store64(held.delta, try self.b.constU64(0), 0);
            }
        }
    }

    pub fn trackBindings(self: *FnLowerer, first: usize, initialized: bool, source: enum { local, parameter }) !void {
        const file = if (source == .local) self.tctx.hostType(.File) else null;
        const drop_trait = self.ws.interner.lookup("Drop");
        const drop_method = if (drop_trait != null) self.ws.interner.lookup("drop") else null;
        for (self.locals.items[first..], first..) |loc, index| {
            if (loc.kind == .agg_slot and lower_traits.ownsWriter(self, loc.ty)) {
                const alive = try self.emitEntryAlloca(8, 8);
                try self.b.store64(alive, try self.b.constU64(if (initialized) 1 else 0), 0);
                try self.held_locks.append(self.gpa, .{ .slot = loc.slot_a, .delta = alive, .depth = self.loops.items.len, .binding = index, .drop_ty = loc.ty });
                continue;
            }
            if (file) |file_ty| {
                if (loc.kind == .agg_slot) try self.trackFileFields(index, file_ty, loc.ty, 0, initialized);
            }
            if (drop_trait) |trait_sym| {
                if (drop_method) |method_sym| {
                    if (loc.ty < self.tctx.types.len and
                        self.tctx.types.items(.tag)[loc.ty] == .struct_ty and
                        self.tctx.layoutOf(loc.ty).size == 0)
                    {
                        if (self.tctx.structNameSym(loc.ty)) |owner| {
                            if (self.lookupTraitMethod(loc.ty, owner, trait_sym, method_sym)) |item| {
                                const alive = try self.emitEntryAlloca(8, 8);
                                try self.b.store64(alive, try self.b.constU64(if (initialized) 1 else 0), 0);
                                const slot = if (loc.kind == .agg_slot) loc.slot_a else try self.emitEntryAlloca(8, 8);
                                try self.held_locks.append(self.gpa, .{
                                    .slot = slot,
                                    .delta = alive,
                                    .depth = self.loops.items.len,
                                    .binding = index,
                                    .drop_item = item,
                                    .drop_ty = loc.ty,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    fn trackFileFields(self: *FnLowerer, index: usize, file: TypeId, ty: TypeId, offset: u32, initialized: bool) !void {
        if (ty == file) {
            const slot = self.locals.items[index].slot_a;
            if (!initialized) try self.b.store64(slot, try self.b.constU64(std.math.maxInt(u64)), offset);
            try self.held_locks.append(self.gpa, .{
                .slot = slot,
                .file_offset = offset,
                .binding = index,
                .depth = self.loops.items.len,
            });
            return;
        }
        const types = &self.tctx.types;
        const count = switch (types.items(.tag)[ty]) {
            .tuple => types.items(.b)[ty],
            .struct_ty => self.tctx.structs.items(.field_len)[types.items(.a)[ty]],
            else => return,
        };
        for (0..count) |i| {
            const field = self.tupleField(ty, @intCast(i)) orelse self.tctx.lookupStructFieldByIndex(ty, @intCast(i)) orelse return;
            if (self.tctx.layoutOf(field.ty).size >= self.tctx.layoutOf(file).size)
                try self.trackFileFields(index, file, field.ty, offset + field.offset, initialized);
        }
    }

    pub fn moveFileTail(self: *FnLowerer, val: Val, start: usize) !Val {
        if (val.kind != .agg_ptr) return val;
        for (self.held_locks.items[start..]) |held| {
            if (held.file_offset == null or held.slot != val.val) continue;
            const layout = self.tctx.layoutOf(val.ty);
            var moved = val;
            moved.val = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitStoreTyped(moved.val, 0, val.ty, val);
            return moved;
        }
        return val;
    }

    pub fn releaseGuard(self: *FnLowerer, index: usize) !void {
        const held = self.held_locks.items[index];
        if (held.file_offset) |off| return runtime_helpers.closeOwned(&self.b, held.slot, off);
        if (held.drop_ty != typeck.TY_VOID) {
            const flag = try self.b.load64(held.delta, 0);
            const live = try self.b.cmp(.cmp_ne, flag, try self.b.constU64(0));
            const run_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            try self.b.branch(live, run_blk, done_blk);
            self.b.switchToBlock(run_blk);
            try self.b.sealBlock(run_blk);
            try self.b.store64(held.delta, try self.b.constU64(0), 0);
            const owned = Val{ .kind = .agg_ptr, .ty = held.drop_ty, .val = held.slot };
            if (held.drop_item) |item| {
                _ = try self.emitGenericItemCall(item, held.drop_ty, owned, &.{}, null, typeck.TY_VOID);
            } else try lower_traits.dropWriters(self, owned);
            if (!self.isTerminated()) try self.b.jump(done_blk);
            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return;
        }
        // Each reader owns one count. Failed and already dropped guards own zero.
        const delta = try self.b.load64(held.delta, 0);
        if (held.atomic) {
            _ = try self.b.atomicRmwSub(.u64, held.slot, delta);
        } else {
            const state = try self.b.load64(held.slot, 0);
            try self.b.store64(held.slot, try self.b.sub(state, delta), 0);
        }
        try self.b.store64(held.delta, try self.b.constU64(0), 0);
    }

    pub fn releaseLocks(self: *FnLowerer, start: usize, depth: usize) !void {
        var i = self.held_locks.items.len;
        while (i > start) {
            i -= 1;
            const held = self.held_locks.items[i];
            if (held.depth < depth) break;
            try self.releaseGuard(i);
        }
    }

    pub fn emitReturnVal(self: *FnLowerer, val: Val) !void {
        if (self.isTerminated()) return;
        if (self.abi.has_sret) try self.emitStoreTyped(self.sret_ptr, 0, self.abi.ret_ty, val);
        try self.releaseLocks(0, 0);
        if (self.abi.has_sret) {
            try self.b.ret(null);
        } else if (self.abi.ssa_ret_type == .void) {
            try self.b.ret(null);
        } else {
            const rv = try self.toScalar(val);
            try self.b.ret(rv);
        }
    }

    // =========================================================================
    // Block & Statement Lowering
    // =========================================================================

    pub const PathSegs = struct {
        start: u32,
        toks: [8]u32 = undefined,
        len: usize = 0,
    };

    pub fn collectPathSegments(self: *const FnLowerer, start_tok: u32, end_tok: u32) PathSegs {
        return pathSegments(self.lexed(), start_tok, end_tok);
    }

    pub fn pathSegments(l: *const lexer.LexResult, start_tok: u32, end_tok: u32) PathSegs {
        const tok_tags = l.tokens.items(.tag);
        var out: PathSegs = .{ .start = start_tok };
        var t = start_tok;
        var angle: u32 = 0;
        while (t < end_tok and t < tok_tags.len) : (t += 1) {
            switch (tok_tags[t]) {
                .lt => angle += 1,
                .gt => {
                    if (angle > 0) angle -= 1;
                },
                .shr => {
                    angle = if (angle >= 2) angle - 2 else 0;
                },
                .colon_colon => {},
                else => {
                    if (angle == 0 and tok_tags[t].isAnyKeywordOrIdent() and out.len < 8) {
                        out.toks[out.len] = t;
                        out.len += 1;
                    }
                },
            }
        }
        return out;
    }

    pub const lowerAssociatedConst = lower_traits.lowerAssociatedConst;
    pub const lowerConstItem = lower_traits.lowerConstItem;
    pub const emitGenericEq = lower_traits.emitGenericEq;
    pub const emitEqBody = lower_traits.emitEqBody;
    pub const structuralHelper = lower_traits.structuralHelper;
    pub const helperBody = lower_traits.helperBody;
    pub const finishHelperBody = lower_traits.finishHelperBody;
    pub const emitDeepClone = lower_traits.emitDeepClone;
    pub const isMemDrop = lower_traits.isMemDrop;
    pub const mayNeedDrop = lower_traits.mayNeedDrop;
    pub const dropValue = lower_traits.dropValue;
    pub const dropSequence = lower_traits.dropSequence;
    pub const visitField = lower_traits.visitField;
    pub const visitFields = lower_traits.visitFields;
    pub const TargetTrait = lower_traits.TargetTrait;
    pub const rangeBoundsTarget = lower_traits.rangeBoundsTarget;
    pub const traitBoundTarget = lower_traits.traitBoundTarget;
    pub const Bounds = lower_traits.Bounds;
    pub const scanTraitBounds = lower_traits.scanTraitBounds;
    pub const readSpec = lower_traits.readSpec;
    pub const readOwner = lower_traits.readOwner;
    pub const readImpl = lower_traits.readImpl;
    pub const dynReadFn = lower_traits.dynReadFn;
    pub const virtualMethods = lower_traits.virtualMethods;
    pub const dynImpl = lower_traits.dynImpl;
    pub const DynOverrides = lower_traits.DynOverrides;
    pub const collectDynOverrides = lower_traits.collectDynOverrides;
    fn isDynRead(self: *FnLowerer, sym: SymId) bool {
        const name = self.ws.interner.get(sym);
        return std.mem.eql(u8, name, "std::io::Read") or (std.mem.eql(u8, name, "Read") and self.res.traitMethods(sym).len == 0);
    }

    pub fn coerceToDynTrait(self: *FnLowerer, v: Val, target_ty: TypeId) anyerror!Val {
        if (self.opts.collect_errors > 1 or v.kind == .dyn_obj)
            return lower_traits.coerceToDynTrait(self, v, target_ty);
        const trait_sym = self.tctx.dynTraitSym(target_ty) orelse return error.UnsupportedConstruct;
        const concrete = self.tctx.derefType(v.ty);
        if (self.tctx.isFatDyn(v.ty) or self.tctx.isFatDyn(concrete) or self.isDynRead(trait_sym) or self.tctx.dynIteratorItem(self.ws, target_ty) != null)
            return lower_traits.coerceToDynTrait(self, v, target_ty);
        if (self.tctx.types.items(.tag)[target_ty] == .box_ty and
            (v.kind != .scalar or self.tctx.types.items(.tag)[v.ty] != .box_ty or self.tctx.types.items(.b)[v.ty] != self.tctx.types.items(.b)[target_ty]))
            return error.UnsupportedConstruct;
        if (v.kind != .agg_ptr and (v.kind != .scalar or concrete == v.ty)) return error.UnsupportedConstruct;
        const methods = try self.virtualMethods(target_ty);
        if (methods.len == 0) return lower_traits.coerceToDynTrait(self, v, target_ty);
        const key = VtableKey{ .concrete_ty = concrete, .trait_ty = self.tctx.derefAll(target_ty) };
        const offset = self.out.vtable_cache.get(key) orelse try self.reserveLazyVtable(key, methods);
        return .{ .kind = .dyn_obj, .ty = target_ty, .val = v.val, .len = try self.b.strPtr(offset, @intCast(methods.len * 4)) };
    }

    // Validate every implementation now, even when no call needs its body yet.
    fn reserveLazyVtable(self: *FnLowerer, key: VtableKey, methods: []const ItemId) !u32 {
        const concrete = key.concrete_ty;
        const trait_item = self.tctx.types.items(.b)[key.trait_ty] - 1;
        var overrides: DynOverrides = .empty;
        defer overrides.deinit(self.gpa);
        var checked: std.AutoHashMapUnmanaged(ItemId, void) = .empty;
        defer checked.deinit(self.gpa);
        try checked.put(self.gpa, trait_item, {});
        try self.collectDynOverrides(concrete, trait_item, &overrides);
        const items_start = self.out.lazy_vtable_items.items.len;
        try self.out.lazy_vtable_items.ensureUnusedCapacity(self.gpa, methods.len);
        for (methods) |declaration| {
            const method = self.res.items.items(.name)[declaration];
            const slot_trait = self.res.virtual_method_trait.get(declaration) orelse trait_item;
            if (!(try checked.getOrPut(self.gpa, slot_trait)).found_existing)
                try self.collectDynOverrides(concrete, slot_trait, &overrides);
            const item = overrides.get(.{ .trait = slot_trait, .name = method }) orelse default: {
                const tree = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[declaration]];
                if (tree.fnInfo(self.res.items.items(.ast_node)[declaration]).body == parser.null_node)
                    return error.UnsupportedConstruct;
                break :default declaration;
            };
            self.out.lazy_vtable_items.appendAssumeCapacity(item);
        }

        const rodata = &self.out.module.rodata;
        const old_len = rodata.items.len;
        const start = std.mem.alignForward(usize, old_len, 4);
        if (start > NONE or methods.len > (NONE - start) / 4) return error.RodataTooLarge;
        try rodata.resize(self.gpa, start + methods.len * 4);
        @memset(rodata.items[old_len..], 0);
        const vt = LoweredModule.LazyVtable{
            .trait_item = trait_item,
            .concrete_ty = concrete,
            .rodata_start = @intCast(start),
            .items_start = @intCast(items_start),
            .items_len = @intCast(methods.len),
        };
        try self.out.lazy_vtables.append(self.gpa, vt);
        try self.out.vtable_cache.put(self.gpa, key, vt.rodata_start);
        // Calls can precede the first coercion for this concrete type.
        for (0..vt.items_len) |i| {
            const slot: u32 = @intCast(i);
            if (self.out.live_vtable_slots.contains(.{ .trait_item = trait_item, .slot = slot }))
                try self.lowerVtableSlot(vt, slot);
        }
        return vt.rodata_start;
    }

    fn lowerVtableSlot(self: *FnLowerer, vt: LoweredModule.LazyVtable, slot: u32) !void {
        const item = self.out.lazy_vtable_items.items[vt.items_start + slot];
        const callee = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, vt.concrete_ty, @splat(typeck.TY_ERROR));
        try self.out.module.vtable_entries.append(self.gpa, .{ .rodata_offset = vt.rodata_start + slot * 4, .callee = callee });
    }

    fn markVtableSlotLive(self: *FnLowerer, trait_item: ItemId, slot: u32) !void {
        if ((try self.out.live_vtable_slots.getOrPut(self.gpa, .{ .trait_item = trait_item, .slot = slot })).found_existing) return;
        for (self.out.lazy_vtables.items) |vt| {
            if (vt.trait_item == trait_item and slot < vt.items_len)
                try self.lowerVtableSlot(vt, slot);
        }
    }

    pub const emitDynCall = lower_traits.emitDynCall;

    pub fn emitDynCallPrepared(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex, prepared: ?Val) anyerror!Val {
        const sym = self.tctx.dynTraitSym(recv.ty) orelse return error.UnsupportedConstruct;
        if (self.opts.collect_errors <= 1 and !self.isDynRead(sym)) {
            const method = self.ws.interner.lookup(name) orelse return error.UnknownFunction;
            for (try self.virtualMethods(recv.ty), 0..) |declaration, slot| {
                if (self.res.items.items(.name)[declaration] != method) continue;
                const trait_item = self.tctx.types.items(.b)[self.tctx.derefAll(recv.ty)] - 1;
                try self.markVtableSlotLive(trait_item, @intCast(slot));
                break;
            }
        }
        return lower_traits.emitDynCallPrepared(self, recv, name, args, prepared);
    }
    pub const emitDefaultValue = lower_traits.emitDefaultValue;
    pub const formatDerivedDebug = lower_traits.formatDerivedDebug;
    pub const emitDebugBody = lower_traits.emitDebugBody;
    pub const debugField = lower_traits.debugField;

    pub const commandOutput = lower_stdlib.commandOutput;
    pub const newBuffer = lower_stdlib.newBuffer;
    pub const bufferElem = lower_stdlib.bufferElem;
    pub const CollectionLayout = lower_stdlib.CollectionLayout;
    pub const collectionLayout = lower_stdlib.collectionLayout;
    pub const CollectionOp = lower_stdlib.CollectionOp;
    pub const collectionInsert = lower_stdlib.collectionInsert;
    pub const collectionMethod = lower_stdlib.collectionMethod;
    pub const collectionEntry = lower_stdlib.collectionEntry;
    pub const EntryCalls = lower_stdlib.EntryCalls;
    pub const applyEntryModifiers = lower_stdlib.applyEntryModifiers;
    pub const collectionAccess = lower_stdlib.collectionAccess;
    pub const ioObject = lower_stdlib.ioObject;
    pub const bytePosition = lower_stdlib.bytePosition;
    pub const OpenField = lower_stdlib.OpenField;
    pub const newOpenOptions = lower_stdlib.newOpenOptions;
    pub const openFile = lower_stdlib.openFile;
    pub const openOptionsMethod = lower_stdlib.openOptionsMethod;
    pub const FileTypeExt = lower_stdlib.FileTypeExt;
    pub const FdMethod = lower_stdlib.FdMethod;
    pub const isFd = lower_stdlib.isFd;
    pub const fdMethodType = lower_stdlib.fdMethodType;
    pub const wrapFd = lower_stdlib.wrapFd;
    pub const fsMethod = lower_stdlib.fsMethod;
    pub const pathBufType = lower_stdlib.pathBufType;
    pub const absolutePath = lower_stdlib.absolutePath;
    pub const pathPush = lower_stdlib.pathPush;
    pub const pathComponent = lower_stdlib.pathComponent;
    pub const replacePathPart = lower_stdlib.replacePathPart;
    pub const envDir = lower_stdlib.envDir;
    pub const envVar = lower_stdlib.envVar;
    pub const fsQuery = lower_stdlib.fsQuery;
    pub const readDirNext = lower_stdlib.readDirNext;
    pub const pathMode = lower_stdlib.pathMode;
    pub const standard_streams = lower_stdlib.standard_streams;
    pub const outputStream = lower_stdlib.outputStream;
    pub const lockStream = lower_stdlib.lockStream;
    pub const readableFd = lower_stdlib.readableFd;
    pub const bufWriterInner = lower_stdlib.bufWriterInner;
    pub const WriterOp = lower_stdlib.WriterOp;
    pub const bufferedWrite = lower_stdlib.bufferedWrite;
    pub const fdWriter = lower_stdlib.fdWriter;
    pub const newBufReader = lower_stdlib.newBufReader;
    pub const ReadOp = lower_stdlib.ReadOp;
    pub const ReaderAdapterOp = lower_stdlib.ReaderAdapterOp;
    pub const readLimited = lower_stdlib.readLimited;
    pub const fillSlice = lower_stdlib.fillSlice;
    pub const ioOk = lower_stdlib.ioOk;
    pub const readFromPlace = lower_stdlib.readFromPlace;
    pub const bufLinesNext = lower_stdlib.bufLinesNext;
    pub const ReadTarget = lower_stdlib.ReadTarget;
    pub const transferBytes = lower_stdlib.transferBytes;
    pub const stringDestination = lower_stdlib.stringDestination;
    pub const readString = lower_stdlib.readString;
    pub const readerMethod = lower_stdlib.readerMethod;
    pub const readerMethodPrepared = lower_stdlib.readerMethodPrepared;
    pub const bufRead = lower_stdlib.bufRead;
    pub const readDestination = lower_stdlib.readDestination;
    pub const lowerFdRead = lower_stdlib.lowerFdRead;
    pub const fdReadBuffer = lower_stdlib.fdReadBuffer;
    pub const fdSyscallResult = lower_stdlib.fdSyscallResult;
    pub const lowerFsRead = lower_stdlib.lowerFsRead;
    pub const lowerWrite = lower_stdlib.lowerWrite;
    pub const radixDigit = lower_stdlib.radixDigit;
    pub const parsePathTarget = lower_stdlib.parsePathTarget;
    pub const parseValue = lower_stdlib.parseValue;
    pub const parseErrorType = lower_stdlib.parseErrorType;
    pub const parseFloat = lower_stdlib.parseFloat;
    pub const parseInteger = lower_stdlib.parseInteger;
    pub const resolveTypeSpan = lower_stdlib.resolveTypeSpan;
    pub const isBorrowedPathConstructor = lower_stdlib.isBorrowedPathConstructor;
    pub const borrowedConstructor = lower_stdlib.borrowedConstructor;
    pub const borrowedPath = lower_stdlib.borrowedPath;
    pub const nextPathPart = lower_stdlib.nextPathPart;
    pub const pathPartRank = lower_stdlib.pathPartRank;
    pub const comparePaths = lower_stdlib.comparePaths;
    pub const pathSequence = lower_stdlib.pathSequence;
    pub const newLock = lower_stdlib.newLock;
    pub const boxValue = lower_stdlib.boxValue;
    pub const boxSlice = lower_stdlib.boxSlice;
    pub const isCopyPayload = lower_stdlib.isCopyPayload;
    pub const cellValue = lower_stdlib.cellValue;
    pub const neonMax = lower_stdlib.neonMax;
    pub const neonVector = lower_stdlib.neonVector;
    pub const lowerNeonFamily = lower_stdlib.lowerNeonFamily;
    pub const lowerNeon = lower_stdlib.lowerNeon;
    pub const charFromCodePoint = lower_stdlib.charFromCodePoint;
    // Each inlined scope owns a runtime FIFO. A spawn site can execute
    // zero or many times, with a different environment on every visit.
    pub const ThreadScope = struct {
        queue: ValueId,
        signatures: std.ArrayListUnmanaged(TypeId) = .empty,
    };

    pub fn spawnThread(self: *FnLowerer, node: NodeIndex) anyerror!Val {
        const handle = try lower_stdlib.spawnThread(self, node);
        const scope = self.thread_scope orelse return handle;
        const site = std.mem.indexOfScalar(TypeId, scope.signatures.items, handle.ty) orelse blk: {
            try scope.signatures.append(self.gpa, handle.ty);
            break :blk scope.signatures.items.len - 1;
        };
        const entry = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(32)});
        try self.b.store64(entry, try self.b.constU64(0), 0);
        try self.b.store64(entry, handle.val, 8);
        try self.b.store64(entry, handle.len, 16);
        try self.b.store64(entry, try self.b.constU64(site), 24);
        try self.b.store64(try self.b.load64(scope.queue, 8), entry, 0);
        try self.b.store64(scope.queue, entry, 8);
        return handle;
    }
    pub const isAnyhowError = lower_stdlib.isAnyhowError;
    pub const eraseError = lower_stdlib.eraseError;
    pub const errorWithCause = lower_stdlib.errorWithCause;
    pub const nextCause = lower_stdlib.nextCause;
    pub const nowNanos = lower_stdlib.nowNanos;
    pub const durationConstructor = lower_stdlib.durationConstructor;
    pub const onceLockMethod = lower_stdlib.onceLockMethod;
    pub const initOnce = lower_stdlib.initOnce;
    pub const AtomicOrdering = lower_stdlib.AtomicOrdering;
    pub const checkAtomicOrder = lower_stdlib.checkAtomicOrder;
    pub const atomicMethod = lower_stdlib.atomicMethod;
    pub const timeMethod = lower_stdlib.timeMethod;
    pub const interrupted_code = lower_stdlib.interrupted_code;
    pub const write_zero_code = lower_stdlib.write_zero_code;
    pub const other_code = lower_stdlib.other_code;
    pub const invalid_data_code = lower_stdlib.invalid_data_code;
    pub const io_tag_mask = lower_stdlib.io_tag_mask;
    pub const io_custom_tag = lower_stdlib.io_custom_tag;
    pub const io_kind_tag = lower_stdlib.io_kind_tag;
    pub const ioErrorMethod = lower_stdlib.ioErrorMethod;
    pub const emitWriterAll = lower_stdlib.emitWriterAll;
    pub const dropCommand = lower_stdlib.dropCommand;
    pub const commandFd = lower_stdlib.commandFd;
    pub const commandArg = lower_stdlib.commandArg;
    pub const spawnCommand = lower_stdlib.spawnCommand;
    pub const waitChild = lower_stdlib.waitChild;
    pub const commandStatus = lower_stdlib.commandStatus;
    pub const processMethod = lower_stdlib.processMethod;
    pub const PointerOp = lower_stdlib.PointerOp;
    pub const PointerMath = lower_stdlib.PointerMath;
    pub const pointerMath = lower_stdlib.pointerMath;
    pub const pointerOp = lower_stdlib.pointerOp;
    pub const pointerOperation = lower_stdlib.pointerOperation;

    pub const inferNoneOptionHint = lower_expr.inferNoneOptionHint;
    pub const localPathSym = lower_expr.localPathSym;
    pub const isEmptyArrayInit = lower_expr.isEmptyArrayInit;
    pub const needsLocalHint = lower_expr.needsLocalHint;
    pub const collectionArg = lower_expr.collectionArg;
    pub const inferLocalInitHint = lower_expr.inferLocalInitHint;
    pub const LocalHintKind = lower_expr.LocalHintKind;
    pub const arrayArgumentHint = lower_expr.arrayArgumentHint;
    pub const argumentLocal = lower_expr.argumentLocal;
    pub const hintCallItem = lower_expr.hintCallItem;
    pub const hintReceiverType = lower_expr.hintReceiverType;
    pub const inferLocalUses = lower_expr.inferLocalUses;
    pub const lowerBlock = lower_expr.lowerBlock;
    pub const bindEnclosingItems = lower_expr.bindEnclosingItems;
    pub const bindBlockItems = lower_expr.bindBlockItems;
    pub const lowerBlockWithHint = lower_expr.lowerBlockWithHint;
    pub const lowerExpr = lower_expr.lowerExpr;
    pub const lowerExprWithHint = lower_expr.lowerExprWithHint;
    pub const lowerTryExpr = lower_expr.lowerTryExpr;
    pub const lowerClosureExpr = lower_expr.lowerClosureExpr;
    pub const lowerLiteral = lower_expr.lowerLiteral;
    pub const tupleConstructorType = lower_expr.tupleConstructorType;
    pub const constructorType = lower_expr.constructorType;
    pub const lowerPathExpr = lower_expr.lowerPathExpr;
    pub const zeroedSlot = lower_expr.zeroedSlot;
    pub const BoundTag = lower_expr.BoundTag;
    pub const tupleBound = lower_expr.tupleBound;
    pub const emitBound = lower_expr.emitBound;
    pub const emitEnumSlot = lower_expr.emitEnumSlot;
    pub const emitEnumVariant = lower_expr.emitEnumVariant;
    pub const lowerItemAccess = demand_lower.lowerItemAccess;
    pub const emitOptionNone = lower_expr.emitOptionNone;
    pub const emitOptionSome = lower_expr.emitOptionSome;
    pub const emitTaggedOption = lower_expr.emitTaggedOption;
    pub const emitResultOk = lower_expr.emitResultOk;
    pub const emitResultErr = lower_expr.emitResultErr;
    pub const byteArrayLiteral = lower_expr.byteArrayLiteral;
    pub const byteStringType = lower_expr.byteStringType;
    pub const copyArray = lower_expr.copyArray;
    pub const lowerUnary = lower_expr.lowerUnary;
    pub fn tryPromoteArray(self: *FnLowerer, node: NodeIndex, elem: TypeId) anyerror!?Val {
        if (try lower_expr.tryPromoteArray(self, node, elem)) |value| return value;
        // A nested borrow stored by a getter must outlive the getter's stack.
        const arena = self.table_arena orelse return null;
        const a = self.ast();
        const first = a.nodes.items(.lhs)[node];
        const end = a.nodes.items(.rhs)[node];
        const array = try self.tctx.internArray(self.gpa, elem, end - first);
        const layout = self.tctx.layoutOf(array);
        const offset = std.mem.alignForward(u32, self.out.static_end, @max(8, layout.@"align"));
        if (offset > LoweredModule.static_capacity or layout.size > LoweredModule.static_capacity - offset)
            return error.UnsupportedConstruct;
        self.out.static_end = offset + layout.size;
        const ptr = try self.b.gep(arena, try self.b.constU64(offset), 1);
        const value = try self.lowerArrayLit(first, end, array);
        try self.emitStoreTyped(ptr, 0, array, value);
        return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, array, false), .val = ptr };
    }
    pub const lowerSliceWithBounds = lower_expr.lowerSliceWithBounds;
    pub const lowerSliceRange = lower_expr.lowerSliceRange;
    pub const lowerSliceRangeWithHint = lower_expr.lowerSliceRangeWithHint;
    pub const stringBoundary = lower_expr.stringBoundary;
    pub const sliceAccess = lower_expr.sliceAccess;
    pub const pair128 = lower_expr.pair128;
    pub const const128 = lower_expr.const128;
    pub const widen = lower_expr.widen;
    pub const select128 = lower_expr.select128;
    pub const negate128 = lower_expr.negate128;
    pub const wideAddSub = lower_expr.wideAddSub;
    pub const wideBinary = lower_expr.wideBinary;
    pub const wideBinaryMode = lower_expr.wideBinaryMode;
    pub const pow128 = lower_expr.pow128;
    pub const mulOverflow128 = lower_expr.mulOverflow128;
    pub const lowerBinary = lower_expr.lowerBinary;
    pub const wrappingValue = lower_expr.wrappingValue;
    pub const isShift = lower_expr.isShift;
    pub const wrappingRhsHint = lower_expr.wrappingRhsHint;
    pub const wrappingBinary = lower_expr.wrappingBinary;
    pub const assignWrapping = lower_expr.assignWrapping;
    pub const integerBinary = lower_expr.integerBinary;
    pub const LvalueAddr = lower_expr.LvalueAddr;
    pub const borrowUnsizedPlace = lower_expr.borrowUnsizedPlace;
    pub const PlaceUse = lower_expr.PlaceUse;
    pub const lowerPlaceAddr = lower_expr.lowerPlaceAddr;
    pub const requireMutablePath = lower_expr.requireMutablePath;
    pub const lowerIndexBase = lower_expr.lowerIndexBase;
    pub const derefIndexBase = lower_expr.derefIndexBase;
    pub const lowerIndexReference = lower_expr.lowerIndexReference;
    pub const lowerIndexAddrWithVal = lower_expr.lowerIndexAddrWithVal;
    pub const tupleField = lower_expr.tupleField;
    pub const applyFieldOffset = lower_expr.applyFieldOffset;
    pub const lowerAssign = lower_expr.lowerAssign;
    pub const AssignSource = lower_expr.AssignSource;
    pub const tryAppendText = lower_expr.tryAppendText;
    pub const assignPlace = lower_expr.assignPlace;
    pub const applyCompoundOp = lower_expr.applyCompoundOp;
    pub const wildcardPointerMutability = lower_expr.wildcardPointerMutability;
    pub const inferPointerCast = lower_expr.inferPointerCast;
    pub const lowerCast = lower_expr.lowerCast;
    pub const castValue = lower_expr.castValue;
    pub const convertPrimitive = lower_expr.convertPrimitive;
    pub const tryFromInteger = lower_expr.tryFromInteger;
    pub const lowerFieldExpr = lower_expr.lowerFieldExpr;
    pub const lowerIndexExpr = lower_expr.lowerIndexExpr;
    pub const literalImage = demand_lower.literalImage;
    pub const borrowTailLiteral = lower_expr.borrowTailLiteral;
    pub const structLiteralPath = lower_expr.structLiteralPath;
    pub const structLiteralItem = lower_expr.structLiteralItem;
    pub const lowerStructLit = lower_expr.lowerStructLit;
    pub const sliceElemHint = lower_expr.sliceElemHint;
    pub const arrayElemHint = lower_expr.arrayElemHint;
    pub const lowerArrayLit = demand_lower.lowerArrayLit;
    pub const lowerArrayTransform = lower_expr.lowerArrayTransform;
    pub const lowerArrayRepeat = lower_expr.lowerArrayRepeat;
    pub const patternLeafToken = lower_expr.patternLeafToken;
    pub const patternLeafInAst = lower_expr.patternLeafInAst;
    pub const patternHint = lower_expr.patternHint;
    pub const lowerPatLitVal = lower_expr.lowerPatLitVal;
    pub const emitPatCondition = lower_expr.emitPatCondition;
    pub const bindPattern = lower_expr.bindPattern;
    pub const patHasBindings = lower_expr.patHasBindings;
    pub const bindProjectedPattern = lower_expr.bindProjectedPattern;
    pub const bindPayloadPattern = lower_expr.bindPayloadPattern;
    pub const ConditionClauses = lower_expr.ConditionClauses;
    pub const lowerCondition = lower_expr.lowerCondition;
    pub const lowerIfExpr = lower_expr.lowerIfExpr;
    pub const lowerMatchExpr = lower_expr.lowerMatchExpr;
    pub const loopLabel = lower_expr.loopLabel;
    pub const lowerWhileExpr = lower_expr.lowerWhileExpr;
    pub const lowerLoopExpr = lower_expr.lowerLoopExpr;
    pub const formatOk = lower_expr.formatOk;
    pub const literalBytes = lower_expr.literalBytes;
    pub const formatLiteral = lower_expr.formatLiteral;
    pub const formatInteger = lower_expr.formatInteger;
    pub const isBoxedError = lower_expr.isBoxedError;
    pub const boxErrorMessage = lower_expr.boxErrorMessage;
    pub const formatMethod = lower_expr.formatMethod;
    pub const debugString = lower_expr.debugString;
    pub const debugSequence = lower_expr.debugSequence;
    pub const formatFixed = lower_expr.formatFixed;
    pub const formatValue = lower_expr.formatValue;
    pub const callFormatter = lower_expr.callFormatter;
    pub const lowerFormat = lower_expr.lowerFormat;
    pub const formatInto = lower_expr.formatInto;
    pub const lowerMacroExpr = lower_expr.lowerMacroExpr;

    pub const importedOwner = lower_methods.importedOwner;
    pub const PathMember = lower_methods.PathMember;
    pub const stdPathMember = lower_methods.stdPathMember;
    pub const pathSeparator = lower_methods.pathSeparator;
    pub const explicitStdOwner = lower_methods.explicitStdOwner;
    pub const scopedOwner = lower_methods.scopedOwner;
    pub const associatedOwner = lower_methods.associatedOwner;
    pub const receiverItem = lower_methods.receiverItem;
    pub const instantiatedOwner = lower_methods.instantiatedOwner;
    pub const fieldOwner = lower_methods.fieldOwner;
    pub const concreteOwner = lower_methods.concreteOwner;
    pub const blanketMethod = lower_methods.blanketMethod;
    pub const selectMethod = lower_methods.selectMethod;
    pub const lookupReceiverMethod = lower_methods.lookupReceiverMethod;
    pub const lookupRefBlanketMethod = lower_methods.lookupRefBlanketMethod;
    pub const matchesBlanketBound = lower_methods.matchesBlanketBound;
    pub const lookupBlanketDefault = lower_methods.lookupBlanketDefault;
    pub const lookupDotMethod = lower_methods.lookupDotMethod;
    pub const lookupTraitMethod = lower_methods.lookupTraitMethod;
    pub const traitMethodOrDefault = lower_methods.traitMethodOrDefault;
    pub const takesReceiver = lower_methods.takesReceiver;
    pub const PathMethod = lower_methods.PathMethod;
    pub const builtinImplMethod = lower_methods.builtinImplMethod;
    pub const PathCall = lower_methods.PathCall;
    pub const matchesPathCall = lower_methods.matchesPathCall;
    pub const boundPathMethod = lower_methods.boundPathMethod;
    pub const pathMethod = lower_methods.pathMethod;
    pub const associatedPathMethod = lower_methods.associatedPathMethod;
    pub const spreadHighBit = lower_methods.spreadHighBit;
    pub const integerLog = lower_methods.integerLog;
    pub const IntEndian = lower_methods.IntEndian;
    pub const swapLimb = lower_methods.swapLimb;
    pub const integerMethod = lower_methods.integerMethod;
    pub const sequenceContains = lower_methods.sequenceContains;
    pub const TrimPattern = lower_methods.TrimPattern;
    pub const trimPattern = lower_methods.trimPattern;
    pub const sequenceEq = lower_methods.sequenceEq;
    pub const newVec = lower_methods.newVec;
    pub const newDeque = lower_methods.newDeque;
    pub const refinesVecElem = lower_methods.refinesVecElem;
    pub const inferVecReceiver = lower_methods.inferVecReceiver;
    pub const truncateVec = lower_methods.truncateVec;
    pub const resizeVec = lower_methods.resizeVec;
    pub const FillSource = lower_methods.FillSource;
    pub const fillRange = lower_methods.fillRange;
    pub const changeVecCapacity = lower_methods.changeVecCapacity;
    pub const reserveVec = lower_methods.reserveVec;
    pub const isDeque = lower_methods.isDeque;
    pub const dequeIndex = lower_methods.dequeIndex;
    pub const dequePtr = lower_methods.dequePtr;
    pub const pushDeque = lower_methods.pushDeque;
    pub const dequeMethod = lower_methods.dequeMethod;
    pub const pushVec = lower_methods.pushVec;
    pub const pushChar = lower_methods.pushChar;
    pub const charBytes = lower_methods.charBytes;
    pub const dequeSlices = lower_methods.dequeSlices;
    pub const transformBytes = lower_methods.transformBytes;
    pub const replaceVecRange = lower_methods.replaceVecRange;
    pub const moveBytes = lower_methods.moveBytes;
    pub const copyBuffer = lower_methods.copyBuffer;
    pub const joinStrings = lower_methods.joinStrings;
    pub const extendVec = lower_methods.extendVec;
    pub const moveBuffer = lower_methods.moveBuffer;
    pub const ElementTransfer = lower_methods.ElementTransfer;
    pub const extendBuffer = lower_methods.extendBuffer;
    pub const transferElements = lower_methods.transferElements;
    pub const lossyUtf8 = lower_methods.lossyUtf8;
    pub const makeCow = lower_methods.makeCow;
    pub const cowOwnedType = lower_methods.cowOwnedType;
    pub const cowOwned = lower_methods.cowOwned;
    pub const referenceValue = lower_methods.referenceValue;
    pub const borrowBuffer = lower_methods.borrowBuffer;
    pub const mutableSliceRef = lower_methods.mutableSliceRef;
    pub const coerceToByteSlice = lower_methods.coerceToByteSlice;
    pub const overloadedDeref = lower_methods.overloadedDeref;
    pub const derefPlace = lower_methods.derefPlace;
    pub const pointerDerefView = lower_methods.pointerDerefView;
    pub const derefPayload = lower_methods.derefPayload;
    pub const loadThroughRefs = lower_methods.loadThroughRefs;
    pub const orderedKey = lower_methods.orderedKey;
    pub const KeyOrder = lower_methods.KeyOrder;
    pub const selectExtremum = lower_methods.selectExtremum;
    pub const emitGenericLt = lower_methods.emitGenericLt;
    pub const orderingCode = lower_methods.orderingCode;
    pub const orderingValue = lower_methods.orderingValue;
    pub const compareValues = lower_methods.compareValues;
    pub const compareKeys = lower_methods.compareKeys;
    pub const compareKeyFields = lower_methods.compareKeyFields;
    pub const Compaction = lower_methods.Compaction;
    pub const compactSequence = lower_methods.compactSequence;
    pub const SequenceComparison = lower_methods.SequenceComparison;
    pub const insertionSort = lower_methods.insertionSort;
    pub const Search = lower_methods.Search;
    pub const searchSorted = lower_methods.searchSorted;
    pub const expandF32 = lower_methods.expandF32;
    pub const packF32 = lower_methods.packF32;
    pub const floatExtrema = lower_methods.floatExtrema;
    pub const FpCategory = lower_methods.FpCategory;
    pub const floatBitsType = lower_methods.floatBitsType;
    pub const floatQueryType = lower_methods.floatQueryType;
    pub const FloatMethod = lower_methods.FloatMethod;
    pub const floatMethod = lower_methods.floatMethod;
    pub const tryIntoArray = lower_methods.tryIntoArray;
    pub const scalarOption = lower_methods.scalarOption;
    pub const CharProperty = lower_methods.CharProperty;
    pub const charProperty = lower_methods.charProperty;
    pub const AsciiMethod = lower_methods.AsciiMethod;
    pub const scalarRange = lower_methods.scalarRange;
    pub const asciiCase = lower_methods.asciiCase;
    pub const charOrByteMethod = lower_methods.charOrByteMethod;
    pub const mapInputHint = lower_methods.mapInputHint;
    pub const lowerMethodCall = lower_methods.lowerMethodCall;
    pub const derefMethod = lower_methods.derefMethod;
    pub const projectDeref = lower_methods.projectDeref;
    pub const needsMutableTarget = lower_methods.needsMutableTarget;
    pub const callRefBlanket = lower_methods.callRefBlanket;
    pub const dispatchMethod = lower_methods.dispatchMethod;
    pub const lowerUnwrapOr = lower_methods.lowerUnwrapOr;
    pub const OptionBinary = lower_methods.OptionBinary;
    pub const dropOptionPayloadIf = lower_methods.dropOptionPayloadIf;
    pub const lowerOptionBinary = lower_methods.lowerOptionBinary;
    pub const ConditionalPayload = lower_methods.ConditionalPayload;
    pub const lowerConditionalOption = lower_methods.lowerConditionalOption;
    pub const lowerPayloadMapOr = lower_methods.lowerPayloadMapOr;
    pub const lowerOptionAndThen = lower_methods.lowerOptionAndThen;
    pub const ResultOp = lower_methods.ResultOp;
    pub const lowerResultMap = lower_methods.lowerResultMap;

    pub const inferredStructType = lower_call.inferredStructType;
    pub const constructTupleStruct = lower_call.constructTupleStruct;
    pub const lowerCall = lower_call.lowerCall;
    pub const isConversion = lower_call.isConversion;
    pub const cowFrom = lower_call.cowFrom;
    pub const convertInto = lower_call.convertInto;
    pub const callFromImpl = lower_call.callFromImpl;
    pub const lowerVariantCall = lower_call.lowerVariantCall;
    pub const moduleScope = lower_call.moduleScope;
    pub const resolveFreeFnItem = lower_call.resolveFreeFnItem;
    pub const emitClosureCall = lower_call.emitClosureCall;
    pub const inferClosureRetType = lower_call.inferClosureRetType;
    pub const typeHasUnknown = lower_call.typeHasUnknown;
    pub const typeHasParam = lower_call.typeHasParam;
    pub const unifyTypes = lower_call.unifyTypes;
    pub const refineAggregate = lower_call.refineAggregate;
    pub const InferenceContext = lower_call.InferenceContext;
    pub const inferMatchResultHint = lower_call.inferMatchResultHint;
    pub const BranchContext = lower_call.BranchContext;
    pub const inferBranchHint = lower_call.inferBranchHint;
    pub const inferArms = lower_call.inferArms;
    pub const inferIfBranches = lower_call.inferIfBranches;
    pub const InferredBinding = lower_call.InferredBinding;
    pub const inferBindings = lower_call.inferBindings;
    pub const inferAstExprType = lower_call.inferAstExprType;
    pub const InlineExit = lower_call.InlineExit;
    pub const finishInlineReturn = lower_call.finishInlineReturn;
    pub const lowerInlineBody = lower_call.lowerInlineBody;
    pub const invokeInlineCallableZero = lower_call.invokeInlineCallableZero;
    pub const invokeInlineCallable = lower_call.invokeInlineCallable;
    pub const bindClosureArgument = lower_call.bindClosureArgument;
    pub const invokeInlineCallableArgs = lower_call.invokeInlineCallableArgs;
    pub const genericIndex = lower_call.genericIndex;
    pub const inferWhereOutputs = lower_call.inferWhereOutputs;
    pub const inferCallableOutput = lower_call.inferCallableOutput;
    pub const referencePointee = lower_call.referencePointee;
    pub const inferSourceType = lower_call.inferSourceType;
    pub const inferCallType = lower_call.inferCallType;
    pub const resolveTypeNodeIn = lower_call.resolveTypeNodeIn;
    pub const externScalar = lower_call.externScalar;
    pub const emitExternCall = lower_call.emitExternCall;
    pub const pathTurbofish = lower_call.pathTurbofish;
    pub const VariantInference = lower_call.VariantInference;
    pub const variantHint = lower_call.variantHint;
    pub const segmentTurbofish = lower_call.segmentTurbofish;
    pub const evalConstArg = lower_call.evalConstArg;
    pub const parseFnArgs = lower_call.parseFnArgs;
    pub const emitGenericItemCall = lower_call.emitGenericItemCall;
    pub const emitFnPointerCall = lower_call.emitFnPointerCall;
    pub const emitDirectCall = lower_call.emitDirectCall;
    pub const emitPreEvaluatedCall = lower_call.emitPreEvaluatedCall;
    pub const emitAbiCall = lower_call.emitAbiCall;

    pub const readScalarAt = lower_iter.readScalarAt;
    pub const IteratorFrame = lower_iter.IteratorFrame;
    pub const inlineIteratorCall = lower_iter.inlineIteratorCall;
    pub const IterCallable = lower_iter.IterCallable;
    pub const iterCallable = lower_iter.iterCallable;
    pub const IterMode = lower_iter.IterMode;
    pub const IterSpec = lower_iter.IterSpec;
    pub const Adapter = lower_iter.Adapter;
    pub const Consumer = lower_iter.Consumer;
    pub const iteratorCounter = lower_iter.iteratorCounter;
    pub const vecIntoIter = lower_iter.vecIntoIter;
    pub const isArgs = lower_iter.isArgs;
    pub const argsItem = lower_iter.argsItem;
    pub const argsNext = lower_iter.argsNext;
    pub const StoredIterator = lower_iter.StoredIterator;
    pub const storedIterator = lower_iter.storedIterator;
    pub const charsAsStr = lower_iter.charsAsStr;
    pub const charsNext = lower_iter.charsNext;
    pub const iteratorNextMethod = lower_iter.iteratorNextMethod;
    pub const iteratorSource = lower_iter.iteratorSource;
    pub const pollIterator = lower_iter.pollIterator;
    pub const peekOperation = lower_iter.peekOperation;
    pub const iteratorMethod = lower_iter.iteratorMethod;
    pub const cloneCounter = lower_iter.cloneCounter;
    pub const cloneIterator = lower_iter.cloneIterator;
    pub const cloneAdapters = lower_iter.cloneAdapters;
    pub const iteratorHandle = lower_iter.iteratorHandle;
    pub const tuplePair = lower_iter.tuplePair;
    pub const filterItem = lower_iter.filterItem;
    pub const applyAdapters = lower_iter.applyAdapters;
    pub const collectItem = lower_iter.collectItem;
    pub const compareIterators = lower_iter.compareIterators;
    pub const chainNext = lower_iter.chainNext;
    pub const bindCaptures = lower_iter.bindCaptures;
    pub const generatorHint = lower_iter.generatorHint;
    pub const fromFnItem = lower_iter.fromFnItem;
    pub const ownsDeque = lower_iter.ownsDeque;
    pub const dropDequeIterator = lower_iter.dropDequeIterator;
    pub const consumeIterator = lower_iter.consumeIterator;
    pub const iteratorArgument = lower_iter.iteratorArgument;
    pub const reifyLazyIterator = lower_iter.reifyLazyIterator;
    pub const iteratorBoundItem = lower_iter.iteratorBoundItem;
    pub const bindingSym = lower_iter.bindingSym;
    pub const loopBindingHint = lower_iter.loopBindingHint;
    pub const isSimpleUnrollableSubtree = lower_iter.isSimpleUnrollableSubtree;
    pub const forIterator = lower_iter.forIterator;
    pub const singleTail = lower_iter.singleTail;
    pub const forwardedIterator = lower_iter.forwardedIterator;
    pub const lowerForExpr = lower_iter.lowerForExpr;
};

// ============================================================================
// AST Pre-Scan for Captured and Borrowed Locals
// ============================================================================

pub fn collectSlotLocalsInBody(
    gpa: Allocator,
    ws: *workspace.Workspace,
    file_id: FileId,
    ast: *const parser.Ast,
    body_node: NodeIndex,
    out: *std.AutoHashMapUnmanaged(SymId, void),
) Allocator.Error!void {
    var stack: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer stack.deinit(gpa);
    var mutated: SymSet = .empty;
    defer mutated.deinit(gpa);
    try walkSlotLocals(gpa, ws, file_id, ast, body_node, out, &mutated, &stack);
}

const SymSet = std.AutoHashMapUnmanaged(SymId, void);

fn scanFunction(l: *FnLowerer, body: NodeIndex) !void {
    const out = l.out;
    const syms = &out.body_scan_syms;
    if (out.body_scan_cache.get(l.item_id)) |span| {
        for (syms.items[span.slot_start..][0..span.slot_len]) |sym| try l.slot_locals.put(l.gpa, sym, {});
        for (syms.items[span.mut_start..][0..span.mut_len]) |sym| try l.mutated_locals.put(l.gpa, sym, {});
        return;
    }
    try walkSlotLocals(l.gpa, l.ws, l.file_id, l.ast(), body, &l.slot_locals, &l.mutated_locals, &l.node_stack);
    const start: u32 = @intCast(syms.items.len);
    inline for (.{ &l.slot_locals, &l.mutated_locals }) |set| {
        var keys = set.keyIterator();
        while (keys.next()) |k| try syms.append(l.gpa, k.*);
    }
    try out.body_scan_cache.put(l.gpa, l.item_id, .{ .slot_start = start, .slot_len = l.slot_locals.count(), .mut_start = start + l.slot_locals.count(), .mut_len = l.mutated_locals.count() });
}

fn walkSlotLocals(
    gpa: Allocator,
    ws: *workspace.Workspace,
    file_id: FileId,
    ast: *const parser.Ast,
    body_node: NodeIndex,
    out: *SymSet,
    mutated: *SymSet,
    stack: *std.ArrayListUnmanaged(NodeIndex),
) Allocator.Error!void {
    if (body_node == parser.null_node) return;
    const lexed = &ws.files.items(.lexed)[file_id];
    const tags = ast.nodes.items(.tag);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);

    const start = stack.items.len;
    try stack.append(gpa, body_node);

    while (stack.items.len > start) {
        const n = stack.pop().?;
        if (n == parser.null_node or n >= tags.len) continue;
        const tag = tags[n];
        const src_bytes = ws.files.items(.src)[file_id];
        if (tag == .expr_assign or tag == .expr_method_call or (tag == .expr_unary and lexed.tokens.items(.tag)[ast.nodes.items(.main_tok)[n]] == .amp)) {
            var operand = lhss[n];
            while (operand < tags.len and tags[operand] == .expr_paren) operand = lhss[operand];
            if (operand < tags.len and tags[operand] == .expr_path and rhss[operand] == lhss[operand] + 1) {
                const method = if (tag == .expr_method_call) resolve.tokText(src_bytes, lexed, ast.nodes.items(.main_tok)[n]) else "";
                const reader = tag == .expr_method_call and (std.meta.stringToEnum(FnLowerer.ReadOp, method) != null or std.mem.eql(u8, method, "by_ref"));
                const writes = tag == .expr_assign or reader or std.mem.eql(u8, method, "set_ip") or std.mem.eql(u8, method, "set_port");
                if (writes or tag == .expr_unary) {
                    const sym = try ws.interner.intern(gpa, resolve.tokText(src_bytes, lexed, lhss[operand]));
                    if (writes) try mutated.put(gpa, sym, {});
                    if (reader or tag == .expr_unary) try out.put(gpa, sym, {});
                }
            } else if (tag == .expr_assign) try collectIdentRefsInSubtree(gpa, ws, file_id, ast, operand, mutated);
        }
        if (tag == .pat_or or tag == .expr_macro_call) try collectIdentRefsInSubtree(gpa, ws, file_id, ast, n, mutated);
        if (tag == .pat_or) continue;
        if (tag == .stmt_let) {
            const info = ast.letInfo(n);
            if (info.init_expr == parser.null_node) try collectIdentRefsInSubtree(gpa, ws, file_id, ast, info.pat, mutated);
        }
        if (tag == .expr_macro_call) {
            // Macro arguments are parsed lazily. Discover borrows before
            // allocating locals so &mut inside an assertion names real storage.
            const end = rhss[n];
            var bang = ast.nodes.items(.main_tok)[n];
            const tokens = lexed.tokens.items(.tag);
            while (bang < end and tokens[bang] != .bang) bang += 1;
            if (bang + 3 >= end) continue;
            const args = tokens[bang + 2 .. end - 1];
            // write! implicitly mutably borrows a bare destination, including
            // scalar enums whose updated discriminant must survive the call.
            if (bang > 0 and args.len > 0 and args[0] == .ident and (args.len == 1 or args[1] == .comma)) {
                const src = ws.files.items(.src)[file_id];
                const macro_name = resolve.tokText(src, lexed, bang - 1);
                if (std.mem.eql(u8, macro_name, "write") or std.mem.eql(u8, macro_name, "writeln"))
                    try out.put(gpa, try ws.interner.intern(gpa, resolve.tokText(src, lexed, bang + 2)), {});
            }
            if (std.mem.indexOfScalar(@TypeOf(tokens[0]), args, .amp) == null) continue;
            var parsed = try parser.parseExprsFromTokens(gpa, ws.files.items(.src)[file_id], &lexed.tokens, bang + 2, end - 1, &ast.cfg_env);
            defer parsed.deinit(gpa);
            if (parsed.ast.summary.error_count != 0) {
                try collectIdentRefsInSubtree(gpa, ws, file_id, ast, n, out);
                continue;
            }
            for (parsed.args.items) |arg|
                try walkSlotLocals(gpa, ws, file_id, &parsed.ast, arg, out, mutated, stack);
            continue;
        }
        if (tag == .expr_closure) {
            const cinfo = ast.closureInfo(n);
            try collectIdentRefsInSubtree(gpa, ws, file_id, ast, cinfo.body, out);
            continue;
        }
        try pushNodeChildren(gpa, ast, n, lhss[n], rhss[n], stack);
    }
}

pub fn collectIdentRefsInSubtree(
    gpa: Allocator,
    ws: *workspace.Workspace,
    file_id: FileId,
    ast: *const parser.Ast,
    root_node: NodeIndex,
    out: *std.AutoHashMapUnmanaged(SymId, void),
) Allocator.Error!void {
    if (root_node == parser.null_node) return;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tags = ast.nodes.items(.tag);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);
    const tok_tags = lexed.tokens.items(.tag);

    var stack: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer stack.deinit(gpa);
    try stack.append(gpa, root_node);

    while (stack.items.len > 0) {
        const n = stack.pop().?;
        if (n == parser.null_node or n >= tags.len) continue;
        const tag = tags[n];
        if (tag == .pat_ident or tag == .pat_field or tag == .pat_tuple_struct or tag == .pat_struct) {
            try out.put(gpa, try ws.interner.intern(gpa, resolve.tokText(src, lexed, ast.nodes.items(.main_tok)[n])), {});
        }
        if (tag == .expr_path) {
            const t = lhss[n];
            const e = rhss[n];
            if (t < e and t < tok_tags.len and tok_tags[t].isAnyKeywordOrIdent()) {
                const sym = try ws.interner.intern(gpa, resolve.tokText(src, lexed, t));
                try out.put(gpa, sym, {});
            }
            continue;
        }
        if (tag == .expr_struct_field and rhss[n] == parser.null_node) {
            const sym = try ws.interner.intern(gpa, resolve.tokText(src, lexed, ast.nodes.items(.main_tok)[n]));
            try out.put(gpa, sym, {});
            continue;
        }
        if (tag == .expr_macro_call or tag == .pat_path) {
            var t = lhss[n];
            const e = rhss[n];
            while (t < e and t < tok_tags.len) : (t += 1) {
                if (tok_tags[t].isIdentLike()) {
                    const sym = try ws.interner.intern(gpa, resolve.tokText(src, lexed, t));
                    try out.put(gpa, sym, {});
                }
            }
            continue;
        }
        try pushNodeChildren(gpa, ast, n, lhss[n], rhss[n], &stack);
    }
}

pub fn pushNodeChildren(
    gpa: Allocator,
    ast: *const parser.Ast,
    n: NodeIndex,
    lhs: u32,
    rhs: u32,
    stack: *std.ArrayListUnmanaged(NodeIndex),
) Allocator.Error!void {
    switch (ast.nodes.items(.tag)[n]) {
        .pat_tuple, .pat_slice, .pat_tuple_struct, .pat_struct, .expr_block, .expr_array, .expr_tuple, .expr_if, .expr_match, .expr_for, .expr_struct_lit => {
            if (lhs <= rhs and rhs <= ast.extra_data.items.len) {
                try stack.appendSlice(gpa, ast.extra_data.items[lhs..rhs]);
            }
        },
        .expr_call, .expr_method_call => {
            try stack.append(gpa, lhs);
            const args = ast.callArgs(n);
            try stack.appendSlice(gpa, args);
        },
        .stmt_let => {
            const info = ast.letInfo(n);
            if (info.else_block != parser.null_node) try stack.append(gpa, info.else_block);
            try stack.append(gpa, info.pat);
            try stack.append(gpa, info.init_expr);
        },
        .expr_closure => {
            try stack.append(gpa, rhs);
        },
        .expr_match_arm => {
            try stack.append(gpa, lhs);
            try stack.append(gpa, rhs);
            if (ast.match_arm_guards.count() != 0) {
                if (ast.match_arm_guards.get(n)) |g| try stack.append(gpa, g);
            }
        },
        .pat_or, .expr_binary, .expr_assign, .expr_index, .expr_array_repeat, .expr_while, .expr_let_cond, .expr_range => {
            try stack.append(gpa, lhs);
            try stack.append(gpa, rhs);
        },
        .pat_ident, .pat_field, .pat_ref, .expr_unary, .expr_cast, .expr_field, .expr_paren, .expr_try, .expr_return, .expr_break, .expr_loop, .expr_unsafe_block, .expr_const_block, .expr_try_block, .stmt_expr, .stmt_expr_semi => {
            try stack.append(gpa, lhs);
        },
        .expr_struct_field => {
            try stack.append(gpa, rhs);
        },
        else => {},
    }
}

// ============================================================================
// Function & Closure Entry Builders
// ============================================================================

pub fn buildParamIrTypes(tctx: *const typeck.TypeContext, spec: *const MonoFnSpec, abi: FnAbi) [max_ssa_params]IrType {
    var param_ir_types: [max_ssa_params]IrType = @splat(.void);
    var p_idx: usize = 0;
    if (abi.has_sret) {
        param_ir_types[p_idx] = .ptr;
        p_idx += 1;
    }
    for (spec.params[0..spec.param_len]) |p| {
        if (p.ty == typeck.TY_VOID) continue;
        if (isPairType(tctx, p.ty)) {
            param_ir_types[p_idx] = if (tctx.isInt128(p.ty)) .u64 else .ptr;
            param_ir_types[p_idx + 1] = if (tctx.isFatDyn(p.ty)) .ptr else .u64;
            p_idx += 2;
        } else {
            param_ir_types[p_idx] = if (isPtrType(tctx, p.ty) or tctx.isAggregate(p.ty)) .ptr else .u64;
            p_idx += 1;
        }
    }
    if (abi.needsPack()) param_ir_types[pack_index] = .ptr;
    return param_ir_types;
}

pub fn lowerFunctionBody(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    spec: MonoFnSpec,
    abi: FnAbi,
    opts: LowerOptions,
    scratch: *FnScratch,
) !void {
    const fi = spec.file_id;
    const node = res.items.items(.ast_node)[spec.item_id];
    const name_sym = res.items.items(.name)[spec.item_id];
    const param_ir_types = buildParamIrTypes(tctx, &spec, abi);

    var lowerer = FnLowerer{
        .gpa = gpa,
        .ws = ws,
        .res = res,
        .tctx = tctx,
        .out = out,
        .opts = opts,
        .file_id = fi,
        .scope = res.items.items(.scope)[spec.item_id],
        .item_id = spec.item_id,
        .self_ty = spec.self_ty,
        .subst = spec.subst,
        .abi = abi,
        .b = .{ .allocator = gpa, .name = "" },
        .alloca_blk = 0,
        .body_entry = 1,
    };
    defer lowerer.deinit();
    scratch.builder = try ssa.SsaBuilder.init(scratch.arena.allocator(), ws.interner.get(name_sym), param_ir_types[0..abi.physicalCount()], abi.ssa_ret_type);
    scratch.exchange(&lowerer);
    defer scratch.exchange(&lowerer);
    errdefer lowerer.reportLocation(node);

    if (res.declaring_block.get(spec.item_id)) |block| try lowerer.bindEnclosingItems(block);
    const finfo = lowerer.ast().fnInfo(node);
    try scanFunction(&lowerer, finfo.body);

    const alloca_blk = try lowerer.b.createBlock();
    const body_entry = try lowerer.b.createBlock();
    lowerer.alloca_blk = alloca_blk;
    lowerer.body_entry = body_entry;
    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.sealBlock(alloca_blk);

    const incoming = try abi.incoming(&lowerer.b);
    var ssa_p: u8 = 0;
    if (abi.has_sret) {
        lowerer.sret_ptr = incoming[ssa_p];
        ssa_p += 1;
    }
    // Slice bounds checks can split control flow. Keep the allocation block
    // open and continue lowering the body where pattern binding leaves off.
    lowerer.b.switchToBlock(body_entry);
    for (spec.params[0..spec.param_len]) |p| {
        if (p.ty == typeck.TY_VOID) {
            // Unit has a source binding but consumes no ABI argument.
            try lowerer.bindVal(p.name, .{ .kind = .void_val, .ty = p.ty }, p.ty);
            continue;
        }
        if (p.pat_node != parser.null_node and lowerer.ast().nodes.items(.tag)[p.pat_node] != .pat_ident) {
            const pair = isPairType(tctx, p.ty);
            const param_val = Val{
                .kind = if (pair) pairKind(tctx, p.ty) else if (tctx.isAggregate(p.ty)) .agg_ptr else .scalar,
                .ty = p.ty,
                .val = incoming[ssa_p],
                .len = if (pair) incoming[ssa_p + 1] else NONE,
            };
            ssa_p += if (pair) @as(u8, 2) else 1;
            const first = lowerer.locals.items.len;
            try lowerer.bindPattern(p.pat_node, param_val, p.ty);
            if (!p.self_is_ref) try lowerer.trackBindings(first, true, .parameter);
            continue;
        }
        const flags = if (p.pat_node != parser.null_node) lowerer.ast().nodes.items(.rhs)[p.pat_node] else parser.null_node;
        const needs_slot = lowerer.slot_locals.contains(p.name) or tctx.types.items(.tag)[p.ty] == .box_ty or
            (flags != parser.null_node and flags & 1 != 0);
        const first_param = lowerer.locals.items.len;
        if (isPairType(tctx, p.ty)) {
            const p_val = incoming[ssa_p];
            const l_val = incoming[ssa_p + 1];
            ssa_p += 2;
            if (needs_slot) {
                const slot = try lowerer.emitEntryAlloca(16, 8);
                try lowerer.b.store64(slot, p_val, 0);
                try lowerer.b.store64(slot, l_val, 8);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = pairLocal(tctx, p.ty, true), .ty = p.ty, .slot_a = slot });
            } else {
                const pv = lowerer.allocVarId();
                const lv = lowerer.allocVarId();
                try lowerer.b.writeVar(pv, body_entry, p_val);
                try lowerer.b.writeVar(lv, body_entry, l_val);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = pairLocal(tctx, p.ty, false), .ty = p.ty, .slot_a = pv, .slot_b = lv });
                lowerer.rememberBinding(p_val, l_val);
            }
        } else if (tctx.isAggregate(p.ty) and !p.self_is_ref) {
            const p_val = incoming[ssa_p];
            ssa_p += 1;
            try lowerer.locals.append(gpa, .{ .name = p.name, .kind = .agg_slot, .ty = p.ty, .slot_a = p_val });
        } else {
            const p_val = incoming[ssa_p];
            ssa_p += 1;
            if (needs_slot) {
                const slot = try lowerer.emitEntryAlloca(8, 8);
                try lowerer.b.store64(slot, p_val, 0);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = .scalar_slot, .ty = p.ty, .slot_a = slot });
            } else {
                const vid = lowerer.allocVarId();
                try lowerer.b.writeVar(vid, body_entry, p_val);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = .scalar_var, .ty = p.ty, .slot_a = vid });
                lowerer.rememberBinding(p_val, NONE);
            }
        }
        if (!p.self_is_ref) try lowerer.trackBindings(first_param, true, .parameter);
    }

    const body_val = try lowerer.lowerBlockWithHint(finfo.body, abi.ret_ty);
    if (!lowerer.isTerminated()) {
        try lowerer.emitReturnVal(body_val);
    }

    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.jump(body_entry);
    try lowerer.b.sealBlock(body_entry);
}

pub fn lowerClosureBody(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    spec: MonoFnSpec,
    abi: FnAbi,
    opts: LowerOptions,
    scratch: *FnScratch,
) !void {
    const crec = out.closures.items[spec.closure_id];
    const fi = crec.file_id;
    const param_ir_types = buildParamIrTypes(tctx, &spec, abi);

    var lowerer = FnLowerer{
        .gpa = gpa,
        .ws = ws,
        .res = res,
        .tctx = tctx,
        .out = out,
        .opts = opts,
        .file_id = fi,
        .scope = crec.scope,
        .item_id = NONE,
        .self_ty = spec.self_ty,
        .subst = spec.subst,
        .abi = abi,
        .b = .{ .allocator = gpa, .name = "" },
        .alloca_blk = 0,
        .body_entry = 1,
    };
    defer lowerer.deinit();
    scratch.builder = try ssa.SsaBuilder.init(scratch.arena.allocator(), "__blaze_closure", param_ir_types[0..abi.physicalCount()], abi.ssa_ret_type);
    scratch.exchange(&lowerer);
    defer scratch.exchange(&lowerer);

    lowerer.macro_ast = crec.macro_ast;
    errdefer lowerer.reportLocation(crec.node);
    try lowerer.use_aliases.appendSlice(gpa, crec.use_aliases.items);
    try lowerer.local_glob_enums.appendSlice(gpa, crec.local_glob_enums.items);
    const cinfo = lowerer.ast().closureInfo(crec.node);
    lowerer.closure_body = cinfo.body;
    try walkSlotLocals(gpa, ws, fi, lowerer.ast(), cinfo.body, &lowerer.slot_locals, &lowerer.mutated_locals, &lowerer.node_stack);

    const alloca_blk = try lowerer.b.createBlock();
    const body_entry = try lowerer.b.createBlock();
    lowerer.alloca_blk = alloca_blk;
    lowerer.body_entry = body_entry;
    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.sealBlock(alloca_blk);

    // Materialize ALL incoming SSA params first (contiguous at entry before any env loads).
    const incoming = try abi.incoming(&lowerer.b);
    var ssa_p: u8 = 0;
    if (abi.has_sret) {
        lowerer.sret_ptr = incoming[ssa_p];
        ssa_p += 1;
    }

    const first_arg: usize = @intFromBool(spec.param_len != 0 and spec.params[0].is_self);
    const env_ptr = if (first_arg != 0) incoming[ssa_p] else NONE;
    ssa_p += @intCast(first_arg);

    var explicit_p_a: [max_params]ValueId = @splat(NONE);
    var explicit_p_b: [max_params]ValueId = @splat(NONE);
    for (spec.params[first_arg..spec.param_len], 0..) |p, pi| {
        if (p.ty == typeck.TY_VOID) continue;
        if (isPairType(tctx, p.ty)) {
            explicit_p_a[pi] = incoming[ssa_p];
            explicit_p_b[pi] = incoming[ssa_p + 1];
            ssa_p += 2;
        } else {
            explicit_p_a[pi] = incoming[ssa_p];
            ssa_p += 1;
        }
    }

    lowerer.b.switchToBlock(body_entry);
    try lowerer.bindCaptures(env_ptr, crec.captures.items);

    // Bind the argument as a pattern even when its ABI is a scalar (&tuple).
    for (spec.params[first_arg..spec.param_len], 0..) |p, pi| {
        if (p.ty == typeck.TY_VOID) {
            try lowerer.bindClosureArgument(p.pat_node, .{ .kind = .void_val, .ty = p.ty }, p.ty);
            continue;
        }
        const arg = Val{
            .ty = p.ty,
            .kind = if (isPairType(tctx, p.ty)) pairKind(tctx, p.ty) else if (tctx.isAggregate(p.ty)) .agg_ptr else .scalar,
            .val = explicit_p_a[pi],
            .len = explicit_p_b[pi],
        };
        try lowerer.bindClosureArgument(p.pat_node, arg, p.ty);
    }

    const body_val = try lowerer.lowerExprWithHint(cinfo.body, abi.ret_ty);
    try lowerer.consumeLocal(cinfo.body, .move);
    if (!lowerer.isTerminated()) {
        try lowerer.emitReturnVal(try lowerer.coercePair(body_val, abi.ret_ty));
    }

    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.jump(body_entry);
    try lowerer.b.sealBlock(body_entry);
}

// ============================================================================
// Literal & Primitive Helpers
// ============================================================================

pub fn intLiteralSuffix(raw: []const u8) ?TypeId {
    if (raw.len < 2) return null;
    switch (raw[raw.len - 1]) {
        '8' => {
            if (std.mem.endsWith(u8, raw, "u128")) return typeck.TY_U128;
            if (std.mem.endsWith(u8, raw, "i128")) return typeck.TY_I128;
            if (std.mem.endsWith(u8, raw, "u8")) return typeck.TY_U8;
            if (std.mem.endsWith(u8, raw, "i8")) return typeck.TY_I8;
        },
        '6' => {
            if (std.mem.endsWith(u8, raw, "u16")) return typeck.TY_U16;
            if (std.mem.endsWith(u8, raw, "i16")) return typeck.TY_I16;
        },
        '2' => {
            if (std.mem.endsWith(u8, raw, "u32")) return typeck.TY_U32;
            if (std.mem.endsWith(u8, raw, "i32")) return typeck.TY_I32;
        },
        '4' => {
            if (std.mem.endsWith(u8, raw, "u64")) return typeck.TY_U64;
            if (std.mem.endsWith(u8, raw, "i64")) return typeck.TY_I64;
        },
        'e' => {
            if (std.mem.endsWith(u8, raw, "usize")) return typeck.TY_USIZE;
            if (std.mem.endsWith(u8, raw, "isize")) return typeck.TY_ISIZE;
        },
        else => return null,
    }
    return null;
}

pub fn inferIntLitType(raw: []const u8, hint_ty: TypeId) TypeId {
    if (intLiteralSuffix(raw)) |ty| return ty;
    if (hint_ty == typeck.TY_U128 or hint_ty == typeck.TY_I128) return hint_ty;
    if (hint_ty >= typeck.TY_U8 and hint_ty <= typeck.TY_ISIZE) return hint_ty;
    return typeck.TY_U64;
}

pub const primitiveFromName = typeck.primitiveFromName;

pub fn parseByteOrCharLit(raw: []const u8) u64 {
    var s = raw;
    if (std.mem.startsWith(u8, s, "b'")) s = s[2..] else if (std.mem.startsWith(u8, s, "'")) s = s[1..];
    if (std.mem.endsWith(u8, s, "'")) s = s[0 .. s.len - 1];
    if (s.len == 0) return 0;
    if (s[0] == '\\' and s.len >= 2) {
        return switch (s[1]) {
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            '0' => 0,
            '\\' => '\\',
            '\'' => '\'',
            '"' => '"',
            'x' => if (s.len >= 4) (std.fmt.parseInt(u8, s[2..4], 16) catch 0) else 0,
            else => s[1],
        };
    }
    return std.unicode.utf8Decode(s) catch s[0];
}

// Generic arguments live in token spans. Recover tuple boundaries before
// resolving their fields, since the path resolver only handles unit tuples.
pub fn resolveLowerType(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tc: *typeck.TypeContext, fi: FileId, node: NodeIndex, subst: *const typeck.TypeSubst) Allocator.Error!TypeId {
    return resolveLowerTypeInAst(&ws.files.items(.ast)[fi], gpa, ws, res, tc, fi, node, subst);
}

pub fn resolveLowerTypeInAst(ast: *const parser.Ast, gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tc: *typeck.TypeContext, fi: FileId, node: NodeIndex, subst: *const typeck.TypeSubst) Allocator.Error!TypeId {
    const ty = try typeck.resolveTypeInAst(ast, gpa, ws, res, tc, fi, node, subst);
    if (node == parser.null_node) return ty;
    const nodes = &ast.nodes;
    if (nodes.items(.tag)[node] != .ty_path) return ty;
    const tag = tc.types.items(.tag)[ty];
    if (tag != .option_ty and tag != .vec_ty) return ty;
    const tokens = ws.files.items(.lexed)[fi].tokens.items(.tag);
    const saved = nodes.get(node);
    var i = saved.lhs;
    while (i < saved.rhs and tokens[i] != .lt) i += 1;
    if (i + 4 >= saved.rhs or tokens[i + 1] != .l_paren or tokens[saved.rhs - 2] != .r_paren) return ty;
    var fields: std.ArrayListUnmanaged(TypeId) = .empty;
    defer fields.deinit(gpa);
    i += 2;
    var start = i;
    var depth: u32 = 0;
    while (i <= saved.rhs - 2) : (i += 1) {
        if (depth == 0 and (tokens[i] == .comma or tokens[i] == .r_paren)) {
            if (i > start) {
                try fields.append(gpa, try typeck.resolveTypePathTokens(gpa, ws, res, tc, fi, start, i, subst));
            }
            start = i + 1;
        } else switch (tokens[i]) {
            .lt, .l_paren, .l_bracket => depth += 1,
            .gt, .r_paren, .r_bracket => depth -|= 1,
            else => {},
        }
    }
    if (fields.items.len == 0) return ty;
    const tuple = try tc.internTuple(gpa, fields.items);
    return if (tag == .option_ty) tc.internOption(gpa, tuple) else tc.internVec(gpa, tuple);
}

test {
    _ = @import("lower/tests.zig");
}

test "repeated nested const slice accesses share one static getter" {
    const testing = std.testing;
    const gpa = testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "tables",
        \\#![no_core]
        \\const RANGES: &[(char, char)] = &[('a', 'z'), ('A', 'Z'), ('0', '9'), ('\u{100}', '\u{110}')];
        \\const TABLE: &[(&str, &[(char, char)])] = &[
        \\    ("one", RANGES), ("two", RANGES), ("three", RANGES), ("four", RANGES),
        \\];
        \\pub fn count() -> usize { TABLE.len() + TABLE.len() }
    );
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try testing.expectEqual(0, res.error_count);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try testing.expectEqual(0, tctx.error_count);
    var lowered = try lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi, .emit_macho_entry = false });
    defer lowered.deinit(gpa);
    try @import("../ir/opt.zig").validateModule(gpa, &lowered.module);
    var getters: usize = 0;
    for (lowered.module.functions.items) |func| {
        if (std.mem.startsWith(u8, func.name, "__blaze_const_")) getters += 1;
    }
    try testing.expectEqual(1, getters);
}

test "wide calls pack 28 logical parameters into eight physical arguments" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "wide",
        \\#![no_core]
        \\fn wide(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64,
        \\        h: u64, i: u64, j: u64, k: u64, l: u64, m: u64, n: u64,
        \\        o: u64, p: u64, q: u64, r: u64, s: u64, t: u64, u: u64,
        \\        v: u64, w: u64, x: u64, y: u64, z: u64, aa: u64, ab: u64) -> u64 { ab }
        \\pub fn run() -> u64 {
        \\    wide(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
        \\         15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28)
        \\}
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try std.testing.expectEqual(0, res.error_count);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try std.testing.expectEqual(0, tctx.error_count);
    var lowered = try lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi, .emit_macho_entry = false });
    defer lowered.deinit(gpa);
    try @import("../ir/opt.zig").validateModule(gpa, &lowered.module);
    for (lowered.module.functions.items) |func| {
        if (func.param_count != 8) continue;
        try std.testing.expectEqual(.ptr, func.param_types[pack_index]);
        return;
    }
    return error.MissingPackedFunction;
}
