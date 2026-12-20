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

const std = @import("std");
const Allocator = std.mem.Allocator;
const cas = @import("../cas.zig");
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser.zig");
const ssa = @import("../ir/ssa.zig");
const workspace = @import("workspace.zig");
const resolve = @import("resolve.zig");
const typeck = @import("typeck.zig");
const runtime_helpers = @import("runtime_helpers.zig");
const macro = @import("../front/macro.zig");

const SymId = cas.SymId;
const ItemId = resolve.ItemId;
const FileId = workspace.FileId;
const NodeIndex = parser.NodeIndex;
const TypeId = typeck.TypeId;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const FnId = ssa.FnId;
const VarId = ssa.VarId;
const IrType = ssa.IrType;
const Op = ssa.Op;
const NONE = ssa.NONE;

pub const LowerMode = enum {
    native,
    sfi,
};

pub const LowerOptions = struct {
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

pub const ClosureCallKey = struct {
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

pub const ClosureRecord = struct {
    parse_target: ?TypeId = null,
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

    fn deinit(self: *ClosureRecord, gpa: Allocator) void {
        self.captures.deinit(gpa);
        self.use_aliases.deinit(gpa);
        self.local_glob_enums.deinit(gpa);
    }
};

const max_params = 16;
const max_ssa_params = 24;
const pack_index = 7;

pub const FnAbi = struct {
    item_id: ItemId,
    fn_id: FnId,
    has_sret: bool,
    ret_ty: TypeId,
    ssa_param_count: u8,
    ssa_ret_type: IrType,

    fn physicalCount(self: FnAbi) u8 {
        return @min(self.ssa_param_count, pack_index + 1);
    }

    fn needsPack(self: FnAbi) bool {
        return self.ssa_param_count > self.physicalCount();
    }

    fn incoming(self: FnAbi, b: *ssa.SsaBuilder) ![max_ssa_params]ValueId {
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

const Helper = enum { utf8_error, str_boundary, replace_str, chars, lowercase, repeat, vec_reserve_elem, fs_read, fs_write, fd_write_all, fs_metadata, fs_read_dir, fmt_u64, fmt_i64, bstr_escape, bstr_unescape, memrchr, memchr_count, udiv128, box_alloc, args_next, f64_exp };

const VtableKey = struct { concrete_ty: TypeId, trait_sym: SymId };

pub const LoweredModule = struct {
    const static_capacity = 16384;

    macro_asts: std.ArrayListUnmanaged(*parser.Ast) = .empty,
    vtable_cache: std.AutoHashMapUnmanaged(VtableKey, u32) = .empty,
    test_fns: std.ArrayListUnmanaged(LoweredTest) = .empty,
    helpers: std.EnumArray(Helper, ?FnId) = .initFill(null),
    module: ssa.Module = .{},
    main_fn: ?FnId = null,
    entry_fn: ?FnId = null,
    fn_by_name: std.AutoHashMapUnmanaged(SymId, FnId) = .empty,
    fn_by_item: std.AutoHashMapUnmanaged(ItemId, FnId) = .empty,
    fn_abis: std.ArrayListUnmanaged(FnAbi) = .empty,
    fn_specs: std.ArrayListUnmanaged(MonoFnSpec) = .empty,

    // Demand-driven monomorphization & runtime helper caches
    mono_map: std.AutoHashMapUnmanaged(MonoKey, FnId) = .empty,
    closure_fn_map: std.AutoHashMapUnmanaged(ClosureCallKey, FnId) = .empty,
    closures: std.ArrayListUnmanaged(ClosureRecord) = .empty,
    work_queue: std.ArrayListUnmanaged(FnId) = .empty,

    // Global word 24 points to a zero-filled arena shared by all statics.
    static_offsets: std.AutoHashMapUnmanaged(ItemId, u32) = .empty,
    static_end: u32 = 0,
    vec_reserve_fn: ?FnId = null,
    vec_push_fn: ?FnId = null,
    vec_extend_fn: ?FnId = null,
    args_iter_ty: ?TypeId = null,
    args_os_iter_ty: ?TypeId = null,
    byte_matches_ty: ?TypeId = null,
    output_stream_ty: ?TypeId = null,
    bytes_eq_fn: ?FnId = null,
    validate_utf8_fn: ?FnId = null,

    pub fn deinit(self: *LoweredModule, gpa: Allocator) void {
        self.static_offsets.deinit(gpa);
        self.vtable_cache.deinit(gpa);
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
        self.mono_map.deinit(gpa);
        self.closure_fn_map.deinit(gpa);
        for (self.closures.items) |*c| c.deinit(gpa);
        self.closures.deinit(gpa);
        self.work_queue.deinit(gpa);
    }

    pub fn findFn(self: *const LoweredModule, ws: *const workspace.Workspace, name: []const u8) ?FnId {
        const sym = ws.interner.lookup(name) orelse return null;
        return self.fn_by_name.get(sym);
    }
};

const ValKind = enum {
    void_val,
    scalar,
    agg_ptr,
    slice,
    int128,
    dyn_obj,
};

const PendingStride = union(enum) { reserve: ValueId, clone: ValueId };

const Val = struct {
    kind: ValKind,
    ty: TypeId,
    val: ValueId = NONE,
    len: ValueId = NONE,
    pending_stride: ?PendingStride = null,
};

const LocalKind = enum {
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

fn isPairKind(kind: ValKind) bool {
    return kind == .slice or kind == .int128 or kind == .dyn_obj;
}

fn isPairType(tc: *const typeck.TypeContext, ty: TypeId) bool {
    return tc.isFatSlice(ty) or tc.isInt128(ty) or tc.isFatDyn(ty);
}

fn pairKind(tc: *const typeck.TypeContext, ty: TypeId) ValKind {
    if (tc.isInt128(ty)) return .int128;
    if (tc.isFatDyn(ty)) return .dyn_obj;
    return .slice;
}

fn pairLocal(tc: *const typeck.TypeContext, ty: TypeId, slot: bool) LocalKind {
    if (tc.isInt128(ty)) return if (slot) .int128_slot else .int128_var;
    if (tc.isFatDyn(ty)) return if (slot) .dyn_slot else .dyn_var;
    return if (slot) .slice_slot else .slice_var;
}

const LocalBinding = struct {
    name: SymId,
    kind: LocalKind,
    ty: TypeId,
    /// `.scalar_var`: Braun `VarId`. `.scalar_slot`/`.agg_slot`/`.slice_slot`: stack ptr `ValueId`. `.slice_var`: ptr `VarId`.
    slot_a: u32,
    /// `.slice_var`: len `VarId`.
    slot_b: u32 = NONE,
    pending_stride: ?PendingStride = null,
};

const LoopCtx = struct {
    continue_blk: BlockId,
    break_blk: BlockId,
    break_var: ?VarId,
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
    var out: LoweredModule = .{};
    errdefer out.deinit(gpa);

    const kinds = res.items.items(.kind);
    const names = res.items.items(.name);
    const file_ids = res.items.items(.file_id);
    const ast_nodes = res.items.items(.ast_node);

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
            _ = try ensureMonoFn(gpa, ws, res, tctx, &out, item_id, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
        }
    }

    if (out.work_queue.items.len == 0) return error.NoFunctionsToLower;

    // 2. Drain demand-driven work queue (FIFO) until transitive closure of reachable items is lowered!
    var q_idx: usize = 0;
    while (q_idx < out.work_queue.items.len) : (q_idx += 1) {
        const fn_id = out.work_queue.items[q_idx];
        const spec = out.fn_specs.items[fn_id];
        const abi = out.fn_abis.items[fn_id];
        switch (spec.kind) {
            .fn_item => {
                const func = lowerFunction(gpa, ws, res, tctx, &out, spec, abi, opts) catch |err| {
                    if (opts.print_error) {
                        const fpath = ws.interner.get(ws.files.items(.path)[spec.file_id]);
                        const fname = ws.interner.get(res.items.items(.name)[spec.item_id]);
                        std.debug.print("blaze: lower error {s} in {s}::{s}\n", .{ @errorName(err), fpath, fname });
                    }
                    return err;
                };
                out.module.functions.items[fn_id] = func;
            },
            .closure => {
                const func = lowerClosureFunction(gpa, ws, res, tctx, &out, spec, abi, opts) catch |err| {
                    if (opts.print_error) {
                        const fpath = ws.interner.get(ws.files.items(.path)[spec.file_id]);
                        std.debug.print("blaze: lower error {s} in closure#{d} ({s})\n", .{ @errorName(err), spec.closure_id, fpath });
                    }
                    return err;
                };
                out.module.functions.items[fn_id] = func;
            },
            .runtime_helper => {}, // Already materialized when reserved!
        }
    }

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

/// Trait declarations share signature resolution with concrete bodies.
fn resolveFnSpec(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    item_id: ItemId,
    concrete_self: TypeId,
    type_args_in: [4]TypeId,
    const_args_in: [4]u64,
    require_body: bool,
) !MonoFnSpec {
    const fi = res.items.items(.file_id)[item_id];
    const node = res.items.items(.ast_node)[item_id];
    const ast = &ws.files.items(.ast)[fi];
    const lexed = &ws.files.items(.lexed)[fi];
    const tok_tags = lexed.tokens.items(.tag);
    const finfo = ast.fnInfo(node);
    if (require_body and finfo.body == parser.null_node) return error.UnknownFunction;

    // Build substitution environment for `Self`, `Self::Assoc`, generic types `<A, N>`, and const generics `<const N: usize>`.
    var subst = if (concrete_self < tctx.types.len) switch (tctx.types.items(.tag)[concrete_self]) {
        .struct_ty => tctx.structs.items(.subst)[tctx.types.items(.a)[concrete_self]],
        .enum_ty => tctx.enums.items(.subst)[tctx.types.items(.a)[concrete_self]],
        else => typeck.TypeSubst{},
    } else typeck.TypeSubst{};
    subst.scope = res.items.items(.scope)[item_id];
    subst.self_ty = concrete_self;
    subst.self_owner_sym = tctx.structNameSym(concrete_self) orelse .empty;
    const gparams = try typeck.extractFnGenericParams(gpa, ws, fi, node);
    var t_idx: usize = 0;
    var c_idx: usize = 0;
    for (0..gparams.len) |gi| {
        if (gparams.is_const[gi]) {
            const cval = if (c_idx < 4) const_args_in[c_idx] else 0;
            subst.addConst(gparams.syms[gi], cval);
            c_idx += 1;
        } else {
            const arg_ty = if (t_idx < 4 and type_args_in[t_idx] != typeck.TY_ERROR) type_args_in[t_idx] else typeck.TY_VOID;
            subst.add(gparams.syms[gi], arg_ty);
            t_idx += 1;
        }
    }

    var spec = MonoFnSpec{
        .kind = .fn_item,
        .item_id = item_id,
        .file_id = fi,
        .self_ty = concrete_self,
        .subst = subst,
    };

    var impl_trait_idx: usize = t_idx;
    for (finfo.params) |pnode| {
        const p_tok = ast.nodes.items(.main_tok)[pnode];
        const p_lhs = ast.nodes.items(.lhs)[pnode];
        const p_rhs = ast.nodes.items(.rhs)[pnode];
        if (p_lhs == parser.null_node) {
            if (p_tok < tok_tags.len and tok_tags[p_tok] == .dot_dot_dot) continue;
            var off = p_tok;
            var is_ref = false;
            var is_mut = false;
            if (off < tok_tags.len and tok_tags[off] == .amp) {
                is_ref = true;
                off += 1;
                if (off < tok_tags.len and tok_tags[off] == .lifetime) off += 1;
            }
            if (off < tok_tags.len and tok_tags[off] == .kw_mut) {
                is_mut = true;
                off += 1;
            }
            const self_sym = try ws.interner.intern(gpa, "self");
            const p_ty: TypeId = if (p_rhs != parser.null_node)
                try resolveLowerType(gpa, ws, res, tctx, fi, p_rhs, &subst)
            else if (is_ref)
                try tctx.internRef(gpa, concrete_self, is_mut)
            else
                concrete_self;
            if (spec.param_len >= spec.params.len) return error.TooManyParams;
            spec.params[spec.param_len] = .{
                .name = self_sym,
                .ty = p_ty,
                .is_self = true,
                .self_is_ref = is_ref,
            };
            spec.param_len += 1;
        } else {
            const pname = try typeck.extractPatNameSym(gpa, ws, fi, p_lhs);
            const p_ty = if (p_rhs != parser.null_node and ast.nodes.items(.tag)[p_rhs] == .ty_impl_trait) blk: {
                const ty_arg = if (impl_trait_idx < 4 and type_args_in[impl_trait_idx] != typeck.TY_ERROR) type_args_in[impl_trait_idx] else typeck.TY_VOID;
                impl_trait_idx += 1;
                break :blk ty_arg;
            } else if (p_rhs != parser.null_node)
                try resolveLowerType(gpa, ws, res, tctx, fi, p_rhs, &subst)
            else
                typeck.TY_U64;
            if (spec.param_len >= spec.params.len) return error.TooManyParams;
            spec.params[spec.param_len] = .{
                .name = pname,
                .ty = p_ty,
                .is_self = false,
                .self_is_ref = false,
                .pat_node = p_lhs,
            };
            spec.param_len += 1;
        }
    }

    spec.ret_ty = if (finfo.ret_ty != parser.null_node)
        try resolveLowerType(gpa, ws, res, tctx, fi, finfo.ret_ty, &subst)
    else
        typeck.TY_VOID;

    return spec;
}

fn ensureMonoFn(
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

fn ensureMonoFnWithConsts(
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
    const concrete_self = if (self_ty_in != typeck.TY_ERROR) tctx.derefAll(self_ty_in) else blk: {
        const owner_sym = res.items.items(.owner_type)[item_id];
        if (owner_sym != .empty) {
            if (res.scopedType(res.items.items(.scope)[item_id], owner_sym) orelse res.lookupType(owner_sym)) |ti| {
                if (tctx.item_to_type.get(ti)) |st| break :blk st;
            }
        }
        break :blk typeck.TY_ERROR;
    };

    const key = MonoKey{
        .item_id = item_id,
        .self_ty = concrete_self,
        .type_args = type_args_in,
        .const_args = const_args_in,
    };
    if (out.mono_map.get(key)) |existing| return existing;

    const spec = try resolveFnSpec(gpa, ws, res, tctx, item_id, concrete_self, type_args_in, const_args_in, true);
    const fn_id: FnId = @intCast(out.fn_abis.items.len);
    const abi = try computeFnAbiFromSpec(tctx, item_id, fn_id, &spec);

    // Reserve placeholder slot in `module.functions` so indices match `fn_id`.
    try out.module.functions.append(gpa, .{ .name = ws.interner.get(res.items.items(.name)[item_id]) });
    try out.fn_abis.append(gpa, abi);
    try out.fn_specs.append(gpa, spec);
    try out.mono_map.put(gpa, key, fn_id);
    if (!out.fn_by_item.contains(item_id)) {
        try out.fn_by_item.put(gpa, item_id, fn_id);
    }
    if (res.items.items(.kind)[item_id] == .fn_def) {
        const nm = res.items.items(.name)[item_id];
        if (!out.fn_by_name.contains(nm)) {
            try out.fn_by_name.put(gpa, nm, fn_id);
        }
    }
    try out.work_queue.append(gpa, fn_id);
    return fn_id;
}

// Type checking addresses syntax by file ID. Borrow the macro tree only for
// that lookup, leaving item resolution and monomorphization on the source AST.
fn withSyntax(ws: *workspace.Workspace, fi: FileId, tree: ?*const parser.Ast, comptime lookup: anytype, args: anytype) @typeInfo(@TypeOf(lookup)).@"fn".return_type.? {
    const syntax = tree orelse return @call(.auto, lookup, args);
    const original = ws.files.items(.ast)[fi];
    ws.files.items(.ast)[fi] = syntax.*;
    defer ws.files.items(.ast)[fi] = original;
    return @call(.auto, lookup, args);
}

fn ensureClosureFn(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    closure_id: u32,
    arg_tys: []const TypeId,
    ret_ty: TypeId,
) !FnId {
    var key = ClosureCallKey{
        .closure_id = closure_id,
        .ret_ty = ret_ty,
    };
    for (0..@min(arg_tys.len, 4)) |i| key.arg_tys[i] = arg_tys[i];
    if (out.closure_fn_map.get(key)) |existing| return existing;

    const crec = &out.closures.items[closure_id];
    const ast = crec.macro_ast orelse &ws.files.items(.ast)[crec.file_id];
    const cinfo = ast.closureInfo(crec.node);

    var spec = MonoFnSpec{
        .kind = .closure,
        .item_id = NONE,
        .file_id = crec.file_id,
        .self_ty = crec.self_ty,
        .subst = crec.subst,
        .closure_id = closure_id,
        .ret_ty = ret_ty,
    };

    // Param 0 is always `&mut env_struct` pointer.
    const env_ptr_ty = try tctx.internRef(gpa, crec.env_struct_ty, true);
    spec.params[0] = .{
        .name = try ws.interner.intern(gpa, "__env"),
        .ty = env_ptr_ty,
        .is_self = true,
        .self_is_ref = true,
    };
    spec.param_len = 1;

    for (0..cinfo.param_count) |pi| {
        const pat = cinfo.param_pairs[pi * 2];
        const pty_node = cinfo.param_pairs[pi * 2 + 1];
        const pname = try withSyntax(ws, crec.file_id, crec.macro_ast, typeck.extractPatNameSym, .{ gpa, ws, crec.file_id, pat });
        const annot_ty: TypeId = if (pty_node != parser.null_node)
            try withSyntax(ws, crec.file_id, crec.macro_ast, resolveLowerType, .{ gpa, ws, res, tctx, crec.file_id, pty_node, &crec.subst })
        else
            typeck.TY_ERROR;
        const pty = if (annot_ty != typeck.TY_ERROR)
            annot_ty
        else if (pi < arg_tys.len and arg_tys[pi] != typeck.TY_VOID and arg_tys[pi] != typeck.TY_ERROR)
            arg_tys[pi]
        else
            typeck.TY_U64;
        if (spec.param_len >= spec.params.len) return error.TooManyParams;
        spec.params[spec.param_len] = .{
            .name = pname,
            .ty = pty,
            .is_self = false,
            .self_is_ref = false,
            .pat_node = pat,
        };
        spec.param_len += 1;
    }

    const fn_id: FnId = @intCast(out.fn_abis.items.len);
    const abi = try computeFnAbiFromSpec(tctx, NONE, fn_id, &spec);

    try out.module.functions.append(gpa, .{ .name = "__blaze_closure" });
    try out.fn_abis.append(gpa, abi);
    try out.fn_specs.append(gpa, spec);
    try out.closure_fn_map.put(gpa, key, fn_id);
    try out.work_queue.append(gpa, fn_id);
    return fn_id;
}

fn ensureVecReserveFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.vec_reserve_fn) |id| return id;
    const func = try runtime_helpers.emitVecReserve(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, 2, .void);
    out.vec_reserve_fn = id;
    return id;
}

fn ensureVecPushFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.vec_push_fn) |id| return id;
    const res_id = try ensureVecReserveFn(gpa, out);
    const func = try runtime_helpers.emitVecPush(gpa, res_id);
    const id = try appendRuntimeHelper(gpa, out, func, 2, .void);
    out.vec_push_fn = id;
    return id;
}

fn ensureVecExtendFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.vec_extend_fn) |id| return id;
    const res_id = try ensureVecReserveFn(gpa, out);
    const func = try runtime_helpers.emitVecExtend(gpa, res_id);
    const id = try appendRuntimeHelper(gpa, out, func, 3, .void);
    out.vec_extend_fn = id;
    return id;
}

fn ensureBytesEqFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.bytes_eq_fn) |id| return id;
    const func = try runtime_helpers.emitBytesEq(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, 4, .u64);
    out.bytes_eq_fn = id;
    return id;
}

fn ensureValidateUtf8Fn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.validate_utf8_fn) |id| return id;
    const func = try runtime_helpers.emitValidateUtf8(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, 2, .u64);
    out.validate_utf8_fn = id;
    return id;
}

fn appendRuntimeHelper(gpa: Allocator, out: *LoweredModule, func: ssa.Function, param_count: u8, ret_ir: IrType) !FnId {
    const fn_id: FnId = @intCast(out.fn_abis.items.len);
    try out.module.functions.append(gpa, func);
    try out.fn_abis.append(gpa, .{
        .item_id = NONE,
        .fn_id = fn_id,
        .has_sret = false,
        .ret_ty = if (ret_ir == .void) typeck.TY_VOID else typeck.TY_BOOL,
        .ssa_param_count = param_count,
        .ssa_ret_type = ret_ir,
    });
    try out.fn_specs.append(gpa, .{
        .kind = .runtime_helper,
        .item_id = NONE,
        .file_id = 0,
        .self_ty = typeck.TY_ERROR,
    });
    return fn_id;
}

fn computeFnAbiFromSpec(tctx: *const typeck.TypeContext, item_id: ItemId, fn_id: FnId, spec: *const MonoFnSpec) !FnAbi {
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

fn isPtrType(tctx: *const typeck.TypeContext, ty: TypeId) bool {
    if (ty >= tctx.types.len) return false;
    return switch (tctx.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .box_ty => !isPairType(tctx, ty),
        else => false,
    };
}

const TestPath = struct { offset: u32, len: u32 };

// The JIT invokes a void callback without parameters. A Result-returning
// Rust test requires a hidden return buffer and must fail when it returns Err.
fn emitTestEntry(gpa: Allocator, tctx: *typeck.TypeContext, abi: FnAbi, opts: LowerOptions, path: ?TestPath) !ssa.Function {
    if (abi.ssa_param_count != @intFromBool(abi.has_sret)) return error.UnsupportedConstruct;
    var b = try ssa.SsaBuilder.init(gpa, "_blaze_test_entry", &.{}, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    if (path) |p| {
        const argv = try b.stackAlloc(16, 8);
        try b.store64(argv, try b.strPtr(p.offset, p.len), 0);
        try b.store64(argv, try b.constU64(0), 8);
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
    try emitFailure(&b, opts, .void, 101);
    b.switchToBlock(passed);
    try b.sealBlock(passed);
    try b.ret(null);
    return b.finish();
}

fn emitFailure(b: *ssa.SsaBuilder, opts: LowerOptions, ret: IrType, exit_code: u64) !void {
    if (opts.test_panic_addr != 0) {
        const target = try b.constTyped(.ptr, opts.test_panic_addr);
        _ = try b.callIndirect(target, .void, &.{try b.constU64(exit_code)});
    } else if (opts.mode == .native) {
        _ = try b.syscall(1, &.{try b.constU64(exit_code)});
    }
    try b.ret(if (ret == .void) null else try b.constU64(0));
}

fn emitMachoEntryWrapper(gpa: Allocator, tctx: *typeck.TypeContext, main_id: FnId, main_abi: FnAbi) !ssa.Function {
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

const FnLowerer = struct {
    // Only accept locks whose lexical release point is known.
    lock_binding: NodeIndex = parser.null_node,
    lock_slots: ?*std.ArrayListUnmanaged(ValueId) = null,
    reported_location: bool = false,
    clone_depth: u8 = 0,
    eq_path: std.ArrayListUnmanaged([2]TypeId) = .empty,
    iterators: std.AutoHashMapUnmanaged(ValueId, IterSpec) = .empty,
    adapters: std.ArrayListUnmanaged(Adapter) = .empty,
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    opts: LowerOptions,

    file_id: FileId,
    scope: resolve.ScopeId = 0,
    item_id: ItemId,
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
    loops: std.ArrayListUnmanaged(LoopCtx) = .empty,
    /// Captured and explicitly borrowed locals need stable stack addresses.
    slot_locals: std.AutoHashMapUnmanaged(SymId, void) = .empty,

    fn deinit(self: *FnLowerer) void {
        self.b.deinit();
        self.locals.deinit(self.gpa);
        self.use_aliases.deinit(self.gpa);
        self.local_glob_enums.deinit(self.gpa);
        self.loops.deinit(self.gpa);
        self.eq_path.deinit(self.gpa);
        self.iterators.deinit(self.gpa);
        self.adapters.deinit(self.gpa);
        self.slot_locals.deinit(self.gpa);
    }

    inline fn ast(self: *const FnLowerer) *const parser.Ast {
        return self.macro_ast orelse &self.ws.files.items(.ast)[self.file_id];
    }

    inline fn lexed(self: *const FnLowerer) *const lexer.LexResult {
        return &self.ws.files.items(.lexed)[self.file_id];
    }

    inline fn src(self: *const FnLowerer) []const u8 {
        return self.ws.files.items(.src)[self.file_id];
    }

    inline fn tokSlice(self: *const FnLowerer, tok: u32) []const u8 {
        return resolve.tokText(self.src(), self.lexed(), tok);
    }

    // Report the innermost failing node while its macro AST and file are active.
    fn reportLocation(self: *FnLowerer, node: NodeIndex) void {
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

    inline fn isTerminated(self: *const FnLowerer) bool {
        return self.b.blocks.items[self.b.current_block].terminated;
    }

    fn allocVarId(self: *FnLowerer) VarId {
        const id = self.next_var_id;
        self.next_var_id += 1;
        return id;
    }

    /// Emits a `stack_alloc` into block 0 (`alloca_blk`) so it strictly dominates every
    /// instruction in the function and never grows the stack inside loops.
    fn emitEntryAlloca(self: *FnLowerer, size_bytes: u32, alignment: u32) !ValueId {
        const saved = self.b.current_block;
        self.b.switchToBlock(self.alloca_blk);
        const slot = try self.b.stackAlloc(@max(size_bytes, 8), @max(alignment, 8));
        self.b.switchToBlock(saved);
        return slot;
    }

    fn lookupLocal(self: *const FnLowerer, name: SymId) ?LocalBinding {
        const index = self.localIndex(name) orelse return null;
        return self.locals.items[index];
    }

    fn localIndex(self: *const FnLowerer, name: SymId) ?usize {
        var i = self.locals.items.len;
        while (i > 0) {
            i -= 1;
            if (self.locals.items[i].name == name) return i;
        }
        return null;
    }

    fn lookupBlockUse(self: *const FnLowerer, sym: SymId) ?ItemId {
        var i = self.use_aliases.items.len;
        while (i > 0) {
            i -= 1;
            const alias = self.use_aliases.items[i];
            if (alias.name == sym) return alias.item;
        }
        return null;
    }

    fn lookupScopedConst(self: *const FnLowerer, sym: SymId) ?ItemId {
        if (self.lookupBlockUse(sym)) |id| {
            const k = self.res.items.items(.kind)[id];
            return if (k == .const_def or k == .static_def) id else null;
        }
        if (self.scope != 0) {
            if (self.res.lookupInScope(self.scope, sym)) |id| {
                const k = self.res.items.items(.kind)[id];
                if (k == .const_def or k == .static_def) return id;
            }
        }
        if (self.file_id < self.res.file_scopes.items.len) {
            const fscope = self.res.file_scopes.items[self.file_id];
            if (self.res.lookupInScope(fscope, sym)) |id| {
                const k = self.res.items.items(.kind)[id];
                if (k == .const_def or k == .static_def) return id;
            }
        }
        return self.res.lookupConst(sym);
    }

    fn lookupScopedEnumVariant(self: *const FnLowerer, sym: SymId) ?struct { enum_ty: TypeId, vloc: typeck.EnumVariantLoc } {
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
            for (self.res.enumGlobsInScope(sc)) |enum_item| {
                const ety = self.tctx.item_to_type.get(enum_item) orelse continue;
                if (self.tctx.lookupEnumVariant(ety, sym)) |vloc| {
                    return .{ .enum_ty = ety, .vloc = vloc };
                }
            }
        }
        return null;
    }

    fn maskToWidth(self: *FnLowerer, val: ValueId, ty: TypeId) !ValueId {
        return switch (ty) {
            typeck.TY_U8 => self.b.bitAnd(val, try self.b.constU64(0xFF)),
            typeck.TY_U16 => self.b.bitAnd(val, try self.b.constU64(0xFFFF)),
            typeck.TY_U32 => self.b.bitAnd(val, try self.b.constU64(0xFFFF_FFFF)),
            else => val,
        };
    }

    fn signExtendFromType(self: *FnLowerer, val: ValueId, src_ty: TypeId) !ValueId {
        return switch (src_ty) {
            typeck.TY_I8 => blk: {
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

    fn readLocal(self: *FnLowerer, loc: LocalBinding) !Val {
        return switch (loc.kind) {
            .scalar_var => .{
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
            },
            .slice_var, .dyn_var, .int128_var => .{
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

    fn coercePair(self: *FnLowerer, v: Val, ty: TypeId) anyerror!Val {
        if (v.kind == .void_val or v.ty == ty and isPairKind(v.kind)) return v;
        if (v.kind == .slice and self.tctx.isFatSlice(ty)) {
            // A byte buffer cannot stand in for an array of slice descriptors.
            const expected = self.tctx.sliceElemType(ty) orelse return error.UnsupportedConstruct;
            const actual = self.tctx.sliceElemType(v.ty) orelse return error.UnsupportedConstruct;
            if (self.tctx.isFatSlice(expected) != self.tctx.isFatSlice(actual)) return error.UnsupportedConstruct;
            return v;
        }
        // A borrowed aggregate occupies one pointer slot. Copying the first
        // word of its payload into that slot would turn data into an address.
        if (v.kind == .agg_ptr and ty < self.tctx.types.len and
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
        if (self.tctx.isFatDyn(ty) and v.kind != .dyn_obj) return self.coerceToDynTrait(v, ty);
        return v;
    }

    fn bindVal(self: *FnLowerer, name: SymId, input: Val, declared_ty: TypeId) !void {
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
                    if (self.iterators.get(val.val)) |spec| try self.iterators.put(self.gpa, s, spec);
                    try self.emitCopyBytes(s, val.val, layout.size);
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
                }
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

    fn emitCopyBytes(self: *FnLowerer, dst_ptr: ValueId, src_ptr: ValueId, size_bytes: u32) !void {
        var off: u32 = 0;
        while (off + 8 <= size_bytes) : (off += 8) {
            const w = try self.b.load64(src_ptr, off);
            try self.b.store64(dst_ptr, w, off);
        }
        while (off + 4 <= size_bytes) : (off += 4) {
            const w = try self.b.load32(src_ptr, off);
            try self.b.store32(dst_ptr, w, off);
        }
        while (off < size_bytes) : (off += 1) {
            const w = try self.b.load8(src_ptr, off);
            try self.b.store8(dst_ptr, w, off);
        }
    }

    fn emitLoadTyped(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId) !Val {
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
        const layout = self.tctx.layoutOf(ty);
        const v = switch (layout.size) {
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
        const scalar_ty = if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .enum_ty)
            self.tctx.enums.items(.unit_ty)[self.tctx.types.items(.a)[ty]]
        else
            ty;
        const extended = if (self.tctx.isSigned(scalar_ty)) try self.signExtendFromType(v, scalar_ty) else v;
        return .{ .kind = .scalar, .ty = ty, .val = extended };
    }

    fn emitStoreTyped(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId, input: Val) !void {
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
            try self.emitCopyBytes(dst, val.val, layout.size);
            return;
        }
        const v = try self.toScalar(val);
        const layout = self.tctx.layoutOf(ty);
        switch (layout.size) {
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

    fn toScalar(self: *FnLowerer, v: Val) !ValueId {
        return switch (v.kind) {
            .scalar, .agg_ptr, .slice, .int128, .dyn_obj => v.val,
            .void_val => self.b.constU64(0),
        };
    }

    fn helper(self: *FnLowerer, which: Helper) anyerror!FnId {
        if (self.out.helpers.get(which)) |id| return id;
        const func = try switch (which) {
            .vec_reserve_elem => runtime_helpers.emitVecReserveElem(self.gpa),
            .fs_read => runtime_helpers.emitFsRead(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
            .fs_write => runtime_helpers.emitFsWrite(self.gpa),
            .fd_write_all => runtime_helpers.emitFdWriteAll(self.gpa),
            .fs_metadata => runtime_helpers.emitFsMetadata(self.gpa),
            .fs_read_dir => runtime_helpers.emitFsReadDir(self.gpa, try self.helper(.vec_reserve_elem), try ensureVecReserveFn(self.gpa, self.out)),
            .fmt_u64 => runtime_helpers.emitFmtU64(self.gpa, try ensureVecPushFn(self.gpa, self.out)),
            .fmt_i64 => runtime_helpers.emitFmtI64(self.gpa, try self.helper(.fmt_u64), try ensureVecPushFn(self.gpa, self.out)),
            .utf8_error => runtime_helpers.emitUtf8Error(self.gpa),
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
            .f64_exp => runtime_helpers.emitF64Exp(self.gpa),
            .args_next => runtime_helpers.emitArgsNext(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
        };
        const id = try appendRuntimeHelper(self.gpa, self.out, func, func.param_count, func.ret_type);
        self.out.helpers.set(which, id);
        return id;
    }

    fn emitTrap(self: *FnLowerer, exit_code: u64) !void {
        if (self.isTerminated()) return;
        try emitFailure(&self.b, self.opts, self.abi.ssa_ret_type, exit_code);
    }

    fn emitBoundsCheck(self: *FnLowerer, cond_ok: ValueId) !void {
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

    fn emitReturnVal(self: *FnLowerer, val: Val) !void {
        if (self.isTerminated()) return;
        if (self.abi.has_sret) {
            try self.emitStoreTyped(self.sret_ptr, 0, self.abi.ret_ty, val);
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

    /// Scans subsequent statements in a block for `var_name = Some(expr)` to infer `Option<T>`
    /// when a local binding was declared as `let mut var_name = None;` without a type annotation.
    fn inferNoneOptionHint(self: *FnLowerer, var_sym: SymId, stmts: []const NodeIndex) Allocator.Error!?TypeId {
        const a = self.ast();
        const tags = a.nodes.items(.tag);
        const lhss = a.nodes.items(.lhs);
        const rhss = a.nodes.items(.rhs);
        const target_name = self.ws.interner.get(var_sym);
        var stack: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer stack.deinit(self.gpa);
        for (stmts) |s| try stack.append(self.gpa, s);
        while (stack.items.len > 0) {
            const n = stack.pop().?;
            if (n == parser.null_node or n >= tags.len) continue;
            if (tags[n] == .expr_assign and tags[lhss[n]] == .expr_path) {
                const l_s = lhss[lhss[n]];
                const l_e = rhss[lhss[n]];
                if (l_e > l_s and std.mem.eql(u8, self.tokSlice(l_e - 1), target_name)) {
                    const rhs_n = rhss[n];
                    if (rhs_n != parser.null_node and tags[rhs_n] == .expr_call and tags[lhss[rhs_n]] == .expr_path) {
                        const c_s = lhss[lhss[rhs_n]];
                        const c_e = rhss[lhss[rhs_n]];
                        if (c_e > c_s and std.mem.eql(u8, self.tokSlice(c_e - 1), "Some")) {
                            const cargs = a.callArgs(rhs_n);
                            if (cargs.len == 1) {
                                const inner = cargs[0];
                                if (tags[inner] == .expr_tuple) {
                                    const elems = a.extra_data.items[lhss[inner]..rhss[inner]];
                                    var etys: [8]TypeId = @splat(typeck.TY_U64);
                                    const n_e = @min(elems.len, 8);
                                    const tup_ty = try self.tctx.internTuple(self.gpa, etys[0..n_e]);
                                    return try self.tctx.internOption(self.gpa, tup_ty);
                                }
                                if (tags[inner] == .expr_struct_lit) {
                                    const sn = self.tokSlice(a.nodes.items(.main_tok)[inner]);
                                    if (self.ws.interner.lookup(sn)) |ssym| {
                                        if (self.res.lookupType(ssym)) |ti| {
                                            if (self.tctx.item_to_type.get(ti)) |sty| {
                                                return try self.tctx.internOption(self.gpa, sty);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            try pushNodeChildren(self.gpa, a, n, lhss[n], rhss[n], &stack);
        }
        return null;
    }

    fn localPathSym(self: *FnLowerer, node: NodeIndex) Allocator.Error!SymId {
        const a = self.ast();
        if (node == parser.null_node or a.nodes.items(.tag)[node] != .expr_path) return .empty;
        const start = a.nodes.items(.lhs)[node];
        if (a.nodes.items(.rhs)[node] != start + 1) return .empty;
        return self.ws.interner.intern(self.gpa, self.tokSlice(start));
    }

    fn needsLocalHint(self: *FnLowerer, node: NodeIndex) Allocator.Error!bool {
        const a = self.ast();
        const tags = a.nodes.items(.tag);
        const name = switch (tags[node]) {
            .expr_array_repeat, .expr_array, .expr_macro_call => return true,
            .expr_literal => return self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[node]] == .int_lit,
            .expr_method_call => self.tokSlice(a.nodes.items(.main_tok)[node]),
            .expr_call => blk: {
                const callee = a.nodes.items(.lhs)[node];
                if (tags[callee] != .expr_path) return false;
                const path = self.collectPathSegments(a.nodes.items(.lhs)[callee], a.nodes.items(.rhs)[callee]);
                if (path.len == 0) return false;
                if (path.len == 1) {
                    if (try self.resolveFreeFnItem(path)) |item| {
                        if (self.tctx.fn_sigs.get(item)) |sig| {
                            if (sig.ret_ty < self.tctx.types.len and self.tctx.types.items(.tag)[sig.ret_ty] == .array) return true;
                        }
                    }
                }
                break :blk self.tokSlice(path.toks[path.len - 1]);
            },
            else => return false,
        };
        for ([_][]const u8{ "from_fn", "collect", "try_into", "default", "new", "with_capacity", "unwrap", "expect" }) |candidate| {
            if (std.mem.eql(u8, name, candidate)) return true;
        }
        return false;
    }

    fn inferLocalInitHint(self: *FnLowerer, var_sym: SymId, init_node: NodeIndex, stmts: []const NodeIndex) Allocator.Error!?TypeId {
        const a = self.ast();
        const tags = a.nodes.items(.tag);
        const lhss = a.nodes.items(.lhs);
        const rhss = a.nodes.items(.rhs);
        const vec_ctor = tags[init_node] == .expr_macro_call or tags[init_node] == .expr_call and tags[lhss[init_node]] == .expr_path and blk: {
            const callee = lhss[init_node];
            const path = self.collectPathSegments(lhss[callee], rhss[callee]);
            if (path.len < 2 or !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "Vec")) break :blk false;
            const method = self.tokSlice(path.toks[path.len - 1]);
            break :blk std.mem.eql(u8, method, "new") or std.mem.eql(u8, method, "with_capacity");
        };
        const kind: LocalHintKind = if (vec_ctor) .vector else if (tags[init_node] == .expr_literal) .integer else .other;
        return self.inferLocalUses(var_sym, kind, stmts);
    }

    const LocalHintKind = enum { vector, integer, other };

    fn hintCallItem(self: *FnLowerer, segs: PathSegs) Allocator.Error!?ItemId {
        if (segs.len == 0) return null;
        if (segs.len >= 2) {
            const owner = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 2]));
            const name = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 1]));
            if (self.res.lookupMethodOrTraitDefault(owner, name)) |item| return item;
        }
        return self.resolveFreeFnItem(segs);
    }

    // Look through earlier let bindings before the loop body has been lowered.
    fn hintReceiverType(self: *FnLowerer, node: NodeIndex, stmts: []const NodeIndex, use_node: NodeIndex) Allocator.Error!?TypeId {
        const a = self.ast();
        const tags = a.nodes.items(.tag);
        const lhs = a.nodes.items(.lhs);
        const main = a.nodes.items(.main_tok);
        const item = switch (tags[node]) {
            .expr_path => {
                const sym = try self.localPathSym(node);
                if (sym == .empty) return null;
                var i = stmts.len;
                while (i != 0) {
                    i -= 1;
                    const stmt = stmts[i];
                    if (tags[stmt] != .stmt_let or main[stmt] >= main[use_node]) continue;
                    const info = a.letInfo(stmt);
                    if (try self.bindingSym(info.pat) != sym) continue;
                    if (info.init_expr == parser.null_node) return null;
                    return self.hintReceiverType(info.init_expr, stmts[0..i], stmt);
                }
                const local = self.lookupLocal(sym) orelse return null;
                return local.ty;
            },
            .expr_call => blk: {
                const callee = lhs[node];
                if (tags[callee] != .expr_path) return null;
                break :blk try self.hintCallItem(self.collectPathSegments(lhs[callee], a.nodes.items(.rhs)[callee])) orelse return null;
            },
            .expr_method_call => blk: {
                const ty = try self.hintReceiverType(lhs[node], stmts, node) orelse return null;
                const name = self.tokSlice(main[node]);
                if (ty < self.tctx.types.len and std.mem.eql(u8, name, "unwrap")) {
                    const tag = self.tctx.types.items(.tag)[ty];
                    if (tag == .result_ty or tag == .option_ty) return self.tctx.types.items(.a)[ty];
                }
                const owner = self.tctx.structNameSym(ty) orelse return null;
                const method = try self.ws.interner.intern(self.gpa, name);
                break :blk self.res.lookupMethodOrTraitDefault(owner, method) orelse return null;
            },
            else => return null,
        };
        const sig = self.tctx.fn_sigs.get(item) orelse return null;
        return sig.ret_ty;
    }

    fn inferLocalUses(self: *FnLowerer, var_sym: SymId, kind: LocalHintKind, stmts: []const NodeIndex) Allocator.Error!?TypeId {
        const a = self.ast();
        const tags = a.nodes.items(.tag);
        const lhss = a.nodes.items(.lhs);
        const rhss = a.nodes.items(.rhs);
        const target_name = self.ws.interner.get(var_sym);
        var elem_ty: ?TypeId = null;

        // 1. Check if `abi.ret_ty` (or its Ok/Some payload) is `[T; N]` and `var` is returned.
        var ret_arr_ty: ?TypeId = null;
        if (self.abi.ret_ty < self.tctx.types.len) {
            const rtag = self.tctx.types.items(.tag)[self.abi.ret_ty];
            if (rtag == .array) {
                ret_arr_ty = self.abi.ret_ty;
            } else if (rtag == .result_ty or rtag == .option_ty) {
                const ok_t = self.tctx.types.items(.a)[self.abi.ret_ty];
                if (ok_t < self.tctx.types.len and self.tctx.types.items(.tag)[ok_t] == .array) ret_arr_ty = ok_t;
            }
        }

        var stack: std.ArrayListUnmanaged(NodeIndex) = .empty;
        defer stack.deinit(self.gpa);
        for (stmts) |stmt| {
            if (tags[stmt] == .stmt_let) {
                const pat = a.letInfo(stmt).pat;
                const binding = try withSyntax(self.ws, self.file_id, self.macro_ast, typeck.extractPatNameSym, .{ self.gpa, self.ws, self.file_id, pat });
                if (binding == var_sym) {
                    try pushNodeChildren(self.gpa, a, stmt, lhss[stmt], rhss[stmt], &stack);
                    break;
                }
            }
            try stack.append(self.gpa, stmt);
        }
        while (stack.items.len > 0 and elem_ty == null) {
            const n = stack.pop().?;
            if (n == parser.null_node or n >= tags.len) continue;
            // Unsuffixed counters used as indices carry usize into later tuple pushes.
            if (kind == .integer) {
                if (tags[n] == .expr_index and try self.localPathSym(rhss[n]) == var_sym) return typeck.TY_USIZE;
                try pushNodeChildren(self.gpa, a, n, lhss[n], rhss[n], &stack);
                continue;
            }
            switch (tags[n]) {
                .expr_for => {
                    // A named array element needs its binding's hint before the loop.
                    const parts = a.extra_data.items[lhss[n]..rhss[n]];
                    if (tags[parts[0]] == .pat_tuple and tags[parts[1]] == .expr_array) {
                        const pats = a.extra_data.items[lhss[parts[0]]..rhss[parts[0]]];
                        for (a.extra_data.items[lhss[parts[1]]..rhss[parts[1]]]) |row| {
                            if (tags[row] != .expr_tuple) continue;
                            const fields = a.extra_data.items[lhss[row]..rhss[row]];
                            if (fields.len != pats.len) continue;
                            for (fields, pats) |field, pat| {
                                if (try self.localPathSym(field) != var_sym) continue;
                                const ty = try self.loopBindingHint(pat, parts[2]);
                                if (ty != typeck.TY_ERROR) return ty;
                            }
                        }
                    }
                },
                .stmt_let => if (kind == .vector) {
                    const info = a.letInfo(n);
                    const call = info.init_expr;
                    if (info.ty != parser.null_node and call != parser.null_node and tags[call] == .expr_method_call and
                        try self.localPathSym(lhss[call]) == var_sym and std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[call]), "pop"))
                    {
                        const ty = try withSyntax(self.ws, self.file_id, self.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, self.file_id, info.ty, &self.subst });
                        if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .option_ty)
                            return try self.tctx.internVec(self.gpa, self.tctx.types.items(.a)[ty]);
                    }
                },
                .expr_return => if (try self.localPathSym(lhss[n]) == var_sym) return self.abi.ret_ty,
                .expr_assign => if (try self.localPathSym(rhss[n]) == var_sym) {
                    if (self.lookupLocal(try self.localPathSym(lhss[n]))) |dest| return dest.ty;
                },
                .expr_struct_lit => {
                    for (a.extra_data.items[lhss[n]..rhss[n]]) |field| {
                        if (tags[field] != .expr_struct_field) continue;
                        const key = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[field]));
                        const value = if (rhss[field] == parser.null_node) key else try self.localPathSym(rhss[field]);
                        if (value != var_sym) continue;
                        var tok = a.nodes.items(.main_tok)[n];
                        const tt = self.lexed().tokens.items(.tag);
                        while (tok + 2 < tt.len and tt[tok + 2].isIdentLike() and tt[tok + 1] == .colon_colon) tok += 2;
                        const name = self.tokSlice(tok);
                        const ty = if (std.mem.eql(u8, name, "Self")) self.self_ty else blk: {
                            const item = self.res.lookupType(try self.ws.interner.intern(self.gpa, name)) orelse continue;
                            break :blk self.tctx.item_to_type.get(item) orelse continue;
                        };
                        if (self.tctx.lookupStructField(ty, key)) |loc| return loc.ty;
                    }
                },
                .expr_call => {
                    const cargs = a.callArgs(n);
                    if (tags[lhss[n]] == .expr_path) {
                        const segs = self.collectPathSegments(lhss[lhss[n]], rhss[lhss[n]]);
                        if (segs.len > 0) {
                            const fn_nm = self.tokSlice(segs.toks[segs.len - 1]);
                            if ((std.mem.eql(u8, fn_nm, "Ok") or std.mem.eql(u8, fn_nm, "Some")) and cargs.len == 1) {
                                if (tags[cargs[0]] == .expr_path and rhss[cargs[0]] > lhss[cargs[0]] and std.mem.eql(u8, self.tokSlice(rhss[cargs[0]] - 1), target_name)) {
                                    if (ret_arr_ty) |rt| return rt;
                                }
                            }
                            if ((std.mem.eql(u8, fn_nm, "from_le_bytes") or std.mem.eql(u8, fn_nm, "from_be_bytes")) and cargs.len == 1) {
                                if (tags[cargs[0]] == .expr_path and rhss[cargs[0]] > lhss[cargs[0]] and std.mem.eql(u8, self.tokSlice(rhss[cargs[0]] - 1), target_name)) {
                                    elem_ty = typeck.TY_U8;
                                    break;
                                }
                            }
                            for (cargs, 0..) |arg, ai| {
                                const borrowed = tags[arg] == .expr_unary and self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[arg]] == .amp;
                                if (try self.localPathSym(if (borrowed) lhss[arg] else arg) != var_sym) continue;
                                const item = try self.hintCallItem(segs) orelse break;
                                const sig = self.tctx.fn_sigs.get(item) orelse break;
                                const params = self.tctx.fnSigParams(sig);
                                if (ai >= params.len) break;
                                const ty = params[ai].ty;
                                if (!borrowed) return ty;
                                const target = self.tctx.derefAll(ty);
                                if (target < self.tctx.types.len) switch (self.tctx.types.items(.tag)[target]) {
                                    .array, .struct_ty => return target,
                                    else => {},
                                };
                                if (self.tctx.sliceElemType(ty)) |elem| {
                                    elem_ty = elem;
                                    break;
                                }
                                return target;
                            }
                        }
                    }
                },
                .expr_method_call => {
                    const mname = self.tokSlice(a.nodes.items(.main_tok)[n]);
                    const args = a.methodCallArgs(n);
                    var recv = lhss[n];
                    if (tags[recv] == .expr_index) recv = lhss[recv];
                    const receiver = try self.localPathSym(recv);
                    if (kind == .vector and receiver == var_sym and args.len == 1 and std.mem.eql(u8, mname, "push")) {
                        // Only already-bound arguments are available during lookahead.
                        // A later binding (including tuple components) resolves at push.
                        if (self.lookupLocal(try self.localPathSym(args[0]))) |arg|
                            return try self.tctx.internVec(self.gpa, arg.ty);
                    } else if (receiver == var_sym and args.len == 1 and std.mem.eql(u8, mname, "copy_from_slice")) {
                        var source_node = args[0];
                        if (tags[source_node] == .expr_unary) source_node = lhss[source_node];
                        if (tags[source_node] == .expr_index) source_node = lhss[source_node];
                        if (self.lookupLocal(try self.localPathSym(source_node))) |local| {
                            const ty = self.tctx.derefAll(local.ty);
                            elem_ty = self.tctx.sliceElemType(local.ty);
                            if (ty < self.tctx.types.len) {
                                const tag = self.tctx.types.items(.tag)[ty];
                                if (tag == .array or tag == .vec_ty) elem_ty = self.tctx.types.items(.a)[ty];
                            }
                        }
                    } else {
                        for (args, 1..) |arg, ai| {
                            const borrowed = tags[arg] == .expr_unary and self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[arg]] == .amp;
                            if (try self.localPathSym(if (borrowed) lhss[arg] else arg) != var_sym) continue;
                            const recv_ty = try self.hintReceiverType(recv, stmts, n) orelse break;
                            const owner = self.tctx.structNameSym(recv_ty) orelse break;
                            const method = try self.ws.interner.intern(self.gpa, mname);
                            const item = self.res.lookupMethodOrTraitDefault(owner, method) orelse break;
                            const sig = self.tctx.fn_sigs.get(item) orelse break;
                            const params = self.tctx.fnSigParams(sig);
                            if (ai >= params.len) break;
                            const ty = params[ai].ty;
                            return if (borrowed) self.tctx.derefAll(ty) else ty;
                        }
                    }
                },
                .expr_macro_call => {
                    // Reuse call inference for every argument of qualified calls
                    // inside assertions, including borrowed const-generic arrays.
                    var bang = a.nodes.items(.main_tok)[n];
                    const end = rhss[n];
                    const ttags = self.lexed().tokens.items(.tag);
                    while (bang < end and ttags[bang] != .bang) bang += 1;
                    if (bang + 3 >= end) continue;
                    var ti = bang + 2;
                    while (ti < end and !(ttags[ti] == .ident and std.mem.eql(u8, self.tokSlice(ti), target_name))) ti += 1;
                    if (ti == end) continue;
                    var parsed = try parser.parseExprsFromTokens(self.gpa, self.src(), &self.lexed().tokens, bang + 2, end - 1);
                    defer parsed.deinit(self.gpa);
                    if (parsed.ast.summary.error_count != 0) continue;
                    const outer_ast = self.macro_ast;
                    self.macro_ast = &parsed.ast;
                    defer self.macro_ast = outer_ast;
                    if (try self.inferLocalUses(var_sym, kind, parsed.args.items)) |ty| return ty;
                    // A fixed-size return can constrain the other operand even
                    // when the method receiver is declared inside the loop.
                    if (parsed.args.items.len >= 2 and bang > 0 and std.mem.eql(u8, self.tokSlice(bang - 1), "assert_eq")) {
                        const operands = parsed.args.items[0..2];
                        for (operands, 0..) |operand, i| {
                            const call = operands[1 - i];
                            const mtags = parsed.ast.nodes.items(.tag);
                            const wrapped = mtags[operand] == .expr_call;
                            if (wrapped) {
                                const ctor = parsed.ast.nodes.items(.lhs)[operand];
                                const payload = parsed.ast.callArgs(operand);
                                if (mtags[ctor] != .expr_path or payload.len != 1 or
                                    !std.mem.eql(u8, self.tokSlice(parsed.ast.nodes.items(.main_tok)[ctor]), "Ok") or
                                    try self.localPathSym(payload[0]) != var_sym) continue;
                            } else if (try self.localPathSym(operand) != var_sym) continue;
                            if (mtags[call] != .expr_call) continue;
                            const callee = parsed.ast.nodes.items(.lhs)[call];
                            if (mtags[callee] != .expr_path) continue;
                            const path = self.collectPathSegments(parsed.ast.nodes.items(.lhs)[callee], parsed.ast.nodes.items(.rhs)[callee]);
                            const item = try self.hintCallItem(path) orelse continue;
                            const sig = self.tctx.fn_sigs.get(item) orelse continue;
                            var ty = sig.ret_ty;
                            if (wrapped) {
                                if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .result_ty) continue;
                                ty = self.tctx.types.items(.a)[ty];
                            }
                            if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .array and
                                self.tctx.types.items(.b)[ty] != 0) return ty;
                        }
                    }
                },
                else => {},
            }
            try pushNodeChildren(self.gpa, a, n, lhss[n], rhss[n], &stack);
        }
        if (elem_ty) |et| {
            if (kind == .vector) return try self.tctx.internVec(self.gpa, et);
            return try self.tctx.internSlice(self.gpa, et);
        }
        return null;
    }

    fn lowerBlock(self: *FnLowerer, block_node: NodeIndex) anyerror!Val {
        return self.lowerBlockWithHint(block_node, typeck.TY_ERROR);
    }

    // Imports, functions and constants share one lexical stack so the
    // innermost declaration wins regardless of how it was introduced.
    fn bindBlockItems(self: *FnLowerer, block: NodeIndex) !void {
        const a = self.ast();
        var globs: std.ArrayListUnmanaged(ItemId) = .empty;
        defer globs.deinit(self.gpa);
        const stmts = a.extra_data.items[a.nodes.items(.lhs)[block]..a.nodes.items(.rhs)[block]];
        for (stmts) |stmt| {
            if (a.nodes.items(.tag)[stmt] != .stmt_item) continue;
            const item = a.nodes.items(.lhs)[stmt];
            if (item == parser.null_node) continue;
            if (self.macro_ast == null) {
                if (self.res.item_by_node.get(.{ .file = self.file_id, .node = item })) |id| {
                    try self.use_aliases.append(self.gpa, .{ .name = self.res.items.items(.name)[id], .item = id });
                    continue;
                }
            }
            if (a.nodes.items(.tag)[item] != .item_use) continue;
            try resolve.collectBlockUse(self.gpa, self.ws, self.res, self.file_id, self.scope, a.nodes.items(.lhs)[item], a.nodes.items(.rhs)[item], &self.use_aliases, &globs);
        }
        for (globs.items) |item| {
            const ty = self.tctx.item_to_type.get(item) orelse return error.UnsupportedConstruct;
            try self.local_glob_enums.append(self.gpa, ty);
        }
    }

    fn lowerBlockWithHint(self: *FnLowerer, block_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const saved_locals = self.locals.items.len;
        defer self.locals.shrinkRetainingCapacity(saved_locals);

        const a = self.ast();
        const span_s = a.nodes.items(.lhs)[block_node];
        const span_e = a.nodes.items(.rhs)[block_node];
        const stmts = a.extra_data.items[span_s..span_e];

        // Item visibility spans the entire block, even before the use statement.
        const saved_uses = self.use_aliases.items.len;
        defer self.use_aliases.shrinkRetainingCapacity(saved_uses);
        const saved_globs = self.local_glob_enums.items.len;
        defer self.local_glob_enums.shrinkRetainingCapacity(saved_globs);
        try self.bindBlockItems(block_node);

        // Propagate the expected tail type back to the binding returned
        // by this block. Only the last binding of a shadowed name is visible.
        const TailBinding = struct { ty: TypeId, stmt: NodeIndex = parser.null_node };
        var returned: std.AutoHashMapUnmanaged(SymId, TailBinding) = .empty;
        defer returned.deinit(self.gpa);
        if (hint_ty < self.tctx.types.len and hint_ty != typeck.TY_ERROR and stmts.len != 0) {
            const tail = stmts[stmts.len - 1];
            if (a.nodes.items(.tag)[tail] == .stmt_expr) {
                var expr = a.nodes.items(.lhs)[tail];
                var expected = hint_ty;
                const tag = self.tctx.types.items(.tag)[expected];
                if ((tag == .option_ty or tag == .result_ty) and a.nodes.items(.tag)[expr] == .expr_call) {
                    const callee = try self.localPathSym(a.nodes.items(.lhs)[expr]);
                    const args = a.callArgs(expr);
                    const ctor: []const u8 = if (tag == .option_ty) "Some" else "Ok";
                    if (args.len == 1 and callee != .empty and std.mem.eql(u8, self.ws.interner.get(callee), ctor)) {
                        expr = args[0];
                        expected = self.tctx.types.items(.a)[expected];
                    }
                }
                if (a.nodes.items(.tag)[expr] == .expr_tuple) {
                    const elems = a.extra_data.items[a.nodes.items(.lhs)[expr]..a.nodes.items(.rhs)[expr]];
                    for (elems, 0..) |elem, i| {
                        const name = try self.localPathSym(elem);
                        if (name == .empty) continue;
                        const field = self.tupleField(expected, @intCast(i)) orelse continue;
                        try returned.put(self.gpa, name, .{ .ty = field.ty });
                    }
                } else {
                    const name = try self.localPathSym(expr);
                    if (name != .empty) try returned.put(self.gpa, name, .{ .ty = expected });
                }
                if (returned.count() != 0) {
                    for (stmts) |stmt| {
                        if (a.nodes.items(.tag)[stmt] != .stmt_let) continue;
                        const pat = a.letInfo(stmt).pat;
                        const sym = try withSyntax(self.ws, self.file_id, self.macro_ast, typeck.extractPatNameSym, .{ self.gpa, self.ws, self.file_id, pat });
                        if (returned.getPtr(sym)) |binding| binding.stmt = stmt;
                    }
                }
            }
        }

        var locks: std.ArrayListUnmanaged(ValueId) = .empty;
        defer locks.deinit(self.gpa);
        var last_val: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        for (stmts, 0..) |stmt, idx| {
            if (a.cfg_disabled_nodes.contains(stmt)) continue;
            if (self.isTerminated()) break;
            const stag = a.nodes.items(.tag)[stmt];
            const is_last = (idx + 1 == stmts.len);
            errdefer self.reportLocation(stmt);
            switch (stag) {
                .stmt_let => {
                    const info = a.letInfo(stmt);
                    const decl_ty: TypeId = if (info.ty != parser.null_node)
                        try withSyntax(self.ws, self.file_id, self.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, self.file_id, info.ty, &self.subst })
                    else
                        typeck.TY_ERROR;
                    var init_hint = decl_ty;
                    if (info.ty == parser.null_node and init_hint == typeck.TY_ERROR and info.init_expr != parser.null_node) {
                        const itag = a.nodes.items(.tag)[info.init_expr];
                        const var_sym = try withSyntax(self.ws, self.file_id, self.macro_ast, typeck.extractPatNameSym, .{ self.gpa, self.ws, self.file_id, info.pat });
                        if (var_sym != .empty) {
                            if (returned.get(var_sym)) |binding| {
                                if (binding.stmt == stmt) init_hint = binding.ty;
                            }
                            if (init_hint == typeck.TY_ERROR and itag == .expr_path) {
                                const ps = a.nodes.items(.lhs)[info.init_expr];
                                const pe = a.nodes.items(.rhs)[info.init_expr];
                                if (pe > ps and std.mem.eql(u8, self.tokSlice(pe - 1), "None")) {
                                    if (try self.inferNoneOptionHint(var_sym, stmts[idx + 1 ..])) |inferred| init_hint = inferred;
                                }
                            } else if (init_hint == typeck.TY_ERROR and try self.needsLocalHint(info.init_expr)) {
                                if (try self.inferLocalInitHint(var_sym, info.init_expr, stmts[idx + 1 ..])) |inferred| init_hint = inferred;
                            }
                        }
                    }
                    const saved_binding = self.lock_binding;
                    const saved_slots = self.lock_slots;
                    defer self.lock_binding = saved_binding;
                    defer self.lock_slots = saved_slots;
                    self.lock_binding = parser.null_node;
                    self.lock_slots = &locks;
                    if (info.init_expr != parser.null_node and a.nodes.items(.tag)[info.init_expr] == .expr_method_call and
                        std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[info.init_expr]), "unwrap"))
                        self.lock_binding = a.nodes.items(.lhs)[info.init_expr];
                    const init_val: Val = if (info.init_expr != parser.null_node)
                        try self.lowerExprWithHint(info.init_expr, init_hint)
                    else blk: {
                        const ty = if (decl_ty != typeck.TY_ERROR) decl_ty else typeck.TY_U64;
                        if (self.tctx.isAggregate(ty)) {
                            const l = self.tctx.layoutOf(ty);
                            const slot = try self.emitEntryAlloca(l.size, l.@"align");
                            break :blk Val{ .kind = .agg_ptr, .ty = ty, .val = slot };
                        }
                        break :blk Val{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(0) };
                    };
                    if (!self.isTerminated()) {
                        const types = &self.tctx.types;
                        const kind = types.items(.tag)[decl_ty];
                        const inferred = switch (kind) {
                            .vec_ty, .set_ty => types.items(.a)[decl_ty] == typeck.TY_ERROR,
                            .map_ty => types.items(.a)[decl_ty] == typeck.TY_ERROR and types.items(.b)[decl_ty] == typeck.TY_ERROR,
                            else => false,
                        };
                        const binding_ty = if (inferred and init_val.ty < types.len and types.items(.tag)[init_val.ty] == kind) init_val.ty else decl_ty;
                        if (info.else_block != parser.null_node) {
                            if (try self.emitPatCondition(info.pat, init_val)) |matched| {
                                const match_blk = try self.b.createBlock();
                                const else_blk = try self.b.createBlock();
                                try self.b.branch(matched, match_blk, else_blk);

                                self.b.switchToBlock(else_blk);
                                try self.b.sealBlock(else_blk);
                                _ = try self.lowerBlock(info.else_block);
                                if (!self.isTerminated()) try self.emitTrap(101);

                                self.b.switchToBlock(match_blk);
                                try self.b.sealBlock(match_blk);
                            }
                        }
                        try self.bindPattern(info.pat, init_val, binding_ty);
                    }
                    last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
                },
                .stmt_expr_semi => {
                    const expr = a.nodes.items(.lhs)[stmt];
                    _ = try self.lowerExpr(expr);
                    last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
                },
                .stmt_expr => {
                    const expr = a.nodes.items(.lhs)[stmt];
                    const discarded_drain = !is_last and a.nodes.items(.tag)[expr] == .expr_method_call and
                        std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[expr]), "drain");
                    const v = try self.lowerExprWithHint(expr, if (is_last) hint_ty else if (discarded_drain) typeck.TY_VOID else typeck.TY_ERROR);
                    if (is_last) last_val = v;
                },
                .stmt_item => {
                    const item_node = a.nodes.items(.lhs)[stmt];
                    if (self.macro_ast != null and item_node != parser.null_node and a.nodes.items(.tag)[item_node] == .item_const) {
                        const kw_tok = a.nodes.items(.main_tok)[item_node];
                        const tok_tags = self.lexed().tokens.items(.tag);
                        var name_tok = kw_tok + 1;
                        if (name_tok < tok_tags.len and tok_tags[name_tok] == .kw_mut) name_tok += 1;
                        if (name_tok < tok_tags.len) {
                            const cname = try self.ws.interner.intern(self.gpa, self.tokSlice(name_tok));
                            const ty_node = a.nodes.items(.lhs)[item_node];
                            const init_expr = a.nodes.items(.rhs)[item_node];
                            const decl_ty: TypeId = if (ty_node != parser.null_node)
                                try withSyntax(self.ws, self.file_id, self.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, self.file_id, ty_node, &self.subst })
                            else
                                typeck.TY_ERROR;
                            if (init_expr != parser.null_node) {
                                const cval = try self.lowerExprWithHint(init_expr, decl_ty);
                                try self.bindVal(cname, cval, decl_ty);
                            }
                        }
                    }
                    last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
                },
                .inner_attr => {
                    last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
                },
                else => {},
            }
        }
        if (!self.isTerminated()) {
            while (locks.pop()) |slot| try self.b.store64(slot, try self.b.constU64(0), 0);
        }
        return self.coercePair(last_val, hint_ty);
    }

    // =========================================================================
    // Expression Lowering
    // =========================================================================

    fn lowerExpr(self: *FnLowerer, node: NodeIndex) anyerror!Val {
        return self.lowerExprWithHint(node, typeck.TY_ERROR);
    }

    fn lowerExprWithHint(self: *FnLowerer, node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        errdefer self.reportLocation(node);
        if (node == parser.null_node or self.isTerminated()) {
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        const a = self.ast();
        const tag = a.nodes.items(.tag)[node];
        const main_tok = a.nodes.items(.main_tok)[node];
        const lhs = a.nodes.items(.lhs)[node];
        const rhs = a.nodes.items(.rhs)[node];

        switch (tag) {
            .expr_block => return self.lowerBlockWithHint(node, hint_ty),
            .expr_unsafe_block, .expr_const_block, .expr_try_block => return self.lowerBlockWithHint(lhs, hint_ty),
            .expr_paren => return self.lowerExprWithHint(lhs, hint_ty),
            .expr_literal => return self.lowerLiteral(main_tok, hint_ty),
            .expr_path => {
                if (self.parsePathTarget(node, hint_ty)) |target| {
                    // Function items carry their identity in the monomorphized callable type.
                    const id: u32 = @intCast(self.out.closures.items.len);
                    const ty = try self.tctx.internClosure(self.gpa, id, typeck.TY_VOID);
                    try self.out.closures.append(self.gpa, .{
                        .parse_target = target,
                        .file_id = self.file_id,
                        .node = node,
                        .self_ty = self.self_ty,
                        .subst = self.subst,
                        .env_struct_ty = typeck.TY_VOID,
                        .closure_ty = ty,
                    });
                    return .{ .kind = .agg_ptr, .ty = ty, .val = try self.emitEntryAlloca(8, 8) };
                }
                return self.lowerPathExpr(lhs, rhs, hint_ty);
            },
            .expr_unary => return self.lowerUnary(main_tok, lhs, rhs, hint_ty),
            .expr_binary => return self.lowerBinary(main_tok, lhs, rhs, hint_ty),
            .expr_assign => return self.lowerAssign(main_tok, lhs, rhs),
            .expr_cast => return self.lowerCast(lhs, rhs),
            .expr_try => return self.lowerTryExpr(lhs, hint_ty),
            .expr_closure => return self.lowerClosureExpr(node),
            .expr_call => return self.lowerCall(node, lhs, hint_ty),
            .expr_method_call => return self.lowerMethodCall(node, main_tok, lhs, hint_ty),
            .expr_field => return self.lowerFieldExpr(main_tok, lhs),
            .expr_index => return self.lowerIndexExpr(lhs, rhs),
            .expr_struct_lit => return self.lowerStructLit(main_tok, lhs, rhs),
            .expr_array => return self.lowerArrayLit(lhs, rhs, hint_ty),
            .expr_array_repeat => return self.lowerArrayRepeat(lhs, rhs, hint_ty),
            .expr_tuple => {
                if (lhs == rhs) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                const elems = a.extra_data.items[lhs..rhs];
                const vals = try self.gpa.alloc(Val, elems.len);
                defer self.gpa.free(vals);
                const tys = try self.gpa.alloc(TypeId, elems.len);
                defer self.gpa.free(tys);
                for (elems, 0..) |node_idx, i| {
                    const field = self.tupleField(hint_ty, @intCast(i));
                    vals[i] = try self.lowerExprWithHint(node_idx, if (field) |f| f.ty else typeck.TY_ERROR);
                    if (field) |f| {
                        if (self.tctx.isInt(f.ty) and self.tctx.isInt(vals[i].ty) and f.ty != vals[i].ty) {
                            const s = try self.toScalar(vals[i]);
                            vals[i] = .{
                                .kind = .scalar,
                                .ty = f.ty,
                                .val = if (self.tctx.isSigned(vals[i].ty)) try self.signExtendFromType(s, vals[i].ty) else try self.maskToWidth(s, vals[i].ty),
                            };
                        }
                    }
                    tys[i] = vals[i].ty;
                }
                const ty = try self.tctx.internTuple(self.gpa, tys);
                const layout = self.tctx.layoutOf(ty);
                const ptr = try self.emitEntryAlloca(layout.size, layout.@"align");
                for (vals, 0..) |v, i| {
                    const field = self.tupleField(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
                    try self.emitStoreTyped(ptr, field.offset, field.ty, v);
                }
                return .{ .kind = .agg_ptr, .ty = ty, .val = ptr };
            },
            .expr_range => {
                if (lhs == parser.null_node or rhs == parser.null_node) return error.UnsupportedConstruct;
                const inclusive = self.lexed().tokens.items(.tag)[main_tok] == .dot_dot_eq;
                const hint_elem: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .range_ty)
                    self.tctx.types.items(.a)[hint_ty]
                else
                    typeck.TY_ERROR;
                const lo_v = try self.lowerExprWithHint(lhs, hint_elem);
                const hi_v = try self.lowerExprWithHint(rhs, if (hint_elem != typeck.TY_ERROR) hint_elem else lo_v.ty);
                const elem_ty: TypeId = if (hint_elem != typeck.TY_ERROR)
                    hint_elem
                else if (hi_v.ty != typeck.TY_ERROR and lo_v.ty == typeck.TY_I64 and hi_v.ty != typeck.TY_I64)
                    hi_v.ty
                else if (lo_v.ty != typeck.TY_ERROR)
                    lo_v.ty
                else
                    typeck.TY_USIZE;
                const ptr = try self.emitEntryAlloca(16, 8);
                try self.b.store64(ptr, try self.toScalar(lo_v), 0);
                try self.b.store64(ptr, try self.toScalar(hi_v), 8);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internRangeInclusive(self.gpa, elem_ty, inclusive), .val = ptr };
            },
            .expr_if => return self.lowerIfExpr(lhs, rhs, hint_ty),
            .expr_match => return self.lowerMatchExpr(lhs, rhs, hint_ty),
            .expr_while => return self.lowerWhileExpr(lhs, rhs),
            .expr_for => return self.lowerForExpr(lhs, rhs),
            .expr_loop => return self.lowerLoopExpr(lhs, hint_ty),
            .expr_return => {
                const rv: Val = if (lhs != parser.null_node)
                    try self.lowerExprWithHint(lhs, self.abi.ret_ty)
                else
                    .{ .kind = .void_val, .ty = typeck.TY_VOID };
                try self.emitReturnVal(rv);
                return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            },
            .expr_break => {
                if (self.loops.items.len > 0) {
                    const loop_idx = self.loops.items.len - 1;
                    if (lhs != parser.null_node) {
                        const bv = try self.lowerExpr(lhs);
                        const lctx = &self.loops.items[loop_idx];
                        if (lctx.break_var) |bvar| {
                            try self.b.writeVar(bvar, self.b.current_block, try self.toScalar(bv));
                            lctx.break_ty = bv.ty;
                            lctx.has_break_val = true;
                        }
                    }
                    const break_blk = self.loops.items[loop_idx].break_blk;
                    if (!self.isTerminated()) try self.b.jump(break_blk);
                }
                return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            },
            .expr_continue => {
                if (self.loops.items.len > 0) {
                    const lctx = self.loops.items[self.loops.items.len - 1];
                    if (!self.isTerminated()) try self.b.jump(lctx.continue_blk);
                }
                return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            },
            .expr_macro_call => return self.lowerMacroExpr(main_tok, rhs, hint_ty),
            else => return .{ .kind = .void_val, .ty = typeck.TY_VOID },
        }
    }

    fn lowerTryExpr(self: *FnLowerer, inner_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        var inner_hint: TypeId = typeck.TY_ERROR;
        if (hint_ty != typeck.TY_ERROR and self.ast().nodes.items(.tag)[inner_node] == .expr_method_call and
            std.mem.eql(u8, self.tokSlice(self.ast().nodes.items(.main_tok)[inner_node]), "try_into"))
        {
            inner_hint = try self.tctx.internResult(self.gpa, hint_ty, typeck.TY_I64);
        } else if (hint_ty != typeck.TY_ERROR and self.abi.ret_ty < self.tctx.types.len) {
            const rtag = self.tctx.types.items(.tag)[self.abi.ret_ty];
            if (rtag == .result_ty) {
                inner_hint = try self.tctx.internResult(self.gpa, hint_ty, self.tctx.types.items(.b)[self.abi.ret_ty]);
            } else if (rtag == .option_ty) {
                inner_hint = try self.tctx.internOption(self.gpa, hint_ty);
            }
        }
        const inner = try self.lowerExprWithHint(inner_node, inner_hint);
        if (inner.ty >= self.tctx.types.len) return inner;
        const tag = self.tctx.types.items(.tag)[inner.ty];

        if (tag == .result_ty) {
            const ok_ty = self.tctx.types.items(.a)[inner.ty];
            const err_ty = self.tctx.types.items(.b)[inner.ty];
            const ptr = try self.toScalar(inner);
            const discr = try self.b.load64(ptr, 0);
            const z = try self.b.constU64(0);
            const is_ok = try self.b.cmp(.cmp_eq, discr, z);

            const ok_blk = try self.b.createBlock();
            const err_blk = try self.b.createBlock();
            try self.b.branch(is_ok, ok_blk, err_blk);

            self.b.switchToBlock(err_blk);
            try self.b.sealBlock(err_blk);
            const err_val = try self.emitLoadTyped(ptr, 8, err_ty);
            const ret_err = try self.emitResultErr(err_val, self.abi.ret_ty);
            try self.emitReturnVal(ret_err);

            self.b.switchToBlock(ok_blk);
            try self.b.sealBlock(ok_blk);
            if (ok_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(ptr, 8, ok_ty);
        }

        if (tag == .option_ty) {
            const inner_ty = self.tctx.types.items(.a)[inner.ty];
            const ptr = try self.toScalar(inner);
            const discr = try self.b.load64(ptr, 0);

            const some_blk = try self.b.createBlock();
            const none_blk = try self.b.createBlock();
            try self.b.branch(discr, some_blk, none_blk);

            self.b.switchToBlock(none_blk);
            try self.b.sealBlock(none_blk);
            const ret_none = try self.emitOptionNone(self.abi.ret_ty);
            try self.emitReturnVal(ret_none);

            self.b.switchToBlock(some_blk);
            try self.b.sealBlock(some_blk);
            if (inner_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(ptr, 8, inner_ty);
        }

        return inner;
    }

    /// Lowers a closure expression into a zero-cost stack-allocated environment struct!
    fn lowerClosureExpr(self: *FnLowerer, closure_node: NodeIndex) anyerror!Val {
        const cinfo = self.ast().closureInfo(closure_node);

        // Collect all outer local names referenced inside this closure body (excluding closure's own params).
        var param_names: std.AutoHashMapUnmanaged(SymId, void) = .empty;
        defer param_names.deinit(self.gpa);
        for (0..cinfo.param_count) |pi| {
            const pat = cinfo.param_pairs[pi * 2];
            const pname = try withSyntax(self.ws, self.file_id, self.macro_ast, typeck.extractPatNameSym, .{ self.gpa, self.ws, self.file_id, pat });
            if (pname != .empty) try param_names.put(self.gpa, pname, {});
        }

        var refs: std.AutoHashMapUnmanaged(SymId, void) = .empty;
        defer refs.deinit(self.gpa);
        try collectIdentRefsInSubtree(self.gpa, self.ws, self.file_id, self.ast(), cinfo.body, &refs);

        var cap_names: std.ArrayListUnmanaged(SymId) = .empty;
        defer cap_names.deinit(self.gpa);
        var cap_tys: std.ArrayListUnmanaged(TypeId) = .empty;
        defer cap_tys.deinit(self.gpa);
        var cap_fields: std.ArrayListUnmanaged(CaptureField) = .empty;
        errdefer cap_fields.deinit(self.gpa);
        var cap_vals: std.ArrayListUnmanaged(Val) = .empty;
        defer cap_vals.deinit(self.gpa);

        // Preserve deterministic capture order from outer `self.locals`.
        const is_move_closure = self.lexed().tokens.items(.tag)[self.ast().nodes.items(.main_tok)[closure_node]] == .kw_move;
        var seen: std.AutoHashMapUnmanaged(SymId, void) = .empty;
        defer seen.deinit(self.gpa);
        var li = self.locals.items.len;
        while (li > 0) {
            li -= 1;
            const loc = self.locals.items[li];
            if (param_names.contains(loc.name)) continue;
            if (!refs.contains(loc.name)) continue;
            if (seen.contains(loc.name)) continue;
            try seen.put(self.gpa, loc.name, {});

            switch (loc.kind) {
                .scalar_slot => {
                    if (is_move_closure) {
                        const v = try self.b.load64(loc.slot_a, 0);
                        try cap_names.append(self.gpa, loc.name);
                        try cap_tys.append(self.gpa, loc.ty);
                        try cap_fields.append(self.gpa, .{
                            .name = loc.name,
                            .ty = loc.ty,
                            .field_offset = 0,
                            .by_slot_ptr = false,
                            .is_pair = false,
                        });
                        try cap_vals.append(self.gpa, .{ .kind = .scalar, .ty = loc.ty, .val = v });
                    } else {
                        // Store pointer to outer scalar slot (`*mut T`) so mutations propagate back!
                        const ptr_ty = try self.tctx.internPtr(self.gpa, loc.ty, true);
                        try cap_names.append(self.gpa, loc.name);
                        try cap_tys.append(self.gpa, ptr_ty);
                        try cap_fields.append(self.gpa, .{
                            .name = loc.name,
                            .ty = loc.ty,
                            .field_offset = 0,
                            .by_slot_ptr = true,
                            .is_pair = false,
                        });
                        try cap_vals.append(self.gpa, .{ .kind = .scalar, .ty = ptr_ty, .val = loc.slot_a });
                    }
                },
                .slice_slot, .dyn_slot, .int128_slot => {
                    if (is_move_closure) {
                        const pv = try self.b.load64(loc.slot_a, 0);
                        const lv = try self.b.load64(loc.slot_a, 8);
                        try cap_names.append(self.gpa, loc.name);
                        try cap_tys.append(self.gpa, loc.ty);
                        try cap_fields.append(self.gpa, .{
                            .name = loc.name,
                            .ty = loc.ty,
                            .field_offset = 0,
                            .by_slot_ptr = false,
                            .is_pair = true,
                        });
                        try cap_vals.append(self.gpa, .{ .kind = pairKind(self.tctx, loc.ty), .ty = loc.ty, .val = pv, .len = lv });
                    } else {
                        const ptr_ty = try self.tctx.internPtr(self.gpa, loc.ty, true);
                        try cap_names.append(self.gpa, loc.name);
                        try cap_tys.append(self.gpa, ptr_ty);
                        try cap_fields.append(self.gpa, .{
                            .name = loc.name,
                            .ty = loc.ty,
                            .field_offset = 0,
                            .by_slot_ptr = true,
                            .is_pair = true,
                        });
                        try cap_vals.append(self.gpa, .{ .kind = .scalar, .ty = ptr_ty, .val = loc.slot_a });
                    }
                },
                .agg_slot => {
                    // A moved aggregate must survive the factory's stack frame.
                    const field_ty = if (is_move_closure) loc.ty else try self.tctx.internPtr(self.gpa, loc.ty, true);
                    try cap_names.append(self.gpa, loc.name);
                    try cap_tys.append(self.gpa, field_ty);
                    try cap_fields.append(self.gpa, .{
                        .name = loc.name,
                        .ty = loc.ty,
                        .field_offset = 0,
                        .by_slot_ptr = !is_move_closure,
                        .is_pair = false,
                    });
                    try cap_vals.append(self.gpa, .{ .kind = if (is_move_closure) .agg_ptr else .scalar, .ty = field_ty, .val = loc.slot_a });
                },
                .scalar_var => {
                    const v = try self.b.readVar(loc.slot_a, self.b.current_block);
                    try cap_names.append(self.gpa, loc.name);
                    try cap_tys.append(self.gpa, loc.ty);
                    try cap_fields.append(self.gpa, .{
                        .name = loc.name,
                        .ty = loc.ty,
                        .field_offset = 0,
                        .by_slot_ptr = false,
                        .is_pair = false,
                    });
                    try cap_vals.append(self.gpa, .{ .kind = .scalar, .ty = loc.ty, .val = v });
                },
                .slice_var, .dyn_var, .int128_var => {
                    const pv = try self.b.readVar(loc.slot_a, self.b.current_block);
                    const lv = try self.b.readVar(loc.slot_b, self.b.current_block);
                    try cap_names.append(self.gpa, loc.name);
                    try cap_tys.append(self.gpa, loc.ty);
                    try cap_fields.append(self.gpa, .{
                        .name = loc.name,
                        .ty = loc.ty,
                        .field_offset = 0,
                        .by_slot_ptr = false,
                        .is_pair = true,
                    });
                    try cap_vals.append(self.gpa, .{ .kind = pairKind(self.tctx, loc.ty), .ty = loc.ty, .val = pv, .len = lv });
                },
            }
        }

        // Scalar locals use word-sized slots even for narrow Rust types.
        for (cap_tys.items, cap_vals.items) |*ty, value| {
            if (value.kind == .scalar) ty.* = typeck.TY_U64;
        }
        const closure_id: u32 = @intCast(self.out.closures.items.len);
        const cname = try self.ws.interner.intern(self.gpa, "__closure_env");
        const env_struct_ty = try self.tctx.createAnonStruct(self.gpa, cname, cap_names.items, cap_tys.items);
        const closure_ty = try self.tctx.internClosure(self.gpa, closure_id, env_struct_ty);

        const layout = self.tctx.layoutOf(env_struct_ty);
        const env_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));

        for (cap_fields.items, 0..) |*cf, idx| {
            const floc = self.tctx.lookupStructFieldByIndex(env_struct_ty, @intCast(idx)).?;
            cf.field_offset = floc.offset;
            try self.emitStoreTyped(env_slot, floc.offset, floc.ty, cap_vals.items[idx]);
        }

        try self.out.closures.append(self.gpa, .{
            .file_id = self.file_id,
            .scope = self.scope,
            .node = closure_node,
            .macro_ast = self.macro_ast,
            .self_ty = self.self_ty,
            .subst = self.subst,
            .env_struct_ty = env_struct_ty,
            .closure_ty = closure_ty,
            .captures = cap_fields,
            .use_aliases = try self.use_aliases.clone(self.gpa),
            .local_glob_enums = try self.local_glob_enums.clone(self.gpa),
        });

        return .{ .kind = .agg_ptr, .ty = closure_ty, .val = env_slot };
    }

    fn lowerLiteral(self: *FnLowerer, tok: u32, hint_ty: TypeId) !Val {
        const ttag = self.lexed().tokens.items(.tag)[tok];
        const text = self.tokSlice(tok);
        switch (ttag) {
            .kw_true => return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(1) },
            .kw_false => return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(0) },
            .int_lit => {
                const ty = inferIntLitType(text, hint_ty);
                if (self.tctx.isInt128(ty)) {
                    const suffix = std.mem.endsWith(u8, text, "u128") or std.mem.endsWith(u8, text, "i128");
                    const digits = std.mem.trimEnd(u8, if (suffix) text[0 .. text.len - 4] else text, "_");
                    return self.const128(ty, std.fmt.parseInt(u128, digits, 0) catch return error.InvalidLiteral);
                }
                const v = typeck.parseRustInt(text) orelse return error.InvalidLiteral;

                return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(v) };
            },
            .float_lit => {
                const trimmed = if (std.mem.endsWith(u8, text, "f64") or std.mem.endsWith(u8, text, "f32"))
                    text[0 .. text.len - 3]
                else
                    text;
                var clean_buf: [128]u8 = undefined;
                var clean_len: usize = 0;
                for (trimmed) |c| {
                    if (c != '_' and clean_len < clean_buf.len) {
                        clean_buf[clean_len] = c;
                        clean_len += 1;
                    }
                }
                if (std.mem.endsWith(u8, text, "f32") or (hint_ty == typeck.TY_F32 and !std.mem.endsWith(u8, text, "f64"))) {
                    const small = std.fmt.parseFloat(f32, clean_buf[0..clean_len]) catch return error.InvalidLiteral;
                    return .{ .kind = .scalar, .ty = typeck.TY_F32, .val = try self.b.constU64(@bitCast(@as(f64, small))) };
                }
                const fv = std.fmt.parseFloat(f64, clean_buf[0..clean_len]) catch return error.InvalidLiteral;
                return .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.constU64(@bitCast(fv)) };
            },
            .byte_lit => {
                const bval = parseByteOrCharLit(text);
                return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.constU64(bval) };
            },
            .char_lit => {
                const cval = parseByteOrCharLit(text);
                return .{ .kind = .scalar, .ty = typeck.TY_CHAR, .val = try self.b.constU64(cval) };
            },
            .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit => {
                const bytes = try unescapeStringLit(self.gpa, text, ttag);
                defer self.gpa.free(bytes);
                if (ttag == .byte_str_lit or ttag == .raw_byte_str_lit) {
                    const ty = try self.byteStringType(bytes.len);
                    const off = try self.out.module.addRodata(self.gpa, bytes);
                    return .{ .kind = .scalar, .ty = ty, .val = try self.b.strPtr(off, @intCast(bytes.len)) };
                }
                return self.literalBytes(bytes, try self.tctx.internRef(self.gpa, typeck.TY_STR, false));
            },
            else => return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.constU64(0) },
        }
    }

    fn lowerPathExpr(self: *FnLowerer, start_tok: u32, end_tok: u32, hint_ty: TypeId) !Val {
        // Macro expansion can leave a standalone $crate:: qualifier before
        // a nested macro or an empty expansion. It has no value of its own.
        const tags = self.lexed().tokens.items(.tag);
        if (start_tok > 0 and start_tok + 2 < tags.len and tags[start_tok - 1] == .dollar and
            tags[start_tok] == .kw_crate and tags[start_tok + 1] == .colon_colon and
            (tags[start_tok + 2] == .dollar or tags[start_tok + 2] == .r_brace or
                (start_tok + 3 < tags.len and tags[start_tok + 3] == .bang and end_tok <= start_tok + 2)))
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        const segs = self.collectPathSegments(start_tok, end_tok);
        if (segs.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

        const last_str = self.tokSlice(segs.toks[segs.len - 1]);

        if (segs.len >= 2) {
            if (std.mem.eql(u8, last_str, "ZERO") and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "Duration"))
                return .{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = try self.b.constU64(0) };
            if (std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "ErrorKind")) {
                const code: ?u64 = if (std.mem.eql(u8, last_str, "BrokenPipe"))
                    32 // EPIPE
                else if (std.mem.eql(u8, last_str, "Interrupted"))
                    interrupted_code
                else if (std.mem.eql(u8, last_str, "WriteZero"))
                    write_zero_code
                else
                    null;
                if (code) |value| return .{ .kind = .scalar, .ty = typeck.TY_I64, .val = try self.b.constU64(value) };
            }
            if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 2]))) |ty| {
                inline for (.{ f32, f64 }, .{ typeck.TY_F32, typeck.TY_F64 }) |F, float_ty| {
                    if (ty == float_ty) {
                        const value: ?F = if (std.mem.eql(u8, last_str, "NAN"))
                            std.math.nan(F)
                        else if (std.mem.eql(u8, last_str, "MAX"))
                            std.math.floatMax(F)
                        else if (std.mem.eql(u8, last_str, "MIN"))
                            -std.math.floatMax(F)
                        else if (std.mem.eql(u8, last_str, "INFINITY"))
                            std.math.inf(F)
                        else if (std.mem.eql(u8, last_str, "NEG_INFINITY"))
                            -std.math.inf(F)
                        else if (std.mem.eql(u8, last_str, "EPSILON"))
                            std.math.floatEps(F)
                        else if (std.mem.eql(u8, last_str, "MIN_POSITIVE"))
                            std.math.floatMin(F)
                        else
                            null;
                        if (value) |v| return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(@bitCast(@as(f64, v))) };
                    }
                }
                if (self.tctx.isInt128(ty)) {
                    const signed = ty == typeck.TY_I128;
                    if (std.mem.eql(u8, last_str, "MIN")) return self.const128(ty, if (signed) 1 << 127 else 0);
                    if (std.mem.eql(u8, last_str, "MAX")) return self.const128(ty, if (signed) (1 << 127) - 1 else std.math.maxInt(u128));
                }
            }
            if (segs.len >= 3 and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "consts")) {
                if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 3]))) |ty| {
                    if (ty == typeck.TY_F32 or ty == typeck.TY_F64) {
                        const cval: ?f64 = if (std.mem.eql(u8, last_str, "LN_2"))
                            std.math.ln2
                        else if (std.mem.eql(u8, last_str, "LN_10"))
                            std.math.ln10
                        else if (std.mem.eql(u8, last_str, "PI"))
                            std.math.pi
                        else if (std.mem.eql(u8, last_str, "TAU"))
                            std.math.tau
                        else if (std.mem.eql(u8, last_str, "E"))
                            std.math.e
                        else if (std.mem.eql(u8, last_str, "SQRT_2"))
                            std.math.sqrt2
                        else if (std.mem.eql(u8, last_str, "LOG2_E"))
                            std.math.log2e
                        else if (std.mem.eql(u8, last_str, "LOG10_E"))
                            std.math.log10e
                        else
                            null;
                        if (cval) |v| {
                            const out_v: f64 = if (ty == typeck.TY_F32) @as(f64, @as(f32, @floatCast(v))) else v;
                            return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(@bitCast(out_v)) };
                        }
                    }
                }
            }
        }

        // Single-segment local variable, const generic param, scoped const, glob enum variant, or Option::None.

        if (segs.len == 1) {
            const sym = try self.ws.interner.intern(self.gpa, last_str);
            if (self.lookupLocal(sym)) |loc| {
                return self.readLocal(loc);
            }
            if (self.subst.lookupConst(sym)) |cval| {
                return .{ .kind = .scalar, .ty = if (self.tctx.isInt(hint_ty)) hint_ty else typeck.TY_USIZE, .val = try self.b.constU64(cval) };
            }
            if (self.lookupScopedConst(sym)) |c_item| {
                return self.lowerConstItem(c_item);
            }
            if (self.lookupScopedEnumVariant(sym)) |found| {
                return self.emitEnumVariant(found.enum_ty, found.vloc, &.{});
            }
            if (std.mem.eql(u8, last_str, "None")) return self.emitOptionNone(hint_ty);
        }

        // Qualified associated constants & unit enum variants: `u64::MAX`, `Self::MAX`, `Hasher::PRIME`, `Option::None`, `LineTerminatorImp::CRLF`.
        if (segs.len >= 2) {
            const prev_str = self.tokSlice(segs.toks[segs.len - 2]);
            if (std.mem.eql(u8, prev_str, "Option") and std.mem.eql(u8, last_str, "None")) {
                return self.emitOptionNone(hint_ty);
            }
            const prim_ty_opt: ?TypeId = if (std.mem.eql(u8, prev_str, "Self") and self.tctx.isInt(self.self_ty))
                self.self_ty
            else
                primitiveFromName(prev_str);
            if (prim_ty_opt) |pty| {
                if (std.mem.eql(u8, last_str, "MAX")) {
                    if (self.tctx.isInt128(pty)) {
                        const signed = pty == typeck.TY_I128;
                        return self.const128(pty, if (signed) (1 << 127) - 1 else std.math.maxInt(u128));
                    }
                    const max_v: u64 = switch (pty) {
                        typeck.TY_U8 => std.math.maxInt(u8),
                        typeck.TY_U16 => std.math.maxInt(u16),
                        typeck.TY_U32 => std.math.maxInt(u32),
                        typeck.TY_U64, typeck.TY_USIZE => std.math.maxInt(u64),
                        typeck.TY_I8 => @intCast(std.math.maxInt(i8)),
                        typeck.TY_I16 => @intCast(std.math.maxInt(i16)),
                        typeck.TY_I32 => @intCast(std.math.maxInt(i32)),
                        typeck.TY_I64, typeck.TY_ISIZE => @intCast(std.math.maxInt(i64)),
                        else => std.math.maxInt(u64),
                    };
                    return .{ .kind = .scalar, .ty = pty, .val = try self.b.constU64(max_v) };
                }
                if (std.mem.eql(u8, last_str, "MIN")) {
                    if (self.tctx.isInt128(pty)) {
                        const signed = pty == typeck.TY_I128;
                        return self.const128(pty, if (signed) 1 << 127 else 0);
                    }
                    const min_v: u64 = switch (pty) {
                        typeck.TY_I8 => @bitCast(@as(i64, std.math.minInt(i8))),
                        typeck.TY_I16 => @bitCast(@as(i64, std.math.minInt(i16))),
                        typeck.TY_I32 => @bitCast(@as(i64, std.math.minInt(i32))),
                        typeck.TY_I64, typeck.TY_ISIZE => @bitCast(@as(i64, std.math.minInt(i64))),
                        else => 0,
                    };
                    return .{ .kind = .scalar, .ty = pty, .val = try self.b.constU64(min_v) };
                }
            }

            // Associated const `Owner::CONST` or `Self::CONST` (e.g. `Hasher::OFFSET_BASIS`, `Hasher::PRIME`)!
            const owner_sym: SymId = if (std.mem.eql(u8, prev_str, "Self"))
                self.tctx.structNameSym(self.self_ty) orelse .empty
            else
                try self.ws.interner.intern(self.gpa, prev_str);
            const const_sym = try self.ws.interner.intern(self.gpa, last_str);
            if (owner_sym != .empty) {
                if (self.res.lookupAssocConst(owner_sym, const_sym)) |c_item| {
                    return self.lowerConstItem(c_item);
                }
            }

            // Unit enum variant `EnumName::Variant` (e.g. `LineTerminatorImp::CRLF`)!
            if (self.res.scopedType(self.scope, owner_sym) orelse self.res.lookupType(owner_sym)) |type_item| {
                if (self.tctx.item_to_type.get(type_item)) |ety| {
                    if (ety < self.tctx.types.len and self.tctx.types.items(.tag)[ety] == .enum_ty) {
                        if (self.tctx.lookupEnumVariant(ety, const_sym)) |vloc| {
                            return self.emitEnumVariant(ety, vloc, &.{});
                        }
                    }
                }
            }
        }

        if (try self.resolveFreeFnItem(segs)) |item| {
            const fi = self.res.items.items(.file_id)[item];
            const node = self.res.items.items(.ast_node)[item];
            if ((try typeck.extractFnGenericParams(self.gpa, self.ws, fi, node)).len != 0) return error.UnsupportedConstruct;
            const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
            const spec = self.out.fn_specs.items[id];
            var inputs: [max_params]TypeId = undefined;
            for (spec.params[0..spec.param_len], 0..) |param, i| {
                if (param.is_self) return error.UnsupportedConstruct;
                inputs[i] = param.ty;
            }
            const ty = try self.tctx.internFnPtr(self.gpa, spec.ret_ty, inputs[0..spec.param_len]);
            return .{ .kind = .scalar, .ty = ty, .val = try self.b.fnPtr(id) };
        }
        std.debug.print("  -> unresolved path ending in {s} at token {d}\n", .{ last_str, start_tok });
        return error.UnknownVariable;
    }

    fn emitEnumSlot(self: *FnLowerer, enum_ty: TypeId, discr: u64) !ValueId {
        const layout = self.tctx.layoutOf(enum_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        // Payload enums have a word-aligned size. Clear padding and inactive fields on every reuse.
        const zero = try self.b.constU64(0);
        var off: u32 = 0;
        while (off < layout.size) : (off += 8) try self.b.store64(slot, zero, off);
        try self.b.store64(slot, try self.b.constU64(discr), 0);
        return slot;
    }

    fn emitEnumVariant(self: *FnLowerer, enum_ty: TypeId, vloc: typeck.EnumVariantLoc, arg_vals: []const Val) !Val {
        if (!self.tctx.enumHasPayload(enum_ty)) {
            return .{ .kind = .scalar, .ty = enum_ty, .val = try self.b.constU64(vloc.discr) };
        }
        const slot = try self.emitEnumSlot(enum_ty, vloc.discr);
        var off: u32 = 8;
        for (arg_vals, 0..) |av, idx| {
            const pt = if (idx < vloc.payload_tys.len) vloc.payload_tys[idx] else av.ty;
            const pl = self.tctx.layoutOf(pt);
            const al = @max(pl.@"align", 1);
            off = (off +| (al - 1)) & ~(al - 1);
            try self.emitStoreTyped(slot, off, pt, av);
            off +|= pl.size;
        }
        return .{ .kind = .agg_ptr, .ty = enum_ty, .val = slot };
    }

    fn lowerConstItem(self: *FnLowerer, item_id: ItemId) anyerror!Val {
        const fi = self.res.items.items(.file_id)[item_id];
        const node = self.res.items.items(.ast_node)[item_id];
        const ast_c = &self.ws.files.items(.ast)[fi];
        const ty_node = ast_c.nodes.items(.lhs)[node];
        const init_expr = ast_c.nodes.items(.rhs)[node];
        if (init_expr != parser.null_node) {
            const saved_fi = self.file_id;
            const saved_scope = self.scope;
            const saved_macro = self.macro_ast;
            const saved_self = self.self_ty;
            const saved_subst = self.subst;
            // Associated initializers resolve both type-position and expression-position
            // Self in the declaring impl, including nested references to other constants.
            const owner = self.res.items.items(.owner_type)[item_id];
            if (owner != .empty and (self.tctx.structNameSym(self.self_ty) orelse .empty) != owner) {
                const owner_item = self.res.lookupType(owner) orelse return error.UnsupportedConstruct;
                self.self_ty = self.tctx.item_to_type.get(owner_item) orelse return error.UnsupportedConstruct;
                self.subst = .{ .self_ty = self.self_ty, .self_owner_sym = owner };
            }
            // A caller's local bindings cannot shadow names in a const initializer.
            const saved_locals = self.locals;
            self.locals = .empty;
            const saved_uses = self.use_aliases;
            self.use_aliases = .empty;
            const saved_globs = self.local_glob_enums;
            self.local_glob_enums = .empty;
            self.file_id = fi;
            self.scope = self.res.items.items(.scope)[item_id];
            self.subst.scope = self.scope;
            self.macro_ast = null;
            defer {
                self.locals.deinit(self.gpa);
                self.locals = saved_locals;
                self.use_aliases.deinit(self.gpa);
                self.use_aliases = saved_uses;
                self.local_glob_enums.deinit(self.gpa);
                self.local_glob_enums = saved_globs;
                self.self_ty = saved_self;
                self.subst = saved_subst;
                self.file_id = saved_fi;
                self.scope = saved_scope;
                self.macro_ast = saved_macro;
            }
            if (self.res.declaring_block.get(item_id)) |block| try self.bindBlockItems(block);
            const decl_ty: TypeId = if (ty_node != parser.null_node)
                try resolveLowerType(self.gpa, self.ws, self.res, self.tctx, fi, ty_node, &self.subst)
            else
                typeck.TY_ERROR;
            if (ast_c.nodes.items(.tag)[node] == .item_static and decl_ty < self.tctx.types.len and self.tctx.types.items(.tag)[decl_ty] == .once_lock_ty) {
                if (ast_c.nodes.items(.tag)[init_expr] != .expr_call or ast_c.callArgs(init_expr).len != 0) return error.UnsupportedConstruct;
                const path = ast_c.nodes.items(.lhs)[init_expr];
                if (ast_c.nodes.items(.tag)[path] != .expr_path) return error.UnsupportedConstruct;
                const segs = self.collectPathSegments(ast_c.nodes.items(.lhs)[path], ast_c.nodes.items(.rhs)[path]);
                if (segs.len < 2 or !std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "OnceLock") or
                    !std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 1]), "new")) return error.UnsupportedConstruct;
                const offset = self.out.static_offsets.get(item_id) orelse blk: {
                    const start = self.out.static_end;
                    const size = self.tctx.layoutOf(decl_ty).size;
                    if (size > LoweredModule.static_capacity - start) return error.UnsupportedConstruct;
                    try self.out.static_offsets.put(self.gpa, item_id, start);
                    self.out.static_end += size;
                    break :blk start;
                };
                // The JIT global block is only 64 bytes. Keep the payloads
                // in a process-lifetime mapping on both standalone targets.
                const base = try self.b.globalAddr(24);
                const allocate = try self.b.createBlock();
                const done = try self.b.createBlock();
                try self.b.branch(try self.b.load64(base, 0), done, allocate);
                self.b.switchToBlock(allocate);
                try self.b.sealBlock(allocate);
                const arena = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(LoweredModule.static_capacity)});
                try self.b.store64(base, arena, 0);
                try self.b.jump(done);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                const ptr = try self.b.gep(try self.b.load64(base, 0), try self.b.constU64(offset), 1);
                return .{ .kind = .agg_ptr, .ty = decl_ty, .val = ptr };
            }
            return self.coercePair(try self.lowerExprWithHint(init_expr, decl_ty), decl_ty);
        }
        return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.constU64(0) };
    }

    fn emitOptionNone(self: *FnLowerer, hint_ty: TypeId) !Val {
        const opt_ty = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
            hint_ty
        else
            try self.tctx.internOption(self.gpa, typeck.TY_USIZE);
        const layout = self.tctx.layoutOf(opt_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        const z = try self.b.constU64(0);
        try self.b.store64(slot, z, 0); // tag = 0 (None)
        if (layout.size >= 16) try self.b.store64(slot, z, 8);
        return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
    }

    fn emitOptionSome(self: *FnLowerer, inner_val: Val, hint_ty: TypeId) !Val {
        const inner_ty = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
            self.tctx.types.items(.a)[hint_ty]
        else
            inner_val.ty;
        const opt_ty = try self.tctx.internOption(self.gpa, inner_ty);
        const layout = self.tctx.layoutOf(opt_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        const one = try self.b.constU64(1);
        try self.b.store64(slot, one, 0); // tag = 1 (Some)
        try self.emitStoreTyped(slot, 8, inner_ty, inner_val);
        return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
    }

    fn emitResultOk(self: *FnLowerer, ok_val: Val, hint_ty: TypeId) !Val {
        var ok_ty = ok_val.ty;
        var err_ty: TypeId = typeck.TY_VOID;
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty) {
            const h_ok = self.tctx.types.items(.a)[hint_ty];
            if (h_ok != typeck.TY_ERROR and self.tctx.types.items(.tag)[h_ok] != .generic_param) ok_ty = h_ok;
            err_ty = self.tctx.types.items(.b)[hint_ty];
        }
        const res_ty = try self.tctx.internResult(self.gpa, ok_ty, err_ty);
        const layout = self.tctx.layoutOf(res_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        const z = try self.b.constU64(0);
        try self.b.store64(slot, z, 0); // tag = 0 (Ok)
        if (ok_ty != typeck.TY_VOID) {
            try self.emitStoreTyped(slot, 8, ok_ty, ok_val);
        }
        return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
    }

    fn emitResultErr(self: *FnLowerer, err_val: Val, hint_ty: TypeId) !Val {
        var ok_ty: TypeId = typeck.TY_VOID;
        var err_ty = err_val.ty;
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty) {
            ok_ty = self.tctx.types.items(.a)[hint_ty];
            const h_err = self.tctx.types.items(.b)[hint_ty];
            if (h_err != typeck.TY_ERROR and self.tctx.types.items(.tag)[h_err] != .generic_param) err_ty = h_err;
        }
        const res_ty = try self.tctx.internResult(self.gpa, ok_ty, err_ty);
        const layout = self.tctx.layoutOf(res_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        const one = try self.b.constU64(1);
        try self.b.store64(slot, one, 0); // tag = 1 (Err)
        if (err_ty != typeck.TY_VOID) {
            const payload = if (err_val.ty != err_ty and self.isAnyhowError(err_ty)) try self.eraseError(err_val, err_ty) else err_val;
            try self.emitStoreTyped(slot, 8, err_ty, payload);
        }
        return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
    }

    fn byteStringType(self: *FnLowerer, len: usize) !TypeId {
        const array_ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, @intCast(len));
        return self.tctx.internRef(self.gpa, array_ty, false);
    }

    fn copyArray(self: *FnLowerer, src_ptr: ValueId, array_ty: TypeId) !Val {
        const layout = self.tctx.layoutOf(array_ty);
        const slot = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
        try self.emitCopyBytes(slot, src_ptr, layout.size);
        return .{ .kind = .agg_ptr, .ty = array_ty, .val = slot };
    }

    fn lowerUnary(self: *FnLowerer, op_tok: u32, rhs_node: NodeIndex, is_mut_flag: u32, hint_ty: TypeId) anyerror!Val {
        const op_tag = self.lexed().tokens.items(.tag)[op_tok];
        switch (op_tag) {
            .minus => {
                const v = try self.lowerExprWithHint(rhs_node, hint_ty);
                if (v.kind == .int128) return self.negate128(v);
                if (self.tctx.isFloat(v.ty)) return .{ .kind = .scalar, .ty = v.ty, .val = try self.b.fneg(v.val) };
                const z = try self.b.constU64(0);
                return .{ .kind = .scalar, .ty = v.ty, .val = try self.b.sub(z, try self.toScalar(v)) };
            },
            .bang => {
                const v = try self.lowerExprWithHint(rhs_node, hint_ty);
                if (v.kind == .int128) return self.wideBinary(.caret, v, try self.const128(v.ty, std.math.maxInt(u128)));
                const s = try self.toScalar(v);
                if (v.ty == typeck.TY_BOOL) {
                    const z = try self.b.constU64(0);
                    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, s, z) };
                }
                const all_ones = try self.b.constU64(std.math.maxInt(u64));
                const inv = try self.maskToWidth(try self.b.bitXor(s, all_ones), v.ty);
                return .{ .kind = .scalar, .ty = v.ty, .val = inv };
            },
            .amp, .amp_amp => {
                const is_mut = is_mut_flag == 1;
                const rtag = self.ast().nodes.items(.tag)[rhs_node];

                // `&s[a..b]` or `&s[match_val]` (`Index<Match>` for `[u8]` / `str` / `Vec<u8>`)!
                if (rtag == .expr_index) {
                    const base_node = self.ast().nodes.items(.lhs)[rhs_node];
                    const idx_node = self.ast().nodes.items(.rhs)[rhs_node];
                    if (self.ast().nodes.items(.tag)[idx_node] == .expr_range) {
                        const base_hint: TypeId = if (self.tctx.sliceElemType(hint_ty)) |elem|
                            try self.tctx.internSlice(self.gpa, elem)
                        else
                            typeck.TY_ERROR;
                        return self.lowerSliceRangeWithHint(base_node, idx_node, base_hint);
                    }
                    // Check if index expression has type `Match` (struct with `start`/`end` fields)!
                    const indexed = try self.lowerExpr(base_node);
                    const idx_val = try self.lowerExpr(idx_node);
                    if (idx_val.kind == .agg_ptr and self.tctx.types.items(.tag)[self.tctx.derefAll(indexed.ty)] != .map_ty) {
                        if (self.tctx.types.items(.tag)[idx_val.ty] == .range_ty) {
                            return self.lowerSliceWithBounds(indexed, try self.b.load64(idx_val.val, 0), try self.b.load64(idx_val.val, 8));
                        }
                        const start_sym = try self.ws.interner.intern(self.gpa, "start");
                        const end_sym = try self.ws.interner.intern(self.gpa, "end");
                        if (self.tctx.lookupStructField(idx_val.ty, start_sym)) |sf| {
                            if (self.tctx.lookupStructField(idx_val.ty, end_sym)) |ef| {
                                const start_v = try self.toScalar(try self.emitLoadTyped(idx_val.val, sf.offset, sf.ty));
                                const end_v = try self.toScalar(try self.emitLoadTyped(idx_val.val, ef.offset, ef.ty));
                                return self.lowerSliceWithBounds(indexed, start_v, end_v);
                            }
                        }
                    }
                    // Otherwise regular `&arr[i]` element reference (reusing already-evaluated `idx_val` so side effects run once!).
                    const elem_lv = try self.lowerIndexAddrWithVal(indexed, idx_val);
                    const ref_ty = try self.tctx.internRef(self.gpa, elem_lv.ty, is_mut);
                    return .{ .kind = .scalar, .ty = ref_ty, .val = elem_lv.ptr };
                }

                // Rvalue static promotion for constant byte arrays like `&[b'\r', b'\n']` (so returning from fn never dangles!).
                if (!is_mut and rtag == .expr_array) {
                    if (self.tctx.sliceElemType(hint_ty)) |elem| {
                        if (elem != typeck.TY_U8) return self.coerceToByteSlice(try self.lowerExprWithHint(rhs_node, hint_ty));
                    }
                    if (try self.tryPromoteByteArray(rhs_node)) |promoted| {
                        return self.coercePair(promoted, hint_ty);
                    }
                }

                if (try self.tryLowerLvalueAddr(rhs_node)) |lv| {
                    if (lv.ty < self.tctx.types.len and self.tctx.types.items(.tag)[lv.ty] == .cow_ty and
                        (self.tctx.sliceElemType(hint_ty) != null or (rtag == .expr_unary and
                            self.lexed().tokens.items(.tag)[self.ast().nodes.items(.main_tok)[rhs_node]] == .star)))
                    {
                        return self.coerceToByteSlice(.{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr });
                    }
                    if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[lv.ty] == .ref_mut and
                        self.tctx.types.items(.tag)[hint_ty] == (if (is_mut) typeck.TypeTag.ref_mut else typeck.TypeTag.ref_imm) and
                        self.tctx.derefType(lv.ty) == self.tctx.derefType(hint_ty))
                        return .{ .kind = .scalar, .ty = hint_ty, .val = try self.b.load64(lv.ptr, 0) };
                    if (try self.borrowBuffer(lv.ty, lv.ptr, hint_ty, is_mut)) |view| return view;
                    const ref_ty = try self.tctx.internRef(self.gpa, lv.ty, is_mut);
                    return .{ .kind = .scalar, .ty = ref_ty, .val = lv.ptr };
                }
                const inner_hint: TypeId = if (self.tctx.sliceElemType(hint_ty)) |elem|
                    try self.tctx.internSlice(self.gpa, elem)
                else if (hint_ty != typeck.TY_ERROR)
                    self.tctx.derefType(hint_ty)
                else
                    typeck.TY_ERROR;
                const v = try self.lowerExprWithHint(rhs_node, inner_hint);
                if (v.kind == .slice) return v;
                if (v.kind == .agg_ptr) {
                    if (try self.borrowBuffer(v.ty, v.val, hint_ty, is_mut)) |view| return view;
                }
                return self.referenceValue(v, is_mut);
            },
            .star => {
                const byte_array = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .array and
                    self.tctx.types.items(.a)[hint_ty] == typeck.TY_U8;
                const inner_hint: TypeId = if (byte_array)
                    try self.tctx.internRef(self.gpa, hint_ty, false)
                else if (self.tctx.sliceElemType(hint_ty)) |elem|
                    try self.tctx.internSlice(self.gpa, elem)
                else if (hint_ty != typeck.TY_ERROR)
                    self.tctx.derefType(hint_ty)
                else
                    typeck.TY_ERROR;
                const v = try self.lowerExprWithHint(rhs_node, inner_hint);
                if (byte_array and v.kind == .slice and self.tctx.sliceElemType(v.ty) == typeck.TY_U8 and
                    self.tctx.derefType(v.ty) != typeck.TY_STR)
                {
                    const n = try self.b.constU64(self.tctx.types.items(.b)[hint_ty]);
                    try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, v.len, n));
                    return self.copyArray(v.val, hint_ty);
                }
                if (v.ty < self.tctx.types.len and self.tctx.types.items(.tag)[v.ty] == .cow_ty)
                    return self.coerceToByteSlice(v);
                const inner_ty = self.tctx.derefType(v.ty);
                if (inner_ty < self.tctx.types.len and self.tctx.types.items(.tag)[inner_ty] == .array and
                    ((v.kind == .scalar and inner_ty != v.ty) or (v.kind == .agg_ptr and inner_ty == v.ty)))
                {
                    if (byte_array and inner_ty != hint_ty) return error.InvalidLiteral;
                    return self.copyArray(v.val, inner_ty);
                }
                return self.emitLoadTyped(try self.toScalar(v), 0, inner_ty);
            },
            else => return self.lowerExpr(rhs_node),
        }
    }

    fn tryPromoteByteArray(self: *FnLowerer, arr_node: NodeIndex) !?Val {
        const a = self.ast();
        const span_s = a.nodes.items(.lhs)[arr_node];
        const span_e = a.nodes.items(.rhs)[arr_node];
        const elems = a.extra_data.items[span_s..span_e];
        if (elems.len == 0) return null;

        var bytes: std.ArrayListUnmanaged(u8) = .empty;
        defer bytes.deinit(self.gpa);
        try bytes.ensureTotalCapacity(self.gpa, elems.len);

        for (elems) |en| {
            if (a.nodes.items(.tag)[en] != .expr_literal) return null;
            const tok = a.nodes.items(.main_tok)[en];
            const ttag = self.lexed().tokens.items(.tag)[tok];
            const txt = self.tokSlice(tok);
            if (ttag == .byte_lit) {
                bytes.appendAssumeCapacity(@truncate(parseByteOrCharLit(txt)));
            } else if (ttag == .int_lit) {
                const iv = typeck.parseRustInt(txt) orelse return null;
                if (iv > 255) return null;
                bytes.appendAssumeCapacity(@intCast(iv));
            } else {
                return null;
            }
        }
        const off = try self.out.module.addRodata(self.gpa, bytes.items);
        const ptr = try self.b.strPtr(off, @intCast(bytes.items.len));
        return .{ .kind = .scalar, .ty = try self.byteStringType(bytes.items.len), .val = ptr };
    }

    fn lowerSliceWithBounds(self: *FnLowerer, base: Val, start_v: ValueId, end_v: ValueId) anyerror!Val {
        return self.sliceAccess(base, parser.null_node, .{ start_v, end_v }, false);
    }

    fn lowerSliceRange(self: *FnLowerer, base_node: NodeIndex, range_node: NodeIndex) anyerror!Val {
        return self.lowerSliceRangeWithHint(base_node, range_node, typeck.TY_ERROR);
    }

    fn lowerSliceRangeWithHint(self: *FnLowerer, base_node: NodeIndex, range_node: NodeIndex, base_hint: TypeId) anyerror!Val {
        return self.sliceAccess(try self.lowerExprWithHint(base_node, base_hint), range_node, null, false);
    }

    // A valid UTF-8 string can only be split at the end or before a non-continuation byte.
    fn stringBoundary(self: *FnLowerer, ptr: ValueId, len: ValueId, index: ValueId) !ValueId {
        const check = try self.b.createBlock();
        const done = try self.b.createBlock();
        const valid = self.allocVarId();
        try self.b.writeVar(valid, self.b.current_block, try self.b.cmp(.cmp_eq, index, len));
        try self.b.branch(try self.b.cmp(.cmp_ult, index, len), check, done);
        self.b.switchToBlock(check);
        try self.b.sealBlock(check);
        const byte = try self.b.load8(try self.b.gep(ptr, index, 1), 0);
        const prefix = try self.b.bitAnd(byte, try self.b.constU64(0xc0));
        try self.b.writeVar(valid, check, try self.b.cmp(.cmp_ne, prefix, try self.b.constU64(0x80)));
        try self.b.jump(done);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        return self.b.readVar(valid, done);
    }

    /// Indexing and get share element strides and bounds. Only indexing traps.
    fn sliceAccess(self: *FnLowerer, base: Val, index: NodeIndex, bounds: ?[2]ValueId, optional: bool) anyerror!Val {
        const ty = self.tctx.derefAll(base.ty);
        const is_string = ty == typeck.TY_STR or (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .string_ty);
        var ptr = base.val;
        var len = base.len;
        var elem = self.tctx.sliceElemType(base.ty) orelse typeck.TY_U8;
        if (base.kind != .slice) {
            switch (self.tctx.types.items(.tag)[ty]) {
                .array => {
                    elem = self.tctx.types.items(.a)[ty];
                    len = try self.b.constU64(self.tctx.types.items(.b)[ty]);
                },
                .vec_ty, .string_ty => {
                    if (!is_string) elem = self.tctx.types.items(.a)[ty];
                    ptr = try self.b.load64(base.val, 0);
                    len = try self.b.load64(base.val, 8);
                },
                else => return error.UnsupportedConstruct,
            }
        }
        const nodes = self.ast().nodes;
        var start: ValueId = undefined;
        var end: ?ValueId = null;
        var inclusive = false;
        if (bounds) |pair| {
            start = pair[0];
            end = pair[1];
        } else if (nodes.items(.tag)[index] == .expr_range) {
            const lo = nodes.items(.lhs)[index];
            const hi = nodes.items(.rhs)[index];
            start = if (lo == parser.null_node) try self.b.constU64(0) else try self.toScalar(try self.lowerExpr(lo));
            end = if (hi == parser.null_node) len else try self.toScalar(try self.lowerExpr(hi));
            inclusive = self.lexed().tokens.items(.tag)[nodes.items(.main_tok)[index]] == .dot_dot_eq;
        } else {
            const idx = try self.lowerExpr(index);
            if (idx.ty < self.tctx.types.len and self.tctx.types.items(.tag)[idx.ty] == .range_ty) {
                start = try self.b.load64(idx.val, 0);
                end = try self.b.load64(idx.val, 8);
            } else start = try self.toScalar(idx);
        }

        const address = try self.b.gep(ptr, start, @max(self.tctx.layoutOf(elem).size, 1));
        var ok: ValueId = undefined;
        var result: Val = undefined;
        if (end) |last| {
            const within = try self.b.cmp(if (inclusive) .cmp_ult else .cmp_ule, last, len);
            const stop = if (inclusive) try self.b.add(last, try self.b.constU64(1)) else last;
            ok = try self.b.bitAnd(within, try self.b.cmp(.cmp_ule, start, stop));
            if (is_string) {
                const begin_ok = try self.stringBoundary(ptr, len, start);
                const end_ok = try self.stringBoundary(ptr, len, stop);
                ok = try self.b.bitAnd(ok, try self.b.bitAnd(begin_ok, end_ok));
            }
            const inner = if (is_string) typeck.TY_STR else try self.tctx.internSlice(self.gpa, elem);
            result = .{ .kind = .slice, .ty = try self.tctx.internRef(self.gpa, inner, false), .val = address, .len = try self.b.sub(stop, start) };
        } else {
            ok = try self.b.cmp(.cmp_ult, start, len);
            result = .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, false), .val = address };
        }
        if (!optional) {
            try self.emitBoundsCheck(ok);
            return result;
        }
        const opt = try self.tctx.internOption(self.gpa, result.ty);
        const slot = try self.emitEntryAlloca(self.tctx.layoutOf(opt).size, 8);
        try self.b.store64(slot, ok, 0);
        try self.emitStoreTyped(slot, 8, result.ty, result);
        return .{ .kind = .agg_ptr, .ty = opt, .val = slot };
    }

    fn pair128(ty: TypeId, lo: ValueId, hi: ValueId) Val {
        return .{ .kind = .int128, .ty = ty, .val = lo, .len = hi };
    }

    fn const128(self: *FnLowerer, ty: TypeId, bits: u128) !Val {
        return pair128(ty, try self.b.constU64(@truncate(bits)), try self.b.constU64(@truncate(bits >> 64)));
    }

    fn widen(self: *FnLowerer, v: Val, ty: TypeId) !Val {
        if (v.kind == .int128) return pair128(ty, v.val, v.len);
        const lo = try self.toScalar(v);
        const hi = if (self.tctx.isSigned(v.ty)) try self.b.asr(lo, try self.b.constU64(63)) else try self.b.constU64(0);
        return pair128(ty, lo, hi);
    }

    fn select128(self: *FnLowerer, cond: ValueId, x: Val, y: Val) !Val {
        return pair128(x.ty, try self.b.select(.u64, cond, x.val, y.val), try self.b.select(.u64, cond, x.len, y.len));
    }

    fn negate128(self: *FnLowerer, x: Val) !Val {
        const b = &self.b;
        const z = try b.constU64(0);
        return pair128(x.ty, try b.sub(z, x.val), try b.sub(try b.sub(z, x.len), try b.subsB(z, x.val)));
    }

    fn wideAddSub(self: *FnLowerer, x: Val, y: Val, sub: bool, overflow: ?*ValueId) !Val {
        const b = &self.b;
        const lo = if (sub) try b.sub(x.val, y.val) else try b.add(x.val, y.val);
        const carry = if (sub) try b.subsB(x.val, y.val) else try b.addsC(x.val, y.val);
        const upper = if (sub) try b.sub(x.len, y.len) else try b.add(x.len, y.len);
        const hi = if (sub) try b.sub(upper, carry) else try b.add(upper, carry);
        if (overflow) |out| {
            const first = if (sub) try b.subsB(x.len, y.len) else try b.addsC(x.len, y.len);
            const second = if (sub) try b.subsB(upper, carry) else try b.addsC(upper, carry);
            out.* = try b.bitOr(first, second);
        }
        return pair128(x.ty, lo, hi);
    }

    fn wideBinary(self: *FnLowerer, op: lexer.TokenTag, lhs: Val, rhs: Val) anyerror!Val {
        const b = &self.b;
        const ty = if (lhs.kind == .int128) lhs.ty else rhs.ty;
        const signed = ty == typeck.TY_I128;
        const x = try self.widen(lhs, ty);
        const y = try self.widen(rhs, ty);
        switch (op) {
            .plus, .plus_eq => return self.wideAddSub(x, y, false, null),
            .minus, .minus_eq => return self.wideAddSub(x, y, true, null),
            .star, .star_eq => {
                const cross = try b.add(try b.mul(x.len, y.val), try b.mul(x.val, y.len));
                return pair128(ty, try b.mul(x.val, y.val), try b.add(cross, try b.umulh(x.val, y.val)));
            },
            .amp, .amp_eq => return pair128(ty, try b.bitAnd(x.val, y.val), try b.bitAnd(x.len, y.len)),
            .pipe, .pipe_eq => return pair128(ty, try b.bitOr(x.val, y.val), try b.bitOr(x.len, y.len)),
            .caret, .caret_eq => return pair128(ty, try b.bitXor(x.val, y.val), try b.bitXor(x.len, y.len)),
            .shl, .shl_eq, .shr, .shr_eq => {
                const z = try b.constU64(0);
                const mask = try b.constU64(63);
                const n = try b.bitAnd(y.val, mask);
                const large = try b.bitAnd(y.val, try b.constU64(64));
                // Both select arms execute. Keep every limb shift in 0..63,
                // then discard the cross-limb carry when n == 0 (shift 0 or 64).
                const back = try b.bitAnd(try b.sub(z, n), mask);
                if (op == .shl or op == .shl_eq) {
                    const low = try b.shl(x.val, n);
                    const carry = try b.select(.u64, n, try b.lsr(x.val, back), z);
                    return pair128(ty, try b.select(.u64, large, z, low), try b.select(.u64, large, low, try b.bitOr(try b.shl(x.len, n), carry)));
                }
                const high = if (signed) try b.asr(x.len, n) else try b.lsr(x.len, n);
                const fill = if (signed) try b.asr(x.len, try b.constU64(63)) else z;
                const carry = try b.select(.u64, n, try b.shl(x.len, back), z);
                return pair128(ty, try b.select(.u64, large, high, try b.bitOr(try b.lsr(x.val, n), carry)), try b.select(.u64, large, fill, high));
            },
            .slash, .slash_eq, .percent, .percent_eq => {
                const z = try b.constU64(0);
                try self.emitBoundsCheck(try b.cmp(.cmp_ne, try b.bitOr(y.val, y.len), z));
                const rem = op == .percent or op == .percent_eq;
                const nx = if (signed) try b.cmp(.cmp_lt, x.len, z) else z;
                const ny = if (signed) try b.cmp(.cmp_lt, y.len, z) else z;
                if (signed) {
                    const min = try self.emitGenericEq(x, try self.const128(ty, 1 << 127));
                    const neg_one = try self.emitGenericEq(y, try self.const128(ty, std.math.maxInt(u128)));
                    try self.emitBoundsCheck(try b.cmp(.cmp_eq, try b.bitAnd(min, neg_one), z));
                }
                const a = if (signed) try self.select128(nx, try self.negate128(x), x) else x;
                const d = if (signed) try self.select128(ny, try self.negate128(y), y) else y;
                const slot = try self.emitEntryAlloca(32, 8);
                _ = try b.call(try self.helper(.udiv128), .void, &.{ slot, a.val, a.len, d.val, d.len });
                const result = try self.emitLoadTyped(slot, if (rem) 16 else 0, ty);
                if (!signed) return result;
                return self.select128(if (rem) nx else try b.bitXor(nx, ny), try self.negate128(result), result);
            },
            .eq_eq, .bang_eq, .lt, .gt, .lt_eq, .gt_eq => {
                const swap = op == .gt or op == .gt_eq;
                const a = if (swap) y else x;
                const d = if (swap) x else y;
                const same = try b.cmp(.cmp_eq, a.len, d.len);
                const result = if (op == .eq_eq or op == .bang_eq)
                    try b.bitAnd(same, try b.cmp(.cmp_eq, a.val, d.val))
                else
                    try b.select(.u64, same, try b.cmp(if (op == .gt_eq or op == .lt_eq) .cmp_ule else .cmp_ult, a.val, d.val), try b.cmp(if (signed) .cmp_lt else .cmp_ult, a.len, d.len));
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (op == .bang_eq) try b.cmp(.cmp_eq, result, try b.constU64(0)) else result };
            },
            else => return error.UnsupportedConstruct,
        }
    }

    fn pow128(self: *FnLowerer, base: Val, exponent: ValueId) !Val {
        const b = &self.b;
        const acc = try self.emitEntryAlloca(16, 8);
        const factor = try self.emitEntryAlloca(16, 8);
        const one = try self.const128(base.ty, 1);
        try self.emitStoreTyped(acc, 0, base.ty, one);
        try self.emitStoreTyped(factor, 0, base.ty, base);
        const exp = self.allocVarId();
        try b.writeVar(exp, b.current_block, exponent);
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(head);
        b.switchToBlock(head);
        const n = try b.readVar(exp, head);
        try b.branch(try b.cmp(.cmp_ne, n, one.len), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const x = try self.emitLoadTyped(factor, 0, base.ty);
        const r = try self.emitLoadTyped(acc, 0, base.ty);
        const product = try self.wideBinary(.star, r, x);
        try self.emitStoreTyped(acc, 0, base.ty, try self.select128(try b.bitAnd(n, one.val), product, r));
        try self.emitStoreTyped(factor, 0, base.ty, try self.wideBinary(.star, x, x));
        try b.writeVar(exp, body, try b.lsr(n, one.val));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return self.emitLoadTyped(acc, 0, base.ty);
    }

    // For |x|*|y|, any nonzero term above limb 1 or carry out of
    // limb 1 exceeds u128. Signed products must also fit their sign's limit.
    fn mulOverflow128(self: *FnLowerer, x: Val, y: Val) !ValueId {
        const b = &self.b;
        const z = try b.constU64(0);
        const signed = x.ty == typeck.TY_I128;
        const nx = try b.cmp(.cmp_lt, x.len, z);
        const ny = try b.cmp(.cmp_lt, y.len, z);
        const a = if (signed) try self.select128(nx, try self.negate128(x), x) else x;
        const d = if (signed) try self.select128(ny, try self.negate128(y), y) else y;
        const h = try b.umulh(a.val, d.val);
        const p = try b.mul(a.len, d.val);
        const q = try b.mul(a.val, d.len);
        const hp = try b.add(h, p);
        var overflow = try b.bitAnd(try b.cmp(.cmp_ne, a.len, z), try b.cmp(.cmp_ne, d.len, z));
        overflow = try b.bitOr(overflow, try b.bitOr(try b.umulh(a.len, d.val), try b.umulh(a.val, d.len)));
        overflow = try b.bitOr(overflow, try b.bitOr(try b.addsC(h, p), try b.addsC(hp, q)));
        if (signed) {
            const mag = pair128(typeck.TY_U128, try b.mul(a.val, d.val), try b.add(hp, q));
            const limit = try self.select128(try b.bitXor(nx, ny), try self.const128(mag.ty, 1 << 127), try self.const128(mag.ty, (1 << 127) - 1));
            overflow = try b.bitOr(overflow, (try self.wideBinary(.gt, mag, limit)).val);
        }
        return try b.cmp(.cmp_ne, overflow, z);
    }

    fn spreadHighBit(self: *FnLowerer, value: ValueId, bits: u8) !ValueId {
        var v = value;
        var shift: u64 = 1;
        while (shift < bits) : (shift *= 2)
            v = try self.b.bitOr(v, try self.b.lsr(v, try self.b.constU64(shift)));
        return v;
    }

    fn integerMethod(self: *FnLowerer, x: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
        const b = &self.b;
        const eq = std.mem.eql;
        const bits: u8 = @intCast(@max(@as(u32, 1), self.tctx.layoutOf(x.ty).size) * 8);
        const signed = self.tctx.isSigned(x.ty);

        if (args.len == 0) {
            if (!signed and eq(u8, name, "next_power_of_two")) {
                const zero = try b.constU64(0);
                if (x.kind == .int128) {
                    const one = try self.const128(x.ty, 1);
                    const is_zero = try b.cmp(.cmp_eq, try b.bitOr(x.val, x.len), zero);
                    const v = try self.wideAddSub(try self.select128(is_zero, one, x), one, true, null);
                    // A set bit in the upper limb fills the entire lower limb.
                    const lo = try b.select(.u64, try b.cmp(.cmp_eq, v.len, zero), try self.spreadHighBit(v.val, 64), try b.constU64(std.math.maxInt(u64)));
                    const filled = pair128(x.ty, lo, try self.spreadHighBit(v.len, 64));
                    return try self.wideAddSub(filled, one, false, null);
                }
                const one = try b.constU64(1);
                const value = try self.maskToWidth(try self.toScalar(x), x.ty);
                const v = try b.select(.u64, try b.cmp(.cmp_eq, value, zero), zero, try b.sub(value, one));
                const rounded = try b.add(try self.spreadHighBit(v, bits), one);
                return .{ .kind = .scalar, .ty = x.ty, .val = try self.maskToWidth(rounded, x.ty) };
            }
            const is_le = eq(u8, name, "to_le_bytes");
            const is_be = eq(u8, name, "to_be_bytes");
            if (is_le or is_be) {
                const n_bytes = self.tctx.layoutOf(x.ty).size;
                const slot = try self.emitEntryAlloca(@max(n_bytes, 8), 8);
                if (x.kind == .int128) {
                    var bi: u32 = 0;
                    while (bi < 16) : (bi += 1) {
                        const logical = if (is_le) bi else 15 - bi;
                        const limb = if (logical < 8) x.val else x.len;
                        const shift_amt: u64 = @as(u64, logical & 7) * 8;
                        const shifted = if (shift_amt == 0) limb else try b.lsr(limb, try b.constU64(shift_amt));
                        try b.store8(slot, shifted, bi);
                    }
                } else {
                    const sv = try self.toScalar(x);
                    var bi: u32 = 0;
                    while (bi < n_bytes) : (bi += 1) {
                        const shift_amt: u64 = if (is_le) @as(u64, bi) * 8 else @as(u64, n_bytes - 1 - bi) * 8;
                        const shifted = if (shift_amt == 0) sv else try b.lsr(sv, try b.constU64(shift_amt));
                        try b.store8(slot, shifted, bi);
                    }
                }
                const arr_ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, n_bytes);
                return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
            }
            if (x.kind != .int128 and (eq(u8, name, "leading_zeros") or eq(u8, name, "trailing_zeros") or eq(u8, name, "count_ones"))) {
                const sv = try self.maskToWidth(try self.toScalar(x), x.ty);
                const zero = try b.constU64(0);
                const one = try b.constU64(1);
                if (eq(u8, name, "count_ones")) {
                    // Exact portable SWAR popcount (works in native + SFI).
                    var v = sv;
                    v = try b.sub(v, try b.bitAnd(try b.lsr(v, one), try b.constU64(0x5555_5555_5555_5555)));
                    v = try b.add(try b.bitAnd(v, try b.constU64(0x3333_3333_3333_3333)), try b.bitAnd(try b.lsr(v, try b.constU64(2)), try b.constU64(0x3333_3333_3333_3333)));
                    v = try b.bitAnd(try b.add(v, try b.lsr(v, try b.constU64(4))), try b.constU64(0x0F0F_0F0F_0F0F_0F0F));
                    v = try b.lsr(try b.mul(v, try b.constU64(0x0101_0101_0101_0101)), try b.constU64(56));
                    return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = v };
                }
                if (eq(u8, name, "leading_zeros")) {
                    // Binary search CLZ over `bits` width (zero branches, exact for 8/16/32/64-bit).
                    var v = sv;
                    var n = try b.constU64(0);
                    const is_zero = try b.cmp(.cmp_eq, v, zero);
                    if (bits >= 64) {
                        const top_z = try b.cmp(.cmp_eq, try b.lsr(v, try b.constU64(32)), zero);
                        n = try b.select(.u64, top_z, try b.add(n, try b.constU64(32)), n);
                        v = try b.select(.u64, top_z, try b.shl(v, try b.constU64(32)), v);
                    }
                    if (bits >= 32) {
                        const sh: u64 = @as(u64, bits) - 16;
                        const top_z = try b.cmp(.cmp_eq, try b.lsr(v, try b.constU64(sh)), zero);
                        n = try b.select(.u64, top_z, try b.add(n, try b.constU64(16)), n);
                        v = try b.select(.u64, top_z, try self.maskToWidth(try b.shl(v, try b.constU64(16)), x.ty), v);
                    }
                    if (bits >= 16) {
                        const sh: u64 = @as(u64, bits) - 8;
                        const top_z = try b.cmp(.cmp_eq, try b.lsr(v, try b.constU64(sh)), zero);
                        n = try b.select(.u64, top_z, try b.add(n, try b.constU64(8)), n);
                        v = try b.select(.u64, top_z, try self.maskToWidth(try b.shl(v, try b.constU64(8)), x.ty), v);
                    }
                    inline for (.{ 4, 2, 1 }) |step| {
                        const sh: u64 = @as(u64, bits) - step;
                        const top_z = try b.cmp(.cmp_eq, try b.lsr(v, try b.constU64(sh)), zero);
                        n = try b.select(.u64, top_z, try b.add(n, try b.constU64(step)), n);
                        v = try b.select(.u64, top_z, try self.maskToWidth(try b.shl(v, try b.constU64(step)), x.ty), v);
                    }
                    const res = try b.select(.u64, is_zero, try b.constU64(bits), n);
                    return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = res };
                }
                // `trailing_zeros`: binary search CTZ over `bits` width.
                var v = sv;
                var n = try b.constU64(0);
                const is_zero = try b.cmp(.cmp_eq, v, zero);
                if (bits >= 64) {
                    const low_z = try b.cmp(.cmp_eq, try b.bitAnd(v, try b.constU64(0xFFFF_FFFF)), zero);
                    n = try b.select(.u64, low_z, try b.add(n, try b.constU64(32)), n);
                    v = try b.select(.u64, low_z, try b.lsr(v, try b.constU64(32)), v);
                }
                if (bits >= 32) {
                    const low_z = try b.cmp(.cmp_eq, try b.bitAnd(v, try b.constU64(0xFFFF)), zero);
                    n = try b.select(.u64, low_z, try b.add(n, try b.constU64(16)), n);
                    v = try b.select(.u64, low_z, try b.lsr(v, try b.constU64(16)), v);
                }
                if (bits >= 16) {
                    const low_z = try b.cmp(.cmp_eq, try b.bitAnd(v, try b.constU64(0xFF)), zero);
                    n = try b.select(.u64, low_z, try b.add(n, try b.constU64(8)), n);
                    v = try b.select(.u64, low_z, try b.lsr(v, try b.constU64(8)), v);
                }
                inline for (.{ .{ 4, 0xF }, .{ 2, 0x3 }, .{ 1, 0x1 } }) |pair| {
                    const low_z = try b.cmp(.cmp_eq, try b.bitAnd(v, try b.constU64(pair[1])), zero);
                    n = try b.select(.u64, low_z, try b.add(n, try b.constU64(pair[0])), n);
                    v = try b.select(.u64, low_z, try b.lsr(v, try b.constU64(pair[0])), v);
                }
                const res = try b.select(.u64, is_zero, try b.constU64(bits), n);
                return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = res };
            }
            return null;
        }

        if (args.len != 1) return null;
        const arg = args[0];

        if (eq(u8, name, "min") or eq(u8, name, "max")) {
            return try self.selectExtremum(x, try self.lowerExprWithHint(arg, x.ty), eq(u8, name, "min"));
        }
        if (x.kind != .int128) {
            if (eq(u8, name, "div_ceil")) {
                const zero = try b.constU64(0);
                const one = try b.constU64(1);
                if (signed) {
                    const av = try self.signExtendFromType(try self.toScalar(x), x.ty);
                    const bv = try self.signExtendFromType(try self.toScalar(try self.lowerExprWithHint(arg, x.ty)), x.ty);
                    try self.emitBoundsCheck(try b.cmp(.cmp_ne, bv, zero));
                    const q = try b.sdiv(av, bv);
                    const r = try b.sub(av, try b.mul(q, bv));
                    const has_rem = try b.cmp(.cmp_ne, r, zero);
                    const same_sign = try b.cmp(.cmp_le, zero, try b.bitXor(av, bv));
                    const bump = try b.bitAnd(has_rem, same_sign);
                    const res = try b.add(q, try b.select(.u64, bump, one, zero));
                    return .{ .kind = .scalar, .ty = x.ty, .val = try self.signExtendFromType(res, x.ty) };
                }
                const av = try self.maskToWidth(try self.toScalar(x), x.ty);
                const bv = try self.maskToWidth(try self.toScalar(try self.lowerExprWithHint(arg, x.ty)), x.ty);
                try self.emitBoundsCheck(try b.cmp(.cmp_ne, bv, zero));
                const q = try b.udiv(av, bv);
                const r = try b.urem(av, bv);
                const has_rem = try b.cmp(.cmp_ne, r, zero);
                return .{ .kind = .scalar, .ty = x.ty, .val = try b.add(q, try b.select(.u64, has_rem, one, zero)) };
            }
            if (eq(u8, name, "rotate_left") or eq(u8, name, "rotate_right")) {
                const sv = try self.maskToWidth(try self.toScalar(x), x.ty);
                const n_raw = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U32));
                const w_mask = try b.constU64(@as(u64, bits) - 1);
                const sh = try b.bitAnd(n_raw, w_mask);
                const inv = try b.bitAnd(try b.sub(try b.constU64(bits), sh), w_mask);
                const rotated = if (eq(u8, name, "rotate_left"))
                    try b.bitOr(try b.shl(sv, sh), try b.lsr(sv, inv))
                else
                    try b.bitOr(try b.lsr(sv, sh), try b.shl(sv, inv));
                const masked = try self.maskToWidth(rotated, x.ty);
                return .{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(masked, x.ty) else masked };
            }
            if (eq(u8, name, "checked_shl") or eq(u8, name, "checked_shr")) {
                const sv = try self.toScalar(x);
                const n_v = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U32));
                const ok = try b.cmp(.cmp_ult, n_v, try b.constU64(bits));
                const raw_val = if (eq(u8, name, "checked_shl"))
                    try self.maskToWidth(try b.shl(sv, n_v), x.ty)
                else if (signed)
                    try b.asr(sv, n_v)
                else
                    try b.lsr(try self.maskToWidth(sv, x.ty), n_v);
                const val = if (signed and eq(u8, name, "checked_shl")) try self.signExtendFromType(raw_val, x.ty) else raw_val;
                const opt_ty = try self.tctx.internOption(self.gpa, x.ty);
                const slot = try self.emitEntryAlloca(16, 8);
                try b.store64(slot, ok, 0);
                try b.store64(slot, val, 8);
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
            if (eq(u8, name, "checked_add_signed")) {
                const rhs_ty: TypeId = switch (x.ty) {
                    typeck.TY_U8 => typeck.TY_I8,
                    typeck.TY_U16 => typeck.TY_I16,
                    typeck.TY_U32 => typeck.TY_I32,
                    typeck.TY_USIZE => typeck.TY_ISIZE,
                    else => typeck.TY_I64,
                };
                const bv = try self.signExtendFromType(try self.toScalar(try self.lowerExprWithHint(arg, rhs_ty)), rhs_ty);
                const sum = try self.wideBinary(.plus, try self.widen(x, typeck.TY_I128), try self.widen(.{ .kind = .scalar, .ty = rhs_ty, .val = bv }, typeck.TY_I128));
                const min_b = try self.const128(typeck.TY_I128, 0);
                const max_b = try self.const128(typeck.TY_I128, (@as(u128, 1) << @as(u7, @intCast(bits))) - 1);
                const ge_min = try b.cmp(.cmp_eq, (try self.wideBinary(.lt, sum, min_b)).val, try b.constU64(0));
                const le_max = try b.cmp(.cmp_eq, (try self.wideBinary(.gt, sum, max_b)).val, try b.constU64(0));
                const ok = try b.bitAnd(ge_min, le_max);
                const opt_ty = try self.tctx.internOption(self.gpa, x.ty);
                const slot = try self.emitEntryAlloca(16, 8);
                try b.store64(slot, ok, 0);
                try b.store64(slot, try self.maskToWidth(sum.val, x.ty), 8);
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
            if (eq(u8, name, "wrapping_add") or eq(u8, name, "wrapping_sub") or eq(u8, name, "wrapping_mul")) {
                const av = try self.toScalar(x);
                const bv = try self.toScalar(try self.lowerExprWithHint(arg, x.ty));
                const raw = if (eq(u8, name, "wrapping_add"))
                    try b.add(av, bv)
                else if (eq(u8, name, "wrapping_sub"))
                    try b.sub(av, bv)
                else
                    try b.mul(av, bv);
                const masked = try self.maskToWidth(raw, x.ty);
                return .{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(masked, x.ty) else masked };
            }
            if (eq(u8, name, "checked_add") or eq(u8, name, "checked_sub") or eq(u8, name, "checked_mul")) {
                const op_c: lexer.TokenTag = if (eq(u8, name, "checked_add")) .plus else if (eq(u8, name, "checked_sub")) .minus else .star;
                const rhs_v = try self.lowerExprWithHint(arg, x.ty);
                const bound = @as(u128, 1) << (@as(u7, @intCast(bits)) - @as(u7, @intFromBool(signed)));
                const min_b = try self.const128(typeck.TY_I128, if (signed) 0 -% bound else 0);
                const max_b = try self.const128(typeck.TY_I128, bound - 1);
                const res128 = try self.wideBinary(op_c, try self.widen(x, typeck.TY_I128), try self.widen(rhs_v, typeck.TY_I128));
                const below = (try self.wideBinary(.lt, res128, min_b)).val;
                const above = (try self.wideBinary(.gt, res128, max_b)).val;
                const ok = try b.cmp(.cmp_eq, try b.bitOr(below, above), try b.constU64(0));
                const val = if (signed) try self.signExtendFromType(res128.val, x.ty) else try self.maskToWidth(res128.val, x.ty);
                const opt_ty = try self.tctx.internOption(self.gpa, x.ty);
                const slot = try self.emitEntryAlloca(16, 8);
                try b.store64(slot, ok, 0);
                try b.store64(slot, val, 8);
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
        }

        const sat = eq(u8, name, "saturating_add") or eq(u8, name, "saturating_sub");
        if (x.kind != .int128 and !sat) return null;
        if (eq(u8, name, "pow")) return try self.pow128(x, try self.toScalar(try self.lowerExpr(arg)));
        const op: lexer.TokenTag = if (eq(u8, name, "checked_add") or eq(u8, name, "wrapping_add") or eq(u8, name, "saturating_add") or eq(u8, name, "overflowing_add"))
            .plus
        else if (eq(u8, name, "checked_sub") or eq(u8, name, "wrapping_sub") or eq(u8, name, "saturating_sub") or eq(u8, name, "overflowing_sub"))
            .minus
        else if (eq(u8, name, "checked_mul") or eq(u8, name, "wrapping_mul"))
            .star
        else
            return null;
        const rhs = try self.lowerExprWithHint(arg, x.ty);
        if (x.kind != .int128) {
            const bound = @as(u128, 1) << (@as(u7, @intCast(bits)) - @as(u7, @intFromBool(signed)));
            const min = try self.const128(typeck.TY_I128, if (signed) 0 -% bound else 0);
            const max = try self.const128(typeck.TY_I128, bound - 1);
            const sum = try self.wideBinary(op, try self.widen(x, min.ty), try self.widen(rhs, min.ty));
            const below = (try self.wideBinary(.lt, sum, min)).val;
            const above = (try self.wideBinary(.gt, sum, max)).val;
            return Val{ .kind = .scalar, .ty = x.ty, .val = try b.select(.u64, below, min.val, try b.select(.u64, above, max.val, sum.val)) };
        }
        const y = try self.widen(rhs, x.ty);
        if (std.mem.startsWith(u8, name, "wrapping_")) return try self.wideBinary(op, x, y);
        var carry: ValueId = undefined;
        const r = if (op == .star or signed)
            try self.wideBinary(op, x, y)
        else
            try self.wideAddSub(x, y, op == .minus, &carry);
        const z = try b.constU64(0);
        const overflow = if (op == .star) try self.mulOverflow128(x, y) else if (signed) blk: {
            const changed = try b.bitXor(x.len, r.len);
            const other = try b.bitXor(y.len, if (op == .plus) r.len else x.len);
            break :blk try b.cmp(.cmp_lt, try b.bitAnd(changed, other), z);
        } else carry;
        if (std.mem.startsWith(u8, name, "overflowing_"))
            return try self.tuplePair(r, .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = overflow });
        if (sat) {
            const limit = if (signed) try self.select128(try b.cmp(.cmp_lt, x.len, z), try self.const128(x.ty, 1 << 127), try self.const128(x.ty, (1 << 127) - 1)) else try self.const128(x.ty, if (op == .plus) std.math.maxInt(u128) else 0);
            return try self.select128(overflow, limit, r);
        }
        const option = try self.emitOptionSome(r, typeck.TY_ERROR);
        try b.store64(option.val, try b.cmp(.cmp_eq, overflow, z), 0);
        return option;
    }

    fn lowerBinary(self: *FnLowerer, op_tok: u32, lhs_node: NodeIndex, rhs_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const op_tag = self.lexed().tokens.items(.tag)[op_tok];

        // Short-circuit `&&` and `||` with proper CFG branching.
        if (op_tag == .amp_amp or op_tag == .pipe_pipe) {
            const lv = try self.lowerExpr(lhs_node);
            const lc = try self.toScalar(lv);
            const rhs_blk = try self.b.createBlock();
            const merge_blk = try self.b.createBlock();
            const res_var = self.allocVarId();

            const short_val = try self.b.constU64(if (op_tag == .pipe_pipe) 1 else 0);
            try self.b.writeVar(res_var, self.b.current_block, short_val);
            if (op_tag == .amp_amp) {
                try self.b.branch(lc, rhs_blk, merge_blk);
            } else {
                try self.b.branch(lc, merge_blk, rhs_blk);
            }

            self.b.switchToBlock(rhs_blk);
            try self.b.sealBlock(rhs_blk);
            const rv = try self.lowerExpr(rhs_node);
            if (!self.isTerminated()) {
                try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(rv));
                try self.b.jump(merge_blk);
            }

            self.b.switchToBlock(merge_blk);
            try self.b.sealBlock(merge_blk);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(res_var, merge_blk) };
        }

        const lv = try self.lowerExprWithHint(lhs_node, if (self.tctx.isInt128(hint_ty)) hint_ty else typeck.TY_ERROR);
        const rv = try self.lowerExprWithHint(rhs_node, lv.ty);
        if (lv.kind == .int128 or (rv.kind == .int128 and op_tag != .shl and op_tag != .shr)) return self.wideBinary(op_tag, lv, rv);

        // Derived `PartialEq` (`==` / `!=`) for structs, data-carrying enums, Option, slices, and Vec!
        if (op_tag == .eq_eq or op_tag == .bang_eq) {
            const base_ty = self.tctx.derefAll(lv.ty);
            if (lv.kind == .slice or rv.kind == .slice or lv.kind == .agg_ptr or rv.kind == .agg_ptr or
                (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .array and
                    (self.tctx.types.items(.tag)[lv.ty] == .ref_imm or self.tctx.types.items(.tag)[lv.ty] == .ref_mut)))
            {
                var eq_v = try self.emitGenericEq(lv, rv);
                if (op_tag == .bang_eq) {
                    const z = try self.b.constU64(0);
                    eq_v = try self.b.cmp(.cmp_eq, eq_v, z);
                }
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = eq_v };
            }
        }

        if ((lv.kind == .agg_ptr or lv.kind == .slice or self.tctx.derefType(lv.ty) != lv.ty) and
            (op_tag == .lt or op_tag == .gt or op_tag == .lt_eq or op_tag == .gt_eq))
        {
            const reverse = op_tag == .gt or op_tag == .gt_eq;
            const x = if (reverse) rv else lv;
            const y = if (reverse) lv else rv;
            const result = if (op_tag == .lt_eq or op_tag == .gt_eq) blk: {
                const order = try self.compareKeys(x, y);
                break :blk try self.b.bitOr(order.less, order.equal);
            } else try self.emitGenericLt(x, y);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = result };
        }

        const a_val = try self.toScalar(lv);
        const b_val = try self.toScalar(rv);
        const res_ty = if (lv.ty != typeck.TY_ERROR) lv.ty else rv.ty;
        if (self.tctx.isFloat(res_ty) or self.tctx.isFloat(rv.ty)) {
            return switch (op_tag) {
                .plus => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fadd(a_val, b_val) },
                .minus => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fsub(a_val, b_val) },
                .star => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fmul(a_val, b_val) },
                .slash => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fdiv(a_val, b_val) },
                .eq_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_eq, a_val, b_val) },
                .bang_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_ne, a_val, b_val) },
                .lt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_lt, a_val, b_val) },
                .lt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_le, a_val, b_val) },
                .gt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_lt, b_val, a_val) },
                .gt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_le, b_val, a_val) },
                else => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = a_val },
            };
        }
        const signed = self.tctx.isSigned(res_ty);

        return switch (op_tag) {
            .plus => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.add(a_val, b_val) },
            .minus => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.sub(a_val, b_val) },
            .star => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.mul(a_val, b_val) },
            .slash => .{ .kind = .scalar, .ty = res_ty, .val = if (signed) try self.b.sdiv(a_val, b_val) else try self.b.udiv(a_val, b_val) },
            .percent => .{
                .kind = .scalar,
                .ty = res_ty,
                .val = if (signed) blk: {
                    const q = try self.b.sdiv(a_val, b_val);
                    const prod = try self.b.mul(q, b_val);
                    break :blk try self.b.sub(a_val, prod);
                } else try self.b.urem(a_val, b_val),
            },
            .amp => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitAnd(a_val, b_val) },
            .pipe => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitOr(a_val, b_val) },
            .caret => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitXor(a_val, b_val) },
            .shl => .{ .kind = .scalar, .ty = res_ty, .val = try self.maskToWidth(try self.b.shl(a_val, b_val), res_ty) },
            .shr => .{ .kind = .scalar, .ty = res_ty, .val = if (signed) try self.b.asr(a_val, b_val) else try self.b.lsr(a_val, b_val) },
            .eq_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, a_val, b_val) },
            .bang_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, a_val, b_val) },
            .lt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, a_val, b_val) },
            .lt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, a_val, b_val) },
            .gt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, b_val, a_val) },
            .gt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, b_val, a_val) },
            else => .{ .kind = .scalar, .ty = res_ty, .val = a_val },
        };
    }

    /// Structural derived `PartialEq` comparison over scalars, slices, Vec, structs, Option, Result, and payload enums.
    fn emitGenericEq(self: *FnLowerer, lv_in: Val, rv_in: Val) anyerror!ValueId {
        // A recursive container needs an out-of-line comparator. Re-entering
        // the same pair during inline expansion would overflow the host stack.
        const pair = [2]TypeId{ lv_in.ty, rv_in.ty };
        for (self.eq_path.items) |ancestor| {
            if (std.mem.eql(TypeId, &ancestor, &pair)) return error.RecursiveEquality;
        }
        try self.eq_path.append(self.gpa, pair);
        defer _ = self.eq_path.pop();
        var lv = lv_in;
        var rv = rv_in;
        // Dereference thin references `&T == &T` (e.g. `Option<&u8>` comparing `Some(&0xc3)`!)
        while (lv.kind == .scalar and lv.ty < self.tctx.types.len and
            (self.tctx.types.items(.tag)[lv.ty] == .ref_imm or self.tctx.types.items(.tag)[lv.ty] == .ref_mut or self.tctx.types.items(.tag)[lv.ty] == .box_ty) and
            !self.tctx.isFatSlice(lv.ty) and !self.tctx.isFatDyn(lv.ty))
        {
            const inner = self.tctx.derefType(lv.ty);
            if (self.tctx.isAggregate(inner)) {
                lv = .{ .kind = .agg_ptr, .ty = inner, .val = lv.val };
                break;
            }
            lv = try self.emitLoadTyped(lv.val, 0, inner);
        }
        while (rv.kind == .scalar and rv.ty < self.tctx.types.len and
            (self.tctx.types.items(.tag)[rv.ty] == .ref_imm or self.tctx.types.items(.tag)[rv.ty] == .ref_mut or self.tctx.types.items(.tag)[rv.ty] == .box_ty) and
            !self.tctx.isFatSlice(rv.ty) and !self.tctx.isFatDyn(rv.ty))
        {
            const inner = self.tctx.derefType(rv.ty);
            if (self.tctx.isAggregate(inner)) {
                rv = .{ .kind = .agg_ptr, .ty = inner, .val = rv.val };
                break;
            }
            rv = try self.emitLoadTyped(rv.val, 0, inner);
        }
        if (lv.kind == .int128 or rv.kind == .int128) return (try self.wideBinary(.eq_eq, lv, rv)).val;
        const ty = self.tctx.derefAll(lv.ty);
        if (ty >= self.tctx.types.len) return self.b.cmp(.cmp_eq, try self.toScalar(lv), try self.toScalar(rv));
        const tag = self.tctx.types.items(.tag)[ty];
        if (lv.kind == .slice or rv.kind == .slice or tag == .vec_ty or tag == .string_ty or tag == .array or tag == .cow_ty) {
            return self.sequenceEq(try self.coerceToByteSlice(lv), try self.coerceToByteSlice(rv));
        }
        if (self.tctx.isFloat(ty)) return self.b.cmp(.fcmp_eq, lv.val, rv.val);
        switch (tag) {
            .result_ty => {
                const ok_ty = self.tctx.types.items(.a)[ty];
                const err_ty = self.tctx.types.items(.b)[ty];
                const lp = try self.toScalar(lv);
                const rp = try self.toScalar(rv);
                const lt = try self.b.load64(lp, 0);
                const rt = try self.b.load64(rp, 0);
                const same_tag = try self.b.cmp(.cmp_eq, lt, rt);
                const z = try self.b.constU64(0);
                const is_ok = try self.b.cmp(.cmp_eq, lt, z);

                const check_blk = try self.b.createBlock();
                const ok_blk = try self.b.createBlock();
                const err_blk = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                const res_var = self.allocVarId();
                try self.b.writeVar(res_var, self.b.current_block, same_tag);
                try self.b.branch(same_tag, check_blk, done_blk);

                self.b.switchToBlock(check_blk);
                try self.b.sealBlock(check_blk);
                try self.b.branch(is_ok, ok_blk, err_blk);

                self.b.switchToBlock(ok_blk);
                try self.b.sealBlock(ok_blk);
                const ok_eq = if (ok_ty == typeck.TY_VOID)
                    try self.b.constU64(1)
                else
                    try self.emitGenericEq(try self.emitLoadTyped(lp, 8, ok_ty), try self.emitLoadTyped(rp, 8, ok_ty));
                try self.b.writeVar(res_var, self.b.current_block, ok_eq);
                try self.b.jump(done_blk);

                self.b.switchToBlock(err_blk);
                try self.b.sealBlock(err_blk);
                const err_eq = if (err_ty == typeck.TY_VOID)
                    try self.b.constU64(1)
                else
                    try self.emitGenericEq(try self.emitLoadTyped(lp, 8, err_ty), try self.emitLoadTyped(rp, 8, err_ty));
                try self.b.writeVar(res_var, self.b.current_block, err_eq);
                try self.b.jump(done_blk);

                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
                return self.b.readVar(res_var, done_blk);
            },
            .tuple, .range_ty => {
                const len = if (tag == .tuple) self.tctx.types.items(.b)[ty] else 2;
                var equal = try self.b.constU64(1);
                for (0..len) |i| {
                    const field: typeck.FieldLoc = if (tag == .tuple)
                        self.tupleField(ty, @intCast(i)) orelse return error.UnsupportedConstruct
                    else
                        .{ .index = @intCast(i), .ty = typeck.TY_USIZE, .offset = @intCast(i * 8) };
                    const left = try self.emitLoadTyped(lv.val, field.offset, field.ty);
                    const right = try self.emitLoadTyped(rv.val, field.offset, field.ty);
                    equal = try self.b.bitAnd(equal, try self.emitGenericEq(left, right));
                }
                return equal;
            },
            .option_ty => {
                const inner_ty = self.tctx.types.items(.a)[ty];
                const lp = try self.toScalar(lv);
                const rp = try self.toScalar(rv);
                const lt = try self.b.load64(lp, 0);
                const rt = try self.b.load64(rp, 0);
                const same_tag = try self.b.cmp(.cmp_eq, lt, rt);
                const z = try self.b.constU64(0);
                const is_some = try self.b.cmp(.cmp_ne, lt, z);
                const both_some = try self.b.bitAnd(same_tag, is_some);

                const check_blk = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                const res_var = self.allocVarId();
                try self.b.writeVar(res_var, self.b.current_block, same_tag);
                try self.b.branch(both_some, check_blk, done_blk);

                self.b.switchToBlock(check_blk);
                try self.b.sealBlock(check_blk);
                const l_in = try self.emitLoadTyped(lp, 8, inner_ty);
                const r_in = try self.emitLoadTyped(rp, 8, inner_ty);
                const in_eq = try self.emitGenericEq(l_in, r_in);
                try self.b.writeVar(res_var, self.b.current_block, in_eq);
                try self.b.jump(done_blk);

                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
                return self.b.readVar(res_var, done_blk);
            },
            .struct_ty => {
                _ = self.tctx.layoutOf(ty);
                const sid = self.tctx.types.items(.a)[ty];
                const f_start = self.tctx.structs.items(.field_start)[sid];
                const f_len = self.tctx.structs.items(.field_len)[sid];
                if (f_len == 0) return self.b.constU64(1);
                const lp = try self.toScalar(lv);
                const rp = try self.toScalar(rv);
                var acc = try self.b.constU64(1);
                for (0..f_len) |idx| {
                    const fi = f_start + idx;
                    const foff = self.tctx.fields.items(.offset)[fi];
                    const fty = self.tctx.fields.items(.ty)[fi];
                    const lf = try self.emitLoadTyped(lp, foff, fty);
                    const rf = try self.emitLoadTyped(rp, foff, fty);
                    const feq = try self.emitGenericEq(lf, rf);
                    acc = try self.b.bitAnd(acc, feq);
                }
                return acc;
            },
            .enum_ty => {
                if (!self.tctx.enumHasPayload(ty)) {
                    return self.b.cmp(.cmp_eq, try self.toScalar(lv), try self.toScalar(rv));
                }
                const eid = self.tctx.types.items(.a)[ty];
                const v_start = self.tctx.enums.items(.variant_start)[eid];
                const v_count = self.tctx.enums.items(.variant_count)[eid];
                const lp = try self.toScalar(lv);
                const rp = try self.toScalar(rv);
                const lt = try self.b.load64(lp, 0);
                const rt = try self.b.load64(rp, 0);
                const same_tag = try self.b.cmp(.cmp_eq, lt, rt);

                const res_var = self.allocVarId();
                const done_blk = try self.b.createBlock();
                const payload_blk = try self.b.createBlock();
                // Tag equality is final for mismatches and unit variants. Only read active fields.
                try self.b.writeVar(res_var, self.b.current_block, same_tag);
                try self.b.branch(same_tag, payload_blk, done_blk);

                self.b.switchToBlock(payload_blk);
                try self.b.sealBlock(payload_blk);

                for (v_start..v_start + v_count) |vi| {
                    const pl = self.tctx.enum_variants.items(.payload_len)[vi];
                    if (pl == 0) continue;
                    const discr = self.tctx.enum_variants.items(.discr)[vi];
                    const ps = self.tctx.enum_variants.items(.payload_start)[vi];
                    const is_v = try self.b.cmp(.cmp_eq, lt, try self.b.constU64(discr));
                    const match_blk = try self.b.createBlock();
                    const next_blk = try self.b.createBlock();
                    try self.b.branch(is_v, match_blk, next_blk);

                    self.b.switchToBlock(match_blk);
                    try self.b.sealBlock(match_blk);
                    var acc = try self.b.constU64(1);
                    var off: u32 = 8;
                    for (self.tctx.enum_payload_tys.items[ps .. ps + pl]) |pt| {
                        const fl = self.tctx.layoutOf(pt);
                        const al = @max(fl.@"align", 1);
                        off = (off +| (al - 1)) & ~(al - 1);
                        const lf = try self.emitLoadTyped(lp, off, pt);
                        const rf = try self.emitLoadTyped(rp, off, pt);
                        acc = try self.b.bitAnd(acc, try self.emitGenericEq(lf, rf));
                        off +|= fl.size;
                    }
                    try self.b.writeVar(res_var, self.b.current_block, acc);
                    try self.b.jump(done_blk);

                    self.b.switchToBlock(next_blk);
                    try self.b.sealBlock(next_blk);
                }
                try self.b.jump(done_blk);

                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
                return self.b.readVar(res_var, done_blk);
            },
            else => return self.b.cmp(.cmp_eq, try self.toScalar(lv), try self.toScalar(rv)),
        }
    }

    fn trimSubstring(self: *FnLowerer, view: *Val, needle: Val, suffix: bool) !void {
        const header = try self.b.createBlock();
        const compare = try self.b.createBlock();
        const advance = try self.b.createBlock();
        const done = try self.b.createBlock();
        const removed = self.allocVarId();
        const zero = try self.b.constU64(0);
        const nonempty = try self.b.cmp(.cmp_ne, needle.len, zero);
        try self.b.writeVar(removed, self.b.current_block, zero);
        try self.b.jump(header);
        self.b.switchToBlock(header);
        const offset = try self.b.readVar(removed, header);
        const remaining = try self.b.sub(view.len, offset);
        try self.b.branch(try self.b.bitAnd(nonempty, try self.b.cmp(.cmp_ule, needle.len, remaining)), compare, done);
        self.b.switchToBlock(compare);
        try self.b.sealBlock(compare);
        const start = if (suffix) try self.b.sub(remaining, needle.len) else offset;
        const ptr = try self.b.add(view.val, start);
        const same = try self.sequenceEq(.{ .kind = .slice, .ty = view.ty, .val = ptr, .len = needle.len }, needle);
        try self.b.branch(same, advance, done);
        self.b.switchToBlock(advance);
        try self.b.sealBlock(advance);
        try self.b.writeVar(removed, advance, try self.b.add(offset, needle.len));
        try self.b.jump(header);
        try self.b.sealBlock(header);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        if (!suffix) view.val = try self.b.add(view.val, offset);
        view.len = remaining;
    }

    fn sequenceEq(self: *FnLowerer, left: Val, right: Val) anyerror!ValueId {
        // A write through a generic wrapper can leave the caller's vec![]
        // element unresolved. Use the opposite operand's layout for that hole.
        const lhs = self.tctx.sliceElemType(left.ty) orelse typeck.TY_U8;
        const rhs = self.tctx.sliceElemType(right.ty) orelse typeck.TY_U8;
        const elem = if (lhs == typeck.TY_ERROR) rhs else lhs;
        const other = if (rhs == typeck.TY_ERROR) lhs else rhs;
        if (elem == typeck.TY_U8) {
            const eq_fn = try ensureBytesEqFn(self.gpa, self.out);
            return self.b.call(eq_fn, .u64, &.{ left.val, left.len, right.val, right.len });
        }
        const check = try self.b.createBlock();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        const index = self.allocVarId();
        const equal = self.allocVarId();
        const same_len = try self.b.cmp(.cmp_eq, left.len, right.len);
        try self.b.writeVar(equal, self.b.current_block, same_len);
        try self.b.writeVar(index, self.b.current_block, try self.b.constU64(0));
        try self.b.branch(same_len, check, done);
        self.b.switchToBlock(check);
        const i = try self.b.readVar(index, check);
        try self.b.branch(try self.b.cmp(.cmp_ult, i, left.len), body, done);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        const lp = try self.b.gep(left.val, i, @max(1, self.tctx.layoutOf(elem).size));
        const rp = try self.b.gep(right.val, i, @max(1, self.tctx.layoutOf(other).size));
        const same = try self.emitGenericEq(try self.emitLoadTyped(lp, 0, elem), try self.emitLoadTyped(rp, 0, other));
        try self.b.writeVar(equal, self.b.current_block, same);
        try self.b.writeVar(index, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
        try self.b.branch(same, check, done);
        try self.b.sealBlock(check);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        return self.b.readVar(equal, done);
    }

    fn newVec(self: *FnLowerer, elem: TypeId) !Val {
        return self.newBuffer(try self.tctx.internVec(self.gpa, elem));
    }

    fn newBuffer(self: *FnLowerer, ty: TypeId) !Val {
        const ptr = try self.emitEntryAlloca(24, 8);
        const zero = try self.b.constU64(0);
        for (0..3) |i| try self.b.store64(ptr, zero, @intCast(i * 8));
        return .{ .kind = .agg_ptr, .ty = ty, .val = ptr };
    }

    fn bufferElem(self: *FnLowerer, ty: TypeId) TypeId {
        const base = self.tctx.derefAll(ty);
        return if (self.tctx.types.items(.tag)[base] == .string_ty) typeck.TY_U8 else self.tctx.types.items(.a)[base];
    }

    const CollectionLayout = struct { stride: u32, value_offset: u32 };

    fn collectionLayout(self: *FnLowerer, ty: TypeId) !CollectionLayout {
        const kt = self.tctx.types.items(.a)[ty];
        if (self.tctx.types.items(.tag)[ty] == .set_ty)
            return .{ .stride = @max(1, self.tctx.layoutOf(kt).size), .value_offset = 0 };
        const pair = try self.tctx.internTuple(self.gpa, &.{ kt, self.tctx.types.items(.b)[ty] });
        const field = self.tupleField(pair, 1) orelse return error.UnsupportedConstruct;
        return .{ .stride = @max(1, self.tctx.layoutOf(pair).size), .value_offset = field.offset };
    }

    const CollectionOp = enum { contains, insert, remove, get, get_mut, index, or_insert, or_default, or_insert_with };

    fn collectionInsert(self: *FnLowerer, recv: Val, key: Val, value: ?Val) anyerror!Val {
        return self.collectionAccess(recv, key, .insert, value, parser.null_node);
    }

    fn collectionMethod(self: *FnLowerer, recv_node: NodeIndex, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
        const ty = self.tctx.derefAll(recv.ty);
        if (ty >= self.tctx.types.len) return null;
        const tag = self.tctx.types.items(.tag)[ty];
        if (tag == .vec_ty) {
            const write = args.len == 1 and std.mem.eql(u8, name, "write");
            const write_all = args.len == 1 and std.mem.eql(u8, name, "write_all");
            const flush = args.len == 0 and std.mem.eql(u8, name, "flush");
            if (!write and !write_all and !flush) return null;
            const elem = self.bufferElem(ty);
            if (elem != typeck.TY_U8 and elem != typeck.TY_ERROR) return null;
            const vec = if (elem == typeck.TY_ERROR) try self.inferVecReceiver(recv_node, recv, typeck.TY_U8) else recv;
            // Vec has no pending output. A successful append consumes the entire slice.
            var ok = Val{ .kind = .void_val, .ty = typeck.TY_VOID };
            if (!flush) {
                const bytes = try self.coerceToByteSlice(try self.lowerExpr(args[0]));
                if (self.tctx.sliceElemType(bytes.ty) != typeck.TY_U8) return error.UnsupportedConstruct;
                try self.extendVec(vec, bytes);
                if (write) ok = .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = bytes.len };
            }
            return try self.emitResultOk(ok, try self.tctx.internResult(self.gpa, ok.ty, typeck.TY_U64));
        }
        const map = tag == .map_ty;
        if (!map and tag != .set_ty) return null;
        if (args.len == 0) {
            if (std.mem.eql(u8, name, "len")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 8) };
            if (std.mem.eql(u8, name, "is_empty")) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.load64(recv.val, 8), try self.b.constU64(0)) };
            if (std.mem.eql(u8, name, "clear")) {
                try self.b.store64(recv.val, try self.b.constU64(0), 8);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            return null;
        }
        if (std.mem.eql(u8, name, "insert") and args.len == @as(usize, if (map) 2 else 1)) {
            const key = try self.lowerExprWithHint(args[0], self.tctx.types.items(.a)[ty]);
            const value = if (map) try self.lowerExprWithHint(args[1], self.tctx.types.items(.b)[ty]) else null;
            return try self.collectionInsert(recv, key, value);
        }
        if (args.len != 1) return null;
        const op: CollectionOp = if (std.mem.eql(u8, name, if (map) "contains_key" else "contains"))
            .contains
        else if (std.mem.eql(u8, name, "remove"))
            .remove
        else if (map and std.mem.eql(u8, name, "get"))
            .get
        else if (map and std.mem.eql(u8, name, "get_mut"))
            .get_mut
        else
            return null;
        return try self.collectionAccess(recv, try self.lowerExpr(args[0]), op, null, parser.null_node);
    }

    fn collectionEntry(self: *FnLowerer, node: NodeIndex, name: []const u8, args: []const NodeIndex) anyerror!?Val {
        const a = self.ast();
        if (a.nodes.items(.tag)[node] != .expr_method_call or !std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[node]), "entry")) return null;
        const keys = a.methodCallArgs(node);
        if (keys.len != 1) return null;
        const op: CollectionOp = if (args.len == 0 and std.mem.eql(u8, name, "or_default"))
            .or_default
        else if (args.len == 1 and std.mem.eql(u8, name, "or_insert"))
            .or_insert
        else if (args.len == 1 and std.mem.eql(u8, name, "or_insert_with"))
            .or_insert_with
        else
            return null;
        const recv = try self.lowerExpr(a.nodes.items(.lhs)[node]);
        const ty = self.tctx.derefAll(recv.ty);
        if (self.tctx.types.items(.tag)[ty] != .map_ty) return error.UnsupportedConstruct;
        const key = try self.lowerExprWithHint(keys[0], self.tctx.types.items(.a)[ty]);
        const eager = if (op == .or_insert) try self.lowerExprWithHint(args[0], self.tctx.types.items(.b)[ty]) else null;
        return try self.collectionAccess(recv, key, op, eager, if (op == .or_insert_with) args[0] else parser.null_node);
    }

    // Scan once. A hit leaves the cursor on the matching record, a miss at len.
    fn collectionAccess(self: *FnLowerer, recv: Val, key: Val, op: CollectionOp, value: ?Val, factory: NodeIndex) anyerror!Val {
        var ty = self.tctx.derefAll(recv.ty);
        const map = self.tctx.types.items(.tag)[ty] == .map_ty;
        // An unannotated empty collection has no element layout until its
        // first insertion. Refine only the binding owning this exact slot.
        if (self.tctx.types.items(.a)[ty] == typeck.TY_ERROR) {
            if ((op != .insert and op != .or_insert) or key.ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const inferred = if (map) blk: {
                const v = value orelse return error.UnsupportedConstruct;
                if (v.ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
                break :blk try self.tctx.internMap(self.gpa, key.ty, v.ty);
            } else try self.tctx.internSet(self.gpa, key.ty);
            for (self.locals.items) |*local| {
                if (local.kind == .agg_slot and local.slot_a == recv.val and local.ty == ty) local.ty = inferred;
            }
            ty = inferred;
        }
        const kt = self.tctx.types.items(.a)[ty];
        const vt = self.tctx.types.items(.b)[ty];
        const layout = try self.collectionLayout(ty);
        const b = &self.b;
        const data = try b.load64(recv.val, 0);
        const len = try b.load64(recv.val, 8);
        const one = try b.constU64(1);
        const offset = try b.constU64(layout.value_offset);
        const cursor = try self.iteratorCounter();
        const head = try b.createBlock();
        const check = try b.createBlock();
        const advance = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(cursor, head);
        const found = try b.cmp(.cmp_ult, i, len);
        const record = try b.gep(data, i, layout.stride);
        try b.branch(found, check, done);
        b.switchToBlock(check);
        try b.sealBlock(check);
        const equal = try self.emitGenericEq(try self.emitLoadTyped(record, 0, kt), key);
        try b.branch(equal, done, advance);
        b.switchToBlock(advance);
        try b.sealBlock(advance);
        try b.writeVar(cursor, advance, try b.add(i, one));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.sealBlock(done);
        if (op == .contains) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = found };
        const slot = try b.gep(record, offset, 1);
        if (op == .index) {
            try self.emitBoundsCheck(found);
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, vt, false), .val = slot };
        }
        const entry = op == .or_insert or op == .or_default or op == .or_insert_with;
        const borrow = op == .get or op == .get_mut;
        const result_ty = if (entry or borrow) try self.tctx.internRef(self.gpa, vt, op != .get) else vt;
        const result = if (map and !entry) try self.emitOptionNone(try self.tctx.internOption(self.gpa, result_ty)) else null;
        const ptr_var = self.allocVarId();
        if (entry) try b.writeVar(ptr_var, b.current_block, slot);
        const hit = try b.createBlock();
        const miss = try b.createBlock();
        const merge = try b.createBlock();
        try b.branch(found, hit, miss);
        b.switchToBlock(hit);
        try b.sealBlock(hit);
        if (result) |out| {
            try b.store64(out.val, one, 0);
            if (borrow) {
                try b.store64(out.val, slot, 8);
            } else {
                try self.emitStoreTyped(out.val, 8, vt, try self.emitLoadTyped(slot, 0, vt));
            }
        }
        if (op == .insert and map) try self.emitStoreTyped(slot, 0, vt, value orelse return error.UnsupportedConstruct);
        if (op == .remove) {
            const last = try b.sub(len, one);
            try self.emitCopyBytes(record, try b.gep(data, last, layout.stride), layout.stride);
            try b.store64(recv.val, last, 8);
        }
        try b.jump(merge);
        b.switchToBlock(miss);
        try b.sealBlock(miss);
        if (entry or op == .insert) {
            // Stage the record before reserve can move the backing allocation.
            const temp = try self.emitEntryAlloca(layout.stride, @max(8, self.tctx.layoutOf(kt).@"align", if (map) self.tctx.layoutOf(vt).@"align" else 1));
            try self.emitStoreTyped(temp, 0, kt, key);
            if (map) {
                const init = switch (op) {
                    .or_default => try self.emitDefaultValue(vt),
                    .or_insert_with => try self.invokeInlineCallableZero(factory, vt),
                    .or_insert, .insert => value orelse return error.UnsupportedConstruct,
                    .get, .get_mut, .contains, .index, .remove => return error.UnsupportedConstruct,
                };
                try self.emitStoreTyped(temp, layout.value_offset, vt, init);
            }
            _ = try b.call(try self.helper(.vec_reserve_elem), .void, &.{ recv.val, try b.constU64(layout.stride), one });
            const dst = try b.gep(try b.load64(recv.val, 0), len, layout.stride);
            try self.emitCopyBytes(dst, temp, layout.stride);
            try b.store64(recv.val, try b.add(len, one), 8);
            if (entry) try b.writeVar(ptr_var, b.current_block, try b.gep(dst, offset, 1));
        }
        try b.jump(merge);
        b.switchToBlock(merge);
        try b.sealBlock(merge);
        if (entry) return .{ .kind = .scalar, .ty = result_ty, .val = try b.readVar(ptr_var, merge) };
        if (result) |out| return out;
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (op == .insert) try b.cmp(.cmp_eq, found, try b.constU64(0)) else found };
    }

    // Both push and assignment can fill the element hole of Vec<...Vec<_>>.
    // The already emitted outer vector headers have a fixed layout.
    fn refinesVecElem(self: *FnLowerer, expected: TypeId, inferred: TypeId) bool {
        var target = expected;
        var actual = inferred;
        while (target != actual and self.tctx.types.items(.tag)[target] == .vec_ty and
            self.tctx.types.items(.tag)[actual] == .vec_ty and
            self.tctx.types.items(.b)[target] == 0 and self.tctx.types.items(.b)[actual] == 0)
        {
            target = self.bufferElem(target);
            actual = self.bufferElem(actual);
        }
        return target == typeck.TY_ERROR and actual != typeck.TY_ERROR;
    }

    fn inferVecReceiver(self: *FnLowerer, node: NodeIndex, recv: Val, elem: TypeId) !Val {
        if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
        const ty = try self.tctx.internVec(self.gpa, elem);
        var pending = recv.pending_stride;
        const name = try self.localPathSym(node);
        if (name != .empty) {
            const i = self.localIndex(name) orelse return error.UnknownVariable;
            const local = &self.locals.items[i];
            if (local.ty != recv.ty or self.tctx.types.items(.tag)[local.ty] != .vec_ty) return error.UnsupportedConstruct;
            local.ty = ty;
            pending = local.pending_stride;
            local.pending_stride = null;
        }
        if (pending) |fixup| {
            const stride = switch (fixup) {
                .reserve => |id| id,
                // Aggregate elements need deep cloning, not a byte copy.
                .clone => |id| if (self.tctx.isAggregate(elem)) return error.UnsupportedConstruct else id,
            };
            self.b.insts.set(stride, ssa.Inst.makeConst(.u64, @max(1, self.tctx.layoutOf(elem).size)));
        }
        return .{ .kind = .agg_ptr, .val = recv.val, .ty = ty };
    }

    fn reserveVec(self: *FnLowerer, vec: Val, elem: TypeId, count: ValueId) !ValueId {
        const stride = try self.b.constU64(@max(1, self.tctx.layoutOf(elem).size));
        _ = try self.b.call(try self.helper(.vec_reserve_elem), .void, &.{ vec.val, stride, count });
        return stride;
    }

    fn pushVec(self: *FnLowerer, vec: Val, value_in: Val) !void {
        const elem = self.bufferElem(vec.ty);
        if (elem == typeck.TY_U8) {
            _ = try self.b.call(try ensureVecPushFn(self.gpa, self.out), .void, &.{ vec.val, value_in.val });
            return;
        }
        // Snapshot aggregate values before reserveVec so `v.push(v[0])` cannot alias a grown/unmapped buffer.
        const value: Val = if (value_in.kind == .agg_ptr) blk: {
            const layout = self.tctx.layoutOf(elem);
            const tmp = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitCopyBytes(tmp, value_in.val, layout.size);
            break :blk .{ .kind = .agg_ptr, .ty = value_in.ty, .val = tmp };
        } else value_in;
        const one = try self.b.constU64(1);
        _ = try self.reserveVec(vec, elem, one);
        const len = try self.b.load64(vec.val, 8);
        const dest = try self.b.gep(try self.b.load64(vec.val, 0), len, @max(1, self.tctx.layoutOf(elem).size));
        try self.emitStoreTyped(dest, 0, elem, value);
        try self.b.store64(vec.val, try self.b.add(len, one), 8);
    }

    fn pushChar(self: *FnLowerer, vec: Val, cp: ValueId) !void {
        try self.extendVec(vec, try self.charBytes(cp));
    }

    fn charBytes(self: *FnLowerer, cp: ValueId) !Val {
        const buf = try self.emitEntryAlloca(4, 1);
        var width = try self.b.constU64(1);
        var first = cp;
        inline for (.{ 0x80, 0x800, 0x10000 }, .{ 0xc0, 0xe0, 0xf0 }, 1..) |limit, prefix, n| {
            const longer = try self.b.cmp(.cmp_ule, try self.b.constU64(limit), cp);
            width = try self.b.select(.u64, longer, try self.b.constU64(n + 1), width);
            const lead = try self.b.bitOr(try self.b.constU64(prefix), try self.b.lsr(cp, try self.b.constU64(n * 6)));
            first = try self.b.select(.u64, longer, lead, first);
        }
        try self.b.store8(buf, first, 0);
        inline for (1..4) |i| {
            const pos = try self.b.constU64(i + 1);
            const remaining = try self.b.select(.u64, try self.b.cmp(.cmp_ult, width, pos), try self.b.constU64(0), try self.b.sub(width, pos));
            const shift = try self.b.mul(remaining, try self.b.constU64(6));
            const bits = try self.b.bitAnd(try self.b.lsr(cp, shift), try self.b.constU64(63));
            try self.b.store8(buf, try self.b.bitOr(bits, try self.b.constU64(128)), i);
        }
        return .{ .kind = .slice, .val = buf, .len = width, .ty = typeck.TY_SLICE_U8 };
    }

    fn emitDeepClone(self: *FnLowerer, value: Val, ty: TypeId) anyerror!Val {
        if (!self.tctx.isAggregate(ty)) return value;
        // Recursive types through Vec cannot be expanded indefinitely at compile time.
        if (self.clone_depth == 64) return error.UnsupportedConstruct;
        self.clone_depth += 1;
        defer self.clone_depth -= 1;

        const tag = self.tctx.types.items(.tag)[ty];
        if (tag == .vec_ty and self.tctx.types.items(.b)[ty] == 1) {
            const elem = self.bufferElem(ty);
            return self.vecIntoIter(try self.copyBuffer(try self.tctx.internVec(self.gpa, elem), value), elem);
        }
        if (tag == .vec_ty or tag == .string_ty) return self.copyBuffer(ty, value);
        const layout = self.tctx.layoutOf(ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitCopyBytes(slot, value.val, layout.size);
        const data = self.tctx.types.items(.a)[ty];
        if (tag == .option_ty and self.tctx.isAggregate(data)) {
            const some = try self.b.createBlock();
            const done = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_ne, try self.b.load64(slot, 0), try self.b.constU64(0)), some, done);
            self.b.switchToBlock(some);
            try self.b.sealBlock(some);
            const payload = try self.emitLoadTyped(value.val, 8, data);
            try self.emitStoreTyped(slot, 8, data, try self.emitDeepClone(payload, data));
            try self.b.jump(done);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
        } else if (tag == .struct_ty or tag == .tuple) {
            const count = if (tag == .tuple) self.tctx.types.items(.b)[ty] else self.tctx.structs.items(.field_len)[data];
            for (0..count) |i| {
                const field = self.tupleField(ty, @intCast(i)) orelse self.tctx.lookupStructFieldByIndex(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
                if (!self.tctx.isAggregate(field.ty)) continue;
                const child = try self.emitLoadTyped(value.val, field.offset, field.ty);
                try self.emitStoreTyped(slot, field.offset, field.ty, try self.emitDeepClone(child, field.ty));
            }
        }
        return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
    }

    fn transformBytes(self: *FnLowerer, comptime op: Helper, source: Val) !Val {
        const sl = try self.coerceToByteSlice(source);
        const ty = switch (op) {
            .lowercase, .bstr_escape => try self.tctx.internString(self.gpa),
            .bstr_unescape => try self.tctx.internVec(self.gpa, typeck.TY_U8),
            else => @compileError("expected a byte transform"),
        };
        const out = try self.emitEntryAlloca(24, 8);
        _ = try self.b.call(try self.helper(op), .void, &.{ out, sl.val, sl.len });
        return .{ .kind = .agg_ptr, .ty = ty, .val = out };
    }

    fn copyBuffer(self: *FnLowerer, ty: TypeId, source: Val) !Val {
        var vec = try self.newBuffer(ty);
        if (self.bufferElem(ty) == typeck.TY_ERROR) {
            // A loop may clone an initially empty vector before the first
            // push reveals its element type. Copy the current contents (which
            // can be nonempty on backedges) using the same deferred stride
            // as with_capacity, then restore length and capacity in elements.
            const stride = try self.b.constU64(1);
            vec.pending_stride = .{ .clone = stride };
            const data = try self.b.load64(source.val, 0);
            const len = try self.b.load64(source.val, 8);
            const bytes = try self.b.mul(len, stride);
            _ = try self.b.call(try ensureVecExtendFn(self.gpa, self.out), .void, &.{ vec.val, data, bytes });
            const capacity = try self.b.load64(vec.val, 16);
            try self.b.store64(vec.val, len, 8);
            try self.b.store64(vec.val, try self.b.udiv(capacity, stride), 16);
            return vec;
        }
        try self.extendVec(vec, source);
        return vec;
    }

    fn joinStrings(self: *FnLowerer, recv: Val, elem: TypeId, separator: Val) !Val {
        const items = try self.coerceToByteSlice(recv);
        const sep = try self.coerceToByteSlice(separator);
        const result = try self.newBuffer(try self.tctx.internString(self.gpa));
        const b = &self.b;
        const check = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        const index = self.allocVarId();
        const zero = try b.constU64(0);
        try b.writeVar(index, b.current_block, zero);
        try b.jump(check);
        b.switchToBlock(check);
        const i = try b.readVar(index, check);
        try b.branch(try b.cmp(.cmp_ult, i, items.len), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        var prefix = sep;
        prefix.len = try b.select(.u64, try b.cmp(.cmp_ne, i, zero), sep.len, zero);
        try self.extendVec(result, prefix);
        // Both String and &str begin with the data pointer and byte length.
        const ptr = try b.gep(items.val, i, self.tctx.layoutOf(elem).size);
        try self.extendVec(result, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.load64(ptr, 0), .len = try b.load64(ptr, 8) });
        try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
        try b.jump(check);
        try b.sealBlock(check);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return result;
    }

    fn extendVec(self: *FnLowerer, vec: Val, source: Val) !void {
        const sl = try self.coerceToByteSlice(source);
        const elem = self.bufferElem(vec.ty);
        if (elem == typeck.TY_U8) {
            _ = try self.b.call(try ensureVecExtendFn(self.gpa, self.out), .void, &.{ vec.val, sl.val, sl.len });
            return;
        }
        _ = try self.reserveVec(vec, elem, sl.len);
        const stride = @max(1, self.tctx.layoutOf(elem).size);
        const len = try self.b.load64(vec.val, 8);
        const dest = try self.b.gep(try self.b.load64(vec.val, 0), len, stride);
        const check = try self.b.createBlock();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        const index = self.allocVarId();
        try self.b.writeVar(index, self.b.current_block, try self.b.constU64(0));
        try self.b.jump(check);
        self.b.switchToBlock(check);
        const i = try self.b.readVar(index, check);
        try self.b.branch(try self.b.cmp(.cmp_ult, i, sl.len), body, done);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        const src_elem = try self.b.gep(sl.val, i, stride);
        const copied = try self.emitDeepClone(.{ .kind = .agg_ptr, .ty = elem, .val = src_elem }, elem);
        try self.emitCopyBytes(try self.b.gep(dest, i, stride), copied.val, stride);
        try self.b.writeVar(index, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
        try self.b.jump(check);
        try self.b.sealBlock(check);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        try self.b.store64(vec.val, try self.b.add(len, sl.len), 8);
    }

    // Borrow valid input. On the first error, start an owned buffer and
    // consume one maximal invalid subsequence per replacement character.
    fn lossyUtf8(self: *FnLowerer, bytes: Val) !Val {
        const b = &self.b;
        const validate = try self.helper(.utf8_error);
        const zero = try b.constU64(0);
        const success = try b.constU64(std.math.maxInt(u64));
        const slot = try self.emitEntryAlloca(32, 8);
        try b.store64(slot, zero, 0);
        try b.store64(slot, bytes.val, 8);
        try b.store64(slot, bytes.len, 16);
        try b.store64(slot, zero, 24);
        const init = try b.createBlock();
        const replace = try b.createBlock();
        const tail = try b.createBlock();
        const done = try b.createBlock();
        const first = try b.call(validate, .u64, &.{ bytes.val, bytes.len });
        try b.branch(try b.cmp(.cmp_eq, first, success), done, init);
        b.switchToBlock(init);
        try b.sealBlock(init);
        const dest = try self.newBuffer(try self.tctx.internString(self.gpa));
        const replacement = try self.literalBytes("\u{fffd}", typeck.TY_SLICE_U8);
        const offset = self.allocVarId();
        const detail = self.allocVarId();
        try b.writeVar(offset, init, zero);
        try b.writeVar(detail, init, first);
        try b.jump(replace);
        b.switchToBlock(replace);
        const pos = try b.readVar(offset, replace);
        const failure = try b.readVar(detail, replace);
        const prefix = try b.lsr(failure, try b.constU64(2));
        const skip = try b.bitAnd(failure, try b.constU64(3));
        try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.gep(bytes.val, pos, 1), .len = prefix });
        try self.extendVec(dest, replacement);
        // A truncated final character consumes the entire remaining suffix.
        const next = try b.select(.u64, try b.cmp(.cmp_eq, skip, zero), bytes.len, try b.add(pos, try b.add(prefix, skip)));
        const rest = Val{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.gep(bytes.val, next, 1), .len = try b.sub(bytes.len, next) };
        const result = try b.call(validate, .u64, &.{ rest.val, rest.len });
        try b.writeVar(offset, replace, next);
        try b.writeVar(detail, replace, result);
        try b.branch(try b.cmp(.cmp_eq, result, success), tail, replace);
        try b.sealBlock(replace);
        b.switchToBlock(tail);
        try b.sealBlock(tail);
        try self.extendVec(dest, rest);
        try b.store64(slot, try b.constU64(1), 0);
        try self.emitCopyBytes(try b.gep(slot, try b.constU64(8), 1), dest.val, 24);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internCow(self.gpa, typeck.TY_STR), .val = slot };
    }

    fn cowOwnedType(self: *FnLowerer, ty: TypeId) !TypeId {
        const elem = self.tctx.types.items(.a)[ty];
        if (elem == typeck.TY_STR) return self.tctx.internString(self.gpa);
        return self.tctx.internVec(self.gpa, elem);
    }

    fn cowOwned(self: *FnLowerer, recv: Val, ty: TypeId, mutable: bool) !Val {
        const owned_ty = try self.cowOwnedType(ty);
        const payload = try self.b.gep(recv.val, try self.b.constU64(8), 1);
        const copy = try self.b.createBlock();
        const ready = try self.b.createBlock();
        try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.load64(recv.val, 0), try self.b.constU64(0)), copy, ready);
        self.b.switchToBlock(copy);
        try self.b.sealBlock(copy);
        const owned = try self.copyBuffer(owned_ty, recv);
        try self.emitCopyBytes(payload, owned.val, 24);
        try self.b.store64(recv.val, try self.b.constU64(1), 0);
        try self.b.jump(ready);
        self.b.switchToBlock(ready);
        try self.b.sealBlock(ready);
        if (mutable) return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, owned_ty, true), .val = payload };
        return .{ .kind = .agg_ptr, .ty = owned_ty, .val = payload };
    }

    fn referenceValue(self: *FnLowerer, v: Val, is_mut: bool) !Val {
        const ptr = if (v.kind == .agg_ptr) v.val else blk: {
            const layout = self.tctx.layoutOf(v.ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitStoreTyped(slot, 0, v.ty, v);
            break :blk slot;
        };
        return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, v.ty, is_mut), .val = ptr };
    }

    fn borrowBuffer(self: *FnLowerer, ty: TypeId, ptr: ValueId, hint_ty: TypeId, is_mut: bool) !?Val {
        if (self.tctx.sliceElemType(hint_ty) == null or ty >= self.tctx.types.len) return null;
        const tag = self.tctx.types.items(.tag)[ty];
        if (tag != .array and tag != .vec_ty) return null;
        var view = try self.coerceToByteSlice(.{ .kind = .agg_ptr, .ty = ty, .val = ptr });
        if (is_mut) view.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, self.bufferElem(ty)), true);
        return view;
    }

    fn coerceToByteSlice(self: *FnLowerer, v: Val) !Val {
        if (v.kind == .slice) return v;
        const dty = self.tctx.derefAll(v.ty);
        if (dty < self.tctx.types.len) {
            const tag = self.tctx.types.items(.tag)[dty];
            if (tag == .cow_ty) {
                const elem = self.tctx.types.items(.a)[dty];
                const ty = if (elem == typeck.TY_STR)
                    try self.tctx.internRef(self.gpa, typeck.TY_STR, false)
                else
                    try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
                return .{
                    .kind = .slice,
                    .ty = ty,
                    .val = try self.b.load64(v.val, 8),
                    .len = try self.b.load64(v.val, 16),
                };
            }
            if (tag == .vec_ty or tag == .array or tag == .string_ty) {
                const elem = self.bufferElem(dty);
                const ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
                return .{
                    .kind = .slice,
                    .ty = ty,
                    .val = if (tag == .array) v.val else try self.b.load64(v.val, 0),
                    .len = if (tag == .array) try self.b.constU64(self.tctx.types.items(.b)[dty]) else try self.b.load64(v.val, 8),
                };
            }
        }
        return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try self.toScalar(v), .len = try self.b.constU64(0) };
    }

    const LvalueAddr = struct {
        ptr: ValueId,
        ty: TypeId,
    };

    fn tryLowerLvalueAddr(self: *FnLowerer, node: NodeIndex) anyerror!?LvalueAddr {
        const a = self.ast();
        const tag = a.nodes.items(.tag)[node];
        const main_tok = a.nodes.items(.main_tok)[node];
        const lhs = a.nodes.items(.lhs)[node];
        const rhs = a.nodes.items(.rhs)[node];

        switch (tag) {
            .expr_paren => return self.tryLowerLvalueAddr(lhs),
            .expr_path => {
                const segs = self.collectPathSegments(lhs, rhs);
                if (segs.len != 1) return null;
                const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
                const loc = self.lookupLocal(sym) orelse return null;
                if (loc.kind == .agg_slot or loc.kind == .slice_slot) {
                    return .{ .ptr = loc.slot_a, .ty = loc.ty };
                }
                if (loc.kind == .scalar_slot) {
                    if (isPtrType(self.tctx, loc.ty) and self.tctx.types.items(.tag)[loc.ty] != .box_ty) {
                        return .{
                            .ptr = try self.b.load64(loc.slot_a, 0),
                            .ty = self.tctx.derefType(loc.ty),
                        };
                    }
                    return .{ .ptr = loc.slot_a, .ty = loc.ty };
                }
                if (loc.kind == .scalar_var and isPtrType(self.tctx, loc.ty)) {
                    return .{
                        .ptr = try self.b.readVar(loc.slot_a, self.b.current_block),
                        .ty = self.tctx.derefType(loc.ty),
                    };
                }
                return null;
            },
            .expr_unary => {
                if (self.lexed().tokens.items(.tag)[main_tok] == .star) {
                    const pv = try self.lowerExpr(lhs);
                    return .{ .ptr = try self.toScalar(pv), .ty = self.tctx.derefType(pv.ty) };
                }
                return null;
            },
            .expr_field => {
                const base_lv = (try self.tryLowerLvalueAddr(lhs)) orelse blk: {
                    const bv = try self.lowerExpr(lhs);
                    break :blk LvalueAddr{ .ptr = try self.toScalar(bv), .ty = self.tctx.derefType(bv.ty) };
                };
                return self.applyFieldOffset(base_lv, main_tok);
            },
            .expr_index => {
                if (a.nodes.items(.tag)[rhs] == .expr_range) return null;
                const indexed = try self.lowerExpr(lhs);
                return try self.lowerIndexAddrWithVal(indexed, try self.lowerExpr(rhs));
            },
            else => return null,
        }
    }

    fn lowerIndexAddrWithVal(self: *FnLowerer, indexed: Val, idx: Val) anyerror!LvalueAddr {
        const ty = self.tctx.derefAll(indexed.ty);
        if (self.tctx.types.items(.tag)[ty] == .map_ty) {
            const ptr = try self.collectionAccess(indexed, idx, .index, null, parser.null_node);
            return .{ .ptr = ptr.val, .ty = self.tctx.types.items(.b)[ty] };
        }
        const base = try self.coerceToByteSlice(indexed);
        const idx_v = try self.toScalar(idx);
        try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_v, base.len));
        const elem = self.tctx.sliceElemType(base.ty) orelse return error.UnsupportedConstruct;
        const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
        return .{ .ptr = try self.b.gep(base.val, idx_v, stride), .ty = elem };
    }

    fn tupleField(self: *FnLowerer, ty: TypeId, idx: u32) ?typeck.FieldLoc {
        if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .tuple or idx >= self.tctx.types.items(.b)[ty]) return null;
        const start = self.tctx.types.items(.a)[ty];
        var offset: u32 = 0;
        for (self.tctx.extra_types.items[start .. start + idx + 1], 0..) |elem, i| {
            const layout = self.tctx.layoutOf(elem);
            offset = std.mem.alignForward(u32, offset, @max(layout.@"align", 1));
            if (i == idx) return .{ .index = idx, .offset = offset, .ty = elem };
            offset += layout.size;
        }
        return null;
    }

    fn applyFieldOffset(self: *FnLowerer, base_in: LvalueAddr, field_tok: u32) !?LvalueAddr {
        const ftag = self.lexed().tokens.items(.tag)[field_tok];
        const ftxt = self.tokSlice(field_tok);
        var cur = base_in;
        while (isPtrType(self.tctx, cur.ty)) {
            cur.ptr = try self.b.load64(cur.ptr, 0);
            cur.ty = self.tctx.derefType(cur.ty);
        }
        if (cur.ty < self.tctx.types.len and self.tctx.types.items(.tag)[cur.ty] == .range_ty) {
            if (std.mem.eql(u8, ftxt, "end")) {
                cur.ptr = try self.b.gep(cur.ptr, try self.b.constU64(8), 1);
            } else if (!std.mem.eql(u8, ftxt, "start")) return null;
            cur.ty = typeck.TY_USIZE;
            return cur;
        }
        if (ftag == .int_lit or ftag == .float_lit) {
            var it = std.mem.splitScalar(u8, ftxt, '.');
            while (it.next()) |part| {
                const idx: u32 = @intCast(typeck.parseRustInt(part) orelse return null);
                const floc = self.tupleField(cur.ty, idx) orelse self.tctx.lookupStructFieldByIndex(cur.ty, idx) orelse return null;
                if (floc.offset != 0) {
                    const off_v = try self.b.constU64(floc.offset);
                    cur.ptr = try self.b.gep(cur.ptr, off_v, 1);
                }
                cur.ty = floc.ty;
            }
            return cur;
        }
        const fsym = try self.ws.interner.intern(self.gpa, ftxt);
        const floc = self.tctx.lookupStructField(cur.ty, fsym) orelse return null;
        if (floc.offset != 0) {
            const off_v = try self.b.constU64(floc.offset);
            cur.ptr = try self.b.gep(cur.ptr, off_v, 1);
        }
        cur.ty = floc.ty;
        return cur;
    }

    fn lowerAssign(self: *FnLowerer, op_tok: u32, lhs_node: NodeIndex, rhs_node: NodeIndex) anyerror!Val {
        const op_tag = self.lexed().tokens.items(.tag)[op_tok];
        return self.assignPlace(op_tag, lhs_node, .{ .expr = rhs_node });
    }

    const AssignSource = union(enum) {
        expr: NodeIndex,
        value: Val,

        fn resolve(source: AssignSource, fl: *FnLowerer, hint: TypeId) anyerror!Val {
            return switch (source) {
                .expr => |node| fl.lowerExprWithHint(node, hint),
                .value => |v| v,
            };
        }
    };

    fn assignPlace(self: *FnLowerer, op_tag: lexer.TokenTag, lhs_node: NodeIndex, source: AssignSource) anyerror!Val {
        const a = self.ast();
        const ltag = a.nodes.items(.tag)[lhs_node];
        if (ltag == .expr_paren) return self.assignPlace(op_tag, a.nodes.items(.lhs)[lhs_node], source);
        if (ltag == .expr_tuple) {
            if (op_tag != .eq) return error.UnsupportedConstruct;
            const targets = a.extra_data.items[a.nodes.items(.lhs)[lhs_node]..a.nodes.items(.rhs)[lhs_node]];
            const tuple = try source.resolve(self, typeck.TY_ERROR);
            if (self.isTerminated() or (targets.len == 0 and tuple.ty == typeck.TY_VOID))
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            if (tuple.kind != .agg_ptr or self.tctx.types.items(.tag)[tuple.ty] != .tuple or
                self.tctx.types.items(.b)[tuple.ty] != targets.len) return error.UnsupportedConstruct;

            // Tuple literals already own a fresh slot. Snapshot borrowed storage
            // once at the root so earlier writes cannot change later fields.
            var slot = tuple.val;
            if (source == .expr and a.nodes.items(.tag)[source.expr] != .expr_tuple) {
                const layout = self.tctx.layoutOf(tuple.ty);
                slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.emitCopyBytes(slot, tuple.val, layout.size);
            }
            for (targets, 0..) |target, i| {
                const field = self.tupleField(tuple.ty, @intCast(i)) orelse return error.UnsupportedConstruct;
                const value = try self.emitLoadTyped(slot, field.offset, field.ty);
                _ = try self.assignPlace(.eq, target, .{ .value = value });
            }
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }

        // Case 1: Local variable assignment (`x = ...`, `x += ...`).
        if (ltag == .expr_path) {
            const segs = self.collectPathSegments(a.nodes.items(.lhs)[lhs_node], a.nodes.items(.rhs)[lhs_node]);
            if (segs.len == 1) {
                const name = self.tokSlice(segs.toks[0]);
                if (op_tag == .eq and std.mem.eql(u8, name, "_")) {
                    _ = try source.resolve(self, typeck.TY_ERROR);
                    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                }
                const sym = try self.ws.interner.intern(self.gpa, name);
                if (self.lookupLocal(sym)) |loc| {
                    const rhs = try source.resolve(self, loc.ty);
                    if (op_tag == .eq and loc.kind == .agg_slot and
                        self.tctx.types.items(.tag)[loc.ty] == .vec_ty and self.refinesVecElem(loc.ty, rhs.ty))
                        _ = try self.inferVecReceiver(lhs_node, try self.readLocal(loc), self.bufferElem(rhs.ty));
                    const rv = if (op_tag != .eq and self.tctx.isInt128(loc.ty))
                        try self.wideBinary(op_tag, try self.readLocal(loc), rhs)
                    else
                        try self.coercePair(rhs, loc.ty);
                    switch (loc.kind) {
                        .scalar_var => {
                            const new_val = if (op_tag == .eq)
                                try self.toScalar(rv)
                            else blk: {
                                const old_v = try self.b.readVar(loc.slot_a, self.b.current_block);
                                break :blk try self.applyCompoundOp(op_tag, loc.ty, old_v, try self.toScalar(rv));
                            };
                            try self.b.writeVar(loc.slot_a, self.b.current_block, new_val);
                            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                        },
                        .scalar_slot => {
                            const new_val = if (op_tag == .eq)
                                try self.toScalar(rv)
                            else blk: {
                                const old_v = try self.b.load64(loc.slot_a, 0);
                                break :blk try self.applyCompoundOp(op_tag, loc.ty, old_v, try self.toScalar(rv));
                            };
                            try self.b.store64(loc.slot_a, new_val, 0);
                            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                        },
                        .slice_var, .dyn_var, .int128_var => {
                            try self.b.writeVar(loc.slot_a, self.b.current_block, rv.val);
                            try self.b.writeVar(loc.slot_b, self.b.current_block, rv.len);
                            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                        },
                        .slice_slot, .dyn_slot, .int128_slot => {
                            try self.b.store64(loc.slot_a, rv.val, 0);
                            try self.b.store64(loc.slot_a, rv.len, 8);
                            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                        },
                        .agg_slot => {
                            try self.emitStoreTyped(loc.slot_a, 0, loc.ty, rv);
                            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                        },
                    }
                }
            }
        }

        // Case 2: Memory lvalue (`self.start = ...`, `(self.0).0[i] |= ...`, `arr[i] = ...`, `*p = ...`).
        if (try self.tryLowerLvalueAddr(lhs_node)) |lv| {
            if (op_tag == .plus_eq and source == .expr and self.tctx.types.items(.tag)[lv.ty] == .struct_ty) {
                const owner = self.tctx.structNameSym(lv.ty) orelse return error.UnsupportedConstruct;
                const method = try self.ws.interner.intern(self.gpa, "add_assign");
                const item = self.res.lookupMethodOrTraitDefault(owner, method) orelse return error.UnsupportedConstruct;
                const target = Val{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr };
                return self.emitGenericItemCall(item, lv.ty, target, &.{source.expr}, null, typeck.TY_VOID);
            }
            const rv = try source.resolve(self, lv.ty);
            if (op_tag == .eq) {
                try self.emitStoreTyped(lv.ptr, 0, lv.ty, rv);
            } else {
                const old_val = try self.emitLoadTyped(lv.ptr, 0, lv.ty);
                if (self.tctx.isInt128(lv.ty)) {
                    try self.emitStoreTyped(lv.ptr, 0, lv.ty, try self.wideBinary(op_tag, old_val, rv));
                    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                }
                const updated = try self.applyCompoundOp(op_tag, lv.ty, try self.toScalar(old_val), try self.toScalar(rv));
                try self.emitStoreTyped(lv.ptr, 0, lv.ty, .{ .kind = .scalar, .ty = lv.ty, .val = updated });
            }
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }

        return error.UnsupportedConstruct;
    }

    fn applyCompoundOp(self: *FnLowerer, op_tag: lexer.TokenTag, ty: TypeId, old_v: ValueId, rhs_v: ValueId) !ValueId {
        if (self.tctx.isFloat(ty)) {
            return switch (op_tag) {
                .plus_eq => self.b.fadd(old_v, rhs_v),
                .minus_eq => self.b.fsub(old_v, rhs_v),
                .star_eq => self.b.fmul(old_v, rhs_v),
                .slash_eq => self.b.fdiv(old_v, rhs_v),
                else => rhs_v,
            };
        }
        const signed = self.tctx.isSigned(ty);
        return switch (op_tag) {
            .plus_eq => self.b.add(old_v, rhs_v),
            .minus_eq => self.b.sub(old_v, rhs_v),
            .star_eq => self.b.mul(old_v, rhs_v),
            .slash_eq => if (signed) self.b.sdiv(old_v, rhs_v) else self.b.udiv(old_v, rhs_v),
            .percent_eq => if (signed) blk: {
                const q = try self.b.sdiv(old_v, rhs_v);
                const prod = try self.b.mul(q, rhs_v);
                break :blk try self.b.sub(old_v, prod);
            } else try self.b.urem(old_v, rhs_v),
            .amp_eq => self.b.bitAnd(old_v, rhs_v),
            .pipe_eq => self.b.bitOr(old_v, rhs_v),
            .caret_eq => self.b.bitXor(old_v, rhs_v),
            .shl_eq => self.b.shl(old_v, rhs_v),
            .shr_eq => if (signed) self.b.asr(old_v, rhs_v) else self.b.lsr(old_v, rhs_v),
            else => rhs_v,
        };
    }

    fn lowerCast(self: *FnLowerer, expr_node: NodeIndex, ty_node: NodeIndex) anyerror!Val {
        const target_ty = try withSyntax(self.ws, self.file_id, self.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, self.file_id, ty_node, &self.subst });
        const v = try self.lowerExprWithHint(expr_node, target_ty);
        if (self.tctx.isFatDyn(target_ty)) return self.coerceToDynTrait(v, target_ty);
        // Unsizing an array reference retains the element count in the second word.
        if (self.tctx.isFatSlice(target_ty)) {
            var view = try self.coercePair(v, target_ty);
            if (view.kind != .slice) return error.UnsupportedConstruct;
            view.ty = target_ty;
            return view;
        }
        return self.convertPrimitive(v, target_ty);
    }

    fn convertPrimitive(self: *FnLowerer, source: Val, target_ty: TypeId) !Val {
        var v = source;
        if (self.tctx.isInt(target_ty) and v.ty < self.tctx.types.len) {
            const tags = self.tctx.types.items(.tag);
            const by_ref = tags[v.ty] == .ref_imm or tags[v.ty] == .ref_mut;
            const ty = if (by_ref) self.tctx.derefType(v.ty) else v.ty;
            if (ty < tags.len and tags[ty] == .enum_ty) {
                // Unit enums can be narrower than the tag stored in a payload enum.
                if (by_ref or v.kind == .agg_ptr) v = try self.emitLoadTyped(v.val, 0, ty);
                if (v.kind == .agg_ptr)
                    v = .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.load64(v.val, 0) };
            }
        }
        const raw = try self.toScalar(v);
        const sv = try self.signExtendFromType(raw, v.ty);
        if (self.tctx.isFloat(target_ty)) {
            const fv = if (self.tctx.isFloat(v.ty)) sv else if (self.tctx.isSigned(v.ty)) try self.b.i64ToF64(sv) else try self.b.u64ToF64(sv);
            const rounded = if (target_ty == typeck.TY_F32) try self.expandF32(try self.packF32(fv)) else fv;
            return .{ .kind = .scalar, .ty = target_ty, .val = rounded };
        }
        if (self.tctx.isFloat(v.ty)) {
            const iv = if (self.tctx.isSigned(target_ty)) try self.b.f64ToI64(sv) else try self.b.f64ToU64(sv);
            return .{ .kind = .scalar, .ty = target_ty, .val = iv };
        }
        if (self.tctx.isInt128(target_ty)) {
            var normalized = v;
            normalized.val = sv;
            return self.widen(normalized, target_ty);
        }
        const result = if (target_ty == typeck.TY_BOOL)
            try self.b.cmp(.cmp_ne, sv, try self.b.constU64(0))
        else if (self.tctx.isSigned(target_ty))
            try self.signExtendFromType(sv, target_ty)
        else
            try self.maskToWidth(sv, target_ty);
        return .{ .kind = .scalar, .ty = target_ty, .val = result };
    }

    fn tryFromInteger(self: *FnLowerer, v: Val, target_ty: TypeId) !Val {
        // A conversion fits iff extending both values to 128 bits preserves
        // every bit and a signed/unsigned change preserves the sign.
        const source_bits = try self.convertPrimitive(v, typeck.TY_U128);
        const converted = try self.convertPrimitive(v, target_ty);
        const dst = try self.widen(converted, typeck.TY_U128);
        const lo_diff = try self.b.bitXor(source_bits.val, dst.val);
        const hi_diff = try self.b.bitXor(source_bits.len, dst.len);
        var diff = try self.b.bitOr(lo_diff, hi_diff);
        if (self.tctx.isSigned(v.ty) != self.tctx.isSigned(target_ty)) {
            diff = try self.b.bitOr(diff, try self.b.lsr(source_bits.len, try self.b.constU64(63)));
        }
        const failed = try self.b.cmp(.cmp_ne, diff, try self.b.constU64(0));
        const result_ty = try self.tctx.internResult(self.gpa, target_ty, typeck.TY_I64);
        const layout = self.tctx.layoutOf(result_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.b.store64(slot, failed, 0);
        try self.b.store64(slot, try self.b.select(.u64, failed, try self.b.constU64(1), dst.val), 8);
        if (self.tctx.isInt128(target_ty)) try self.b.store64(slot, dst.len, 16);
        return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
    }

    fn lowerFieldExpr(self: *FnLowerer, field_tok: u32, recv_node: NodeIndex) anyerror!Val {
        const base_lv: LvalueAddr = (try self.tryLowerLvalueAddr(recv_node)) orelse blk: {
            const rv = try self.lowerExpr(recv_node);
            break :blk LvalueAddr{ .ptr = try self.toScalar(rv), .ty = self.tctx.derefType(rv.ty) };
        };
        // Only reads may follow Deref here. Writes require a DerefMut projection.
        var base = base_lv;
        var seen: [64]TypeId = undefined;
        var depth: usize = 0;
        while (true) {
            if (try self.applyFieldOffset(base, field_tok)) |target|
                return self.emitLoadTyped(target.ptr, 0, target.ty);
            while (isPtrType(self.tctx, base.ty)) {
                base.ptr = try self.b.load64(base.ptr, 0);
                base.ty = self.tctx.derefType(base.ty);
            }
            if (depth == seen.len or std.mem.indexOfScalar(TypeId, seen[0..depth], base.ty) != null)
                return error.UnsupportedConstruct;
            seen[depth] = base.ty;
            depth += 1;
            const owner = self.tctx.structNameSym(base.ty) orelse return error.UnsupportedConstruct;
            const method = self.res.lookupMethodOrTraitDefault(owner, try self.ws.interner.intern(self.gpa, "deref")) orelse return error.UnsupportedConstruct;
            if (self.res.items.items(.trait_name)[method] != try self.ws.interner.intern(self.gpa, "Deref"))
                return error.UnsupportedConstruct;
            const recv = Val{ .kind = .agg_ptr, .ty = base.ty, .val = base.ptr };
            const projected = try self.emitGenericItemCall(method, base.ty, recv, &.{}, null, typeck.TY_ERROR);
            if (self.tctx.types.items(.tag)[projected.ty] != .ref_imm) return error.UnsupportedConstruct;
            base = .{ .ptr = try self.toScalar(projected), .ty = self.tctx.derefType(projected.ty) };
        }
    }

    fn lowerIndexExpr(self: *FnLowerer, base_node: NodeIndex, idx_node: NodeIndex) anyerror!Val {
        if (self.ast().nodes.items(.tag)[idx_node] == .expr_range) return self.lowerSliceRange(base_node, idx_node);
        const indexed = try self.lowerExpr(base_node);
        const idx = try self.lowerExpr(idx_node);
        if (idx.kind == .agg_ptr and self.tctx.types.items(.tag)[self.tctx.derefAll(indexed.ty)] != .map_ty) {
            if (self.tctx.types.items(.tag)[idx.ty] == .range_ty) {
                return self.lowerSliceWithBounds(indexed, try self.b.load64(idx.val, 0), try self.b.load64(idx.val, 8));
            }
            const start = self.tctx.lookupStructField(idx.ty, try self.ws.interner.intern(self.gpa, "start")) orelse return error.UnsupportedConstruct;
            const end = self.tctx.lookupStructField(idx.ty, try self.ws.interner.intern(self.gpa, "end")) orelse return error.UnsupportedConstruct;
            return self.lowerSliceWithBounds(indexed, try self.b.load64(idx.val, start.offset), try self.b.load64(idx.val, end.offset));
        }
        const addr = try self.lowerIndexAddrWithVal(indexed, idx);
        return self.emitLoadTyped(addr.ptr, 0, addr.ty);
    }

    fn lowerStructLit(self: *FnLowerer, path_tok: u32, span_s: u32, span_e: u32) anyerror!Val {
        const tok_tags = self.lexed().tokens.items(.tag);
        var seg_toks: [8]u32 = undefined;
        var seg_len: usize = 0;
        var t = path_tok;
        while (t < tok_tags.len and tok_tags[t] != .l_brace and tok_tags[t] != .eof) : (t += 1) {
            if (tok_tags[t].isIdentLike() or tok_tags[t] == .kw_Self) {
                if (seg_len < 8) {
                    seg_toks[seg_len] = t;
                    seg_len += 1;
                }
            }
        }
        if (seg_len == 0) return error.UnsupportedConstruct;
        const name_str = self.tokSlice(seg_toks[seg_len - 1]);
        const a = self.ast();
        const field_nodes = a.extra_data.items[span_s..span_e];

        // Check struct-like enum variant construction: `EnumName::Variant { field: val, ... }`!
        {
            const owner_str = if (seg_len >= 2) self.tokSlice(seg_toks[seg_len - 2]) else "";
            const enum_ty_opt: ?TypeId = if (seg_len == 1) blk: {
                const sym = try self.ws.interner.intern(self.gpa, name_str);
                if (self.res.lookupType(sym) != null) break :blk null;
                const found = self.lookupScopedEnumVariant(sym) orelse break :blk null;
                break :blk found.enum_ty;
            } else if (std.mem.eql(u8, owner_str, "Self") and self.self_ty < self.tctx.types.len and self.tctx.types.items(.tag)[self.self_ty] == .enum_ty)
                self.self_ty
            else blk: {
                const osym = try self.ws.interner.intern(self.gpa, owner_str);
                const item_id = self.res.lookupType(osym) orelse break :blk null;
                const ety = self.tctx.item_to_type.get(item_id) orelse break :blk null;
                break :blk if (ety < self.tctx.types.len and self.tctx.types.items(.tag)[ety] == .enum_ty) ety else null;
            };
            if (enum_ty_opt) |ety| {
                const vsym = try self.ws.interner.intern(self.gpa, name_str);
                if (self.tctx.lookupEnumVariant(ety, vsym)) |vloc| {
                    if (!self.tctx.enumHasPayload(ety)) return self.emitEnumVariant(ety, vloc, &.{});
                    const slot = try self.emitEnumSlot(ety, vloc.discr);
                    for (field_nodes) |fnode| {
                        if (a.nodes.items(.tag)[fnode] != .expr_struct_field) continue;
                        const ftok = a.nodes.items(.main_tok)[fnode];
                        const val_expr = a.nodes.items(.rhs)[fnode];
                        const fsym = try self.ws.interner.intern(self.gpa, self.tokSlice(ftok));
                        var off: u32 = 8;
                        for (vloc.payload_tys, 0..) |pt, pidx| {
                            const pl = self.tctx.layoutOf(pt);
                            const al = @max(pl.@"align", 1);
                            off = (off +| (al - 1)) & ~(al - 1);
                            if (pidx < vloc.field_names.len and vloc.field_names[pidx] == fsym) {
                                const fval: Val = if (val_expr != parser.null_node)
                                    try self.lowerExprWithHint(val_expr, pt)
                                else blk: {
                                    const loc = self.lookupLocal(fsym) orelse return error.UnknownVariable;
                                    break :blk try self.readLocal(loc);
                                };
                                try self.emitStoreTyped(slot, off, pt, fval);
                                break;
                            }
                            off +|= pl.size;
                        }
                    }
                    return .{ .kind = .agg_ptr, .ty = ety, .val = slot };
                }
            }
        }

        const struct_ty: TypeId = if (std.mem.eql(u8, name_str, "Self"))
            self.self_ty
        else blk: {
            const sym = try self.ws.interner.intern(self.gpa, name_str);
            const item_id = self.res.lookupType(sym) orelse return error.UnsupportedConstruct;
            if (self.self_ty < self.tctx.types.len and self.tctx.types.items(.tag)[self.self_ty] == .struct_ty and
                self.tctx.structs.items(.item_id)[self.tctx.types.items(.a)[self.self_ty]] == item_id)
                break :blk self.self_ty;
            break :blk self.tctx.item_to_type.get(item_id) orelse return error.UnsupportedConstruct;
        };

        const layout = self.tctx.layoutOf(struct_ty);
        const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));

        for (field_nodes) |fnode| {
            if (a.nodes.items(.tag)[fnode] != .expr_struct_field) {
                const base_val = try self.lowerExpr(fnode);
                try self.emitStoreTyped(slot, 0, struct_ty, base_val);
            }
        }

        for (field_nodes) |fnode| {
            if (a.nodes.items(.tag)[fnode] != .expr_struct_field) continue;
            const ftok = a.nodes.items(.main_tok)[fnode];
            const val_expr = a.nodes.items(.rhs)[fnode];
            const fsym = try self.ws.interner.intern(self.gpa, self.tokSlice(ftok));
            const floc = self.tctx.lookupStructField(struct_ty, fsym) orelse continue;

            const fval: Val = if (val_expr != parser.null_node)
                try self.lowerExprWithHint(val_expr, floc.ty)
            else blk: {
                const loc = self.lookupLocal(fsym) orelse return error.UnknownVariable;
                break :blk try self.readLocal(loc);
            };
            try self.emitStoreTyped(slot, floc.offset, floc.ty, fval);
        }

        return .{ .kind = .agg_ptr, .ty = struct_ty, .val = slot };
    }

    fn lowerArrayLit(self: *FnLowerer, span_s: u32, span_e: u32, hint_ty: TypeId) anyerror!Val {
        const elems = self.ast().extra_data.items[span_s..span_e];
        var elem_ty: TypeId = typeck.TY_U64;
        var has_hint = false;
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .array) {
            elem_ty = self.tctx.types.items(.a)[hint_ty];
            has_hint = true;
        } else if (self.tctx.sliceElemType(hint_ty)) |elem| {
            elem_ty = elem;
            has_hint = true;
        }
        if (!has_hint and elems.len > 1) {
            const a = self.ast();
            const ntags = a.nodes.items(.tag);
            const nlhss = a.nodes.items(.lhs);
            const nrhss = a.nodes.items(.rhs);
            const nmains = a.nodes.items(.main_tok);
            for (elems) |en| {
                if (ntags[en] == .expr_path and nrhss[en] == nlhss[en] + 1) {
                    if (self.ws.interner.lookup(self.tokSlice(nlhss[en]))) |sym| {
                        if (self.lookupLocal(sym)) |loc| {
                            if (loc.ty != typeck.TY_ERROR and loc.ty != typeck.TY_U64) {
                                elem_ty = loc.ty;
                                has_hint = true;
                                break;
                            }
                        }
                    }
                } else if (ntags[en] == .expr_literal) {
                    const lt = self.lexed().tokens.items(.tag)[nmains[en]];
                    if (lt == .byte_lit) {
                        elem_ty = typeck.TY_U8;
                        has_hint = true;
                        break;
                    } else if (lt == .int_lit) {
                        const it = inferIntLitType(self.tokSlice(nmains[en]), typeck.TY_ERROR);
                        if (it != typeck.TY_U64) {
                            elem_ty = it;
                            has_hint = true;
                            break;
                        }
                    }
                }
            }
        }
        var lowered_vals: std.ArrayListUnmanaged(Val) = .empty;
        defer lowered_vals.deinit(self.gpa);
        try lowered_vals.ensureTotalCapacity(self.gpa, elems.len);
        for (elems, 0..) |en, i| {
            const v = try self.lowerExprWithHint(en, if (has_hint) elem_ty else typeck.TY_ERROR);
            // A loop pattern may constrain only some fields. Use the first
            // completed tuple for the stride and for subsequent elements.
            const partial_tuple = i == 0 and has_hint and elem_ty < self.tctx.types.len and
                self.tctx.types.items(.tag)[elem_ty] == .tuple and blk: {
                const start = self.tctx.types.items(.a)[elem_ty];
                const count = self.tctx.types.items(.b)[elem_ty];
                break :blk std.mem.indexOfScalar(TypeId, self.tctx.extra_types.items[start..][0..count], typeck.TY_ERROR) != null;
            };
            if (i == 0 and (!has_hint or partial_tuple) and v.ty != typeck.TY_ERROR) {
                elem_ty = v.ty;
                has_hint = true;
            }
            lowered_vals.appendAssumeCapacity(v);
        }
        const elem_l = self.tctx.layoutOf(elem_ty);
        const stride = @max(@as(u32, 1), (elem_l.size +| (@max(elem_l.@"align", 1) - 1)) & ~(@max(elem_l.@"align", 1) - 1));
        const total = stride *| @as(u32, @intCast(elems.len));
        const slot = try self.emitEntryAlloca(@max(total, 8), @max(elem_l.@"align", 8));
        for (lowered_vals.items, 0..) |v, i| {
            try self.emitStoreTyped(slot, @intCast(i * stride), elem_ty, v);
        }
        const arr_ty = try self.tctx.internArray(self.gpa, elem_ty, @intCast(elems.len));
        return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
    }

    /// Lower the callable once inside the loop, even when its result determines
    /// the array layout. Entry allocations dominate the loop and its exit.
    fn lowerArrayTransform(self: *FnLowerer, source: ?Val, callable: NodeIndex, hint_ty: TypeId) anyerror!Val {
        var expected = hint_ty;
        if (source == null and (expected >= self.tctx.types.len or self.tctx.types.items(.tag)[expected] != .array)) {
            expected = self.abi.ret_ty;
            if (expected < self.tctx.types.len) {
                const tag = self.tctx.types.items(.tag)[expected];
                if (tag == .result_ty or tag == .option_ty) expected = self.tctx.types.items(.a)[expected];
            }
        }
        const has_array = expected < self.tctx.types.len and self.tctx.types.items(.tag)[expected] == .array;
        if (!has_array and source == null) return error.UnsupportedConstruct;
        const input_ty = if (source) |src_val| self.tctx.derefAll(src_val.ty) else expected;
        const count = self.tctx.types.items(.b)[input_ty];
        if (has_array and self.tctx.types.items(.b)[expected] != count) return error.UnsupportedConstruct;
        const elem_hint = if (has_array) self.tctx.types.items(.a)[expected] else typeck.TY_ERROR;

        if (count <= 8) {
            var slot: ValueId = NONE;
            var elem_ty: TypeId = elem_hint;
            var out_stride: u32 = 0;
            for (0..count) |idx| {
                const arg: Val = if (source) |src_val| blk: {
                    const elem = self.tctx.types.items(.a)[input_ty];
                    const layout = self.tctx.layoutOf(elem);
                    const in_stride = std.mem.alignForward(u32, layout.size, @max(layout.@"align", 1));
                    break :blk try self.emitLoadTyped(src_val.val, @intCast(idx * in_stride), elem);
                } else .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(idx) };
                const value = try self.invokeInlineCallable(callable, arg, elem_hint);
                if (idx == 0) {
                    elem_ty = if (elem_hint == typeck.TY_ERROR) value.ty else elem_hint;
                    if (elem_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
                    const out = self.tctx.layoutOf(elem_ty);
                    out_stride = std.mem.alignForward(u32, out.size, @max(out.@"align", 1));
                    const bytes = std.math.mul(u32, out_stride, count) catch return error.UnsupportedConstruct;
                    slot = try self.emitEntryAlloca(@max(bytes, 8), @max(out.@"align", 8));
                }
                if (out_stride != 0) try self.emitStoreTyped(slot, @intCast(idx * out_stride), elem_ty, value);
            }
            if (count == 0) {
                if (elem_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
                slot = try self.emitEntryAlloca(8, 8);
            }
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internArray(self.gpa, elem_ty, count), .val = slot };
        }

        const hdr = try self.b.createBlock();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        const iv = try self.iteratorCounter();
        try self.b.jump(hdr);
        self.b.switchToBlock(hdr);
        const i = try self.b.readVar(iv, hdr);
        try self.b.branch(try self.b.cmp(.cmp_ult, i, try self.b.constU64(count)), body, done);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        const arg: Val = if (source) |src_val| blk: {
            const elem = self.tctx.types.items(.a)[input_ty];
            const layout = self.tctx.layoutOf(elem);
            const stride = std.mem.alignForward(u32, layout.size, @max(layout.@"align", 1));
            const ptr = if (stride == 0) src_val.val else try self.b.gep(src_val.val, i, stride);
            break :blk try self.emitLoadTyped(ptr, 0, elem);
        } else .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = i };
        const value = try self.invokeInlineCallable(callable, arg, elem_hint);
        const elem_ty = if (elem_hint == typeck.TY_ERROR) value.ty else elem_hint;
        if (elem_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
        const out = self.tctx.layoutOf(elem_ty);
        const stride = std.mem.alignForward(u32, out.size, @max(out.@"align", 1));
        const bytes = std.math.mul(u32, stride, count) catch return error.UnsupportedConstruct;
        const slot = try self.emitEntryAlloca(bytes, out.@"align");
        if (stride != 0) try self.emitStoreTyped(try self.b.gep(slot, i, stride), 0, elem_ty, value);
        try self.b.writeVar(iv, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
        try self.b.jump(hdr);
        try self.b.sealBlock(hdr);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internArray(self.gpa, elem_ty, count), .val = slot };
    }

    fn lowerArrayRepeat(self: *FnLowerer, val_node: NodeIndex, count_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        var elem_ty: TypeId = typeck.TY_ERROR;
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .array) {
            elem_ty = self.tctx.types.items(.a)[hint_ty];
        } else if (self.tctx.sliceElemType(hint_ty)) |se| {
            elem_ty = se;
        }
        const raw_count = withSyntax(self.ws, self.file_id, self.macro_ast, typeck.evalConstU64, .{ self.ws, self.res, self.file_id, count_node, &self.subst, 0 }) orelse
            (typeck.parseRustInt(self.tokSlice(self.ast().nodes.items(.main_tok)[count_node])) orelse 0);
        const count = std.math.cast(u32, raw_count) orelse return error.UnsupportedConstruct;
        const elem_val = try self.lowerExprWithHint(val_node, elem_ty);
        if (elem_ty == typeck.TY_ERROR) {
            elem_ty = if (elem_val.ty != typeck.TY_ERROR) elem_val.ty else typeck.TY_U64;
        }
        const elem_l = self.tctx.layoutOf(elem_ty);
        const stride = @max(@as(u32, 1), (elem_l.size +| (@max(elem_l.@"align", 1) - 1)) & ~(@max(elem_l.@"align", 1) - 1));
        const total_bytes = std.math.mul(u32, stride, count) catch return error.UnsupportedConstruct;
        const slot = try self.emitEntryAlloca(@max(total_bytes, 8), @max(elem_l.@"align", 8));
        if (count <= 16) {
            for (0..count) |i| {
                try self.emitStoreTyped(slot, @intCast(i * stride), elem_ty, elem_val);
            }
        } else {
            const hdr = try self.b.createBlock();
            const body = try self.b.createBlock();
            const done = try self.b.createBlock();
            const iv = self.allocVarId();
            try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
            try self.b.jump(hdr);
            self.b.switchToBlock(hdr);
            const cur = try self.b.readVar(iv, hdr);
            try self.b.branch(try self.b.cmp(.cmp_ult, cur, try self.b.constU64(count)), body, done);
            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            const dst_p = try self.b.gep(slot, cur, stride);
            try self.emitStoreTyped(dst_p, 0, elem_ty, elem_val);
            try self.b.writeVar(iv, self.b.current_block, try self.b.add(cur, try self.b.constU64(1)));
            try self.b.jump(hdr);
            try self.b.sealBlock(hdr);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
        }
        const arr_ty = try self.tctx.internArray(self.gpa, elem_ty, count);
        return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
    }

    // =========================================================================
    // Calls, Methods, Closures, Trait Defaults, Blanket `&'a M`, Std Intrinsics
    // =========================================================================

    fn ioObject(self: *FnLowerer, cached: *?TypeId, name: []const u8, fields: []const []const u8, values: []const ValueId) !Val {
        if (cached.* == null) {
            var names: [3]SymId = undefined;
            const types: [3]TypeId = @splat(typeck.TY_U64);
            for (fields, 0..) |field, i| names[i] = try self.ws.interner.intern(self.gpa, field);
            const sym = try self.ws.interner.intern(self.gpa, name);
            cached.* = try self.tctx.createAnonStruct(self.gpa, sym, names[0..fields.len], types[0..fields.len]);
        }
        const slot = try self.emitEntryAlloca(@intCast(values.len * 8), 8);
        for (values, 0..) |value, i| try self.b.store64(slot, value, @intCast(i * 8));
        return .{ .kind = .agg_ptr, .ty = cached.*.?, .val = slot };
    }

    fn bytePosition(self: *FnLowerer, bytes: Val, needle: ValueId, reverse: bool) !Val {
        const index = if (reverse)
            try self.b.call(try self.helper(.memrchr), .u64, &.{ bytes.val, needle, bytes.len })
        else
            try self.b.memchr(bytes.val, needle, bytes.len);
        const found = try self.b.cmp(.cmp_ne, index, try self.b.constU64(std.math.maxInt(u64)));
        const slot = try self.emitEntryAlloca(16, 8);
        try self.b.store64(slot, found, 0);
        try self.b.store64(slot, index, 8);
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, typeck.TY_USIZE), .val = slot };
    }

    fn fsMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
        const ty = self.tctx.derefAll(recv.ty);
        if (ty >= self.tctx.types.len) return null;
        const tag = self.tctx.types.items(.tag)[ty];
        const dir = std.mem.eql(u8, name, "is_dir");
        const file = std.mem.eql(u8, name, "is_file");
        if (args.len == 0) {
            if (tag == .read_dir_ty and std.mem.eql(u8, name, "next")) return try self.readDirNext(recv);
            if (tag == .metadata_ty) {
                if (dir or file) return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.pathMode(try self.b.load64(recv.val, 0), dir) };
                if (std.mem.eql(u8, name, "len")) return Val{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.load64(recv.val, 8) };
            }
            if (tag == .dir_entry_ty) {
                const string = try self.tctx.internString(self.gpa);
                var path = try self.coerceToByteSlice(.{ .kind = .agg_ptr, .ty = string, .val = recv.val });
                if (std.mem.eql(u8, name, "metadata")) return try self.fsQuery(path, false);
                if (std.mem.eql(u8, name, "path")) return try self.copyBuffer(string, path);
                if (std.mem.eql(u8, name, "file_name")) {
                    const start = try self.b.load64(recv.val, 24);
                    path.val = try self.b.gep(path.val, start, 1);
                    path.len = try self.b.sub(path.len, start);
                    return try self.copyBuffer(string, path);
                }
                if (std.mem.eql(u8, name, "file_type")) {
                    const meta = try self.tctx.internMetadata(self.gpa);
                    const slot = try self.emitEntryAlloca(16, 8);
                    const dtype = try self.b.load64(recv.val, 32);
                    try self.b.store64(slot, try self.b.shl(dtype, try self.b.constU64(12)), 0);
                    try self.b.store64(slot, try self.b.constU64(0), 8);
                    return try self.emitResultOk(.{ .kind = .agg_ptr, .ty = meta, .val = slot }, try self.tctx.internResult(self.gpa, meta, typeck.TY_I64));
                }
            }
        }
        if (tag != .string_ty and ty != typeck.TY_STR) return null;
        if (args.len == 1 and std.mem.eql(u8, name, "join")) {
            const dest = try self.copyBuffer(try self.tctx.internString(self.gpa), recv);
            try self.pathPush(dest, try self.lowerExpr(args[0]));
            return dest;
        }
        if (args.len != 0) return null;
        const exists = std.mem.eql(u8, name, "exists");
        const extension = std.mem.eql(u8, name, "extension");
        const component = extension or std.mem.eql(u8, name, "file_name");
        const to_str = std.mem.eql(u8, name, "to_str");
        if (!(dir or file or exists or component or to_str or std.mem.eql(u8, name, "as_path") or
            std.mem.eql(u8, name, "display") or std.mem.eql(u8, name, "to_string_lossy"))) return null;
        var path = try self.coerceToByteSlice(recv);
        path.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
        if (component) return try self.pathComponent(path, extension);
        if (std.mem.eql(u8, name, "to_string_lossy")) return try self.lossyUtf8(path);
        if (to_str) {
            const opt = try self.emitOptionSome(path, typeck.TY_ERROR);
            const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ path.val, path.len });
            try self.b.store64(opt.val, valid, 0);
            return opt;
        }
        if (dir or file or exists) {
            const result = try self.fsQuery(path, false);
            const ok = try self.b.cmp(.cmp_eq, try self.b.load64(result.val, 0), try self.b.constU64(0));
            const yes = if (exists) ok else try self.b.bitAnd(ok, try self.pathMode(try self.b.load64(result.val, 8), dir));
            return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = yes };
        }
        return path;
    }

    fn pathPush(self: *FnLowerer, dest: Val, other: Val) !void {
        const part = try self.coerceToByteSlice(other);
        const zero = try self.b.constU64(0);
        const one = try self.b.constU64(1);
        const slash = try self.b.constU64('/');
        const first = try self.b.createBlock();
        const replace = try self.b.createBlock();
        const relative = try self.b.createBlock();
        const last = try self.b.createBlock();
        const add_sep = try self.b.createBlock();
        const append = try self.b.createBlock();
        try self.b.branch(try self.b.cmp(.cmp_eq, part.len, zero), relative, first);
        self.b.switchToBlock(first);
        try self.b.sealBlock(first);
        try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.load8(part.val, 0), slash), replace, relative);
        self.b.switchToBlock(replace);
        try self.b.sealBlock(replace);
        try self.b.store64(dest.val, zero, 8);
        try self.b.jump(append);
        self.b.switchToBlock(relative);
        try self.b.sealBlock(relative);
        const len = try self.b.load64(dest.val, 8);
        try self.b.branch(try self.b.cmp(.cmp_eq, len, zero), append, last);
        self.b.switchToBlock(last);
        try self.b.sealBlock(last);
        const end = try self.b.gep(try self.b.load64(dest.val, 0), try self.b.sub(len, one), 1);
        try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.load8(end, 0), slash), append, add_sep);
        self.b.switchToBlock(add_sep);
        try self.b.sealBlock(add_sep);
        try self.pushVec(dest, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = slash });
        try self.b.jump(append);
        self.b.switchToBlock(append);
        try self.b.sealBlock(append);
        try self.extendVec(dest, part);
    }

    fn pathComponent(self: *FnLowerer, path: Val, extension: bool) !Val {
        const zero = try self.b.constU64(0);
        const one = try self.b.constU64(1);
        const reverse = try self.helper(.memrchr);
        const end_var = self.allocVarId();
        try self.b.writeVar(end_var, self.b.current_block, path.len);
        const header = try self.b.createBlock();
        const check = try self.b.createBlock();
        const done = try self.b.createBlock();
        try self.b.jump(header);
        self.b.switchToBlock(header);
        const end = try self.b.readVar(end_var, header);
        try self.b.branch(try self.b.cmp(.cmp_eq, end, zero), done, check);
        self.b.switchToBlock(check);
        try self.b.sealBlock(check);
        const prev = try self.b.sub(end, one);
        const last = try self.b.load8(try self.b.gep(path.val, prev, 1), 0);
        try self.b.writeVar(end_var, check, prev);
        try self.b.branch(try self.b.cmp(.cmp_eq, last, try self.b.constU64('/')), header, done);
        try self.b.sealBlock(header);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        // memrchr returns maxInt on a miss, so the following offset wraps to zero.
        const slash = try self.b.call(reverse, .u64, &.{ path.val, try self.b.constU64('/'), end });
        var start = try self.b.add(slash, one);
        const base_len = try self.b.sub(end, start);
        // Neither "." nor ".." names a file. Only inspect the first two bytes.
        const two = try self.b.constU64(2);
        const short = try self.b.cmp(.cmp_ult, base_len, try self.b.constU64(3));
        const prefix = try self.b.select(.u64, short, base_len, two);
        const base = try self.b.gep(path.val, start, 1);
        const dots = try self.b.call(try self.helper(.memchr_count), .u64, &.{ base, try self.b.constU64('.'), prefix });
        var has = try self.b.cmp(.cmp_ne, dots, base_len);
        if (extension) {
            const dot = try self.b.call(reverse, .u64, &.{ path.val, try self.b.constU64('.'), end });
            const valid = try self.b.bitAnd(try self.b.cmp(.cmp_ult, start, dot), try self.b.cmp(.cmp_ult, dot, end));
            has = try self.b.bitAnd(has, valid);
            start = try self.b.add(dot, one);
        }
        const ptr = try self.b.gep(path.val, start, 1);
        const len = try self.b.sub(end, start);
        const opt = try self.emitOptionSome(.{ .kind = .slice, .ty = path.ty, .val = ptr, .len = len }, typeck.TY_ERROR);
        try self.b.store64(opt.val, has, 0);
        return opt;
    }

    fn fsQuery(self: *FnLowerer, path: Val, directory: bool) !Val {
        const payload = if (directory) try self.tctx.internReadDir(self.gpa) else try self.tctx.internMetadata(self.gpa);
        const ty = try self.tctx.internResult(self.gpa, payload, typeck.TY_I64);
        const layout = self.tctx.layoutOf(ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        _ = try self.b.call(try self.helper(if (directory) .fs_read_dir else .fs_metadata), .void, &.{ slot, path.val, path.len });
        return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
    }

    fn readDirNext(self: *FnLowerer, recv: Val) anyerror!Val {
        const entry = try self.tctx.internDirEntry(self.gpa);
        const result = try self.tctx.internResult(self.gpa, entry, typeck.TY_I64);
        const opt = try self.emitOptionNone(try self.tctx.internOption(self.gpa, result));
        const idx = try self.b.load64(recv.val, 24);
        const has = try self.b.cmp(.cmp_ult, idx, try self.b.load64(recv.val, 8));
        const some = try self.b.createBlock();
        const done = try self.b.createBlock();
        try self.b.branch(has, some, done);
        self.b.switchToBlock(some);
        try self.b.sealBlock(some);
        const ptr = try self.b.gep(try self.b.load64(recv.val, 0), idx, self.tctx.layoutOf(entry).size);
        const one = try self.b.constU64(1);
        try self.b.store64(opt.val, one, 0);
        // emitOptionNone zeroed the nested Result tag (Ok).
        try self.emitStoreTyped(opt.val, 16, entry, .{ .kind = .agg_ptr, .ty = entry, .val = ptr });
        try self.b.store64(recv.val, try self.b.add(idx, one), 24);
        try self.b.jump(done);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        return opt;
    }

    fn pathMode(self: *FnLowerer, mode: ValueId, directory: bool) !ValueId {
        const kind = try self.b.bitAnd(mode, try self.b.constU64(0o170000));
        return self.b.cmp(.cmp_eq, kind, try self.b.constU64(if (directory) 0o040000 else 0o100000));
    }

    fn lowerFsRead(self: *FnLowerer, path: Val, as_string: bool) !Val {
        const slot = try self.emitEntryAlloca(32, 8);
        _ = try self.b.call(try self.helper(.fs_read), .void, &.{ slot, path.val, path.len });
        if (as_string) {
            // An Err payload is an errno, so only inspect the buffer on success.
            const validate = try self.b.createBlock();
            const done = try self.b.createBlock();
            const ok = try self.b.cmp(.cmp_eq, try self.b.load64(slot, 0), try self.b.constU64(0));
            try self.b.branch(ok, validate, done);
            self.b.switchToBlock(validate);
            try self.b.sealBlock(validate);
            const ptr = try self.b.load64(slot, 8);
            const len = try self.b.load64(slot, 16);
            const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ ptr, len });
            const invalid = try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0));
            try self.b.store64(slot, invalid, 0);
            // Darwin EILSEQ.
            try self.b.store64(slot, try self.b.select(.u64, invalid, try self.b.constU64(92), ptr), 8);
            try self.b.jump(done);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
        }
        const payload = if (as_string) try self.tctx.internString(self.gpa) else try self.tctx.internVec(self.gpa, typeck.TY_U8);
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, payload, try self.tctx.internIoError(self.gpa)), .val = slot };
    }

    fn lowerWrite(self: *FnLowerer, destination: Val, data: Val) !Val {
        const slot = try self.emitEntryAlloca(16, 8);
        if (destination.kind == .slice) {
            _ = try self.b.call(try self.helper(.fs_write), .void, &.{ slot, destination.val, destination.len, data.val, data.len });
        } else {
            const fd = try self.b.load64(destination.val, 0);
            _ = try self.b.call(try self.helper(.fd_write_all), .void, &.{ slot, fd, data.val, data.len });
        }
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)), .val = slot };
    }

    fn radixDigit(self: *FnLowerer, ch: ValueId, radix: ValueId) !ValueId {
        const b = &self.b;
        const decimal = try b.sub(ch, try b.constU64('0'));
        const letter = try b.sub(try b.bitOr(ch, try b.constU64(32)), try b.constU64('a'));
        const ten = try b.constU64(10);
        const alpha = try b.select(.u64, try b.cmp(.cmp_ult, letter, try b.constU64(26)), try b.add(letter, ten), radix);
        const digit = try b.select(.u64, try b.cmp(.cmp_ult, decimal, ten), decimal, alpha);
        return digit;
    }

    fn parsePathTarget(self: *FnLowerer, node: NodeIndex, hint: TypeId) ?TypeId {
        const a = self.ast();
        const start = a.nodes.items(.lhs)[node];
        const end = a.nodes.items(.rhs)[node];
        if (end < start + 3) return null;
        const name = self.tokSlice(end - 1);
        const owner = self.tokSlice(end - 3);
        if (std.mem.eql(u8, name, "from_str")) {
            if (primitiveFromName(owner)) |ty| return ty;
            const tags = self.lexed().tokens.items(.tag);
            if (end >= start + 7 and tags[start] == .lt and tags[start + 2] == .kw_as and
                tags[end - 3] == .gt and std.mem.eql(u8, self.tokSlice(end - 4), "FromStr"))
                return primitiveFromName(self.tokSlice(start + 1));
            if (!std.mem.eql(u8, owner, "FromStr")) return null;
        } else if (!std.mem.eql(u8, name, "parse") or !std.mem.eql(u8, owner, "str")) return null;
        for ([_]TypeId{ hint, self.abi.ret_ty }) |ty| {
            if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .result_ty) {
                const target = self.tctx.types.items(.a)[ty];
                if (target != typeck.TY_ERROR and target != typeck.TY_VOID) return target;
            }
        }
        return null;
    }

    fn parseValue(self: *FnLowerer, target: TypeId, source: Val) anyerror!Val {
        const input = try self.coerceToByteSlice(try self.loadThroughRefs(source));
        if (self.tctx.isInt(target)) return self.parseInteger(target, input, try self.b.constU64(10));
        if (self.tctx.isFloat(target)) return self.parseFloat(target, input);
        if (target == typeck.TY_BOOL) {
            const yes = try self.emitGenericEq(input, try self.literalBytes("true", input.ty));
            const no = try self.emitGenericEq(input, try self.literalBytes("false", input.ty));
            const valid = try self.b.bitOr(yes, no);
            const slot = try self.emitEntryAlloca(16, 8);
            const failed = try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0));
            try self.b.store64(slot, failed, 0);
            try self.b.store64(slot, try self.b.bitOr(failed, yes), 8);
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, target, typeck.TY_I64), .val = slot };
        }
        if (target < self.tctx.types.len and self.tctx.types.items(.tag)[target] == .string_ty)
            return self.emitResultOk(try self.copyBuffer(target, input), typeck.TY_ERROR);
        if (self.tctx.structNameSym(target)) |owner| {
            const trait_name = try self.ws.interner.intern(self.gpa, "FromStr");
            if (self.res.hasTraitImpl(owner, trait_name)) {
                const method = try self.ws.interner.intern(self.gpa, "from_str");
                const item = self.res.lookupMethod(owner, method) orelse return error.UnknownFunction;
                const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, target, @splat(typeck.TY_ERROR));
                return self.emitPreEvaluatedCall(id, null, &.{input});
            }
        }
        return error.UnsupportedConstruct;
    }

    fn parseErrorType(self: *FnLowerer, target: TypeId) !TypeId {
        if (self.tctx.isFloat(target))
            return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "ParseFloatError"));
        if (!self.tctx.isInt(target)) return typeck.TY_I64;
        return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "ParseIntError"));
    }

    fn parseFloat(self: *FnLowerer, ty: TypeId, input: Val) anyerror!Val {
        const b = &self.b;
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const ten = try b.constU64(10);
        const result_ty = try self.tctx.internResult(self.gpa, ty, try self.parseErrorType(ty));
        const slot = try self.emitEntryAlloca(16, 8);
        const start = try b.createBlock();
        const head = try b.createBlock();
        const finish = try b.createBlock();
        const done = try b.createBlock();
        // Empty input and a bare sign both fail, with distinct error codes.
        const nonempty = try b.cmp(.cmp_ult, zero, input.len);
        try b.store64(slot, one, 0);
        try b.store64(slot, nonempty, 8);
        try b.branch(nonempty, start, done);
        b.switchToBlock(start);
        try b.sealBlock(start);
        const prefix = try b.load8(input.val, 0);
        const minus = try b.cmp(.cmp_eq, prefix, try b.constU64('-'));
        const first = try b.bitOr(minus, try b.cmp(.cmp_eq, prefix, try b.constU64('+')));
        const State = struct {
            pos: ValueId,
            digits: ValueId,
            point: ValueId,
            scale: ValueId,
            exponent: ValueId,
            in_exp: ValueId,
            after_e: ValueId,
            neg_exp: ValueId,
            seen_digit: ValueId,
            valid: ValueId,
            word: ValueId,
        };
        const fields = @typeInfo(State).@"struct".field_names;
        var vars: [fields.len]VarId = undefined;
        inline for (fields, 0..) |field_name, n| {
            vars[n] = self.allocVarId();
            const initial = if (comptime std.mem.eql(u8, field_name, "pos")) first else if (comptime std.mem.eql(u8, field_name, "valid")) one else zero;
            try b.writeVar(vars[n], start, initial);
        }
        try b.branch(try b.cmp(.cmp_ult, first, input.len), head, done);

        b.switchToBlock(head);
        var s: State = undefined;
        inline for (fields, 0..) |field_name, n| @field(s, field_name) = try b.readVar(vars[n], head);
        const ch = try b.load8(try b.gep(input.val, s.pos, 1), 0);
        const lower = try b.bitOr(ch, try b.constU64(32));
        const digit = try b.sub(ch, try b.constU64('0'));
        const decimal = try b.cmp(.cmp_ult, digit, ten);
        const dot = try b.bitAnd(try b.cmp(.cmp_eq, ch, try b.constU64('.')), try b.cmp(.cmp_eq, try b.bitOr(s.point, s.in_exp), zero));
        const mantissa = try b.bitXor(s.in_exp, one);
        const e = try b.bitAnd(try b.cmp(.cmp_eq, lower, try b.constU64('e')), try b.bitAnd(mantissa, s.seen_digit));
        const negative = try b.cmp(.cmp_eq, ch, try b.constU64('-'));
        const sign = try b.bitAnd(s.after_e, try b.bitOr(negative, try b.cmp(.cmp_eq, ch, try b.constU64('+'))));
        const legal = try b.bitOr(try b.bitOr(decimal, dot), try b.bitOr(e, sign));
        // Keep up to 19 significant digits. Further integral digits move
        // the decimal point, and further fractional digits leave it fixed.
        const full = try b.cmp(.cmp_ule, try b.constU64(1_000_000_000_000_000_000), s.digits);
        const take = try b.bitAnd(decimal, mantissa);
        const append = try b.bitAnd(take, try b.bitXor(full, one));
        const exp_digit = try b.bitAnd(try b.bitAnd(decimal, s.in_exp), try b.cmp(.cmp_ult, s.exponent, try b.constU64(1 << 56)));
        const next = State{
            .pos = try b.add(s.pos, one),
            .digits = try b.select(.u64, append, try b.add(try b.mul(s.digits, ten), digit), s.digits),
            .point = try b.bitOr(s.point, dot),
            .scale = try b.add(s.scale, try b.select(.u64, take, try b.sub(full, s.point), zero)),
            .exponent = try b.select(.u64, exp_digit, try b.add(try b.mul(s.exponent, ten), digit), s.exponent),
            .in_exp = try b.bitOr(s.in_exp, e),
            .after_e = e,
            .neg_exp = try b.bitOr(s.neg_exp, try b.bitAnd(sign, negative)),
            .seen_digit = try b.select(.u64, e, zero, try b.bitOr(decimal, s.seen_digit)),
            .valid = try b.bitAnd(s.valid, legal),
            .word = try b.bitOr(try b.shl(s.word, try b.constU64(8)), lower),
        };
        inline for (fields, 0..) |field_name, n| try b.writeVar(vars[n], head, @field(next, field_name));
        try b.branch(try b.cmp(.cmp_ult, next.pos, input.len), head, finish);
        try b.sealBlock(head);

        b.switchToBlock(finish);
        try b.sealBlock(finish);
        const power = try b.add(next.scale, try b.select(.u64, next.neg_exp, try b.sub(zero, next.exponent), next.exponent));
        const divide = try b.cmp(.cmp_lt, power, zero);
        const magnitude = try b.select(.u64, divide, try b.sub(zero, power), power);
        const limit = try b.constU64(511);
        const bounded = try b.select(.u64, try b.cmp(.cmp_ult, magnitude, limit), magnitude, limit);
        // Build the factor first so ordinary powers through 10^22 use
        // a single rounded operation. Split off 10^256 to avoid overflow.
        var scale = try b.constU64(@bitCast(@as(f64, 1)));
        inline for ([_]f64{ 1e1, 1e2, 1e4, 1e8, 1e16, 1e32, 1e64, 1e128 }, 0..) |factor, bit| {
            const scaled = try b.fmul(scale, try b.constU64(@bitCast(factor)));
            const mask = try b.constU64(1 << bit);
            scale = try b.select(.u64, try b.cmp(.cmp_eq, try b.bitAnd(bounded, mask), mask), scaled, scale);
        }
        const significand = try b.u64ToF64(next.digits);
        const small = try b.select(.u64, divide, try b.fdiv(significand, scale), try b.fmul(significand, scale));
        const high = try b.constU64(@bitCast(@as(f64, 1e256)));
        const large = try b.select(.u64, divide, try b.fdiv(small, high), try b.fmul(small, high));
        var value = try b.select(.u64, try b.cmp(.cmp_ult, bounded, try b.constU64(256)), small, large);
        var valid = try b.bitAnd(next.valid, next.seen_digit);
        const len = try b.sub(input.len, first);
        inline for (.{ "inf", "infinity", "nan" }) |word| {
            const code = comptime blk: {
                var packed_word: u64 = 0;
                for (word) |byte| packed_word = (packed_word << 8) | byte;
                break :blk packed_word;
            };
            const match = try b.bitAnd(try b.cmp(.cmp_eq, len, try b.constU64(word.len)), try b.cmp(.cmp_eq, next.word, try b.constU64(code)));
            const special = if (comptime std.mem.eql(u8, word, "nan")) std.math.nan(f64) else std.math.inf(f64);
            value = try b.select(.u64, match, try b.constU64(@bitCast(special)), value);
            valid = try b.bitOr(valid, match);
        }
        const signed = try b.bitOr(value, try b.shl(minus, try b.constU64(63)));
        const bits = if (ty == typeck.TY_F32) try self.packF32(signed) else signed;
        try b.store64(slot, try b.bitXor(valid, one), 0);
        try b.store64(slot, try b.select(.u64, valid, bits, one), 8);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
    }

    fn parseInteger(self: *FnLowerer, ty: TypeId, input: Val, radix: ValueId) anyerror!Val {
        const b = &self.b;
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const signed = self.tctx.isSigned(ty);
        const wide = self.tctx.isInt128(ty);
        const result_ty = try self.tctx.internResult(self.gpa, ty, try self.parseErrorType(ty));
        const layout = self.tctx.layoutOf(result_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        const failure = self.allocVarId();
        try b.writeVar(failure, b.current_block, zero);
        const pos = self.allocVarId();
        const acc = self.allocVarId();
        const high = if (wide) self.allocVarId() else undefined;
        const start = try b.createBlock();
        const head = try b.createBlock();
        const advance = try b.createBlock();
        const fail = try b.createBlock();
        const ok = try b.createBlock();
        const done = try b.createBlock();
        const valid_base = try b.cmp(.cmp_ule, try b.sub(radix, try b.constU64(2)), try b.constU64(34));
        try b.branch(try b.bitAnd(valid_base, try b.cmp(.cmp_ult, zero, input.len)), start, fail);

        b.switchToBlock(start);
        try b.sealBlock(start);
        const prefix = try b.load8(input.val, 0);
        const plus = try b.cmp(.cmp_eq, prefix, try b.constU64('+'));
        const minus = if (signed) try b.cmp(.cmp_eq, prefix, try b.constU64('-')) else zero;
        const first = try b.bitOr(plus, minus);
        try b.writeVar(failure, start, one);
        try b.writeVar(pos, start, first);
        try b.writeVar(acc, start, zero);
        if (wide) try b.writeVar(high, start, zero);
        try b.branch(try b.cmp(.cmp_ult, first, input.len), head, fail);

        b.switchToBlock(head);
        const i = try b.readVar(pos, head);
        const prev = try b.readVar(acc, head);
        const ch = try b.load8(try b.gep(input.val, i, 1), 0);
        const digit = try self.radixDigit(ch, radix);
        const upper = if (wide) try b.readVar(high, head) else zero;
        // Accumulate magnitudes so the most negative signed value is legal.
        const fits = if (wide) blk: {
            // Only decimal FromStr calls use the two-limb accumulator.
            const bound: u128 = if (signed) std.math.maxInt(i128) else std.math.maxInt(u128);
            const cutoff = bound / 10;
            const lo = try b.constU64(@truncate(cutoff));
            const hi = try b.constU64(@truncate(cutoff >> 64));
            const tail = try b.add(try b.constU64(@intCast(bound % 10)), minus);
            const low_ok = try b.select(.u64, try b.cmp(.cmp_eq, prev, lo), try b.cmp(.cmp_ule, digit, tail), try b.cmp(.cmp_ult, prev, lo));
            break :blk try b.select(.u64, try b.cmp(.cmp_eq, upper, hi), low_ok, try b.cmp(.cmp_ult, upper, hi));
        } else blk: {
            const bits = self.tctx.layoutOf(ty).size * 8 - @as(u32, @intFromBool(signed));
            const max = try b.add(try b.constU64(@as(u64, std.math.maxInt(u64)) >> @intCast(64 - bits)), minus);
            break :blk try b.cmp(.cmp_ule, prev, try b.udiv(try b.sub(max, digit), radix));
        };
        const valid_digit = try b.cmp(.cmp_ult, digit, radix);
        try b.writeVar(failure, head, try b.select(.u64, valid_digit, try b.add(try b.constU64(2), minus), one));
        try b.branch(try b.bitAnd(valid_digit, fits), advance, fail);

        b.switchToBlock(advance);
        try b.sealBlock(advance);
        const product = try b.mul(prev, radix);
        const value = try b.add(product, digit);
        const next_high = if (wide) try b.add(try b.add(try b.mul(upper, radix), try b.umulh(prev, radix)), try b.addsC(product, digit)) else zero;
        if (wide) try b.writeVar(high, advance, next_high);
        const next = try b.add(i, one);
        try b.writeVar(acc, advance, value);
        try b.writeVar(pos, advance, next);
        try b.branch(try b.cmp(.cmp_ult, next, input.len), head, ok);
        try b.sealBlock(head);

        b.switchToBlock(ok);
        try b.sealBlock(ok);
        try b.store64(slot, zero, 0);
        try b.store64(slot, if (signed) try b.select(.u64, minus, try b.sub(zero, value), value) else value, 8);
        if (wide) {
            const neg_high = try b.sub(try b.sub(zero, next_high), try b.subsB(zero, value));
            try b.store64(slot, try b.select(.u64, minus, neg_high, next_high), 16);
        }
        try b.jump(done);
        b.switchToBlock(fail);
        try b.sealBlock(fail);
        try b.store64(slot, one, 0);
        try b.store64(slot, try b.readVar(failure, fail), 8);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
    }

    fn resolveTypeSpan(self: *FnLowerer, start: u32, end: u32) Allocator.Error!TypeId {
        return withSyntax(self.ws, self.file_id, self.macro_ast, typeck.resolveTypePathTokens, .{
            self.gpa, self.ws, self.res, self.tctx, self.file_id, start, end, &self.subst,
        });
    }

    fn isBorrowedPathConstructor(owner: []const u8, name: []const u8) bool {
        if (std.mem.eql(u8, owner, "OsStr")) return std.mem.eql(u8, name, "from_bytes") or std.mem.eql(u8, name, "new");
        return std.mem.eql(u8, owner, "Path") and std.mem.eql(u8, name, "new");
    }

    fn borrowedPath(self: *FnLowerer, input: Val) !Val {
        var view = try self.coerceToByteSlice(input);
        view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
        return view;
    }

    fn newMutex(self: *FnLowerer, value: Val) !Val {
        const ty = try self.tctx.internMutex(self.gpa, value.ty);
        const layout = self.tctx.layoutOf(ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.b.store64(slot, try self.b.constU64(0), 0);
        try self.emitStoreTyped(slot, 8, value.ty, value);
        return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
    }

    fn lowerCall(self: *FnLowerer, call_node: NodeIndex, callee_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const a = self.ast();
        const args = a.callArgs(call_node);
        if (a.nodes.items(.tag)[callee_node] != .expr_path) {
            // Parenthesized callable fields, e.g. (self.visitor)(entry).
            const callee = try self.loadThroughRefs(try self.lowerExpr(callee_node));
            if (callee.ty >= self.tctx.types.len) return error.UnsupportedConstruct;
            return switch (self.tctx.types.items(.tag)[callee.ty]) {
                .closure_ty => self.emitClosureCall(callee.ty, callee, args, hint_ty),
                .fn_ptr => self.emitFnPointerCall(callee, args),
                else => error.UnsupportedConstruct,
            };
        }

        const segs = self.collectPathSegments(a.nodes.items(.lhs)[callee_node], a.nodes.items(.rhs)[callee_node]);
        if (segs.len == 0) return error.UnknownFunction;

        const last_str = self.tokSlice(segs.toks[segs.len - 1]);

        if (segs.len >= 2 and args.len == 2 and std.mem.eql(u8, last_str, "fmt")) {
            const trait_name = self.tokSlice(segs.toks[segs.len - 2]);
            if (std.mem.eql(u8, trait_name, "Display") or std.mem.eql(u8, trait_name, "Debug")) {
                const receiver = try self.lowerExpr(args[0]);
                const id = try self.formatMethod(self.tctx.derefAll(receiver.ty), trait_name);
                return self.emitDirectCall(id, receiver, args[1..]);
            }
        }
        if (args.len == 1) {
            if (self.parsePathTarget(callee_node, hint_ty)) |target| return self.parseValue(target, try self.lowerExpr(args[0]));
            const namespace = if (segs.len >= 2) self.tokSlice(segs.toks[segs.len - 2]) else "";
            if (segs.len >= 3 and std.mem.eql(u8, namespace, "Error")) {
                const module = self.tokSlice(segs.toks[segs.len - 3]);
                if (std.mem.eql(u8, module, "io") and std.mem.eql(u8, last_str, "from_raw_os_error")) {
                    const code = try self.lowerExprWithHint(args[0], typeck.TY_I32);
                    return .{ .kind = .scalar, .ty = try self.tctx.internIoError(self.gpa), .val = try self.toScalar(code) };
                }
                if (std.mem.eql(u8, module, "anyhow") and (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "from") or std.mem.eql(u8, last_str, "msg")))
                    return self.eraseError(try self.lowerExpr(args[0]), try self.tctx.internAnyhowError(self.gpa, self.ws));
            }
            if (std.mem.eql(u8, last_str, "new")) {
                if (std.mem.eql(u8, namespace, "Mutex")) {
                    const inner = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .mutex_ty)
                        self.tctx.types.items(.a)[hint_ty]
                    else
                        typeck.TY_ERROR;
                    return self.newMutex(try self.lowerExprWithHint(args[0], inner));
                }
                if (std.mem.eql(u8, namespace, "AtomicBool") or std.mem.eql(u8, namespace, "AtomicUsize")) {
                    const inner: TypeId = if (std.mem.eql(u8, namespace, "AtomicBool")) typeck.TY_BOOL else typeck.TY_USIZE;
                    const value = try self.lowerExprWithHint(args[0], inner);
                    const layout = self.tctx.layoutOf(inner);
                    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                    try self.emitStoreTyped(slot, 0, inner, value);
                    return .{ .kind = .agg_ptr, .ty = try self.tctx.internAtomic(self.gpa, inner), .val = slot };
                }
            }
            if (std.mem.eql(u8, namespace, "Cell") and std.mem.eql(u8, last_str, "new")) {
                const hinted = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .cell_ty;
                const value = try self.lowerExprWithHint(args[0], if (hinted) self.tctx.types.items(.a)[hint_ty] else typeck.TY_ERROR);
                const inner = if (hinted) self.tctx.types.items(.a)[hint_ty] else value.ty;
                const layout = self.tctx.layoutOf(inner);
                const slot = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
                try self.emitStoreTyped(slot, 0, inner, value);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internCell(self.gpa, inner), .val = slot };
            }
            if (std.mem.eql(u8, last_str, "black_box") and (segs.len == 1 or std.mem.eql(u8, namespace, "hint")))
                return self.lowerExprWithHint(args[0], hint_ty);
            if (std.mem.eql(u8, last_str, "B") and (segs.len == 1 or std.mem.eql(u8, namespace, "bstr"))) {
                const bytes = try self.coerceToByteSlice(try self.lowerExpr(args[0]));
                return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = bytes.val, .len = bytes.len };
            }
        }

        if (segs.len >= 2 and args.len == 1 and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "Cow")) {
            const owned = std.mem.eql(u8, last_str, "Owned");
            if (owned or std.mem.eql(u8, last_str, "Borrowed")) {
                const hinted = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .cow_ty;
                const source = try self.lowerExprWithHint(args[0], if (owned and hinted) try self.cowOwnedType(hint_ty) else typeck.TY_ERROR);
                const src_ty = self.tctx.derefAll(source.ty);
                const bytes = try self.coerceToByteSlice(source);
                const src_tag = self.tctx.types.items(.tag)[src_ty];
                if (owned and src_tag != .string_ty and src_tag != .vec_ty) return error.UnsupportedConstruct;
                const elem = if (src_tag == .string_ty or src_ty == typeck.TY_STR) typeck.TY_STR else self.tctx.sliceElemType(bytes.ty) orelse typeck.TY_U8;
                const cow_ty = if (hinted) hint_ty else try self.tctx.internCow(self.gpa, elem);
                const slot = try self.emitEntryAlloca(32, 8);
                try self.b.store64(slot, try self.b.constU64(@intFromBool(owned)), 0);
                try self.b.store64(slot, bytes.val, 8);
                try self.b.store64(slot, bytes.len, 16);
                try self.b.store64(slot, if (owned) try self.b.load64(source.val, 16) else try self.b.constU64(0), 24);
                return .{ .kind = .agg_ptr, .ty = cow_ty, .val = slot };
            }
        }

        // 0. Invoking a local closure variable (`append(i, dst)`, `name_to_index(name)`, `matched(m)`)!
        if (segs.len == 1) {
            const sym = try self.ws.interner.intern(self.gpa, last_str);
            if (self.lookupLocal(sym)) |loc| {
                const deref_ty = self.tctx.derefAll(loc.ty);
                if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .fn_ptr) {
                    const ptr = try self.loadThroughRefs(try self.readLocal(loc));
                    return self.emitFnPointerCall(ptr, args);
                }
                if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .closure_ty) {
                    const env_val = try self.loadThroughRefs(try self.readLocal(loc));
                    return self.emitClosureCall(deref_ty, env_val, args, hint_ty);
                }
            }
        }

        // 1. Built-in `Some(v)`, `Ok(v)`, `Err(e)`
        if (std.mem.eql(u8, last_str, "Some") and args.len == 1) {
            const inner_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                typeck.TY_ERROR;
            const iv = try self.lowerExprWithHint(args[0], inner_hint);
            return self.emitOptionSome(iv, hint_ty);
        }
        if (std.mem.eql(u8, last_str, "Ok") and args.len == 1) {
            const ok_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                typeck.TY_ERROR;
            const ov = try self.lowerExprWithHint(args[0], ok_hint);
            return self.emitResultOk(ov, hint_ty);
        }
        if (std.mem.eql(u8, last_str, "Err") and args.len == 1) {
            const err_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                self.tctx.types.items(.b)[hint_ty]
            else
                typeck.TY_ERROR;
            const ev = try self.lowerExprWithHint(args[0], err_hint);
            return self.emitResultErr(ev, hint_ty);
        }

        if (segs.len >= 2) {
            const owner_tok = segs.toks[segs.len - 2];
            const owner = self.tokSlice(owner_tok);
            if (args.len == 1 and std.mem.eql(u8, owner, "thread") and std.mem.eql(u8, last_str, "spawn")) {
                // Capture now. A single-field handle has the closure environment's
                // layout and keeps deferred execution distinct from calling FnOnce.
                const task = try self.lowerExpr(args[0]);
                if (self.tctx.types.items(.tag)[task.ty] != .closure_ty) return error.UnsupportedConstruct;
                const marker = try self.ws.interner.intern(self.gpa, "std::thread::JoinHandle");
                const handle = try self.tctx.createAnonStruct(self.gpa, marker, &.{.empty}, &.{task.ty});
                return .{ .kind = .agg_ptr, .ty = handle, .val = task.val };
            }
            if (args.len == 0 and std.mem.eql(u8, owner, "Default") and std.mem.eql(u8, last_str, "default"))
                return self.emitDefaultValue(hint_ty);
            if (args.len == 1 and std.mem.eql(u8, owner, "array") and std.mem.eql(u8, last_str, "from_fn"))
                return self.lowerArrayTransform(null, args[0], hint_ty);
            const map_ctor = std.mem.eql(u8, owner, "BTreeMap") or std.mem.eql(u8, owner, "HashMap");
            const set_ctor = std.mem.eql(u8, owner, "BTreeSet") or std.mem.eql(u8, owner, "HashSet");
            if (args.len == 0 and ((std.mem.eql(u8, last_str, "new") and (map_ctor or set_ctor)) or
                (std.mem.eql(u8, last_str, "default") and (map_ctor or set_ctor))))
            {
                var ty = hint_ty;
                if (owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt) {
                    ty = try self.resolveTypeSpan(owner_tok, segs.toks[segs.len - 1] - 1);
                }
                if (ty < self.tctx.types.len and (self.tctx.types.items(.tag)[ty] == .map_ty or self.tctx.types.items(.tag)[ty] == .set_ty))
                    return self.emitDefaultValue(ty);
                if (ty == typeck.TY_ERROR and map_ctor)
                    return self.newBuffer(try self.tctx.internMap(self.gpa, typeck.TY_ERROR, typeck.TY_ERROR));
                if (ty == typeck.TY_ERROR and set_ctor)
                    return self.newBuffer(try self.tctx.internSet(self.gpa, typeck.TY_ERROR));
            }
            if (std.mem.eql(u8, owner, "Vec") and (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "with_capacity"))) {
                var elem: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty) self.tctx.types.items(.a)[hint_ty] else typeck.TY_ERROR;
                if (owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt) {
                    const close = segs.toks[segs.len - 1] - 2;
                    const end = close + @as(u32, @intFromBool(self.lexed().tokens.items(.tag)[close] == .shr));
                    elem = try self.resolveTypeSpan(owner_tok + 3, end);
                    if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
                }
                var vec = try self.newVec(elem);
                if (args.len == 1) {
                    const stride = try self.reserveVec(vec, elem, try self.toScalar(try self.lowerExpr(args[0])));
                    if (elem == typeck.TY_ERROR) vec.pending_stride = .{ .reserve = stride };
                }
                return vec;
            }
            if (args.len == 1 and std.mem.eql(u8, owner, "Vec") and
                (std.mem.eql(u8, last_str, "from") or std.mem.eql(u8, last_str, "from_slice")))
                return self.copyBuffer(try self.tctx.internVec(self.gpa, typeck.TY_U8), try self.lowerExpr(args[0]));
            if (args.len == 1 and std.mem.eql(u8, last_str, "unescape_bytes") and
                (std.mem.eql(u8, owner, "Vec") or std.mem.eql(u8, owner, "ByteVec")))
                return self.transformBytes(.bstr_unescape, try self.lowerExpr(args[0]));
            if (std.mem.eql(u8, owner, "Arc") and args.len == 1 and
                (std.mem.eql(u8, last_str, "clone") or std.mem.eql(u8, last_str, "make_mut")))
            {
                const arg = try self.lowerExpr(args[0]);
                const box_ty = self.tctx.derefType(arg.ty);
                const make_mut = std.mem.eql(u8, last_str, "make_mut");
                const ref_tag = self.tctx.types.items(.tag)[arg.ty];
                if ((ref_tag != .ref_mut and (make_mut or ref_tag != .ref_imm)) or
                    self.tctx.types.items(.tag)[box_ty] != .box_ty) return error.UnsupportedConstruct;
                const old_ptr = try self.b.load64(arg.val, 0);
                if (!make_mut) return .{ .kind = .scalar, .ty = box_ty, .val = old_ptr };

                const inner_ty = self.tctx.derefType(box_ty);
                const inner = try self.emitLoadTyped(old_ptr, 0, inner_ty);
                const cloned = try self.emitDeepClone(inner, inner_ty);
                const size = @max(self.tctx.layoutOf(inner_ty).size, 8);
                const new_ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(size)});
                try self.emitStoreTyped(new_ptr, 0, inner_ty, cloned);
                try self.b.store64(arg.val, new_ptr, 0);
                return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner_ty, true), .val = new_ptr };
            }
            if ((std.mem.eql(u8, owner, "Box") or std.mem.eql(u8, owner, "Arc")) and std.mem.eql(u8, last_str, "new") and args.len == 1) {
                const inner_hint: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .box_ty)
                    self.tctx.types.items(.a)[hint_ty]
                else
                    typeck.TY_ERROR;
                var iv = try self.lowerExprWithHint(args[0], inner_hint);
                if (self.isBoxedError(hint_ty)) return self.boxErrorMessage(hint_ty, iv);
                // A local adapter handle cannot escape its SSA frame in a box.
                if (self.tctx.types.items(.tag)[inner_hint] == .vec_ty and self.tctx.types.items(.b)[inner_hint] == 1) {
                    iv = try self.iteratorArgument(iv, self.bufferElem(inner_hint));
                    if (iv.ty != inner_hint) return error.UnsupportedConstruct;
                }
                // Keep concrete closure identity until a trait-object coercion.
                // A dyn layout cannot hold an arbitrary inline environment.
                const inner_ty = if (self.tctx.types.items(.tag)[iv.ty] == .closure_ty or inner_hint == typeck.TY_ERROR) iv.ty else inner_hint;
                const layout = self.tctx.layoutOf(inner_ty);
                const heap_ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(@max(layout.size, 8))});
                try self.emitStoreTyped(heap_ptr, 0, inner_ty, iv);
                return .{ .kind = .scalar, .ty = try self.tctx.internBox(self.gpa, inner_ty), .val = heap_ptr };
            }
            if (args.len == 0 and std.mem.eql(u8, owner, "Instant") and std.mem.eql(u8, last_str, "now"))
                return .{ .kind = .scalar, .ty = typeck.TY_INSTANT, .val = try self.nowNanos() };
            if (std.mem.eql(u8, owner, "Duration")) {
                if (try self.durationConstructor(last_str, args)) |duration| return duration;
            }
            if (args.len == 1 and isBorrowedPathConstructor(owner, last_str))
                return self.borrowedPath(try self.lowerExpr(args[0]));
            if (std.mem.eql(u8, owner, "String") or std.mem.eql(u8, owner, "OsString") or std.mem.eql(u8, owner, "PathBuf")) {
                const string = if (std.mem.eql(u8, owner, "String")) try self.tctx.internString(self.gpa) else try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, owner));
                if (std.mem.eql(u8, last_str, "new")) return self.newBuffer(string);
                if (args.len == 1 and std.mem.eql(u8, last_str, "from")) return self.copyBuffer(string, try self.lowerExpr(args[0]));
                if (args.len == 1 and ((std.mem.eql(u8, owner, "String") and std.mem.eql(u8, last_str, "from_utf8_unchecked")) or
                    (std.mem.eql(u8, owner, "OsString") and std.mem.eql(u8, last_str, "from_vec"))))
                {
                    // Only String requires a UTF-8 guarantee. Both conversions move the buffer.
                    const bytes_ty = try self.tctx.internVec(self.gpa, typeck.TY_U8);
                    const vec = try self.lowerExprWithHint(args[0], bytes_ty);
                    if (vec.ty != bytes_ty or vec.kind != .agg_ptr) return error.UnsupportedConstruct;
                    return .{ .kind = .agg_ptr, .ty = string, .val = vec.val };
                }
                if (args.len == 1 and std.mem.eql(u8, owner, "String") and std.mem.eql(u8, last_str, "from_utf8_lossy"))
                    return self.lossyUtf8(try self.coerceToByteSlice(try self.lowerExpr(args[0])));
                if (args.len == 1 and std.mem.eql(u8, owner, "String") and std.mem.eql(u8, last_str, "from_utf8")) {
                    const bytes_ty = try self.tctx.internVec(self.gpa, typeck.TY_U8);
                    const vec = try self.lowerExprWithHint(args[0], bytes_ty);
                    if (vec.ty != bytes_ty or vec.kind != .agg_ptr) return error.UnsupportedConstruct;
                    const bytes = try self.coerceToByteSlice(vec);
                    const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ bytes.val, bytes.len });
                    const slot = try self.emitEntryAlloca(32, 8);
                    try self.b.store64(slot, try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0)), 0);
                    // Both variants own the original allocation, including its capacity.
                    try self.b.store64(slot, bytes.val, 8);
                    try self.b.store64(slot, bytes.len, 16);
                    try self.b.store64(slot, try self.b.load64(vec.val, 16), 24);
                    const failure = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "FromUtf8Error"));
                    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, string, failure), .val = slot };
                }
            }
        }

        const size_of = std.mem.eql(u8, last_str, "size_of");
        // Only the final path segment supplies generic arguments to the callee.
        const path_end = a.nodes.items(.rhs)[callee_node];
        const path_lt = segs.toks[segs.len - 1] + 2;
        const path_tags = self.lexed().tokens.items(.tag);
        const path_turbofish: ?[2]u32 = if (path_lt + 2 < path_end and path_end <= path_tags.len and
            path_tags[path_lt - 1] == .colon_colon and path_tags[path_lt] == .lt and
            (path_tags[path_end - 1] == .gt or path_tags[path_end - 1] == .shr))
            .{ path_lt + 1, path_end - 1 }
        else
            null;
        if (args.len == 0 and segs.len >= 2 and std.mem.eql(u8, last_str, "channel") and
            std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mpsc"))
        {
            const span = path_turbofish orelse return error.UnsupportedConstruct;
            const elem = try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1]);
            if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
            // The deferred consumer sees the shared Vec header even after reserve
            // relocates its backing storage. The fourth word records receiver drop.
            const queue = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(32)});
            const zero = try self.b.constU64(0);
            for (0..4) |i| try self.b.store64(queue, zero, @intCast(i * 8));
            const ptr = try self.tctx.internPtr(self.gpa, try self.tctx.internVec(self.gpa, elem), true);
            var ends: [2]Val = undefined;
            for (&ends, [_][]const u8{ "$mpsc::Sender", "$mpsc::Receiver" }) |*end, name| {
                const sym = try self.ws.interner.intern(self.gpa, name);
                const ty = try self.tctx.createAnonStruct(self.gpa, sym, &.{sym}, &.{ptr});
                end.* = .{ .kind = .agg_ptr, .ty = ty, .val = try self.emitEntryAlloca(8, 8) };
                try self.b.store64(end.val, queue, 0);
            }
            return self.tuplePair(ends[0], ends[1]);
        }
        if (args.len == 1 and std.mem.eql(u8, last_str, "drop") and a.nodes.items(.tag)[args[0]] == .expr_path) {
            if (self.lookupLocal(try self.localPathSym(args[0]))) |loc| {
                if (self.tctx.structNameSym(loc.ty)) |sym| {
                    const name = self.ws.interner.get(sym);
                    if (std.mem.eql(u8, name, "$mpsc::Receiver") or std.mem.eql(u8, name, "$mpsc::Sender")) {
                        const end = try self.readLocal(loc);
                        if (std.mem.eql(u8, name, "$mpsc::Receiver"))
                            try self.b.store64(try self.b.load64(end.val, 0), try self.b.constU64(1), 24);
                        try self.b.store64(end.val, try self.b.constU64(0), 0);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    }
                }
            }
        }
        if (args.len == 0 and (size_of or std.mem.eql(u8, last_str, "align_of"))) {
            if (path_turbofish) |span| {
                const target_ty = try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1]);
                if (target_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
                const layout = self.tctx.layoutOf(target_ty);
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(if (size_of) layout.size else layout.@"align") };
            }
        }

        // 3. Built-in `std::slice::from_ref(x)` -> `&[T]` with len = 1!
        if (std.mem.eql(u8, last_str, "from_ref") and args.len == 1) {
            const v = try self.lowerExpr(args[0]);
            const elem_ty = self.tctx.derefType(v.ty);
            const sl_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem_ty), false);
            return .{ .kind = .slice, .ty = sl_ty, .val = try self.toScalar(v), .len = try self.b.constU64(1) };
        }

        // 4. Built-in `std::str::from_utf8(bytes)` -> `Result<&str, u64>` (RFC 3629 UTF-8 validated!)
        if (std.mem.eql(u8, last_str, "from_utf8") and args.len == 1) {
            const bv = try self.coerceToByteSlice(try self.lowerExpr(args[0]));
            const detail = try self.b.call(try self.helper(.utf8_error), .u64, &.{ bv.val, bv.len });
            const is_valid = try self.b.cmp(.cmp_eq, detail, try self.b.constU64(std.math.maxInt(u64)));
            const err_ty = try self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "Utf8Error"));
            const str_ref_ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            const res_ty = try self.tctx.internResult(self.gpa, str_ref_ty, err_ty);
            const slot = try self.emitEntryAlloca(24, 8);
            // Result tag: 0 = Ok, 1 = Err
            const tag_v = try self.b.cmp(.cmp_eq, is_valid, try self.b.constU64(0));
            try self.b.store64(slot, tag_v, 0);
            try self.b.store64(slot, try self.b.select(.u64, is_valid, bv.val, detail), 8);
            try self.b.store64(slot, bv.len, 16);
            return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
        }

        if (segs.len >= 2) {
            const ns = self.tokSlice(segs.toks[segs.len - 2]);
            if (std.mem.eql(u8, ns, "fs")) {
                const directory = std.mem.eql(u8, last_str, "read_dir");
                if (args.len == 1 and (directory or std.mem.eql(u8, last_str, "metadata"))) {
                    return self.fsQuery(try self.coerceToByteSlice(try self.lowerExpr(args[0])), directory);
                }
                const as_string = std.mem.eql(u8, last_str, "read_to_string");
                if (args.len == 1 and (as_string or std.mem.eql(u8, last_str, "read"))) {
                    return self.lowerFsRead(try self.coerceToByteSlice(try self.lowerExpr(args[0])), as_string);
                }
                if (args.len == 2 and std.mem.eql(u8, last_str, "write")) {
                    const path = try self.coerceToByteSlice(try self.lowerExpr(args[0]));
                    return self.lowerWrite(path, try self.coerceToByteSlice(try self.lowerExpr(args[1])));
                }
            }
            if (args.len == 0 and std.mem.eql(u8, ns, "io")) {
                const stderr = std.mem.eql(u8, last_str, "stderr");
                if (stderr or std.mem.eql(u8, last_str, "stdout"))
                    return self.ioObject(&self.out.output_stream_ty, "__Output", &.{"fd"}, &.{try self.b.constU64(if (stderr) 2 else 1)});
            }
            const os_args = std.mem.eql(u8, last_str, "args_os");
            if (args.len == 0 and std.mem.eql(u8, ns, "env") and (os_args or std.mem.eql(u8, last_str, "args"))) {
                const g = try self.b.globalAddr(0);
                const argc = try self.b.load64(g, 0);
                const argv = try self.b.load64(g, 8);
                return self.ioObject(if (os_args) &self.out.args_os_iter_ty else &self.out.args_iter_ty, if (os_args) "__ArgsOs" else "__Args", &.{ "argc", "argv", "idx" }, &.{ argc, argv, try self.b.constU64(0) });
            }
        }

        const matches = std.mem.eql(u8, last_str, "memchr_iter");
        if (args.len == 2 and (matches or std.mem.eql(u8, last_str, "memchr"))) {
            const needle = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_U8));
            const hay = try self.coerceToByteSlice(try self.lowerExpr(args[1]));
            if (matches) return self.ioObject(&self.out.byte_matches_ty, "__ByteMatches", &.{ "ptr", "needle", "len" }, &.{ hay.val, needle, hay.len });
            return self.bytePosition(hay, needle, false);
        }

        // 6. Built-in SFI 4 GiB `uxtw` memory intrinsics
        if (std.mem.eql(u8, last_str, "sfi_load8") and args.len == 1) {
            const idx = try self.toScalar(try self.lowerExpr(args[0]));
            return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.sfiLoad8(idx) };
        }
        if (std.mem.eql(u8, last_str, "sfi_store8") and args.len == 2) {
            const idx = try self.toScalar(try self.lowerExpr(args[0]));
            const val = try self.toScalar(try self.lowerExpr(args[1]));
            try self.b.sfiStore8(idx, val);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (std.mem.eql(u8, last_str, "sfi_load64") and args.len == 1) {
            const idx = try self.toScalar(try self.lowerExpr(args[0]));
            return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.sfiLoad64(idx) };
        }
        if (std.mem.eql(u8, last_str, "sfi_store64") and args.len == 2) {
            const idx = try self.toScalar(try self.lowerExpr(args[0]));
            const val = try self.toScalar(try self.lowerExpr(args[1]));
            try self.b.sfiStore64(idx, val);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (std.mem.eql(u8, last_str, "blaze_syscall") and args.len >= 1) {
            const num_txt = self.tokSlice(self.ast().nodes.items(.main_tok)[args[0]]);
            const sys_num: u32 = @intCast(typeck.parseRustInt(num_txt) orelse 1);
            var sargs: [6]ValueId = undefined;
            const n_sargs = @min(args.len - 1, 6);
            for (0..n_sargs) |si| {
                sargs[si] = try self.toScalar(try self.lowerExpr(args[si + 1]));
            }
            const rv = try self.b.syscall(sys_num, sargs[0..n_sargs]);
            return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = rv };
        }

        if (segs.len >= 2 and args.len == 2 and std.mem.eql(u8, last_str, "from_str_radix")) {
            if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 2]))) |pty| {
                if (self.tctx.isInt(pty) and !self.tctx.isInt128(pty)) {
                    const input = try self.coerceToByteSlice(try self.lowerExpr(args[0]));
                    return self.parseInteger(pty, input, try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_U32)));
                }
            }
        }

        // Use the same lowering for u128::checked_mul(a, b) and a.checked_mul(b).
        if (segs.len >= 2 and (args.len == 2 or (args.len == 1 and
            (std.mem.eql(u8, last_str, "to_le_bytes") or std.mem.eql(u8, last_str, "to_be_bytes")))))
        {
            if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 2]))) |pty| {
                if (self.tctx.isInt128(pty)) {
                    const lhs = try self.widen(try self.lowerExprWithHint(args[0], pty), pty);
                    return (try self.integerMethod(lhs, last_str, args[1..])) orelse error.UnsupportedConstruct;
                }
            }
        }

        // 7. Built-in `usize::from(x)` / `u64::from(x)` / `i64::from(x)` & `from_le_bytes` / `from_be_bytes`!
        if (segs.len >= 2 and args.len == 1) {
            const ty_name = self.tokSlice(segs.toks[segs.len - 2]);
            if (std.mem.eql(u8, ty_name, "ExitCode") and std.mem.eql(u8, last_str, "from"))
                return self.convertPrimitive(try self.lowerExprWithHint(args[0], typeck.TY_U8), typeck.TY_U8);
            if (primitiveFromName(ty_name)) |pty| {
                if (std.mem.eql(u8, last_str, "from")) return self.convertPrimitive(try self.lowerExpr(args[0]), pty);
                if (self.tctx.isInt(pty) and std.mem.eql(u8, last_str, "try_from"))
                    return self.tryFromInteger(try self.lowerExpr(args[0]), pty);
                const is_le = std.mem.eql(u8, last_str, "from_le_bytes");
                const is_be = std.mem.eql(u8, last_str, "from_be_bytes");
                if (is_le or is_be) {
                    const n_bytes = self.tctx.layoutOf(pty).size;
                    const arr_ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, n_bytes);
                    const arr_v = try self.lowerExprWithHint(args[0], arr_ty);
                    const ptr = try self.toScalar(arr_v);
                    if (self.tctx.isInt128(pty)) {
                        var lo = try self.b.constU64(0);
                        var hi = try self.b.constU64(0);
                        var bi: u32 = 0;
                        while (bi < 16) : (bi += 1) {
                            const byte_v = try self.b.load8(ptr, bi);
                            const logical = if (is_le) bi else 15 - bi;
                            const shift_amt: u64 = @as(u64, logical & 7) * 8;
                            const shifted = if (shift_amt == 0) byte_v else try self.b.shl(byte_v, try self.b.constU64(shift_amt));
                            if (logical < 8) lo = try self.b.bitOr(lo, shifted) else hi = try self.b.bitOr(hi, shifted);
                        }
                        return pair128(pty, lo, hi);
                    }
                    var acc = try self.b.constU64(0);
                    var bi: u32 = 0;
                    while (bi < n_bytes) : (bi += 1) {
                        const byte_v = try self.b.load8(ptr, bi);
                        const shift_amt: u64 = if (is_le) @as(u64, bi) * 8 else @as(u64, n_bytes - 1 - bi) * 8;
                        const shifted = if (shift_amt == 0) byte_v else try self.b.shl(byte_v, try self.b.constU64(shift_amt));
                        acc = try self.b.bitOr(acc, shifted);
                    }
                    if (self.tctx.isSigned(pty)) acc = try self.signExtendFromType(acc, pty);
                    return .{ .kind = .scalar, .ty = pty, .val = acc };
                }
            }
        }

        // 8. Tuple struct constructor `ByteSet([0; 4])` / `BitSet([0; 4])` / `LineTerminator(...)` / `NoCaptures(())`!
        if (segs.len == 1) {
            const ctor_sym = try self.ws.interner.intern(self.gpa, last_str);
            const sty = if (std.mem.eql(u8, last_str, "Self"))
                self.self_ty
            else if (self.res.scopedType(self.scope, ctor_sym) orelse self.res.lookupType(ctor_sym)) |type_item| blk: {
                // Use the instantiated layout for named tuple constructors inside generic impls.
                for ([_]TypeId{ hint_ty, self.self_ty }) |candidate| {
                    if (candidate < self.tctx.types.len and self.tctx.types.items(.tag)[candidate] == .struct_ty and
                        self.tctx.structs.items(.item_id)[self.tctx.types.items(.a)[candidate]] == type_item)
                        break :blk candidate;
                }
                break :blk self.tctx.item_to_type.get(type_item) orelse typeck.TY_ERROR;
            } else typeck.TY_ERROR;
            if (sty < self.tctx.types.len and self.tctx.types.items(.tag)[sty] == .struct_ty) {
                const layout = self.tctx.layoutOf(sty);
                const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                for (args, 0..) |arg_node, idx| {
                    const floc = self.tctx.lookupStructFieldByIndex(sty, @intCast(idx)) orelse return error.UnsupportedConstruct;
                    const av = try self.lowerExprWithHint(arg_node, floc.ty);
                    try self.emitStoreTyped(slot, floc.offset, floc.ty, av);
                }
                return .{ .kind = .agg_ptr, .ty = sty, .val = slot };
            }
        }

        // 9. Enum variant constructor `Enum::Variant(args...)` (e.g. `LineTerminatorImp::Byte(b)`, `Ref::Number(i)`, `LineMatchKind::Confirmed(pos)`)!
        if (segs.len >= 2) {
            const enum_str = self.tokSlice(segs.toks[segs.len - 2]);
            const enum_sym = try self.ws.interner.intern(self.gpa, enum_str);
            if (self.res.lookupType(enum_sym)) |type_item| {
                if (self.tctx.item_to_type.get(type_item)) |ety| {
                    if (ety < self.tctx.types.len and self.tctx.types.items(.tag)[ety] == .enum_ty) {
                        const var_sym = try self.ws.interner.intern(self.gpa, last_str);
                        if (self.tctx.lookupEnumVariant(ety, var_sym)) |vloc| {
                            return self.lowerVariantCall(ety, vloc, args);
                        }
                    }
                }
            }
        }

        // 10. Associated function call `Type::method(args...)` / `Self::method(args...)`!
        if (segs.len >= 2) {
            const owner_str = self.tokSlice(segs.toks[segs.len - 2]);
            const owner_sym: SymId = if (std.mem.eql(u8, owner_str, "Self"))
                self.tctx.structNameSym(self.self_ty) orelse .empty
            else
                try self.ws.interner.intern(self.gpa, owner_str);
            const meth_sym = try self.ws.interner.intern(self.gpa, last_str);
            if (owner_sym != .empty) {
                if (self.res.lookupMethodOrTraitDefault(owner_sym, meth_sym)) |meth_item| {
                    const owner_ty: TypeId = if (std.mem.eql(u8, owner_str, "Self"))
                        self.self_ty
                    else if (self.res.scopedType(self.scope, owner_sym) orelse self.res.lookupType(owner_sym)) |ti|
                        self.tctx.item_to_type.get(ti) orelse typeck.TY_ERROR
                    else
                        typeck.TY_ERROR;
                    // The method map stores only one item per name. Resolve overloaded
                    // From implementations against the actual argument, evaluated once.
                    if (args.len == 1 and std.mem.eql(u8, last_str, "from") and owner_ty != typeck.TY_ERROR) {
                        var count: usize = 0;
                        var is_from_impl = false;
                        for (self.res.from_methods.items) |item| {
                            if (self.res.items.items(.owner_type)[item] != owner_sym) continue;
                            count += 1;
                            if (item == meth_item) is_from_impl = true;
                        }
                        if (is_from_impl and count > 1) {
                            const source = try self.lowerExpr(args[0]);
                            return try self.callFromImpl(owner_sym, owner_ty, source) orelse error.UnknownFunction;
                        }
                    }
                    return self.emitGenericItemCall(meth_item, owner_ty, null, args, path_turbofish, hint_ty);
                }
                if (args.len == 0 and std.mem.eql(u8, last_str, "default")) {
                    // Resolve the owner just like a field type, preserving
                    // scoped imports and explicit generic arguments.
                    const owner_ty = if (std.mem.eql(u8, owner_str, "Self"))
                        self.self_ty
                    else
                        try self.resolveTypeSpan(segs.toks[0], segs.toks[segs.len - 1] - 1);
                    if (segs.toks[segs.len - 2] + 2 == segs.toks[segs.len - 1] and hint_ty < self.tctx.types.len and
                        self.tctx.types.items(.tag)[owner_ty] == self.tctx.types.items(.tag)[hint_ty] and
                        (std.mem.eql(u8, owner_str, "Vec") or std.mem.eql(u8, owner_str, "Option")))
                        return self.emitDefaultValue(hint_ty);
                    if (owner_ty != typeck.TY_ERROR) return self.emitDefaultValue(owner_ty);
                }
            }
        }

        // 11. Free function call (scoped via `use` imports first, then module/crate path, then global `fn_map`)!
        if (try self.resolveFreeFnItem(segs)) |fn_item| {
            return self.emitGenericItemCall(fn_item, typeck.TY_ERROR, null, args, path_turbofish, hint_ty);
        }
        if (segs.len == 1) {
            const sym = try self.ws.interner.intern(self.gpa, last_str);
            if (self.lookupLocal(sym) == null and self.lookupScopedConst(sym) == null) {
                if (self.lookupScopedEnumVariant(sym)) |found| return self.lowerVariantCall(found.enum_ty, found.vloc, args);
            }
        }

        // Resolve user functions first. mem::replace moves the old value out
        // before writing the replacement, including for indirect aggregates.
        if (args.len == 2 and std.mem.eql(u8, last_str, "replace") and (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem"))) {
            const dst = try self.lowerExpr(args[0]);
            if (self.tctx.types.items(.tag)[dst.ty] != .ref_mut or dst.kind != .scalar) return error.UnsupportedConstruct;
            const inner = self.tctx.types.items(.a)[dst.ty];
            const value = try self.lowerExprWithHint(args[1], inner);
            if (value.ty != inner) return error.UnsupportedConstruct;
            var old = try self.emitLoadTyped(dst.val, 0, inner);
            if (old.kind == .agg_ptr) {
                const layout = self.tctx.layoutOf(inner);
                old.val = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
                try self.emitCopyBytes(old.val, dst.val, layout.size);
            }
            try self.emitStoreTyped(dst.val, 0, inner, value);
            return old;
        }
        if (self.opts.print_error) {
            std.debug.print("  -> unknown call: {s} (segs={d}) in {s}\n", .{ last_str, segs.len, self.ws.interner.get(self.ws.files.items(.path)[self.file_id]) });
        }
        return error.UnknownFunction;
    }

    fn callFromImpl(self: *FnLowerer, target_sym: SymId, target_ty: TypeId, recv: Val) anyerror!?Val {
        const recv_is_str = self.tctx.derefAll(recv.ty) == typeck.TY_STR;
        var best_item: ?ItemId = null;
        for (self.res.from_methods.items) |from_item| {
            if (self.res.items.items(.owner_type)[from_item] != target_sym) continue;
            const fspec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, from_item, target_ty, @splat(typeck.TY_ERROR), @splat(0), true);
            if (fspec.param_len != 1) continue;
            const pty = fspec.params[0].ty;
            if (pty == recv.ty) {
                best_item = from_item;
                break;
            }
            if (best_item == null and (
                (self.tctx.derefAll(pty) == typeck.TY_STR and recv_is_str) or
                (self.tctx.isInt(pty) and self.tctx.isInt(recv.ty))))
            {
                best_item = from_item;
            }
        }
        if (best_item) |bi| {
            const callee_id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, bi, target_ty, @splat(typeck.TY_ERROR));
            const eval_recv = if (self.tctx.isInt(self.out.fn_specs.items[callee_id].params[0].ty) and self.tctx.isInt(recv.ty))
                Val{ .kind = .scalar, .ty = self.out.fn_specs.items[callee_id].params[0].ty, .val = try self.toScalar(recv) }
            else
                recv;
            return try self.emitPreEvaluatedCall(callee_id, null, &.{eval_recv});
        }
        return null;
    }

    fn lowerVariantCall(self: *FnLowerer, ty: TypeId, loc: typeck.EnumVariantLoc, args: []const NodeIndex) anyerror!Val {
        var values: [max_params]Val = undefined;
        if (args.len != loc.payload_tys.len or args.len > values.len) return error.UnsupportedConstruct;
        for (args, loc.payload_tys, 0..) |arg, pt, i| values[i] = try self.lowerExprWithHint(arg, pt);
        return self.emitEnumVariant(ty, loc, values[0..args.len]);
    }

    fn resolveFreeFnItem(self: *FnLowerer, segs: PathSegs) !?ItemId {
        if (segs.len == 1) {
            const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
            if (self.lookupBlockUse(sym)) |id| {
                return if (self.res.items.items(.kind)[id] == .fn_def) id else null;
            }
        }
        // Walk qualified module/crate path if `segs.len >= 2` (e.g. `grep_matcher::interpolate::interpolate`).
        if (segs.len >= 2) {
            var cur_scope: ?resolve.ScopeId = null;
            const first_str = self.tokSlice(segs.toks[0]);
            var start_idx: usize = 0;
            if (std.mem.eql(u8, first_str, "crate")) {
                const cid = self.ws.files.items(.crate_id)[self.file_id];
                const root_fi = self.ws.crates.items(.root_file)[cid];
                if (root_fi != workspace.NONE and root_fi < self.res.file_scopes.items.len) {
                    cur_scope = self.res.file_scopes.items[root_fi];
                }
                start_idx = 1;
            } else {
                const first_sym = try self.ws.interner.intern(self.gpa, first_str);
                if (self.lookupBlockUse(first_sym)) |id| {
                    cur_scope = self.res.mod_scopes.get(id) orelse return null;
                    start_idx = 1;
                } else if (self.res.crate_scopes.get(first_sym)) |cs| {
                    cur_scope = cs;
                    start_idx = 1;
                } else {
                    const my_scope = self.res.file_scopes.items[self.file_id];
                    if (self.res.lookupInScope(self.scope, first_sym) orelse self.res.lookupInScope(my_scope, first_sym)) |m_item| {
                        if (self.res.mod_scopes.get(m_item)) |ms| {
                            cur_scope = ms;
                            start_idx = 1;
                        }
                    }
                }
            }
            var si = start_idx;
            while (si + 1 < segs.len) : (si += 1) {
                const sc = cur_scope orelse break;
                const s_sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[si]));
                if (self.res.lookupInScope(sc, s_sym)) |m_item| {
                    if (self.res.mod_scopes.get(m_item)) |ms| {
                        cur_scope = ms;
                    } else break;
                } else break;
            }
            if (cur_scope) |sc| {
                const leaf_sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 1]));
                if (self.res.lookupInScope(sc, leaf_sym)) |item| {
                    if (self.res.items.items(.kind)[item] == .fn_def) return item;
                    // A module and a re-exported function may share a name.
                    // Recover the value namespace from the declaring imports
                    // when the scope's single binding represents the module.
                    if (self.res.mod_scopes.contains(item)) {
                        const file = self.res.items.items(.file_id)[item];
                        if (self.res.file_scopes.items[file] == sc) {
                            const tree = &self.ws.files.items(.ast)[file];
                            var aliases: resolve.UseAliases = .empty;
                            defer aliases.deinit(self.gpa);
                            var globs: std.ArrayListUnmanaged(ItemId) = .empty;
                            defer globs.deinit(self.gpa);
                            for (tree.rootItems()) |node| {
                                if (tree.nodes.items(.tag)[node] != .item_use) continue;
                                try resolve.collectBlockUse(self.gpa, self.ws, self.res, file, sc, tree.nodes.items(.lhs)[node], tree.nodes.items(.rhs)[node], &aliases, &globs);
                            }
                            for (aliases.items) |alias| {
                                if (alias.name == leaf_sym and self.res.items.items(.kind)[alias.item] == .fn_def) return alias.item;
                            }
                        }
                        return null;
                    }
                }
            }
        }

        // Lookup in current module scope FIRST (crucial when sibling mods like `mod arm` and `mod x86`
        // define same-named helpers `gate`, `reject`, etc.), then file scope, then global `fn_map`.
        const leaf_sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 1]));
        if (self.scope != 0) {
            if (self.res.lookupInScope(self.scope, leaf_sym)) |item| {
                if (self.res.items.items(.kind)[item] == .fn_def) return item;
            }
        }
        if (self.file_id < self.res.file_scopes.items.len) {
            const fscope = self.res.file_scopes.items[self.file_id];
            if (self.res.lookupInScope(fscope, leaf_sym)) |item| {
                if (self.res.items.items(.kind)[item] == .fn_def) return item;
            }
        }
        return self.res.lookupFn(leaf_sym);
    }

    fn emitClosureCall(self: *FnLowerer, closure_ty: TypeId, env_val: Val, arg_nodes: []const NodeIndex, hint_ty: TypeId) anyerror!Val {
        const closure_id = self.tctx.types.items(.a)[closure_ty];
        var eval_args: [max_params]Val = undefined;
        var arg_tys: [max_params]TypeId = undefined;
        if (arg_nodes.len >= max_params) return error.TooManyParams;
        const n_args = arg_nodes.len;
        if (self.out.closures.items[closure_id].parse_target) |target| {
            if (n_args != 1) return error.UnsupportedConstruct;
            return self.parseValue(target, try self.lowerExpr(arg_nodes[0]));
        }
        // Resolve annotations before evaluating arguments, which may append
        // nested closures and invalidate pointers into the closure table.
        const crec = &self.out.closures.items[closure_id];
        const ast_c = crec.macro_ast orelse &self.ws.files.items(.ast)[crec.file_id];
        const info = ast_c.closureInfo(crec.node);
        if (info.param_count != n_args) return error.UnsupportedConstruct;
        for (0..n_args) |i| {
            const annotation = info.param_pairs[2 * i + 1];
            arg_tys[i] = if (annotation == parser.null_node) typeck.TY_ERROR else try withSyntax(
                self.ws,
                crec.file_id,
                crec.macro_ast,
                resolveLowerType,
                .{ self.gpa, self.ws, self.res, self.tctx, crec.file_id, annotation, &crec.subst },
            );
        }
        for (arg_nodes, 0..) |node, i| {
            const expected = arg_tys[i];
            const value = try self.lowerExprWithHint(node, expected);
            if (expected == typeck.TY_ERROR) {
                eval_args[i] = value;
                arg_tys[i] = value.ty;
            } else {
                eval_args[i] = try self.coercePair(value, expected);
            }
        }
        const ret_ty = try self.inferClosureRetType(closure_id, arg_tys[0..n_args], hint_ty);
        const callee_id = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, closure_id, arg_tys[0..n_args], ret_ty);
        return self.emitPreEvaluatedCall(callee_id, env_val, eval_args[0..n_args]);
    }

    /// Infers concrete return type of a monomorphized closure before creating its SSA `FnAbi`.
    fn inferClosureRetType(self: *FnLowerer, closure_id: u32, arg_tys: []const TypeId, hint_ty: TypeId) anyerror!TypeId {
        const crec = &self.out.closures.items[closure_id];
        if (crec.parse_target) |target| return self.tctx.internResult(self.gpa, target, try self.parseErrorType(target));
        const c_ast = crec.macro_ast orelse &self.ws.files.items(.ast)[crec.file_id];
        const cinfo = c_ast.closureInfo(crec.node);

        if (cinfo.ret_ty != parser.null_node) {
            return withSyntax(self.ws, crec.file_id, crec.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, crec.file_id, cinfo.ret_ty, &crec.subst });
        }
        if (hint_ty != typeck.TY_ERROR and hint_ty != typeck.TY_VOID) return hint_ty;

        var bindings: std.ArrayListUnmanaged(InferredBinding) = .empty;
        defer bindings.deinit(self.gpa);
        for (arg_tys[0..@min(arg_tys.len, cinfo.param_count)], 0..) |ty, pi| {
            const pat = cinfo.param_pairs[pi * 2];
            const name = try withSyntax(self.ws, crec.file_id, crec.macro_ast, typeck.extractPatNameSym, .{ self.gpa, self.ws, crec.file_id, pat });
            if (name != .empty) try bindings.append(self.gpa, .{ .name = name, .ty = ty });
        }
        return self.inferAstExprType(crec.file_id, cinfo.body, crec, &bindings);
    }

    const InferredBinding = struct { name: SymId, ty: TypeId };

    fn inferAstExprType(self: *FnLowerer, fi: FileId, node: NodeIndex, crec: *const ClosureRecord, bindings: *std.ArrayListUnmanaged(InferredBinding)) anyerror!TypeId {
        if (node == parser.null_node) return typeck.TY_VOID;
        const a = crec.macro_ast orelse &self.ws.files.items(.ast)[fi];
        const l = &self.ws.files.items(.lexed)[fi];
        const s = self.ws.files.items(.src)[fi];
        const tag = a.nodes.items(.tag)[node];
        const lhs = a.nodes.items(.lhs)[node];
        const rhs = a.nodes.items(.rhs)[node];
        const main_tok = a.nodes.items(.main_tok)[node];

        switch (tag) {
            .expr_block => {
                const stmts = a.extra_data.items[lhs..rhs];
                const mark = bindings.items.len;
                defer bindings.shrinkRetainingCapacity(mark);
                for (stmts, 0..) |stmt, index| {
                    const stag = a.nodes.items(.tag)[stmt];
                    if (stag == .stmt_let) {
                        const info = a.letInfo(stmt);
                        const name = try withSyntax(self.ws, fi, crec.macro_ast, typeck.extractPatNameSym, .{ self.gpa, self.ws, fi, info.pat });
                        if (name == .empty) continue;
                        const ty = if (info.ty != parser.null_node)
                            try withSyntax(self.ws, fi, crec.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, fi, info.ty, &crec.subst })
                        else
                            try self.inferAstExprType(fi, info.init_expr, crec, bindings);
                        try bindings.append(self.gpa, .{ .name = name, .ty = ty });
                    } else if (stag == .stmt_expr or stag == .stmt_expr_semi) {
                        const expr = a.nodes.items(.lhs)[stmt];
                        if ((stag == .stmt_expr and index + 1 == stmts.len) or a.nodes.items(.tag)[expr] == .expr_return)
                            return self.inferAstExprType(fi, expr, crec, bindings);
                    }
                }
                return typeck.TY_VOID;
            },
            .expr_tuple => {
                if (lhs == rhs) return typeck.TY_VOID;
                const elems = try self.gpa.alloc(TypeId, rhs - lhs);
                defer self.gpa.free(elems);
                for (a.extra_data.items[lhs..rhs], elems) |elem, *ty| {
                    ty.* = try self.inferAstExprType(fi, elem, crec, bindings);
                }
                return self.tctx.internTuple(self.gpa, elems);
            },
            .expr_return, .expr_paren => return self.inferAstExprType(fi, lhs, crec, bindings),
            .expr_literal => {
                const tt = l.tokens.items(.tag)[main_tok];
                return switch (tt) {
                    .kw_true, .kw_false => typeck.TY_BOOL,
                    .byte_lit => typeck.TY_U8,
                    .byte_str_lit, .raw_byte_str_lit => blk: {
                        const bytes = try unescapeStringLit(self.gpa, resolve.tokText(s, l, main_tok), tt);
                        defer self.gpa.free(bytes);
                        break :blk self.byteStringType(bytes.len);
                    },
                    .str_lit, .raw_str_lit => self.tctx.internRef(self.gpa, typeck.TY_STR, false),
                    .int_lit => inferIntLitType(resolve.tokText(s, l, main_tok), typeck.TY_I32),
                    else => typeck.TY_U64,
                };
            },
            .expr_binary => {
                const tt = l.tokens.items(.tag)[main_tok];
                return switch (tt) {
                    .eq_eq, .bang_eq, .lt, .lt_eq, .gt, .gt_eq, .amp_amp, .pipe_pipe => typeck.TY_BOOL,
                    else => self.inferAstExprType(fi, lhs, crec, bindings),
                };
            },
            .expr_call => {
                const args = a.callArgs(node);
                if (a.nodes.items(.tag)[lhs] == .expr_path) {
                    const ps = a.nodes.items(.lhs)[lhs];
                    const pe = a.nodes.items(.rhs)[lhs];
                    if (pe > ps) {
                        const last_nm = resolve.tokText(s, l, pe - 1);
                        if (std.mem.eql(u8, last_nm, "Ok")) {
                            const ok_t = if (args.len >= 1) try self.inferAstExprType(fi, args[0], crec, bindings) else typeck.TY_VOID;
                            return self.tctx.internResult(self.gpa, ok_t, typeck.TY_VOID);
                        }
                        if (std.mem.eql(u8, last_nm, "Err")) {
                            const err_t = if (args.len >= 1) try self.inferAstExprType(fi, args[0], crec, bindings) else typeck.TY_VOID;
                            return self.tctx.internResult(self.gpa, typeck.TY_VOID, err_t);
                        }
                        if (std.mem.eql(u8, last_nm, "Some")) {
                            const in_t = if (args.len >= 1) try self.inferAstExprType(fi, args[0], crec, bindings) else typeck.TY_USIZE;
                            return self.tctx.internOption(self.gpa, in_t);
                        }
                        if (pe >= ps + 3) {
                            const owner_nm = resolve.tokText(s, l, pe - 3);
                            if (primitiveFromName(owner_nm)) |pty| return pty;
                        }
                        // Calling a captured closure (e.g. `matched(m)` inside `|m| Ok(matched(m))` or `append(m, dst)` inside `replace`)!
                        const nm_sym = try self.ws.interner.intern(self.gpa, last_nm);
                        for (crec.captures.items) |cf| {
                            if (cf.name == nm_sym) {
                                const cty = self.tctx.derefAll(cf.ty);
                                if (cty < self.tctx.types.len and self.tctx.types.items(.tag)[cty] == .closure_ty) {
                                    const inner_cid = self.tctx.types.items(.a)[cty];
                                    const inner_args = try self.gpa.alloc(TypeId, args.len);
                                    defer self.gpa.free(inner_args);
                                    for (args, inner_args) |arg, *ty| ty.* = try self.inferAstExprType(fi, arg, crec, bindings);
                                    return self.inferClosureRetType(inner_cid, inner_args, typeck.TY_ERROR);
                                }
                            }
                        }
                        if (pe >= ps + 3) {
                            const owner = try self.ws.interner.intern(self.gpa, resolve.tokText(s, l, pe - 3));
                            if (self.res.lookupMethodOrTraitDefault(owner, nm_sym)) |method| {
                                if (self.tctx.fn_sigs.get(method)) |sig| return sig.ret_ty;
                            }
                        } else if (self.res.lookupType(nm_sym)) |item| {
                            if (self.tctx.item_to_type.get(item)) |ty| return ty;
                        }
                        if (self.res.lookupFn(nm_sym)) |f_item| {
                            if (self.tctx.fn_sigs.get(f_item)) |fsig| return fsig.ret_ty;
                        }
                    }
                }
                return typeck.TY_U64;
            },
            .expr_struct_lit => {
                const sn = resolve.tokText(s, l, main_tok);
                if (std.mem.eql(u8, sn, "Self")) return crec.self_ty;
                const ssym = try self.ws.interner.intern(self.gpa, sn);
                if (self.res.lookupType(ssym)) |ti| {
                    if (self.tctx.item_to_type.get(ti)) |sty| return sty;
                }
                return typeck.TY_U64;
            },
            .expr_index => {
                const base_ty = try self.inferAstExprType(fi, lhs, crec, bindings);
                if (self.tctx.sliceElemType(base_ty)) |elem| return elem;
                const dty = self.tctx.derefAll(base_ty);
                if (dty < self.tctx.types.len) {
                    const dt = self.tctx.types.items(.tag)[dty];
                    if (dt == .array or dt == .vec_ty) return self.tctx.types.items(.a)[dty];
                }
                return typeck.TY_U64;
            },
            .expr_cast => {
                return withSyntax(self.ws, fi, crec.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, fi, rhs, &crec.subst });
            },
            .expr_if => {
                const elems = a.extra_data.items[lhs..rhs];
                if (elems.len >= 3 and elems[2] == parser.null_node) return typeck.TY_VOID;
                const t1 = try self.inferAstExprType(fi, elems[1], crec, bindings);
                if (elems.len >= 3 and elems[2] != parser.null_node) {
                    const t2 = try self.inferAstExprType(fi, elems[2], crec, bindings);
                    if (t1 < self.tctx.types.len and t2 < self.tctx.types.len and
                        self.tctx.types.items(.tag)[t1] == .result_ty and self.tctx.types.items(.tag)[t2] == .result_ty)
                    {
                        const ok_t = if (self.tctx.types.items(.a)[t1] != typeck.TY_VOID) self.tctx.types.items(.a)[t1] else self.tctx.types.items(.a)[t2];
                        const err_t = if (self.tctx.types.items(.b)[t1] != typeck.TY_VOID) self.tctx.types.items(.b)[t1] else self.tctx.types.items(.b)[t2];
                        return self.tctx.internResult(self.gpa, ok_t, err_t);
                    }
                    if (t1 == typeck.TY_VOID or t1 == typeck.TY_NEVER) return t2;
                }
                return t1;
            },
            .expr_match => {
                const items = a.extra_data.items[lhs..rhs];
                var unified = typeck.TY_VOID;
                if (items.len >= 2) for (items[1..]) |arm| {
                    if (a.cfg_disabled_nodes.contains(arm)) continue;
                    const next = try self.inferAstExprType(fi, a.nodes.items(.rhs)[arm], crec, bindings);
                    if (next == typeck.TY_NEVER) continue;
                    if (unified == typeck.TY_VOID) unified = next;
                    if (self.tctx.types.items(.tag)[unified] != .result_ty) return unified;
                    if (self.tctx.types.items(.tag)[next] != .result_ty) continue;
                    // Ok and Err constructors leave opposite payloads unconstrained.
                    const ok = self.tctx.types.items(.a)[unified];
                    const err = self.tctx.types.items(.b)[unified];
                    unified = try self.tctx.internResult(self.gpa, if (ok == typeck.TY_VOID) self.tctx.types.items(.a)[next] else ok, if (err == typeck.TY_VOID) self.tctx.types.items(.b)[next] else err);
                };
                return unified;
            },
            .expr_path => {
                if (rhs > lhs) {
                    const nm = resolve.tokText(s, l, rhs - 1);
                    if (std.mem.eql(u8, nm, "None")) return self.tctx.internOption(self.gpa, typeck.TY_USIZE);
                    const nsym = try self.ws.interner.intern(self.gpa, nm);
                    if (rhs >= lhs + 3) {
                        const owner = try self.ws.interner.intern(self.gpa, resolve.tokText(s, l, rhs - 3));
                        if (self.res.lookupType(owner)) |item| {
                            if (self.tctx.item_to_type.get(item)) |ty| {
                                if (self.tctx.lookupEnumVariant(ty, nsym) != null) return ty;
                            }
                        }
                    }
                    var index = bindings.items.len;
                    while (index > 0) {
                        index -= 1;
                        const binding = bindings.items[index];
                        if (binding.name == nsym) return binding.ty;
                    }
                    for (crec.captures.items) |cf| {
                        if (cf.name == nsym) return cf.ty;
                    }
                    if (self.res.lookupConst(nsym)) |item| {
                        const file = self.res.items.items(.file_id)[item];
                        const decl = self.res.items.items(.ast_node)[item];
                        const ty_node = self.ws.files.items(.ast)[file].nodes.items(.lhs)[decl];
                        if (ty_node != parser.null_node)
                            return resolveLowerType(self.gpa, self.ws, self.res, self.tctx, file, ty_node, &crec.subst);
                    }
                }
                return typeck.TY_U64;
            },
            else => return typeck.TY_VOID,
        }
    }

    fn coerceToDynTrait(self: *FnLowerer, v: Val, target_ty: TypeId) anyerror!Val {
        const trait_sym = self.tctx.dynTraitSym(target_ty) orelse return error.UnsupportedConstruct;
        if (v.kind == .dyn_obj) {
            if (self.tctx.dynTraitSym(v.ty) != trait_sym) return error.UnsupportedConstruct;
            return .{ .kind = .dyn_obj, .ty = target_ty, .val = v.val, .len = v.len };
        }
        const concrete = self.tctx.derefType(v.ty);
        if (v.kind != .agg_ptr and (v.kind != .scalar or concrete == v.ty)) return error.UnsupportedConstruct;
        const owner = self.tctx.structNameSym(concrete) orelse return error.UnsupportedConstruct;
        const key = VtableKey{ .concrete_ty = concrete, .trait_sym = trait_sym };
        const methods = self.res.traitMethods(trait_sym);
        const offset = self.out.vtable_cache.get(key) orelse blk: {
            if (!self.res.hasTraitImpl(owner, trait_sym)) return error.UnsupportedConstruct;
            const callees = try self.gpa.alloc(FnId, methods.len);
            defer self.gpa.free(callees);
            for (methods, callees) |method, *callee| {
                const item = self.res.lookupMethodOrTraitDefault(owner, method) orelse return error.UnknownFunction;
                callee.* = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, concrete, @splat(typeck.TY_ERROR));
            }
            const off = try self.out.module.addVtable(self.gpa, callees);
            try self.out.vtable_cache.put(self.gpa, key, off);
            break :blk off;
        };
        return .{ .kind = .dyn_obj, .ty = target_ty, .val = v.val, .len = try self.b.strPtr(offset, @intCast(methods.len * 4)) };
    }

    fn emitDynCall(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!Val {
        const trait_sym = self.tctx.dynTraitSym(recv.ty) orelse return error.UnsupportedConstruct;
        const method = self.ws.interner.lookup(name) orelse return error.UnknownFunction;
        const slot = self.res.traitMethodIndex(trait_sym, method) orelse return error.UnknownFunction;
        const item = self.res.trait_methods.get(.{ .owner_type = trait_sym, .method_name = method }) orelse return error.UnknownFunction;
        // Implementations receive only the data pointer. Use a thin pointee for erased Self.
        const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item, typeck.TY_U8, @splat(typeck.TY_ERROR), @splat(0), false);
        if (spec.param_len != args.len + 1 or !spec.params[0].self_is_ref) return error.UnsupportedConstruct;
        const abi = try computeFnAbiFromSpec(self.tctx, item, NONE, &spec);
        var eval_args: [max_params]Val = undefined;
        for (args, 0..) |node, i| eval_args[i] = try self.lowerExprWithHint(node, spec.params[i + 1].ty);
        // Each signed PIC relocation is relative to its own slot.
        const entry = try self.b.gep(recv.len, try self.b.constU64(slot), 4);
        const shift = try self.b.constU64(32);
        const delta = try self.b.asr(try self.b.shl(try self.b.load32(entry, 0), shift), shift);
        const addr = try self.b.gep(entry, delta, 1);
        const data = Val{ .kind = .scalar, .ty = spec.params[0].ty, .val = recv.val };
        return self.emitAbiCall(spec, abi, addr, data, eval_args[0..args.len]);
    }

    const IterMode = union(enum) {
        whitespace,
        elements,
        chunks: struct { width: ValueId, exact: bool },
        windows: ValueId,
        split: struct { pattern: ?Val = null, pred: NodeIndex, delimiter: ?ValueId = null, done: VarId },
    };

    const IterSpec = struct {
        item_hint: TypeId = typeck.TY_ERROR,
        source: Val,
        next_fn: ?ItemId = null,
        index: VarId,
        end: VarId,
        reverse: bool = false,
        borrow: bool = false,
        mutable: bool = false,
        projection: enum { pairs, keys, values } = .pairs,
        builtin: enum { none, directory, argv } = .none,
        last: ?usize = null,
        mode: IterMode = .elements,
        flat_map: ?struct { mapper: NodeIndex, data: VarId } = null,
    };

    const Adapter = struct {
        previous: ?usize,
        op: union(enum) { zip: IterSpec, map: NodeIndex, filter: NodeIndex, filter_map: NodeIndex, skip: VarId, take: VarId, copy: bool, enumerate: struct { counter: VarId, reverse: bool } },
    };

    const Consumer = union(enum) {
        extend: Val,
        min,
        max,
        fold: struct { init: NodeIndex, callable: NodeIndex, fallible: bool },
        next,
        count,
        sum,
        product,
        any: NodeIndex,
        all: NodeIndex,
        find: NodeIndex,
        position: NodeIndex,
        collect,
        body: struct { pat: NodeIndex, block: NodeIndex },
    };

    fn iteratorCounter(self: *FnLowerer) !VarId {
        const id = self.allocVarId();
        try self.b.writeVar(id, self.b.current_block, try self.b.constU64(0));
        return id;
    }

    // Keep the remaining slice in the Vec prefix and preserve the allocation base.
    fn vecIntoIter(self: *FnLowerer, vec: Val, elem: TypeId) !Val {
        const slot = try self.emitEntryAlloca(32, 8);
        try self.emitCopyBytes(slot, vec.val, 24);
        try self.b.store64(slot, try self.b.load64(vec.val, 0), 24);
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internVecIter(self.gpa, elem), .val = slot };
    }

    fn isArgs(self: *FnLowerer, ty: TypeId) bool {
        return self.out.args_iter_ty == ty or self.out.args_os_iter_ty == ty;
    }

    fn argsNext(self: *FnLowerer, recv: Val) !Val {
        const elem = if (self.out.args_os_iter_ty == self.tctx.derefAll(recv.ty))
            try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"))
        else
            try self.tctx.internString(self.gpa);
        const slot = try self.emitEntryAlloca(32, 8);
        _ = try self.b.call(try self.helper(.args_next), .void, &.{ slot, recv.val });
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, elem), .val = slot };
    }

    fn iteratorSource(self: *FnLowerer, recv: Val, borrow: bool) !?IterSpec {
        const ty = self.tctx.derefAll(recv.ty);
        if (ty >= self.tctx.types.len) return null;
        var source = recv;
        if (self.isArgs(ty)) return .{ .source = recv, .builtin = .argv, .index = try self.iteratorCounter(), .end = try self.iteratorCounter() };
        var next_fn: ?ItemId = null;
        if (recv.kind != .slice) {
            switch (self.tctx.types.items(.tag)[ty]) {
                .read_dir_ty => return .{ .source = recv, .builtin = .directory, .index = try self.iteratorCounter(), .end = try self.iteratorCounter() },
                .range_ty => {
                    const lo = try self.b.load64(recv.val, 0);
                    const hi = try self.b.load64(recv.val, 8);
                    const signed = self.tctx.isSigned(self.tctx.types.items(.a)[ty]);
                    const ordered = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, lo, hi);
                    const distance = try self.b.sub(hi, lo);
                    const length = if (self.tctx.types.items(.b)[ty] != 0) try self.b.add(distance, try self.b.constU64(1)) else distance;
                    source.val = lo;
                    source.len = try self.b.select(.u64, ordered, length, try self.b.constU64(0));
                },
                .array => source.len = try self.b.constU64(self.tctx.types.items(.b)[ty]),
                .vec_ty, .map_ty, .set_ty => {
                    source.len = try self.b.load64(recv.val, 8);
                    source.val = try self.b.load64(recv.val, 0);
                },
                .struct_ty => {
                    if (borrow) return null;
                    const owner = self.tctx.structNameSym(ty) orelse return null;
                    const next = self.ws.interner.lookup("next") orelse return null;
                    next_fn = self.res.lookupMethodOrTraitDefault(owner, next) orelse return null;
                },
                else => return null,
            }
        }
        const end = self.allocVarId();
        if (next_fn == null) try self.b.writeVar(end, self.b.current_block, source.len);
        const owned_cursor = self.tctx.types.items(.tag)[recv.ty] == .box_ty and
            self.tctx.types.items(.tag)[ty] == .vec_ty and self.tctx.types.items(.b)[ty] == 1;
        return .{ .source = source, .end = end, .index = try self.iteratorCounter(), .next_fn = next_fn, .borrow = borrow or (ty != recv.ty and !owned_cursor) or recv.kind == .slice };
    }

    fn iteratorMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex, hint: TypeId) anyerror!?Val {
        const eql = std.mem.eql;
        const previous = self.iterators.get(recv.val);
        const base_ty = self.tctx.derefAll(recv.ty);
        if (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .vec_ty) {
            const cursor = self.tctx.types.items(.b)[base_ty] == 1;
            const elem = self.tctx.types.items(.a)[base_ty];
            if (args.len == 0 and eql(u8, name, "into_iter") and recv.ty == base_ty) {
                if (cursor) return recv;
                return try self.vecIntoIter(recv, elem);
            }
            if (!cursor and args.len == 1 and eql(u8, name, "truncate") and !self.tctx.isAggregate(elem)) {
                const n = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
                const len = try self.b.load64(recv.val, 8);
                try self.b.store64(recv.val, try self.b.select(.u64, try self.b.cmp(.cmp_ult, n, len), n, len), 8);
                return Val{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if (cursor and args.len == 0 and eql(u8, name, "size_hint")) {
                const len = Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 8) };
                return try self.tuplePair(len, try self.emitOptionSome(len, typeck.TY_ERROR));
            }
            if (cursor and ((args.len == 0 and eql(u8, name, "next")) or (args.len == 1 and eql(u8, name, "nth")))) {
                const zero = try self.b.constU64(0);
                const n = if (args.len == 0) zero else try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
                var spec = (try self.iteratorSource(recv, false)).?;
                spec.borrow = false;
                const len = spec.source.len;
                const valid = try self.b.cmp(.cmp_ult, n, len);
                const consumed = try self.b.select(.u64, valid, try self.b.add(n, try self.b.constU64(1)), len);
                const stride = @max(1, self.tctx.layoutOf(elem).size);
                try self.b.store64(recv.val, try self.b.gep(spec.source.val, consumed, stride), 0);
                try self.b.store64(recv.val, try self.b.sub(len, consumed), 8);
                try self.b.writeVar(spec.index, self.b.current_block, n);
                return try self.consumeIterator(spec, .next, hint);
            }
        }
        if (args.len == 0 and eql(u8, name, "split_whitespace")) {
            const ty = self.tctx.derefAll(recv.ty);
            const str_ref = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            const view: Val = if (ty == typeck.TY_STR and recv.kind == .slice)
                .{ .kind = .slice, .ty = str_ref, .val = recv.val, .len = recv.len }
            else if (self.tctx.types.items(.tag)[ty] == .string_ty)
                .{ .kind = .slice, .ty = str_ref, .val = try self.b.load64(recv.val, 0), .len = try self.b.load64(recv.val, 8) }
            else
                return null;
            var words = (try self.iteratorSource(view, true)) orelse return error.UnsupportedConstruct;
            words.mode = .whitespace;
            return try self.iteratorHandle(words);
        }
        if (args.len == 0 and eql(u8, name, "next_back")) {
            if (previous) |prior| {
                if (prior.mode != .elements or prior.next_fn != null or prior.builtin != .none or prior.last != null) return error.UnsupportedConstruct;
                var backwards = prior;
                backwards.reverse = !prior.reverse;
                return try self.consumeIterator(backwards, .next, hint);
            }
        }
        if (args.len == 0 and (eql(u8, name, "iter") or eql(u8, name, "iter_mut"))) {
            const ty = self.tctx.derefAll(recv.ty);
            if (self.tctx.types.items(.tag)[ty] == .option_ty) {
                const elem = self.tctx.types.items(.a)[ty];
                const payload = try self.b.gep(recv.val, try self.b.constU64(8), 1);
                const view = Val{ .kind = .slice, .ty = try self.tctx.internSlice(self.gpa, elem), .val = payload, .len = try self.b.load64(recv.val, 0) };
                var spec = (try self.iteratorSource(view, true)).?;
                spec.mutable = eql(u8, name, "iter_mut");
                return try self.iteratorHandle(spec);
            }
        }
        const keys = eql(u8, name, "keys");
        const values = eql(u8, name, "values");
        const into_values = eql(u8, name, "into_values");
        if ((keys or values or into_values) and self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] != .map_ty) return null;
        const borrowed = keys or values or eql(u8, name, "iter") or eql(u8, name, "iter_mut");
        const start = borrowed or into_values or eql(u8, name, "into_iter");
        const zip = eql(u8, name, "zip") and args.len == 1;
        const partial_chunks = eql(u8, name, "chunks") or eql(u8, name, "chunks_mut");
        const is_chunks = (partial_chunks or eql(u8, name, "chunks_exact") or eql(u8, name, "chunks_exact_mut")) and args.len == 1;
        const is_windows = eql(u8, name, "windows") and args.len == 1;
        const is_split = eql(u8, name, "split") and args.len == 1;
        const is_flat_map = eql(u8, name, "flat_map") and args.len == 1;
        const fallible = eql(u8, name, "try_fold");
        const consumer: ?Consumer = if (args.len == 2 and (fallible or eql(u8, name, "fold")))
            .{ .fold = .{ .init = args[0], .callable = args[1], .fallible = fallible } }
        else if (args.len == 1 and eql(u8, name, "any"))
            .{ .any = args[0] }
        else if (args.len == 1 and eql(u8, name, "all"))
            .{ .all = args[0] }
        else if (args.len == 1 and eql(u8, name, "find"))
            .{ .find = args[0] }
        else if (args.len == 1 and eql(u8, name, "position"))
            .{ .position = args[0] }
        else if (args.len != 0)
            null
        else if (eql(u8, name, "count"))
            .count
        else if (eql(u8, name, "sum"))
            .sum
        else if (eql(u8, name, "product"))
            .product
        else if (eql(u8, name, "min"))
            .min
        else if (eql(u8, name, "max"))
            .max
        else if (eql(u8, name, "collect"))
            .collect
        else if (previous != null and eql(u8, name, "next"))
            .next
        else
            null;
        const enumerate = eql(u8, name, "enumerate");
        const reverse = eql(u8, name, "rev");
        const copy = eql(u8, name, "copied") or eql(u8, name, "cloned");
        const map = eql(u8, name, "map");
        const filter = eql(u8, name, "filter");
        const filter_map = args.len == 1 and eql(u8, name, "filter_map");
        const take = args.len == 1 and eql(u8, name, "take");
        const skip = args.len == 1 and eql(u8, name, "skip");
        // Keep argv's concrete cursor for constant-time skips and forwarding.
        if (previous == null and self.isArgs(base_ty) and (skip or eql(u8, name, "count"))) return null;
        if (!zip and !start and !is_chunks and !is_windows and !is_split and !is_flat_map and consumer == null and !enumerate and !reverse and !copy and !map and !filter and !filter_map and !take and !skip) return null;
        var source = recv;
        if (is_split and self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] == .string_ty) {
            source = try self.coerceToByteSlice(recv);
            source.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
        }
        var spec = previous orelse (try self.iteratorSource(source, borrowed or is_chunks or is_windows or is_split)) orelse return null;
        if (consumer) |c| return try self.consumeIterator(spec, c, hint);
        if (keys) spec.projection = .keys;
        if (values or into_values) spec.projection = .values;
        if (eql(u8, name, "iter_mut") or eql(u8, name, "chunks_exact_mut") or eql(u8, name, "chunks_mut")) spec.mutable = true;
        if (zip) {
            const other = try self.lowerExpr(args[0]);
            const rhs = self.iterators.get(other.val) orelse (try self.iteratorSource(other, false)) orelse return error.UnsupportedConstruct;
            try self.adapters.append(self.gpa, .{ .previous = spec.last, .op = .{ .zip = rhs } });
            spec.last = self.adapters.items.len - 1;
        } else if (is_chunks or is_windows) {
            const width = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, width, try self.b.constU64(0)));
            spec.mode = if (is_windows) .{ .windows = width } else .{ .chunks = .{ .width = width, .exact = !partial_chunks } };
        } else if (is_split) {
            const done_v = self.allocVarId();
            try self.b.writeVar(done_v, self.b.current_block, try self.b.constU64(0));
            spec.mode = .{ .split = .{ .pred = args[0], .done = done_v } };

            if (self.tctx.derefAll(spec.source.ty) == typeck.TY_STR) {
                const tok = self.ast().nodes.items(.main_tok)[args[0]];
                if (self.lexed().tokens.items(.tag)[tok] != .char_lit) {
                    const tag = self.lexed().tokens.items(.tag)[tok];
                    if (tag != .str_lit and tag != .raw_str_lit) return error.UnsupportedConstruct;
                    const bytes = try unescapeStringLit(self.gpa, self.tokSlice(tok), tag);
                    defer self.gpa.free(bytes);
                    if (bytes.len == 0) return error.UnsupportedConstruct;
                    const pattern = try self.lowerExpr(args[0]);
                    if (pattern.kind != .slice or self.tctx.derefAll(pattern.ty) != typeck.TY_STR) return error.UnsupportedConstruct;

                    spec.mode.split.pattern = pattern;
                } else {
                    const ch = parseByteOrCharLit(self.tokSlice(tok));
                    if (ch > 127) return error.UnsupportedConstruct;
                    spec.mode.split.delimiter = try self.b.constU64(ch);
                }
            }
        } else if (take or skip) {
            const n = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
            if (spec.last != null or spec.mode != .elements or spec.builtin != .none or spec.next_fn != null or spec.flat_map != null) {
                const remaining = self.allocVarId();
                try self.b.writeVar(remaining, self.b.current_block, n);
                try self.adapters.append(self.gpa, .{ .previous = spec.last, .op = if (take) .{ .take = remaining } else .{ .skip = remaining } });
                spec.last = self.adapters.items.len - 1;
                return try self.iteratorHandle(spec);
            }
            const lo = try self.b.readVar(spec.index, self.b.current_block);
            const hi = try self.b.readVar(spec.end, self.b.current_block);
            const len = try self.b.sub(hi, lo);
            const width = try self.b.select(.u64, try self.b.cmp(.cmp_ult, n, len), n, len);
            const limit = if (spec.reverse) try self.b.sub(hi, width) else try self.b.add(lo, width);
            try self.b.writeVar(if (take != spec.reverse) spec.end else spec.index, self.b.current_block, limit);
        } else if (is_flat_map) {
            // Keep a cursor over the current inner buffer across successive next calls.
            spec = .{
                .source = try self.iteratorHandle(spec),
                .index = try self.iteratorCounter(),
                .end = try self.iteratorCounter(),
                .flat_map = .{ .mapper = args[0], .data = try self.iteratorCounter() },
            };
        } else if (reverse) {
            if (spec.flat_map != null or spec.builtin != .none or spec.next_fn != null) return error.UnsupportedConstruct;
            spec.reverse = !spec.reverse;
        } else if (!start) {
            if ((map or filter) and args.len != 1) return error.UnsupportedConstruct;
            try self.adapters.append(self.gpa, .{
                .previous = spec.last,
                .op = if (enumerate) .{ .enumerate = .{ .counter = try self.iteratorCounter(), .reverse = spec.reverse } } else if (copy) .{ .copy = eql(u8, name, "cloned") } else if (map) .{ .map = args[0] } else if (filter_map) .{ .filter_map = args[0] } else .{ .filter = args[0] },
            });
            spec.last = self.adapters.items.len - 1;
        }
        return try self.iteratorHandle(spec);
    }

    fn iteratorHandle(self: *FnLowerer, spec: IterSpec) !Val {
        // A local iterator carries its cursor in Braun variables. Its unique handle
        // identifies the source and immutable adapter chain during lowering.
        const marker = try self.emitEntryAlloca(8, 8);
        try self.b.store64(marker, try self.b.constU64(0), 0);
        try self.iterators.put(self.gpa, marker, spec);
        return Val{ .kind = .agg_ptr, .ty = try self.tctx.internTuple(self.gpa, &.{typeck.TY_USIZE}), .val = marker };
    }

    fn tuplePair(self: *FnLowerer, left: Val, right: Val) !Val {
        const ty = try self.tctx.internTuple(self.gpa, &.{ left.ty, right.ty });
        const layout = self.tctx.layoutOf(ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        const second = self.tupleField(ty, 1) orelse return error.UnsupportedConstruct;
        try self.emitStoreTyped(slot, 0, left.ty, left);
        try self.emitStoreTyped(slot, second.offset, right.ty, right);
        return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
    }

    fn filterItem(self: *FnLowerer, node: NodeIndex, item: Val, header: BlockId) anyerror!void {
        const layout = self.tctx.layoutOf(item.ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitStoreTyped(slot, 0, item.ty, item);
        const pred = try self.invokeInlineCallable(node, .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, item.ty, false), .val = slot }, typeck.TY_BOOL);
        const accepted = try self.b.createBlock();
        try self.b.branch(try self.toScalar(pred), accepted, header);
        self.b.switchToBlock(accepted);
        try self.b.sealBlock(accepted);
    }

    fn applyAdapters(self: *FnLowerer, spec: IterSpec, last: ?usize, input: Val, header: BlockId, done: BlockId) anyerror!Val {
        const stage = self.adapters.items[last orelse return input];
        const item = try self.applyAdapters(spec, stage.previous, input, header, done);
        switch (stage.op) {
            .take, .skip => |remaining| {
                const n = try self.b.readVar(remaining, self.b.current_block);
                const one = try self.b.constU64(1);
                if (stage.op == .take) {
                    try self.b.writeVar(remaining, self.b.current_block, try self.b.sub(n, one));
                } else {
                    const zero = try self.b.constU64(0);
                    const keep = try self.b.cmp(.cmp_eq, n, zero);
                    try self.b.writeVar(remaining, self.b.current_block, try self.b.select(.u64, keep, zero, try self.b.sub(n, one)));
                    const accepted = try self.b.createBlock();
                    try self.b.branch(keep, accepted, header);
                    self.b.switchToBlock(accepted);
                    try self.b.sealBlock(accepted);
                }
                return item;
            },
            .filter_map => |node| {
                const opt = try self.invokeInlineCallable(node, item, typeck.TY_ERROR);
                if (self.tctx.types.items(.tag)[opt.ty] != .option_ty) return error.UnsupportedConstruct;
                const accepted = try self.b.createBlock();
                try self.b.branch(try self.b.load64(opt.val, 0), accepted, header);
                self.b.switchToBlock(accepted);
                try self.b.sealBlock(accepted);
                return self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
            },
            .zip => |rhs| {
                const opt = try self.consumeIterator(rhs, .next, typeck.TY_ERROR);
                const some = try self.b.createBlock();
                try self.b.branch(try self.b.load64(opt.val, 0), some, done);
                self.b.switchToBlock(some);
                try self.b.sealBlock(some);
                return self.tuplePair(item, try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]));
            },
            .map => |node| return self.invokeInlineCallable(node, item, if (last == spec.last) spec.item_hint else typeck.TY_ERROR),
            .copy => |clone| {
                const ty = self.tctx.derefType(item.ty);
                const value = try self.emitLoadTyped(item.val, 0, ty);
                if (clone) {
                    if (self.tctx.structNameSym(ty)) |owner| {
                        if (self.ws.interner.lookup("clone")) |sym| {
                            if (self.res.lookupMethodOrTraitDefault(owner, sym)) |method|
                                return self.emitGenericItemCall(method, ty, item, &.{}, null, typeck.TY_ERROR);
                        }
                    }
                    return self.emitDeepClone(value, ty);
                }
                return value;
            },
            .filter => |node| {
                try self.filterItem(node, item, header);
                return item;
            },
            .enumerate => |state| {
                var i = try self.b.readVar(state.counter, self.b.current_block);
                if (state.reverse == spec.reverse) {
                    try self.b.writeVar(state.counter, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
                } else {
                    const end = try self.b.readVar(spec.end, self.b.current_block);
                    const start = try self.b.readVar(spec.index, self.b.current_block);
                    i = try self.b.add(i, try self.b.sub(end, start));
                }
                return self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = i }, item);
            },
        }
    }

    fn collectItem(self: *FnLowerer, result: *Val, item: Val) anyerror!void {
        switch (self.tctx.types.items(.tag)[result.ty]) {
            .map_ty => {
                const k = self.tupleField(item.ty, 0) orelse return error.UnsupportedConstruct;
                const v = self.tupleField(item.ty, 1) orelse return error.UnsupportedConstruct;
                if (self.tctx.types.items(.a)[result.ty] == typeck.TY_ERROR and self.tctx.types.items(.b)[result.ty] == typeck.TY_ERROR)
                    result.ty = try self.tctx.internMap(self.gpa, k.ty, v.ty);
                _ = try self.collectionInsert(result.*, try self.emitLoadTyped(item.val, k.offset, k.ty), try self.emitLoadTyped(item.val, v.offset, v.ty));
            },
            .set_ty => {
                if (self.tctx.types.items(.a)[result.ty] == typeck.TY_ERROR)
                    result.ty = try self.tctx.internSet(self.gpa, item.ty);
                _ = try self.collectionInsert(result.*, item, null);
            },
            .string_ty => switch (item.ty) {
                typeck.TY_U8 => try self.pushVec(result.*, item),
                typeck.TY_CHAR => try self.pushChar(result.*, try self.toScalar(item)),
                else => try self.extendVec(result.*, item),
            },
            .vec_ty => {
                result.ty = try self.tctx.internVec(self.gpa, item.ty);
                try self.pushVec(result.*, item);
            },
            else => return error.UnsupportedConstruct,
        }
    }

    fn consumeIterator(self: *FnLowerer, spec: IterSpec, consumer: Consumer, hint: TypeId) anyerror!Val {
        var state: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        var fold_join: ?BlockId = null;
        if (consumer == .fold) {
            const init_hint = if (!consumer.fold.fallible) hint else if (hint < self.tctx.types.len) switch (self.tctx.types.items(.tag)[hint]) {
                .option_ty, .result_ty => self.tctx.types.items(.a)[hint],
                else => typeck.TY_ERROR,
            } else typeck.TY_ERROR;
            const init = try self.lowerExprWithHint(consumer.fold.init, init_hint);
            const layout = self.tctx.layoutOf(init.ty);
            state = .{ .kind = .agg_ptr, .ty = init.ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
            try self.emitStoreTyped(state.val, 0, state.ty, init);
        }
        const header = try self.b.createBlock();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        const acc = try self.iteratorCounter();
        const acc_hi = if (consumer == .sum or consumer == .product) try self.iteratorCounter() else NONE;
        if (consumer == .product or consumer == .all) try self.b.writeVar(acc, self.b.current_block, try self.b.constU64(1));
        var result: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        if (consumer == .collect) {
            const target = if (hint < self.tctx.types.len) hint else typeck.TY_ERROR;
            result = switch (self.tctx.types.items(.tag)[target]) {
                .map_ty, .set_ty, .string_ty => try self.newBuffer(target),
                else => try self.newVec(typeck.TY_U8),
            };
        }
        try self.b.jump(header);
        self.b.switchToBlock(header);
        // A completed take must stop before polling even a side-effecting source.
        var stage_id = spec.last;
        while (stage_id) |id| {
            const stage = self.adapters.items[id];
            stage_id = stage.previous;
            if (stage.op != .take) continue;
            const available = try self.b.readVar(stage.op.take, self.b.current_block);
            const poll = try self.b.createBlock();
            try self.b.branch(available, poll, done);
            self.b.switchToBlock(poll);
            try self.b.sealBlock(poll);
        }
        const sequence = spec.source;
        var item: Val = undefined;
        if (spec.flat_map) |flat| {
            const upstream = self.iterators.get(sequence.val) orelse return error.UnsupportedConstruct;
            const refill = try self.b.createBlock();
            const mapped = try self.b.createBlock();
            const i = try self.b.readVar(spec.index, header);
            const end = try self.b.readVar(spec.end, header);
            const data = try self.b.readVar(flat.data, header);
            try self.b.branch(try self.b.cmp(.cmp_ult, i, end), body, refill);

            self.b.switchToBlock(refill);
            try self.b.sealBlock(refill);
            const opt = try self.consumeIterator(upstream, .next, typeck.TY_ERROR);
            try self.b.branch(try self.b.load64(opt.val, 0), mapped, done);
            self.b.switchToBlock(mapped);
            try self.b.sealBlock(mapped);
            const outer = try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
            const inner = try self.invokeInlineCallable(flat.mapper, outer, typeck.TY_ERROR);
            const inner_ty = self.tctx.derefAll(inner.ty);
            if (inner.kind != .slice and (inner_ty >= self.tctx.types.len or
                (self.tctx.types.items(.tag)[inner_ty] != .array and self.tctx.types.items(.tag)[inner_ty] != .vec_ty)))
                return error.UnsupportedConstruct;
            const slice = try self.coerceToByteSlice(inner);
            const elem = self.tctx.sliceElemType(slice.ty) orelse return error.UnsupportedConstruct;
            try self.b.writeVar(flat.data, self.b.current_block, slice.val);
            try self.b.writeVar(spec.end, self.b.current_block, slice.len);
            try self.b.writeVar(spec.index, self.b.current_block, try self.b.constU64(0));
            try self.b.jump(header);

            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            const ptr = try self.b.gep(data, i, @max(self.tctx.layoutOf(elem).size, 1));
            try self.b.writeVar(spec.index, body, try self.b.add(i, try self.b.constU64(1)));
            item = if (inner.kind == .slice or inner_ty != inner.ty)
                .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, self.tctx.types.items(.tag)[inner.ty] == .ref_mut), .val = ptr }
            else
                try self.emitLoadTyped(ptr, 0, elem);
        } else if (spec.builtin != .none or spec.next_fn != null) {
            const opt = switch (spec.builtin) {
                .directory => try self.readDirNext(sequence),
                .argv => try self.argsNext(sequence),
                .none => try self.emitGenericItemCall(spec.next_fn.?, self.tctx.derefAll(sequence.ty), sequence, &.{}, null, typeck.TY_ERROR),
            };
            if (self.tctx.types.items(.tag)[opt.ty] != .option_ty) return error.UnsupportedConstruct;
            try self.b.branch(try self.b.load64(opt.val, 0), body, done);
            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            item = try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
        } else {
            const elem = self.tctx.sliceElemType(sequence.ty) orelse self.tctx.types.items(.a)[self.tctx.derefAll(sequence.ty)];
            const source_ty = self.tctx.derefAll(sequence.ty);
            const source_tag = self.tctx.types.items(.tag)[source_ty];
            const map_layout = if (source_tag == .map_ty) try self.collectionLayout(source_ty) else null;
            const elem_stride = if (map_layout) |layout| layout.stride else @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
            const slice_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), spec.mutable);
            switch (spec.mode) {
                .elements => {
                    const i = try self.b.readVar(spec.index, header);
                    const end = try self.b.readVar(spec.end, header);
                    try self.b.branch(try self.b.cmp(.cmp_ult, i, end), body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    const one = try self.b.constU64(1);
                    const advanced = if (spec.reverse) try self.b.sub(end, one) else try self.b.add(i, one);
                    try self.b.writeVar(if (spec.reverse) spec.end else spec.index, body, advanced);
                    const pos = if (spec.reverse) advanced else i;
                    const ptr = if (source_tag == .range_ty) try self.b.add(sequence.val, pos) else try self.b.gep(sequence.val, pos, elem_stride);
                    if (source_tag == .range_ty) {
                        item = .{ .kind = .scalar, .ty = elem, .val = ptr };
                    } else if (map_layout) |layout| {
                        const val_ty = self.tctx.types.items(.b)[source_ty];
                        const val_ptr = try self.b.gep(ptr, try self.b.constU64(layout.value_offset), 1);
                        const key: Val = if (spec.borrow) .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, false), .val = ptr } else try self.emitLoadTyped(ptr, 0, elem);
                        const value: Val = if (spec.borrow) .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, val_ty, spec.mutable), .val = val_ptr } else try self.emitLoadTyped(val_ptr, 0, val_ty);
                        item = switch (spec.projection) {
                            .keys => key,
                            .values => value,
                            .pairs => try self.tuplePair(key, value),
                        };
                    } else {
                        item = if (spec.borrow) .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, spec.mutable), .val = ptr } else try self.emitLoadTyped(ptr, 0, elem);
                    }
                },
                .chunks => |chunk| {
                    const i = try self.b.readVar(spec.index, header);
                    const end = try self.b.readVar(spec.end, header);
                    const rem = try self.b.sub(end, i);
                    const full = try self.b.cmp(.cmp_ule, chunk.width, rem);
                    const chunk_n = try self.b.select(.u64, full, chunk.width, rem);
                    const has = if (chunk.exact) full else try self.b.cmp(.cmp_ult, i, end);
                    try self.b.branch(has, body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    try self.b.writeVar(spec.index, body, try self.b.add(i, chunk_n));
                    item = .{ .kind = .slice, .ty = slice_ty, .val = try self.b.gep(sequence.val, i, elem_stride), .len = chunk_n };
                },
                .windows => |win_n| {
                    const i = try self.b.readVar(spec.index, header);
                    const end = try self.b.readVar(spec.end, header);
                    const rem = try self.b.sub(end, i);
                    const has = try self.b.bitAnd(try self.b.cmp(.cmp_ule, i, end), try self.b.cmp(.cmp_ule, win_n, rem));
                    try self.b.branch(has, body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    try self.b.writeVar(spec.index, body, try self.b.add(i, try self.b.constU64(1)));
                    item = .{ .kind = .slice, .ty = slice_ty, .val = try self.b.gep(sequence.val, i, elem_stride), .len = win_n };
                },
                .whitespace => {
                    const i = try self.b.readVar(spec.index, header);
                    const end = try self.b.readVar(spec.end, header);
                    const boundary = try self.helper(.str_boundary);
                    const zero = try self.b.constU64(0);
                    const skip = try self.b.call(boundary, .u64, &.{ try self.b.gep(sequence.val, i, 1), try self.b.sub(end, i), zero, zero });
                    const start = try self.b.add(i, skip);
                    try self.b.branch(try self.b.cmp(.cmp_ult, start, end), body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    const ptr = try self.b.gep(sequence.val, start, 1);
                    const len = try self.b.call(boundary, .u64, &.{ ptr, try self.b.sub(end, start), try self.b.constU64(1), zero });
                    try self.b.writeVar(spec.index, body, try self.b.add(start, len));
                    item = .{ .kind = .slice, .ty = sequence.ty, .val = ptr, .len = len };
                },
                .split => |sp| {
                    const is_done = try self.b.readVar(sp.done, header);
                    try self.b.branch(try self.b.cmp(.cmp_eq, is_done, try self.b.constU64(0)), body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    const start_i = try self.b.readVar(spec.index, body);
                    const end = try self.b.readVar(spec.end, body);
                    const scan_hdr = try self.b.createBlock();
                    const scan_body = try self.b.createBlock();
                    const scan_step = try self.b.createBlock();
                    const hit_sep = try self.b.createBlock();
                    const hit_end = try self.b.createBlock();
                    const emit_blk = try self.b.createBlock();
                    const cur_v = self.allocVarId();
                    const seg_end_v = self.allocVarId();
                    try self.b.writeVar(cur_v, body, start_i);
                    try self.b.jump(scan_hdr);
                    self.b.switchToBlock(scan_hdr);
                    const cur = try self.b.readVar(cur_v, scan_hdr);
                    try self.b.branch(try self.b.cmp(.cmp_ult, cur, end), scan_body, hit_end);
                    self.b.switchToBlock(scan_body);
                    try self.b.sealBlock(scan_body);
                    const eptr = try self.b.gep(sequence.val, cur, elem_stride);
                    const pred_v: Val = if (sp.pattern) |pat| blk: {
                        const remaining = try self.b.sub(end, cur);
                        const n = try self.b.select(.u64, try self.b.cmp(.cmp_ult, remaining, pat.len), remaining, pat.len);
                        break :blk .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.call(try ensureBytesEqFn(self.gpa, self.out), .u64, &.{ eptr, n, pat.val, pat.len }) };
                    } else if (sp.delimiter) |sep| .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.load8(eptr, 0), sep) } else try self.invokeInlineCallable(sp.pred, .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, false), .val = eptr }, typeck.TY_BOOL);
                    try self.b.branch(try self.toScalar(pred_v), hit_sep, scan_step);
                    self.b.switchToBlock(scan_step);
                    try self.b.sealBlock(scan_step);
                    try self.b.writeVar(cur_v, scan_step, try self.b.add(cur, try self.b.constU64(1)));
                    try self.b.jump(scan_hdr);
                    try self.b.sealBlock(scan_hdr);
                    self.b.switchToBlock(hit_sep);
                    try self.b.sealBlock(hit_sep);
                    try self.b.writeVar(seg_end_v, hit_sep, cur);
                    try self.b.writeVar(spec.index, hit_sep, try self.b.add(cur, if (sp.pattern) |pat| pat.len else try self.b.constU64(1)));
                    try self.b.jump(emit_blk);
                    self.b.switchToBlock(hit_end);
                    try self.b.sealBlock(hit_end);
                    try self.b.writeVar(seg_end_v, hit_end, end);
                    try self.b.writeVar(sp.done, hit_end, try self.b.constU64(1));
                    try self.b.jump(emit_blk);
                    self.b.switchToBlock(emit_blk);
                    try self.b.sealBlock(emit_blk);
                    const seg_end = try self.b.readVar(seg_end_v, emit_blk);
                    item = .{ .kind = .slice, .ty = if (sp.delimiter != null or sp.pattern != null) sequence.ty else slice_ty, .val = try self.b.gep(sequence.val, start_i, elem_stride), .len = try self.b.sub(seg_end, start_i) };
                },
            }
        }
        item = try self.applyAdapters(spec, spec.last, item, header, done);
        switch (consumer) {
            .min, .max => {
                // The first yielded item initializes the payload, even after filtering.
                const opt_ty = try self.tctx.internOption(self.gpa, item.ty);
                const layout = self.tctx.layoutOf(opt_ty);
                result = .{ .kind = .agg_ptr, .ty = opt_ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
                const compare = try self.b.createBlock();
                const replace = try self.b.createBlock();
                try self.b.branch(try self.b.readVar(acc, self.b.current_block), compare, replace);
                self.b.switchToBlock(compare);
                try self.b.sealBlock(compare);
                const best = try self.emitLoadTyped(result.val, 8, item.ty);
                const less = try self.emitGenericLt(item, best);
                // min keeps the first equal item, max keeps the last.
                if (consumer == .min) try self.b.branch(less, replace, header) else try self.b.branch(less, header, replace);
                self.b.switchToBlock(replace);
                try self.b.sealBlock(replace);
                try self.emitStoreTyped(result.val, 8, item.ty, item);
                try self.b.writeVar(acc, replace, try self.b.constU64(1));
            },
            .fold => |fold| {
                const current = try self.emitLoadTyped(state.val, 0, state.ty);
                var step = try self.invokeInlineCallableArgs(fold.callable, &.{ current, item }, if (fold.fallible) hint else state.ty);
                if (fold.fallible) {
                    const success_tag: u64 = switch (self.tctx.types.items(.tag)[step.ty]) {
                        .option_ty => 1,
                        .result_ty => 0,
                        else => return error.UnsupportedConstruct,
                    };
                    const layout = self.tctx.layoutOf(step.ty);
                    result = .{ .kind = .agg_ptr, .ty = step.ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
                    const advance = try self.b.createBlock();
                    const stop = try self.b.createBlock();
                    fold_join = try self.b.createBlock();
                    const tag = try self.b.load64(step.val, 0);
                    try self.b.branch(try self.b.cmp(.cmp_eq, tag, try self.b.constU64(success_tag)), advance, stop);
                    self.b.switchToBlock(stop);
                    try self.b.sealBlock(stop);
                    try self.emitStoreTyped(result.val, 0, step.ty, step);
                    try self.b.jump(fold_join.?);
                    self.b.switchToBlock(advance);
                    try self.b.sealBlock(advance);
                    step = try self.emitLoadTyped(step.val, 8, self.tctx.types.items(.a)[step.ty]);
                }
                try self.emitStoreTyped(state.val, 0, state.ty, step);
            },
            .body => |loop| {
                const saved = self.locals.items.len;
                defer self.locals.shrinkRetainingCapacity(saved);
                try self.bindPattern(loop.pat, item, item.ty);
                try self.loops.append(self.gpa, .{ .continue_blk = header, .break_blk = done, .break_var = null, .break_ty = typeck.TY_VOID, .has_break_val = false });
                defer _ = self.loops.pop();
                _ = try self.lowerBlock(loop.block);
            },
            .any, .all => |node| {
                const pred = try self.toScalar(try self.invokeInlineCallable(node, item, typeck.TY_BOOL));
                try self.b.writeVar(acc, self.b.current_block, pred);
                if (consumer == .any) try self.b.branch(pred, done, header) else try self.b.branch(pred, header, done);
            },
            .product, .sum, .count => {
                const value: Val = if (consumer == .count) .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(1) } else if (self.tctx.derefType(item.ty) != item.ty) try self.emitLoadTyped(item.val, 0, self.tctx.derefType(item.ty)) else item;
                const total = try self.b.readVar(acc, self.b.current_block);
                if (value.kind == .int128) {
                    const hi = try self.b.readVar(acc_hi, self.b.current_block);
                    const wide = try self.wideBinary(if (consumer == .product) .star else .plus, pair128(value.ty, total, hi), value);
                    try self.b.writeVar(acc_hi, self.b.current_block, wide.len);
                    try self.b.writeVar(acc, self.b.current_block, wide.val);
                } else {
                    const float = consumer != .count and (hint == typeck.TY_F64 or value.ty == typeck.TY_F64);
                    const next = if (consumer == .product and float) blk: {
                        // The adapter's output type is only known inside the loop.
                        const seen = try self.b.readVar(acc_hi, self.b.current_block);
                        const lhs = try self.b.select(.u64, seen, total, try self.b.constU64(@bitCast(@as(f64, 1.0))));
                        try self.b.writeVar(acc_hi, self.b.current_block, try self.b.constU64(1));
                        break :blk try self.b.fmul(lhs, value.val);
                    } else if (consumer == .product) try self.b.mul(total, value.val) else if (float) try self.b.fadd(total, value.val) else try self.b.add(total, value.val);
                    try self.b.writeVar(acc, self.b.current_block, next);
                }
            },
            .extend => |vec| {
                const elem = self.bufferElem(vec.ty);
                if (elem != typeck.TY_ERROR and elem != item.ty) return error.UnsupportedConstruct;
                result = vec;
                try self.collectItem(&result, item);
            },
            .collect => try self.collectItem(&result, item),
            .next, .find, .position => {
                if (consumer == .position) {
                    const index = try self.b.readVar(acc, self.b.current_block);
                    const pred = try self.invokeInlineCallable(consumer.position, item, typeck.TY_BOOL);
                    try self.b.writeVar(acc, self.b.current_block, try self.b.add(index, try self.b.constU64(1)));
                    const found = try self.b.createBlock();
                    try self.b.branch(try self.toScalar(pred), found, header);
                    self.b.switchToBlock(found);
                    try self.b.sealBlock(found);
                    item = .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = index };
                }
                if (consumer == .find) try self.filterItem(consumer.find, item, header);
                result = try self.emitOptionSome(item, hint);
                const join = try self.b.createBlock();
                try self.b.jump(join);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                try self.b.store64(result.val, try self.b.constU64(0), 0);
                try self.b.jump(join);
                try self.b.sealBlock(header);
                self.b.switchToBlock(join);
                try self.b.sealBlock(join);
                return result;
            },
        }
        if (!self.isTerminated()) try self.b.jump(header);
        try self.b.sealBlock(header);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        if (consumer == .fold) {
            const final = try self.emitLoadTyped(state.val, 0, state.ty);
            const join = fold_join orelse return final;
            const some = self.tctx.types.items(.tag)[result.ty] == .option_ty;
            try self.b.store64(result.val, try self.b.constU64(@intFromBool(some)), 0);
            try self.emitStoreTyped(result.val, 8, self.tctx.types.items(.a)[result.ty], final);
            try self.b.jump(join);
            self.b.switchToBlock(join);
            try self.b.sealBlock(join);
            return result;
        }
        if (consumer == .min or consumer == .max) try self.b.store64(result.val, try self.b.readVar(acc, done), 0);
        if (consumer == .any or consumer == .all) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(acc, done) };
        if (consumer == .count or consumer == .sum or consumer == .product) {
            const ty = if (consumer == .count) typeck.TY_USIZE else if (hint == typeck.TY_F64 or self.tctx.isInt(hint)) hint else self.tctx.derefType(item.ty);
            result = .{ .kind = .scalar, .ty = ty, .val = try self.b.readVar(acc, done) };
            if (self.tctx.isInt128(ty)) result = pair128(ty, result.val, try self.b.readVar(acc_hi, done));
            if (consumer == .product and ty == typeck.TY_F64) result.val = try self.b.select(.u64, try self.b.readVar(acc_hi, done), result.val, try self.b.constU64(@bitCast(@as(f64, 1.0))));
        }
        return result;
    }

    fn loadThroughRefs(self: *FnLowerer, arg: Val) !Val {
        var v = arg;
        while (v.kind == .scalar and self.tctx.derefType(v.ty) != v.ty)
            v = try self.emitLoadTyped(v.val, 0, self.tctx.derefType(v.ty));
        return v;
    }

    fn orderedKey(self: *FnLowerer, key: Val) !Val {
        var v = try self.loadThroughRefs(key);
        if (v.kind == .agg_ptr) switch (self.tctx.types.items(.tag)[v.ty]) {
            .struct_ty, .tuple => return v,
            .enum_ty => return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(v.val, 0) },
            .vec_ty, .string_ty, .array, .cow_ty => v = try self.coerceToByteSlice(v),
            else => return error.UnsupportedConstruct,
        };
        return v;
    }

    const KeyOrder = struct { less: ValueId, equal: ValueId };

    fn selectExtremum(self: *FnLowerer, lhs: Val, rhs: Val, minimum: bool) anyerror!Val {
        const less = try self.emitGenericLt(rhs, lhs);
        const a = if (minimum) rhs else lhs;
        const b = if (minimum) lhs else rhs;
        var result = lhs;
        result.val = try self.b.select(.u64, less, a.val, b.val);
        if (lhs.kind == .slice or lhs.kind == .int128)
            result.len = try self.b.select(.u64, less, a.len, b.len);
        return result;
    }

    fn emitGenericLt(self: *FnLowerer, lv: Val, rv: Val) anyerror!ValueId {
        return (try self.compareKeys(lv, rv)).less;
    }

    // Carry equality alongside less-than so nested keys are traversed only once.
    fn compareKeys(self: *FnLowerer, lhs: Val, rhs: Val) anyerror!KeyOrder {
        return self.compareKeyFields(lhs, rhs, 0);
    }

    fn compareKeyFields(self: *FnLowerer, lhs: Val, rhs: Val, depth: u8) anyerror!KeyOrder {
        if (depth == 64) return error.UnsupportedConstruct;
        const x = try self.orderedKey(lhs);
        const y = try self.orderedKey(rhs);
        const b = &self.b;
        if (x.kind != y.kind) return error.UnsupportedConstruct;
        if (x.kind == .agg_ptr) {
            if (x.ty != y.ty) return error.UnsupportedConstruct;
            const finished = try b.createBlock();
            const field_less = self.allocVarId();
            const field_equal = self.allocVarId();
            var field_idx: u32 = 0;
            while (self.tctx.lookupStructFieldByIndex(x.ty, field_idx) orelse self.tupleField(x.ty, field_idx)) |field| : (field_idx += 1) {
                const lhs_field = try self.emitLoadTyped(x.val, field.offset, field.ty);
                const rhs_field = try self.emitLoadTyped(y.val, field.offset, field.ty);
                const order = try self.compareKeyFields(lhs_field, rhs_field, depth + 1);
                try b.writeVar(field_less, b.current_block, order.less);
                try b.writeVar(field_equal, b.current_block, order.equal);
                const next = try b.createBlock();
                try b.branch(order.equal, next, finished);
                b.switchToBlock(next);
                try b.sealBlock(next);
            }
            try b.writeVar(field_less, b.current_block, try b.constU64(0));
            try b.writeVar(field_equal, b.current_block, try b.constU64(1));
            try b.jump(finished);
            b.switchToBlock(finished);
            try b.sealBlock(finished);
            return .{ .less = try b.readVar(field_less, finished), .equal = try b.readVar(field_equal, finished) };
        }
        if (x.kind == .int128) return .{
            .less = (try self.wideBinary(.lt, x, y)).val,
            .equal = (try self.wideBinary(.eq_eq, x, y)).val,
        };
        if (x.kind == .scalar) {
            if (self.tctx.isFloat(x.ty)) return .{
                .less = try b.cmp(.fcmp_lt, x.val, y.val),
                .equal = try b.cmp(.fcmp_eq, x.val, y.val),
            };
            const signed = self.tctx.isSigned(x.ty);
            const a = if (signed) try self.signExtendFromType(x.val, x.ty) else x.val;
            const d = if (signed) try self.signExtendFromType(y.val, y.ty) else y.val;
            return .{ .less = try b.cmp(if (signed) .cmp_lt else .cmp_ult, a, d), .equal = try b.cmp(.cmp_eq, a, d) };
        }
        if (x.kind != .slice) return error.UnsupportedConstruct;

        // The first unequal element decides order. Equal prefixes compare by length.
        const index = try self.iteratorCounter();
        const less = self.allocVarId();
        const equal = self.allocVarId();
        const header = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(index, header);
        try b.writeVar(less, header, try b.cmp(.cmp_ult, x.len, y.len));
        try b.writeVar(equal, header, try b.cmp(.cmp_eq, x.len, y.len));
        try b.branch(try b.bitAnd(try b.cmp(.cmp_ult, i, x.len), try b.cmp(.cmp_ult, i, y.len)), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const elem = self.tctx.sliceElemType(x.ty) orelse typeck.TY_U8;
        if (elem != (self.tctx.sliceElemType(y.ty) orelse typeck.TY_U8)) return error.UnsupportedConstruct;
        const stride = @max(1, self.tctx.layoutOf(elem).size);
        const a = try self.emitLoadTyped(try b.gep(x.val, i, stride), 0, elem);
        const d = try self.emitLoadTyped(try b.gep(y.val, i, stride), 0, elem);
        const part = try self.compareKeyFields(a, d, depth + 1);
        try b.writeVar(less, b.current_block, part.less);
        try b.writeVar(equal, b.current_block, part.equal);
        try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
        try b.branch(part.equal, header, done);
        try b.sealBlock(header);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return .{ .less = try b.readVar(less, done), .equal = try b.readVar(equal, done) };
    }

    fn dedupAdjacent(self: *FnLowerer, seq: Val, elem: TypeId, vec: ?ValueId) anyerror!Val {
        const b = &self.b;
        const layout = self.tctx.layoutOf(elem);
        const stride = @max(1, layout.size);
        const one = try b.constU64(1);
        const first = try b.select(.u64, try b.cmp(.cmp_ult, seq.len, one), seq.len, one);
        const read = self.allocVarId();
        const kept = self.allocVarId();
        const header = try b.createBlock();
        const check = try b.createBlock();
        const keep = try b.createBlock();
        const next = try b.createBlock();
        const done = try b.createBlock();
        try b.writeVar(read, b.current_block, first);
        try b.writeVar(kept, b.current_block, first);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(read, header);
        const n = try b.readVar(kept, header);
        try b.branch(try b.cmp(.cmp_ult, i, seq.len), check, done);
        b.switchToBlock(check);
        try b.sealBlock(check);
        const elem_src = try b.gep(seq.val, i, stride);
        const prev = try b.gep(seq.val, try b.sub(n, one), stride);
        const equal = try self.emitGenericEq(try self.emitLoadTyped(elem_src, 0, elem), try self.emitLoadTyped(prev, 0, elem));
        try b.branch(equal, next, keep);
        b.switchToBlock(keep);
        try b.sealBlock(keep);
        const dst = try b.gep(seq.val, n, stride);
        // Fixed storage still owns the suffix, so move displaced values there.
        if (vec == null) {
            const tmp = try self.emitEntryAlloca(stride, layout.@"align");
            try self.emitCopyBytes(tmp, dst, layout.size);
            try self.emitCopyBytes(dst, elem_src, layout.size);
            try self.emitCopyBytes(elem_src, tmp, layout.size);
        } else {
            try self.emitCopyBytes(dst, elem_src, layout.size);
        }
        try b.writeVar(kept, b.current_block, try b.add(n, one));
        try b.jump(next);
        b.switchToBlock(next);
        try b.sealBlock(next);
        try b.writeVar(read, next, try b.add(i, one));
        try b.jump(header);
        try b.sealBlock(header);
        b.switchToBlock(done);
        try b.sealBlock(done);
        if (vec) |ptr| {
            try b.store64(ptr, n, 8);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        return .{ .kind = .slice, .ty = seq.ty, .val = seq.val, .len = n };
    }

    fn insertionSort(self: *FnLowerer, seq: Val, elem: TypeId, key_fn: ?NodeIndex) anyerror!Val {
        const b = &self.b;
        const layout = self.tctx.layoutOf(elem);
        const stride = @max(1, layout.size);
        const tmp = try self.emitEntryAlloca(stride, layout.@"align");
        const ref = try self.tctx.internRef(self.gpa, elem, false);
        const one = try b.constU64(1);
        const outer = try b.createBlock();
        const start = try b.createBlock();
        const inner = try b.createBlock();
        const check = try b.createBlock();
        const swap = try b.createBlock();
        const next = try b.createBlock();
        const done = try b.createBlock();
        const index = self.allocVarId();
        const cursor = self.allocVarId();
        try b.writeVar(index, b.current_block, one);
        try b.jump(outer);
        b.switchToBlock(outer);
        const i = try b.readVar(index, outer);
        try b.branch(try b.cmp(.cmp_ult, i, seq.len), start, done);
        b.switchToBlock(start);
        try b.sealBlock(start);
        try b.writeVar(cursor, start, i);
        try b.jump(inner);
        b.switchToBlock(inner);
        const j = try b.readVar(cursor, inner);
        try b.branch(try b.cmp(.cmp_eq, j, try b.constU64(0)), next, check);
        b.switchToBlock(check);
        try b.sealBlock(check);
        const prev = try b.sub(j, one);
        const cur_ptr = try b.gep(seq.val, j, stride);
        const prev_ptr = try b.gep(seq.val, prev, stride);
        const cur_key = if (key_fn) |f|
            try self.invokeInlineCallable(f, .{ .kind = .scalar, .ty = ref, .val = cur_ptr }, typeck.TY_ERROR)
        else
            try self.emitLoadTyped(cur_ptr, 0, elem);
        const prev_key = if (key_fn) |f|
            try self.invokeInlineCallable(f, .{ .kind = .scalar, .ty = ref, .val = prev_ptr }, typeck.TY_ERROR)
        else
            try self.emitLoadTyped(prev_ptr, 0, elem);
        try b.branch(try self.emitGenericLt(cur_key, prev_key), swap, next);
        b.switchToBlock(swap);
        try b.sealBlock(swap);
        try self.emitCopyBytes(tmp, cur_ptr, layout.size);
        try self.emitCopyBytes(cur_ptr, prev_ptr, layout.size);
        try self.emitCopyBytes(prev_ptr, tmp, layout.size);
        try b.writeVar(cursor, b.current_block, prev);
        try b.jump(inner);
        try b.sealBlock(inner);
        b.switchToBlock(next);
        try b.sealBlock(next);
        try b.writeVar(index, next, try b.add(i, one));
        try b.jump(outer);
        try b.sealBlock(outer);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    fn searchByKey(self: *FnLowerer, seq: Val, elem: TypeId, target: Val, key_fn: NodeIndex) anyerror!Val {
        const b = &self.b;
        const ref = try self.tctx.internRef(self.gpa, elem, false);
        const index = try self.iteratorCounter();
        const slot = try self.emitEntryAlloca(16, 8);
        const one = try b.constU64(1);
        const header = try b.createBlock();
        const check = try b.createBlock();
        const advance = try b.createBlock();
        const done = try b.createBlock();
        try b.store64(slot, one, 0);
        try b.jump(header);
        b.switchToBlock(header);
        const i = try b.readVar(index, header);
        try b.branch(try b.cmp(.cmp_ult, i, seq.len), check, done);
        b.switchToBlock(check);
        try b.sealBlock(check);
        const ptr = try b.gep(seq.val, i, @max(1, self.tctx.layoutOf(elem).size));
        const key = try self.invokeInlineCallable(key_fn, .{ .kind = .scalar, .ty = ref, .val = ptr }, typeck.TY_ERROR);
        const order = try self.compareKeys(key, target);
        try b.store64(slot, try b.select(.u64, order.equal, try b.constU64(0), one), 0);
        try b.branch(order.less, advance, done);
        b.switchToBlock(advance);
        try b.sealBlock(advance);
        try b.writeVar(index, advance, try b.add(i, one));
        try b.jump(header);
        try b.sealBlock(header);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try b.store64(slot, i, 8);
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, typeck.TY_USIZE), .val = slot };
    }

    // Both float types use binary64 registers. Only f32 memory has a
    // different layout. Rebase normal exponents and scale subnormals exactly.
    fn expandF32(self: *FnLowerer, bits: ValueId) !ValueId {
        const b = &self.b;
        const mag = try b.bitAnd(bits, try b.constU64(0x7fff_ffff));
        const sign = try b.shl(try b.bitAnd(bits, try b.constU64(0x8000_0000)), try b.constU64(32));
        const bias = try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(0x7f80_0000)), try b.constU64(896 << 52), try b.constU64(1792 << 52));
        const normal = try b.add(try b.shl(mag, try b.constU64(29)), bias);
        const tiny = try b.fmul(try b.u64ToF64(mag), try b.constU64(@bitCast(@as(f64, 0x1p-149))));
        return b.bitOr(sign, try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(1 << 23)), tiny, normal));
    }

    fn packF32(self: *FnLowerer, bits: ValueId) !ValueId {
        const b = &self.b;
        const mag = try b.bitAnd(bits, try b.constU64(0x7fff_ffff_ffff_ffff));
        const sign = try b.bitAnd(try b.lsr(bits, try b.constU64(32)), try b.constU64(0x8000_0000));
        // Round the discarded 29 bits to nearest, ties to even.
        const shift = try b.constU64(29);
        const odd = try b.bitAnd(try b.lsr(mag, shift), try b.constU64(1));
        const rounded = try b.add(mag, try b.add(odd, try b.constU64((1 << 28) - 1)));
        const normal = try b.lsr(try b.sub(rounded, try b.constU64(896 << 52)), shift);
        // Adding 2^-97 places the low bit of the sum at 2^-149.
        const bias = try b.constU64(@bitCast(@as(f64, 0x1p-97)));
        const tiny = try b.sub(try b.fadd(mag, bias), bias);
        const finite = try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(897 << 52)), tiny, normal);
        const special = try b.select(.u64, try b.cmp(.fcmp_ne, bits, bits), try b.constU64(0x7fc0_0000), try b.constU64(0x7f80_0000));
        return b.bitOr(sign, try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(1151 << 52)), finite, special));
    }

    fn floatExtrema(self: *FnLowerer, x: ValueId, y: ValueId, minimum: bool) !ValueId {
        const b = &self.b;
        const take_x = if (minimum) try b.cmp(.fcmp_lt, x, y) else try b.cmp(.fcmp_lt, y, x);
        const ordered = try b.select(.u64, take_x, x, y);
        const other = try b.select(.u64, try b.cmp(.fcmp_ne, x, x), y, ordered);
        return b.select(.u64, try b.cmp(.fcmp_ne, y, y), x, other);
    }

    const FloatMethod = enum { is_finite, is_nan, abs, sqrt, exp, min, max, clamp, floor, ceil, round };

    fn floatMethod(self: *FnLowerer, recv: Val, ty: TypeId, name: []const u8, args: []const NodeIndex) anyerror!?Val {
        const op = std.meta.stringToEnum(FloatMethod, name) orelse return null;
        const arity: usize = switch (op) {
            .min, .max => 1,
            .clamp => 2,
            .is_finite, .is_nan, .abs, .sqrt, .exp, .floor, .ceil, .round => 0,
        };
        if (args.len != arity) return null;
        var value = recv;
        while (value.ty != ty) value = try self.emitLoadTyped(value.val, 0, self.tctx.derefType(value.ty));
        const x = value.val;
        const b = &self.b;
        const result = switch (op) {
            .is_nan => return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.fcmp_ne, x, x) },
            .is_finite => {
                const mask = try b.constU64(0x7ff0_0000_0000_0000);
                return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_ne, try b.bitAnd(x, mask), mask) };
            },
            .abs => try b.bitAnd(x, try b.constU64(0x7fff_ffff_ffff_ffff)),
            .sqrt, .exp => blk: {
                const root = if (op == .sqrt) try b.fsqrt(x) else try b.call(try self.helper(.f64_exp), .u64, &.{x});
                break :blk if (ty == typeck.TY_F32) try self.expandF32(try self.packF32(root)) else root;
            },
            .min, .max, .clamp => blk: {
                const y = try self.lowerExprWithHint(args[0], ty);
                const best = try self.floatExtrema(x, y.val, op == .min);
                if (op != .clamp) break :blk best;
                const hi = try self.lowerExprWithHint(args[1], ty);
                break :blk try self.floatExtrema(best, hi.val, true);
            },
            .floor, .ceil, .round => blk: {
                const sign = try b.bitAnd(x, try b.constU64(1 << 63));
                const mag = try b.bitXor(x, sign);
                const small = try b.cmp(.cmp_ult, mag, try b.constU64(@bitCast(@as(f64, 0x1p52))));
                const zero = try b.constU64(0);
                const safe = try b.select(.u64, small, mag, zero);
                const whole = try b.i64ToF64(try b.f64ToI64(safe));
                const frac = try b.fsub(safe, whole);
                const bump = if (op == .round)
                    try b.cmp(.fcmp_le, try b.constU64(@bitCast(@as(f64, 0.5))), frac)
                else
                    try b.bitAnd(try b.cmp(.fcmp_lt, zero, frac), try b.cmp(if (op == .floor) .cmp_ne else .cmp_eq, sign, zero));
                const up = try b.fadd(whole, try b.constU64(@bitCast(@as(f64, 1.0))));
                const signed = try b.bitOr(sign, try b.select(.u64, bump, up, whole));
                break :blk try b.select(.u64, small, signed, x);
            },
        };
        return Val{ .kind = .scalar, .ty = ty, .val = result };
    }

    fn tryIntoArray(self: *FnLowerer, recv: Val, hint: TypeId) !Val {
        const ok = if (hint < self.tctx.types.len and self.tctx.types.items(.tag)[hint] == .result_ty)
            self.tctx.types.items(.a)[hint]
        else
            hint;
        if (ok >= self.tctx.types.len) return error.UnsupportedConstruct;
        const borrowed = switch (self.tctx.types.items(.tag)[ok]) {
            .ref_imm, .ref_mut => true,
            .array => false,
            else => return error.UnsupportedConstruct,
        };
        const ty = if (borrowed) self.tctx.types.items(.a)[ok] else ok;
        if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .array) return error.UnsupportedConstruct;
        const seq = try self.coerceToByteSlice(recv);
        const elem = self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct;
        if (elem != self.tctx.types.items(.a)[ty]) return error.UnsupportedConstruct;
        const n = self.tctx.types.items(.b)[ty];
        const result_ty = try self.tctx.internResult(self.gpa, ok, typeck.TY_I64);
        const layout = self.tctx.layoutOf(result_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        const failed = try self.b.cmp(.cmp_ne, seq.len, try self.b.constU64(n));
        try self.b.store64(slot, failed, 0);
        try self.b.store64(slot, try self.b.constU64(1), 8);

        // Guard the copy so a short slice never reads past its end.
        const copy = try self.b.createBlock();
        const done = try self.b.createBlock();
        try self.b.branch(failed, done, copy);
        self.b.switchToBlock(copy);
        try self.b.sealBlock(copy);
        if (borrowed) {
            try self.b.store64(slot, seq.val, 8);
        } else {
            const payload = try self.b.gep(slot, try self.b.constU64(8), 1);
            try self.emitCopyBytes(payload, seq.val, self.tctx.layoutOf(ty).size);
        }
        try self.b.jump(done);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
    }

    fn isAnyhowError(self: *FnLowerer, ty: TypeId) bool {
        if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .string_ty) return false;
        const owner = self.ws.interner.lookup("anyhow::Error") orelse return false;
        return self.tctx.types.items(.a)[ty] == owner.index();
    }

    // The error keeps an immutable display slice and a pointer to its
    // tagged payload. References returned by downcast borrow that payload.
    fn eraseError(self: *FnLowerer, input: Val, ty: TypeId) anyerror!Val {
        if (input.ty == ty) return input;
        const message = try self.newBuffer(ty);
        const io = input.ty == try self.tctx.internIoError(self.gpa);
        if (io) {
            try self.formatLiteral(message, "os error ");
            try self.formatInteger(message, .{ .kind = .scalar, .ty = typeck.TY_I64, .val = input.val }, "");
        } else {
            try self.formatValue(message, input, "");
        }
        const layout = self.tctx.layoutOf(input.ty);
        const bytes = try self.b.constU64(@as(u64, layout.size) + 16);
        const payload = try self.b.call(try self.helper(.box_alloc), .ptr, &.{bytes});
        try self.b.store64(payload, try self.b.constU64(input.ty), 0);
        try self.emitStoreTyped(payload, 16, input.ty, input);
        try self.b.store64(message.val, payload, 16);
        return message;
    }

    // Darwin SYS_gettimeofday writes a 16-byte timeval. Realtime can move
    // backwards, so Instant subtraction must check ordering before use.
    fn nowNanos(self: *FnLowerer) !ValueId {
        const b = &self.b;
        const tv = try self.emitEntryAlloca(16, 8);
        const zero = try b.constU64(0);
        const rc = try b.syscall(116, &.{ tv, zero, zero });
        try self.emitBoundsCheck(try b.cmp(.cmp_eq, rc, zero));
        const secs = try b.mul(try b.load64(tv, 0), try b.constU64(std.time.ns_per_s));
        const micros = try b.mul(try b.load32(tv, 8), try b.constU64(std.time.ns_per_us));
        return b.add(secs, micros);
    }

    fn durationConstructor(self: *FnLowerer, name: []const u8, args: []const NodeIndex) anyerror!?Val {
        const b = &self.b;
        const new = std.mem.eql(u8, name, "new");
        if (args.len != (if (new) @as(usize, 2) else 1)) return null;
        const scale: u64 = if (new or std.mem.eql(u8, name, "from_secs"))
            std.time.ns_per_s
        else if (std.mem.eql(u8, name, "from_millis"))
            std.time.ns_per_ms
        else if (std.mem.eql(u8, name, "from_micros"))
            std.time.ns_per_us
        else if (std.mem.eql(u8, name, "from_nanos"))
            1
        else
            return null;
        const count = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_U64));
        const extra = if (new) try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_U32)) else try b.constU64(0);
        if (scale > 1) {
            const limit = try b.constU64(std.math.maxInt(u64) / scale);
            try self.emitBoundsCheck(try b.cmp(.cmp_ule, count, limit));
        }
        const base = try b.mul(count, try b.constU64(scale));
        const nanos = try b.add(base, extra);
        if (new) try self.emitBoundsCheck(try b.cmp(.cmp_ule, base, nanos));
        return Val{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = nanos };
    }

    // Like Mutex, standalone execution is single threaded and panic aborts.
    // State 0 is empty, 1 published, 2 initializing. A reentrant get sees None.
    fn onceLockMethod(self: *FnLowerer, cell: Val, name: []const u8, args: []const NodeIndex) anyerror!Val {
        const inner = self.tctx.types.items(.a)[cell.ty];
        const ref = try self.tctx.internRef(self.gpa, inner, false);
        const ptr = try self.b.gep(cell.val, try self.b.constU64(8), 1);
        const value = Val{ .kind = .scalar, .ty = ref, .val = ptr };
        const ready = try self.b.constU64(1);
        if (args.len == 0 and std.mem.eql(u8, name, "get")) {
            const result = try self.emitOptionSome(value, typeck.TY_ERROR);
            try self.b.store64(result.val, try self.b.cmp(.cmp_eq, try self.b.load64(cell.val, 0), ready), 0);
            return result;
        }
        const set = std.mem.eql(u8, name, "set");
        if (args.len != 1 or (!set and !std.mem.eql(u8, name, "get_or_init"))) return error.UnsupportedConstruct;
        const arg = try self.lowerExprWithHint(args[0], if (set) inner else typeck.TY_ERROR);
        if (!set and self.tctx.types.items(.tag)[arg.ty] != .closure_ty) return error.UnsupportedConstruct;
        const state = try self.b.load64(cell.val, 0);
        try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, state, ready));
        const result = if (set) try self.emitResultErr(arg, try self.tctx.internResult(self.gpa, typeck.TY_VOID, inner)) else value;
        const init = try self.b.createBlock();
        const done = try self.b.createBlock();
        try self.b.branch(state, done, init);
        self.b.switchToBlock(init);
        try self.b.sealBlock(init);
        try self.b.store64(cell.val, try self.b.constU64(2), 0);
        const payload = if (set) arg else try self.emitClosureCall(arg.ty, arg, &.{}, inner);
        try self.emitStoreTyped(ptr, 0, inner, payload);
        try self.b.store64(cell.val, ready, 0);
        if (set) try self.b.store64(result.val, try self.b.constU64(0), 0);
        try self.b.jump(done);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        return result;
    }

    // The standalone target has one execution thread. Evaluate operands before
    // the read/modify/write sequence, with no calls or suspension inside it.
    fn atomicMethod(self: *FnLowerer, cell: Val, name: []const u8, args: []const NodeIndex) anyerror!Val {
        const inner = self.tctx.types.items(.a)[cell.ty];
        const load = args.len == 1 and std.mem.eql(u8, name, "load");
        const store = args.len == 2 and std.mem.eql(u8, name, "store");
        const swap = args.len == 2 and std.mem.eql(u8, name, "swap");
        const add = inner == typeck.TY_USIZE and args.len == 2 and std.mem.eql(u8, name, "fetch_add");
        if (!load and !store and !swap and !add) return error.UnsupportedConstruct;

        const node = args[args.len - 1];
        const a = self.ast();
        if (a.nodes.items(.tag)[node] != .expr_path) return error.UnsupportedConstruct;
        const path = self.collectPathSegments(a.nodes.items(.lhs)[node], a.nodes.items(.rhs)[node]);
        if (path.len < 2 or !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "Ordering"))
            return error.UnsupportedConstruct;
        const order = self.tokSlice(path.toks[path.len - 1]);
        if (!(std.mem.eql(u8, order, "SeqCst") or std.mem.eql(u8, order, "Relaxed") or
            (!store and std.mem.eql(u8, order, "Acquire")) or (!load and std.mem.eql(u8, order, "Release")) or
            ((swap or add) and std.mem.eql(u8, order, "AcqRel")))) return error.UnsupportedConstruct;

        if (load) return self.emitLoadTyped(cell.val, 0, inner);
        var next = try self.lowerExprWithHint(args[0], inner);
        if (store) {
            try self.emitStoreTyped(cell.val, 0, inner, next);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        const old = try self.emitLoadTyped(cell.val, 0, inner);
        if (add) next = .{ .kind = .scalar, .ty = inner, .val = try self.b.add(old.val, try self.toScalar(next)) };
        try self.emitStoreTyped(cell.val, 0, inner, next);
        return old;
    }

    fn timeMethod(self: *FnLowerer, recv: Val, ty: TypeId, name: []const u8, args: []const NodeIndex) anyerror!?Val {
        const b = &self.b;
        var v = recv;
        while (v.ty != ty) v = try self.emitLoadTyped(v.val, 0, self.tctx.types.items(.a)[v.ty]);
        if (ty == typeck.TY_INSTANT) {
            const elapsed = std.mem.eql(u8, name, "elapsed");
            const checked = std.mem.eql(u8, name, "checked_duration_since");
            if (elapsed) {
                if (args.len != 0) return null;
            } else if (args.len != 1 or !(checked or std.mem.eql(u8, name, "duration_since") or std.mem.eql(u8, name, "saturating_duration_since"))) return null;
            const end = if (elapsed) try self.nowNanos() else v.val;
            const start = if (elapsed) v.val else try self.toScalar(try self.lowerExprWithHint(args[0], ty));
            const valid = try b.cmp(.cmp_ule, start, end);
            const diff = try b.select(.u64, valid, try b.sub(end, start), try b.constU64(0));
            const duration = Val{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = diff };
            if (!checked) return duration;
            const opt = try self.emitOptionSome(duration, typeck.TY_ERROR);
            try b.store64(opt.val, valid, 0);
            return opt;
        }
        if (args.len != 0) return null;
        const ns = v.val;
        const second = try b.constU64(std.time.ns_per_s);
        if (std.mem.eql(u8, name, "as_secs"))
            return Val{ .kind = .scalar, .ty = typeck.TY_U64, .val = try b.udiv(ns, second) };
        const single = std.mem.eql(u8, name, "as_secs_f32");
        if (single or std.mem.eql(u8, name, "as_secs_f64")) {
            const secs = try b.fdiv(try b.u64ToF64(ns), try b.u64ToF64(second));
            return Val{ .kind = .scalar, .ty = if (single) typeck.TY_F32 else typeck.TY_F64, .val = if (single) try self.expandF32(try self.packF32(secs)) else secs };
        }
        inline for (.{ "millis", "micros", "nanos" }, .{ std.time.ns_per_ms, std.time.ns_per_us, 1 }) |unit, scale| {
            if (std.mem.eql(u8, name, "as_" ++ unit))
                return pair128(typeck.TY_U128, try b.udiv(ns, try b.constU64(scale)), try b.constU64(0));
            if (std.mem.eql(u8, name, "subsec_" ++ unit))
                return Val{ .kind = .scalar, .ty = typeck.TY_U32, .val = try b.udiv(try b.urem(ns, second), try b.constU64(scale)) };
        }
        return null;
    }

    const interrupted_code = 4; // EINTR
    const write_zero_code = std.math.maxInt(u64); // outside positive OS errno values

    // std is outside the parsed trait graph. Share Write's default between
    // method calls and formatted output, honoring concrete overrides first.
    fn emitWriterAll(self: *FnLowerer, recv: Val, data: Val) anyerror!Val {
        const ty = self.tctx.derefAll(recv.ty);
        const owner = self.tctx.structNameSym(ty) orelse return error.UnknownFunction;
        if (self.tctx.sliceElemType(data.ty) != typeck.TY_U8) return error.UnsupportedConstruct;
        const all = try self.ws.interner.intern(self.gpa, "write_all");
        if (self.res.lookupMethodOrTraitDefault(owner, all)) |item| {
            const override = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
            return self.emitPreEvaluatedCall(override, recv, &.{data});
        }
        const write = try self.ws.interner.intern(self.gpa, "write");
        const item = self.res.lookupMethodOrTraitDefault(owner, write) orelse return error.UnknownFunction;
        const method = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
        const io_err = try self.tctx.internIoError(self.gpa);
        const expected = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, io_err);
        const spec = self.out.fn_specs.items[method];
        if (spec.param_len != 2 or !spec.params[0].is_self or self.tctx.sliceElemType(spec.params[1].ty) != typeck.TY_U8 or
            self.out.fn_abis.items[method].ret_ty != expected) return error.UnsupportedConstruct;

        const result_ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, io_err);
        const result = try self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, result_ty);
        const b = &self.b;
        const zero = try b.constU64(0);
        const cursor = self.allocVarId();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const fail = try b.createBlock();
        const done = try b.createBlock();
        try b.writeVar(cursor, b.current_block, zero);
        try b.jump(head);
        b.switchToBlock(head);
        const offset = try b.readVar(cursor, head);
        try b.branch(try b.cmp(.cmp_ult, offset, data.len), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const remaining = try b.sub(data.len, offset);
        const tail = Val{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.gep(data.val, offset, 1), .len = remaining };
        const step = try self.emitPreEvaluatedCall(method, recv, &.{tail});
        const ok = try b.cmp(.cmp_eq, try b.load64(step.val, 0), zero);
        const payload = try b.load64(step.val, 8);
        const progress = try b.bitAnd(try b.cmp(.cmp_ne, payload, zero), try b.cmp(.cmp_ule, payload, remaining));
        const interrupted = try b.cmp(.cmp_eq, payload, try b.constU64(interrupted_code));
        try b.writeVar(cursor, b.current_block, try b.add(offset, try b.select(.u64, ok, payload, zero)));
        try b.branch(try b.select(.u64, ok, progress, interrupted), head, fail);
        try b.sealBlock(head);
        b.switchToBlock(fail);
        try b.sealBlock(fail);
        try b.store64(result.val, try b.constU64(1), 0);
        try b.store64(result.val, try b.select(.u64, ok, try b.constU64(write_zero_code), payload), 8);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return result;
    }

    fn lowerMethodCall(self: *FnLowerer, call_node: NodeIndex, name_tok: u32, recv_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const meth_name = self.tokSlice(name_tok);
        const args = self.ast().methodCallArgs(call_node);
        if (try self.collectionEntry(recv_node, meth_name, args)) |result| return result;

        // Evaluate receiver carefully: if it's an lvalue aggregate, preserve its address so `&mut self` mutates in place!
        const unwrap_result = (args.len == 0 and std.mem.eql(u8, meth_name, "unwrap")) or
            (args.len == 1 and std.mem.eql(u8, meth_name, "expect"));
        const recv_hint: TypeId = if (unwrap_result and hint_ty != typeck.TY_ERROR)
            try self.tctx.internResult(self.gpa, hint_ty, typeck.TY_I64)
        else if (args.len == 1 and (std.mem.eql(u8, meth_name, "ok_or") or std.mem.eql(u8, meth_name, "ok_or_else")) and
            hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
            try self.tctx.internOption(self.gpa, self.tctx.types.items(.a)[hint_ty])
        else if (args.len == 0 and std.mem.eql(u8, meth_name, "ok") and
            hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
            try self.tctx.internResult(self.gpa, self.tctx.types.items(.a)[hint_ty], typeck.TY_I64)
        else if (std.mem.eql(u8, meth_name, "concat") and args.len == 0) blk: {
            if (self.tctx.sliceElemType(hint_ty)) |elem| {
                const inner = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
                break :blk try self.tctx.internSlice(self.gpa, inner);
            }
            break :blk typeck.TY_ERROR;
        } else typeck.TY_ERROR;
        const recv_lv = try self.tryLowerLvalueAddr(recv_node);
        const recv: Val = if (recv_lv) |lv| blk: {
            if (self.tctx.isAggregate(lv.ty)) {
                break :blk Val{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr };
            }
            break :blk try self.lowerExprWithHint(recv_node, recv_hint);
        } else try self.lowerExprWithHint(recv_node, recv_hint);
        const time_ty = self.tctx.derefAll(recv.ty);
        if (self.tctx.structNameSym(time_ty)) |sym| {
            const name = self.ws.interner.get(sym);
            const sender = std.mem.eql(u8, name, "$mpsc::Sender");
            if (sender or std.mem.eql(u8, name, "$mpsc::Receiver")) {
                const end = try self.loadThroughRefs(recv);
                const field = self.tctx.lookupStructFieldByIndex(time_ty, 0) orelse return error.UnsupportedConstruct;
                const ty = self.tctx.types.items(.a)[field.ty];
                const elem = self.bufferElem(ty);
                const queue = try self.b.load64(end.val, 0);
                const vec = Val{ .kind = .agg_ptr, .ty = ty, .val = queue };
                if (sender and args.len == 0 and std.mem.eql(u8, meth_name, "clone")) {
                    const copy = try self.emitEntryAlloca(8, 8);
                    try self.b.store64(copy, queue, 0);
                    return .{ .kind = .agg_ptr, .ty = time_ty, .val = copy };
                }
                if (sender and args.len == 1 and std.mem.eql(u8, meth_name, "send")) {
                    const value = try self.lowerExprWithHint(args[0], elem);
                    if (value.ty != elem) return error.UnsupportedConstruct;
                    const err = try self.tctx.createAnonStruct(self.gpa, try self.ws.interner.intern(self.gpa, "$mpsc::SendError"), &.{.empty}, &.{elem});
                    const result_ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, err);
                    const result = try self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, result_ty);
                    const push = try self.b.createBlock();
                    const closed = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    try self.b.branch(try self.b.load64(queue, 24), closed, push);
                    self.b.switchToBlock(closed);
                    try self.b.sealBlock(closed);
                    try self.b.store64(result.val, try self.b.constU64(1), 0);
                    try self.emitStoreTyped(result.val, 8, elem, value);
                    try self.b.jump(done);
                    self.b.switchToBlock(push);
                    try self.b.sealBlock(push);
                    try self.pushVec(vec, value);
                    try self.b.jump(done);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    return result;
                }
                if (!sender and args.len == 0 and std.mem.eql(u8, meth_name, "iter")) {
                    const iter = try self.vecIntoIter(vec, elem);
                    const zero = try self.b.constU64(0);
                    for (0..3) |i| try self.b.store64(queue, zero, @intCast(i * 8));
                    return iter;
                }
            }
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "join")) {
            if (self.tctx.structNameSym(recv.ty)) |sym| {
                if (std.mem.eql(u8, self.ws.interner.get(sym), "std::thread::JoinHandle")) {
                    const task = self.tctx.lookupStructFieldByIndex(recv.ty, 0) orelse return error.UnsupportedConstruct;
                    const env = Val{ .kind = .agg_ptr, .ty = task.ty, .val = recv.val };
                    const result = try self.emitClosureCall(task.ty, env, &.{}, typeck.TY_ERROR);
                    const any = try self.tctx.internDynTrait(self.gpa, try self.ws.interner.intern(self.gpa, "Any"));
                    const payload = try self.tctx.internBox(self.gpa, any);
                    return self.emitResultOk(result, try self.tctx.internResult(self.gpa, result.ty, payload));
                }
            }
        }
        if (time_ty == typeck.TY_INSTANT or time_ty == typeck.TY_DURATION) {
            if (try self.timeMethod(recv, time_ty, meth_name, args)) |result| return result;
        }
        if (args.len == 0 and recv.ty == typeck.TY_CHAR and std.mem.eql(u8, meth_name, "len_utf8"))
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = (try self.charBytes(recv.val)).len };
        if (args.len == 0 and (std.mem.eql(u8, meth_name, "valid_up_to") or std.mem.eql(u8, meth_name, "error_len")) and self.tctx.derefAll(recv.ty) == try self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "Utf8Error"))) {
            const detail = if (recv.ty == self.tctx.derefAll(recv.ty)) recv.val else try self.b.load64(recv.val, 0);
            if (std.mem.eql(u8, meth_name, "valid_up_to")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.lsr(detail, try self.b.constU64(2)) };
            const n = try self.b.bitAnd(detail, try self.b.constU64(3));
            const opt = try self.emitOptionSome(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = n }, typeck.TY_ERROR);
            try self.b.store64(opt.val, try self.b.cmp(.cmp_ne, n, try self.b.constU64(0)), 0);
            return opt;
        }
        const buffer_ty = self.tctx.derefAll(recv.ty);
        if (args.len == 0 and std.mem.eql(u8, meth_name, "kind") and buffer_ty == try self.tctx.internIoError(self.gpa))
            return .{ .kind = .scalar, .ty = typeck.TY_I64, .val = (try self.loadThroughRefs(recv)).val };
        if (args.len == 0 and self.isAnyhowError(buffer_ty)) {
            if (std.mem.eql(u8, meth_name, "chain")) {
                const array = try self.tctx.internArray(self.gpa, buffer_ty, 1);
                const source: Val = .{ .kind = .agg_ptr, .ty = array, .val = recv.val };
                return self.iteratorHandle((try self.iteratorSource(source, true)) orelse return error.UnsupportedConstruct);
            }
            if (std.mem.eql(u8, meth_name, "downcast_ref")) {
                const span = self.ast().method_turbofish.get(call_node) orelse return error.UnsupportedConstruct;
                const target = try self.resolveTypeSpan(span[0], span[1]);
                if (target == typeck.TY_ERROR) return error.UnsupportedConstruct;
                const reference = try self.tctx.internRef(self.gpa, target, false);
                const payload = try self.b.load64(recv.val, 16);
                const actual = try self.b.load64(payload, 0);
                const ptr = try self.b.gep(payload, try self.b.constU64(16), 1);
                const result = try self.emitOptionSome(.{ .kind = .scalar, .ty = reference, .val = ptr }, typeck.TY_ERROR);
                try self.b.store64(result.val, try self.b.cmp(.cmp_eq, actual, try self.b.constU64(target)), 0);
                return result;
            }
        }
        if (buffer_ty < self.tctx.types.len and self.tctx.types.items(.tag)[buffer_ty] == .string_ty) {
            const owner_id = self.tctx.types.items(.a)[buffer_ty];
            const owner: SymId = if (owner_id == 0) try self.ws.interner.intern(self.gpa, "String") else @fromBackingInt(@intCast(owner_id));
            const method = try self.ws.interner.intern(self.gpa, meth_name);
            if (self.res.lookupMethodOrTraitDefault(owner, method)) |item|
                return self.emitGenericItemCall(item, buffer_ty, recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
            if (args.len == 0 and std.mem.eql(u8, self.ws.interner.get(owner), "OsString")) {
                if (std.mem.eql(u8, meth_name, "into_vec")) return .{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_U8), .val = recv.val };
                if (std.mem.eql(u8, meth_name, "as_os_str")) {
                    var view = try self.coerceToByteSlice(recv);
                    view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                    return view;
                }
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "into_string") and std.mem.eql(u8, self.ws.interner.get(owner), "OsString")) {
                const bytes = try self.coerceToByteSlice(recv);
                const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ bytes.val, bytes.len });
                const string = try self.tctx.internString(self.gpa);
                const result = try self.emitResultOk(.{ .kind = .agg_ptr, .ty = string, .val = recv.val }, try self.tctx.internResult(self.gpa, string, buffer_ty));
                try self.b.store64(result.val, try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0)), 0);
                return result;
            }
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "parse")) {
            const parse_source = self.tctx.derefAll(recv.ty);
            if (parse_source == typeck.TY_STR or self.tctx.types.items(.tag)[parse_source] == .string_ty) {
                const target = if (self.ast().method_turbofish.get(call_node)) |span|
                    try self.resolveTypeSpan(span[0], span[1])
                else if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                    self.tctx.types.items(.a)[hint_ty]
                else
                    typeck.TY_ERROR;
                if (target != typeck.TY_ERROR) return self.parseValue(target, recv);
            }
        }
        const cell_ty = self.tctx.derefAll(recv.ty);
        if (self.tctx.types.items(.tag)[cell_ty] == .mutex_ty and args.len == 0 and std.mem.eql(u8, meth_name, "lock")) {
            if (self.lock_binding != call_node) return error.UnsupportedConstruct;
            const locks = self.lock_slots orelse return error.UnsupportedConstruct;
            const mutex = try self.loadThroughRefs(recv);
            // Standalone execution is single threaded and panic aborts. Reject
            // reentry before creating a second mutable pointer to the payload.
            try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, try self.b.load64(mutex.val, 0), try self.b.constU64(0)));
            try self.b.store64(mutex.val, try self.b.constU64(1), 0);
            try locks.append(self.gpa, mutex.val);
            const guard = try self.tctx.internRef(self.gpa, self.tctx.types.items(.a)[cell_ty], true);
            const ptr = try self.b.gep(mutex.val, try self.b.constU64(8), 1);
            return self.emitResultOk(.{ .kind = .scalar, .ty = guard, .val = ptr }, typeck.TY_ERROR);
        }
        if (self.tctx.types.items(.tag)[cell_ty] == .once_lock_ty)
            return self.onceLockMethod(try self.loadThroughRefs(recv), meth_name, args);
        if (self.tctx.types.items(.tag)[cell_ty] == .atomic_ty)
            return self.atomicMethod(try self.loadThroughRefs(recv), meth_name, args);
        if (self.tctx.types.items(.tag)[cell_ty] == .cell_ty) {
            const cell = try self.loadThroughRefs(recv);
            const inner = self.tctx.types.items(.a)[cell_ty];
            const replace = args.len == 1 and std.mem.eql(u8, meth_name, "replace");
            const set = args.len == 1 and std.mem.eql(u8, meth_name, "set");
            const get = args.len == 0 and std.mem.eql(u8, meth_name, "get");
            // get requires Copy and set must drop the old value. Restrict both
            // to known Copy types until trait and drop evidence is available.
            if (get or set) switch (self.tctx.types.items(.tag)[inner]) {
                .prim, .ref_imm, .ptr_const, .ptr_mut, .fn_ptr => {},
                else => return error.UnsupportedConstruct,
            };
            if (get) return self.emitLoadTyped(cell.val, 0, inner);
            if (set or replace) {
                // Evaluate first: the argument can itself mutate this Cell.
                const next = try self.lowerExprWithHint(args[0], inner);
                var old = Val{ .kind = .void_val, .ty = typeck.TY_VOID };
                if (replace) {
                    old = try self.emitLoadTyped(cell.val, 0, inner);
                    if (old.kind == .agg_ptr) {
                        const layout = self.tctx.layoutOf(inner);
                        old.val = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
                        try self.emitCopyBytes(old.val, cell.val, layout.size);
                    }
                }
                try self.emitStoreTyped(cell.val, 0, inner, next);
                return old;
            }
        }
        if (self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] == .string_ty) {
            if (args.len == 1 and std.mem.eql(u8, meth_name, "write_str")) {
                try self.extendVec(recv, try self.lowerExpr(args[0]));
                return self.formatOk();
            }
            if (args.len == 1 and std.mem.eql(u8, meth_name, "debug_struct")) {
                try self.extendVec(recv, try self.lowerExpr(args[0]));
                try self.formatLiteral(recv, " { ");
                return recv;
            }
            if (args.len == 2 and std.mem.eql(u8, meth_name, "field")) {
                const key = try self.lowerExpr(args[0]);
                const value = try self.lowerExpr(args[1]);
                try self.extendVec(recv, key);
                try self.formatLiteral(recv, ": ");
                try self.formatValue(recv, value, "?");
                try self.formatLiteral(recv, ", ");
                return recv;
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "finish")) {
                try self.formatLiteral(recv, "}");
                return self.formatOk();
            }
        }
        if (self.tctx.isInt(recv.ty)) {
            if (try self.integerMethod(recv, meth_name, args)) |result| return result;
        }
        // Auto-deref `&int` receiver for methods like `w.to_le_bytes()` inside `.iter().flat_map(|w| w.to_le_bytes())`!
        const deref_int_ty = self.tctx.derefAll(recv.ty);
        if (args.len == 0 and std.mem.eql(u8, meth_name, "try_into") and deref_int_ty < self.tctx.types.len) {
            const tag = self.tctx.types.items(.tag)[deref_int_ty];
            if (recv.kind == .slice or tag == .array or tag == .vec_ty)
                return self.tryIntoArray(recv, hint_ty);
        }
        if (self.tctx.isFloat(deref_int_ty)) {
            if (try self.floatMethod(recv, deref_int_ty, meth_name, args)) |result| return result;
        }
        if (deref_int_ty != recv.ty and self.tctx.isInt(deref_int_ty)) {
            const loaded_int = try self.emitLoadTyped(try self.toScalar(recv), 0, deref_int_ty);
            if (try self.integerMethod(loaded_int, meth_name, args)) |result| return result;
        }

        if (args.len == 1 and std.mem.eql(u8, meth_name, "map") and
            deref_int_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_int_ty] == .array and
            !self.iterators.contains(recv.val))
            return self.lowerArrayTransform(recv, args[0], hint_ty);
        const dedup = args.len == 0 and std.mem.eql(u8, meth_name, "dedup");
        if (dedup or
            (args.len == 0 and (std.mem.eql(u8, meth_name, "sort") or std.mem.eql(u8, meth_name, "sort_unstable"))) or
            (args.len == 1 and (std.mem.eql(u8, meth_name, "sort_by_key") or std.mem.eql(u8, meth_name, "sort_unstable_by_key"))) or
            (args.len == 2 and std.mem.eql(u8, meth_name, "binary_search_by_key")))
        {
            const base = self.tctx.derefAll(recv.ty);
            if (recv.kind == .slice or (base < self.tctx.types.len and
                (self.tctx.types.items(.tag)[base] == .vec_ty or self.tctx.types.items(.tag)[base] == .array)))
            {
                const seq = try self.coerceToByteSlice(recv);
                const elem = self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct;
                if (dedup) {
                    const is_vec = base < self.tctx.types.len and self.tctx.types.items(.tag)[base] == .vec_ty;
                    return self.dedupAdjacent(seq, elem, if (is_vec) recv.val else null);
                }
                if (args.len < 2) return self.insertionSort(seq, elem, if (args.len == 1) args[0] else null);
                return self.searchByKey(seq, elem, try self.lowerExpr(args[0]), args[1]);
            }
        }
        if (try self.fsMethod(recv, meth_name, args)) |result| return result;
        if (try self.collectionMethod(recv_node, recv, meth_name, args)) |result| return result;
        var iterator_hint = hint_ty;
        if (std.mem.eql(u8, meth_name, "collect") or std.mem.eql(u8, meth_name, "sum") or std.mem.eql(u8, meth_name, "product")) {
            if (self.ast().method_turbofish.get(call_node)) |span| {
                const end = span[1] + @as(u32, @intFromBool(self.lexed().tokens.items(.tag)[span[1]] == .shr));
                const explicit = try self.resolveTypeSpan(span[0], end);
                if (explicit != typeck.TY_ERROR) iterator_hint = explicit;
            }
        }
        if (try self.iteratorMethod(recv, meth_name, args, iterator_hint)) |result| return result;
        if (args.len == 0 and std.mem.eql(u8, meth_name, "by_ref")) {
            if (self.iterators.contains(recv.val)) return recv;
            const ty = self.tctx.derefAll(recv.ty);
            if (self.tctx.structNameSym(ty)) |owner| {
                if (self.ws.interner.lookup("next")) |next| {
                    if (self.res.lookupMethodOrTraitDefault(owner, next) != null)
                        return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, ty, true), .val = recv.val };
                }
            }
        }
        if (self.isBoxedError(recv.ty) and args.len == 0 and std.mem.eql(u8, meth_name, "as_ref")) {
            const ty = try self.tctx.internRef(self.gpa, self.tctx.derefType(recv.ty), false);
            return .{ .kind = .dyn_obj, .ty = ty, .val = recv.val, .len = try self.b.load64(recv.val, 16) };
        }
        if (recv.kind == .dyn_obj) return self.emitDynCall(recv, meth_name, args);
        // Iterating over a slice of trait references yields &&dyn Trait.
        const pointee = self.tctx.derefType(recv.ty);
        if (recv.kind == .scalar and self.tctx.isFatDyn(pointee)) {
            return self.emitDynCall(try self.emitLoadTyped(recv.val, 0, pointee), meth_name, args);
        }

        const io_ty = self.tctx.derefAll(recv.ty);
        if (io_ty < self.tctx.types.len and self.tctx.types.items(.tag)[io_ty] == .cow_ty and args.len == 0) {
            if (std.mem.eql(u8, meth_name, "into_owned")) return self.cowOwned(recv, io_ty, false);
            if (std.mem.eql(u8, meth_name, "to_mut")) return self.cowOwned(recv, io_ty, true);
            const bytes = try self.coerceToByteSlice(recv);
            if (std.mem.eql(u8, meth_name, "as_ref") or std.mem.eql(u8, meth_name, "deref")) return bytes;
            if (std.mem.eql(u8, meth_name, "as_bytes")) return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = bytes.val, .len = bytes.len };
            if (std.mem.eql(u8, meth_name, "len")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = bytes.len };
            if (std.mem.eql(u8, meth_name, "is_empty")) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, bytes.len, try self.b.constU64(0)) };
        }
        if (self.out.output_stream_ty == io_ty) {
            if (args.len == 1 and std.mem.eql(u8, meth_name, "write_all"))
                return self.lowerWrite(recv, try self.coerceToByteSlice(try self.lowerExpr(args[0])));
            if (args.len == 1 and std.mem.eql(u8, meth_name, "write")) {
                const data = try self.coerceToByteSlice(try self.lowerExpr(args[0]));
                const res = try self.lowerWrite(recv, data);
                const slot = try self.emitEntryAlloca(16, 8);
                const tag_v = try self.b.load64(res.val, 0);
                try self.b.store64(slot, tag_v, 0);
                const err_v = try self.b.load64(res.val, 8);
                const payload = try self.b.select(.u64, try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)), data.len, err_v);
                try self.b.store64(slot, payload, 8);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa)), .val = slot };
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "flush")) {
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, try self.b.constU64(0), 0);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)), .val = slot };
            }
        }
        if (self.isArgs(io_ty)) {
            if (args.len == 0 and std.mem.eql(u8, meth_name, "count")) {
                const argc = try self.b.load64(recv.val, 0);
                const idx = try self.b.load64(recv.val, 16);
                const rem = try self.b.select(.u64, try self.b.cmp(.cmp_ult, idx, argc), try self.b.sub(argc, idx), try self.b.constU64(0));
                try self.b.store64(recv.val, argc, 16);
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = rem };
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "next")) return self.argsNext(recv);
            const skip = std.mem.eql(u8, meth_name, "skip");
            if (args.len == 1 and (skip or std.mem.eql(u8, meth_name, "nth"))) {
                const n = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
                const argc = try self.b.load64(recv.val, 0);
                const idx = try self.b.load64(recv.val, 16);
                const remaining = try self.b.sub(argc, idx);
                const step = try self.b.select(.u64, try self.b.cmp(.cmp_ult, n, remaining), n, remaining);
                try self.b.store64(recv.val, try self.b.add(idx, step), 16);
                if (skip) return recv;
                return self.argsNext(recv);
            }
        }
        // Both range types store the original end, including at the integer maximum.
        if (io_ty < self.tctx.types.len and self.tctx.types.items(.tag)[io_ty] == .range_ty and args.len == 1 and std.mem.eql(u8, meth_name, "contains")) {
            const elem_ty = self.tctx.types.items(.a)[io_ty];
            const inclusive = self.tctx.types.items(.b)[io_ty] != 0;
            const lo = try self.b.load64(recv.val, 0);
            const hi = try self.b.load64(recv.val, 8);
            var item_v = try self.lowerExpr(args[0]);
            const item_deref = self.tctx.derefType(item_v.ty);
            if (item_deref != item_v.ty) item_v = try self.emitLoadTyped(try self.toScalar(item_v), 0, item_deref);
            const x_s = try self.toScalar(item_v);
            const signed = self.tctx.isSigned(item_v.ty) or self.tctx.isSigned(elem_ty);
            const float = self.tctx.isFloat(elem_ty);
            const le: Op = if (float) .fcmp_le else if (signed) .cmp_le else .cmp_ule;
            const lt: Op = if (float) .fcmp_lt else if (signed) .cmp_lt else .cmp_ult;
            const above_start = try self.b.cmp(le, lo, x_s);
            const within_end = try self.b.cmp(if (inclusive) le else lt, x_s, hi);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.bitAnd(above_start, within_end) };
        }
        if (self.out.byte_matches_ty == io_ty and args.len == 0 and std.mem.eql(u8, meth_name, "count")) {
            const ptr = try self.b.load64(recv.val, 0);
            const needle = try self.b.load64(recv.val, 8);
            const len = try self.b.load64(recv.val, 16);
            const count = try self.b.call(try self.helper(.memchr_count), .u64, &.{ ptr, needle, len });
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = count };
        }
        const reverse = std.mem.eql(u8, meth_name, "rfind_byte");
        if (args.len == 1 and (reverse or std.mem.eql(u8, meth_name, "find_byte")) and
            (recv.kind == .slice or (io_ty < self.tctx.types.len and (self.tctx.types.items(.tag)[io_ty] == .cow_ty or
                (self.tctx.types.items(.tag)[io_ty] == .vec_ty and self.tctx.types.items(.a)[io_ty] == typeck.TY_U8)))))
        {
            const bytes = try self.coerceToByteSlice(recv);
            const needle = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_U8));
            return self.bytePosition(bytes, needle, reverse);
        }

        if ((std.mem.eql(u8, meth_name, "get") or std.mem.eql(u8, meth_name, "get_mut")) and args.len == 1) {
            const base_ty = self.tctx.derefAll(recv.ty);
            if (recv.kind == .slice or (base_ty < self.tctx.types.len and switch (self.tctx.types.items(.tag)[base_ty]) {
                .array, .vec_ty, .string_ty => true,
                else => false,
            })) return self.sliceAccess(recv, args[0], null, true);
        }

        // Sequence methods shared across `&[T]` / `&mut [T]` / `[T; N]` / `Vec<T>` / `String` / `&str`:
        // `first`, `first_mut`, `last`, `last_mut`, `starts_with`, `ends_with`, `copy_from_slice`, `fill`, `to_vec`, `concat`
        {
            const base_ty = self.tctx.derefAll(recv.ty);
            const is_seq = recv.kind == .slice or (base_ty < self.tctx.types.len and switch (self.tctx.types.items(.tag)[base_ty]) {
                .array, .vec_ty, .string_ty => true,
                else => false,
            });
            if (is_seq) {
                // BStr is a transparent view of [u8]. Borrow the buffer without
                // copying or validating UTF-8, and retain its exact byte length.
                if (args.len == 0 and std.mem.eql(u8, meth_name, "as_bstr") and
                    base_ty != typeck.TY_STR and self.tctx.types.items(.tag)[base_ty] != .string_ty)
                {
                    const bytes = try self.coerceToByteSlice(recv);
                    if (self.tctx.sliceElemType(bytes.ty) == typeck.TY_U8)
                        return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = bytes.val, .len = bytes.len };
                }
                if ((std.mem.eql(u8, meth_name, "first") or std.mem.eql(u8, meth_name, "first_mut")) and args.len == 0) {
                    const sl = try self.coerceToByteSlice(recv);
                    const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                    const is_mut = std.mem.eql(u8, meth_name, "first_mut");
                    const ref_elem_ty = try self.tctx.internRef(self.gpa, elem_ty, is_mut);
                    const opt_ty = try self.tctx.internOption(self.gpa, ref_elem_ty);
                    const has_any = try self.b.cmp(.cmp_ne, sl.len, try self.b.constU64(0));
                    const slot = try self.emitEntryAlloca(16, 8);
                    try self.b.store64(slot, has_any, 0);
                    try self.b.store64(slot, sl.val, 8);
                    return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
                }
                if ((std.mem.eql(u8, meth_name, "last") or std.mem.eql(u8, meth_name, "last_mut")) and args.len == 0) {
                    const sl = try self.coerceToByteSlice(recv);
                    const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                    const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                    const is_mut = std.mem.eql(u8, meth_name, "last_mut");
                    const ref_elem_ty = try self.tctx.internRef(self.gpa, elem_ty, is_mut);
                    const opt_ty = try self.tctx.internOption(self.gpa, ref_elem_ty);
                    const has_any = try self.b.cmp(.cmp_ne, sl.len, try self.b.constU64(0));
                    const last_idx = try self.b.sub(sl.len, try self.b.constU64(1));
                    const elem_ptr = try self.b.gep(sl.val, last_idx, elem_sz);
                    const slot = try self.emitEntryAlloca(16, 8);
                    try self.b.store64(slot, has_any, 0);
                    try self.b.store64(slot, elem_ptr, 8);
                    return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
                }
                const is_text = base_ty == typeck.TY_STR or (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .string_ty);
                if (!is_text and args.len == 1 and std.mem.eql(u8, meth_name, "contains")) {
                    const seq = try self.coerceToByteSlice(recv);
                    const elem = self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct;
                    const arg = try self.lowerExprWithHint(args[0], try self.tctx.internRef(self.gpa, elem, false));
                    const target = if (arg.ty != elem and self.tctx.derefType(arg.ty) == elem)
                        try self.emitLoadTyped(try self.toScalar(arg), 0, elem)
                    else
                        arg;
                    const check = try self.b.createBlock();
                    const body = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    const index = self.allocVarId();
                    const found = self.allocVarId();
                    const zero = try self.b.constU64(0);
                    try self.b.writeVar(index, self.b.current_block, zero);
                    try self.b.writeVar(found, self.b.current_block, zero);
                    try self.b.jump(check);
                    self.b.switchToBlock(check);
                    const i = try self.b.readVar(index, check);
                    try self.b.branch(try self.b.cmp(.cmp_ult, i, seq.len), body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    const ptr = try self.b.gep(seq.val, i, @max(1, self.tctx.layoutOf(elem).size));
                    const same = try self.emitGenericEq(try self.emitLoadTyped(ptr, 0, elem), target);
                    try self.b.writeVar(found, self.b.current_block, same);
                    try self.b.writeVar(index, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
                    try self.b.branch(same, done, check);
                    try self.b.sealBlock(check);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(found, done) };
                }
                const find_index = is_text and std.mem.eql(u8, meth_name, "find");
                const search = find_index or (is_text and std.mem.eql(u8, meth_name, "contains"));
                const suffix = std.mem.eql(u8, meth_name, "ends_with");
                if (args.len == 1 and (search or suffix or std.mem.eql(u8, meth_name, "starts_with"))) {
                    const sl = try self.coerceToByteSlice(recv);
                    const pattern = try self.lowerExprWithHint(args[0], if (is_text) typeck.TY_ERROR else sl.ty);
                    const pattern_ty = self.tctx.derefAll(pattern.ty);
                    if (is_text and pattern.ty != typeck.TY_CHAR and pattern_ty != typeck.TY_STR and
                        (pattern_ty >= self.tctx.types.len or self.tctx.types.items(.tag)[pattern_ty] != .string_ty))
                        return error.UnsupportedConstruct;
                    const needle = if (is_text and pattern.ty == typeck.TY_CHAR)
                        try self.charBytes(try self.toScalar(pattern))
                    else
                        try self.coerceToByteSlice(pattern);
                    const elem = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                    const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
                    const zero = try self.b.constU64(0);
                    const last = try self.b.sub(sl.len, needle.len);
                    const compare = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    const index = self.allocVarId();
                    const matched = self.allocVarId();
                    try self.b.writeVar(index, self.b.current_block, if (suffix) last else zero);
                    try self.b.writeVar(matched, self.b.current_block, zero);
                    try self.b.branch(try self.b.cmp(.cmp_ule, needle.len, sl.len), compare, done);

                    // Include the final window and let an empty pattern match at byte zero.
                    self.b.switchToBlock(compare);
                    const i = try self.b.readVar(index, compare);
                    const ptr = try self.b.gep(sl.val, i, stride);
                    const same = try self.sequenceEq(.{ .kind = .slice, .ty = sl.ty, .val = ptr, .len = needle.len }, needle);
                    try self.b.writeVar(matched, self.b.current_block, same);
                    if (search) {
                        const advance = try self.b.createBlock();
                        try self.b.branch(same, done, advance);
                        self.b.switchToBlock(advance);
                        try self.b.sealBlock(advance);
                        try self.b.writeVar(index, advance, try self.b.add(i, try self.b.constU64(1)));
                        try self.b.branch(try self.b.cmp(.cmp_ult, i, last), compare, done);
                    } else {
                        try self.b.jump(done);
                    }
                    try self.b.sealBlock(compare);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    const found = try self.b.readVar(matched, done);
                    if (!find_index) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = found };
                    const slot = try self.emitEntryAlloca(16, 8);
                    try self.b.store64(slot, found, 0);
                    try self.b.store64(slot, try self.b.readVar(index, done), 8);
                    return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, typeck.TY_USIZE), .val = slot };
                }
                const split_mut = std.mem.eql(u8, meth_name, "split_at_mut");
                if (!is_text and args.len == 1 and (split_mut or std.mem.eql(u8, meth_name, "split_at"))) {
                    const sl = try self.coerceToByteSlice(recv);
                    const mid = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
                    try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, mid, sl.len));
                    const elem = self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
                    const ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), split_mut);
                    const right = try self.b.gep(sl.val, mid, @max(self.tctx.layoutOf(elem).size, 1));
                    return self.tuplePair(
                        .{ .kind = .slice, .ty = ty, .val = sl.val, .len = mid },
                        .{ .kind = .slice, .ty = ty, .val = right, .len = try self.b.sub(sl.len, mid) },
                    );
                }
                const within = !is_text and args.len == 2 and std.mem.eql(u8, meth_name, "copy_within");
                const drain = args.len == 1 and std.mem.eql(u8, meth_name, "drain") and
                    base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .vec_ty;
                if (drain or within or (std.mem.eql(u8, meth_name, "copy_from_slice") and args.len == 1)) {
                    const dst = try self.coerceToByteSlice(recv);
                    const src_sl = if (within or drain)
                        try self.sliceAccess(dst, args[0], null, false)
                    else
                        try self.coerceToByteSlice(try self.lowerExprWithHint(args[0], dst.ty));
                    if (src_sl.kind != .slice) return error.UnsupportedConstruct;
                    const elem_ty = self.tctx.sliceElemType(dst.ty) orelse typeck.TY_U8;
                    const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                    var dest = dst.val;
                    var source = src_sl.val;
                    var drained: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    var backwards: ?ValueId = null;
                    if (drain) {
                        if (hint_ty != typeck.TY_VOID) drained = try self.copyBuffer(base_ty, src_sl);
                        // Move the tail forward from the end of the checked range.
                        dest = src_sl.val;
                        source = try self.b.gep(dest, src_sl.len, stride);
                    } else if (within) {
                        const offset = try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_USIZE));
                        try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, offset, try self.b.sub(dst.len, src_sl.len)));
                        dest = try self.b.gep(dst.val, offset, stride);
                        backwards = try self.b.cmp(.cmp_ult, src_sl.val, dest);
                    } else {
                        try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, dst.len, src_sl.len));
                    }
                    const total_bytes = if (drain)
                        try self.b.sub(try self.b.gep(dst.val, dst.len, stride), source)
                    else
                        try self.b.mul(src_sl.len, try self.b.constU64(stride));
                    const hdr = try self.b.createBlock();
                    const body = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    const iv = self.allocVarId();
                    try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
                    try self.b.jump(hdr);
                    self.b.switchToBlock(hdr);
                    const cur = try self.b.readVar(iv, hdr);
                    try self.b.branch(try self.b.cmp(.cmp_ult, cur, total_bytes), body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    const next = try self.b.add(cur, try self.b.constU64(1));
                    const index = if (backwards) |rev| try self.b.select(.u64, rev, try self.b.sub(total_bytes, next), cur) else cur;
                    const bv = try self.b.load8(try self.b.gep(source, index, 1), 0);
                    try self.b.store8(try self.b.gep(dest, index, 1), bv, 0);
                    try self.b.writeVar(iv, self.b.current_block, next);
                    try self.b.jump(hdr);
                    try self.b.sealBlock(hdr);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    if (drain) {
                        try self.b.store64(recv.val, try self.b.sub(dst.len, src_sl.len), 8);
                        return drained;
                    }
                    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                }
                if (std.mem.eql(u8, meth_name, "fill") and args.len == 1) {
                    const dst = try self.coerceToByteSlice(recv);
                    const elem_ty = self.tctx.sliceElemType(dst.ty) orelse typeck.TY_U8;
                    const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                    const fill_v = try self.lowerExprWithHint(args[0], elem_ty);
                    const hdr = try self.b.createBlock();
                    const body = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    const iv = self.allocVarId();
                    try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
                    try self.b.jump(hdr);
                    self.b.switchToBlock(hdr);
                    const cur = try self.b.readVar(iv, hdr);
                    try self.b.branch(try self.b.cmp(.cmp_ult, cur, dst.len), body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    try self.emitStoreTyped(try self.b.gep(dst.val, cur, stride), 0, elem_ty, fill_v);
                    try self.b.writeVar(iv, self.b.current_block, try self.b.add(cur, try self.b.constU64(1)));
                    try self.b.jump(hdr);
                    try self.b.sealBlock(hdr);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                }
                if (std.mem.eql(u8, meth_name, "to_vec") and args.len == 0) {
                    const sl = try self.coerceToByteSlice(recv);
                    const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                    const vec = try self.newVec(elem_ty);
                    try self.extendVec(vec, sl);
                    return vec;
                }
                if (std.mem.eql(u8, meth_name, "concat") and args.len == 0) {
                    const outer = try self.coerceToByteSlice(recv);
                    const inner_ty = self.tctx.sliceElemType(outer.ty) orelse typeck.TY_SLICE_U8;
                    const elem_ty = self.tctx.sliceElemType(inner_ty) orelse typeck.TY_U8;
                    const outer_stride = @max(@as(u32, 1), self.tctx.layoutOf(inner_ty).size);
                    const vec = try self.newVec(elem_ty);
                    const hdr = try self.b.createBlock();
                    const body = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    const iv = self.allocVarId();
                    try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
                    try self.b.jump(hdr);
                    self.b.switchToBlock(hdr);
                    const cur = try self.b.readVar(iv, hdr);
                    try self.b.branch(try self.b.cmp(.cmp_ult, cur, outer.len), body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    const inner_val = try self.emitLoadTyped(try self.b.gep(outer.val, cur, outer_stride), 0, inner_ty);
                    try self.extendVec(vec, inner_val);
                    try self.b.writeVar(iv, self.b.current_block, try self.b.add(cur, try self.b.constU64(1)));
                    try self.b.jump(hdr);
                    try self.b.sealBlock(hdr);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    return vec;
                }
            }
        }

        // 1. Built-in slice / `&str` methods: `.len()`, `.is_empty()`, `.as_bytes()`, `.get(i)`, `.last()`, `.parse::<u32>()`.
        if (recv.kind == .slice) {
            if (std.mem.eql(u8, meth_name, "len")) {
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = recv.len };
            }
            if (std.mem.eql(u8, meth_name, "is_empty")) {
                const z = try self.b.constU64(0);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, recv.len, z) };
            }
            if (std.mem.eql(u8, meth_name, "as_bytes")) {
                return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = recv.val, .len = recv.len };
            }
            if (std.mem.eql(u8, meth_name, "last") and args.len == 0) {
                const elem_ty = self.tctx.sliceElemType(recv.ty) orelse typeck.TY_U8;
                const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                const ref_elem_ty = try self.tctx.internRef(self.gpa, elem_ty, false);
                const opt_ty = try self.tctx.internOption(self.gpa, ref_elem_ty);
                const z = try self.b.constU64(0);
                const one = try self.b.constU64(1);
                const has_any = try self.b.cmp(.cmp_ne, recv.len, z);
                const last_idx = try self.b.sub(recv.len, one);
                const elem_ptr = try self.b.gep(recv.val, last_idx, elem_sz);
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, has_any, 0);
                try self.b.store64(slot, elem_ptr, 8);
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
        }

        // 2. Integer methods: `.checked_add(rhs)` -> `Option<T>`!
        if (self.tctx.isInt(recv.ty) and std.mem.eql(u8, meth_name, "checked_add") and args.len == 1) {
            const a_v = try self.toScalar(recv);
            const b_v = try self.toScalar(try self.lowerExprWithHint(args[0], recv.ty));
            const sum = try self.b.add(a_v, b_v);
            const no_wrap = try self.b.cmp(.cmp_ule, a_v, sum);
            const opt_ty = try self.tctx.internOption(self.gpa, recv.ty);
            const slot = try self.emitEntryAlloca(16, 8);
            try self.b.store64(slot, no_wrap, 0);
            try self.b.store64(slot, sum, 8);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }

        const deref_ty = self.tctx.derefAll(recv.ty);
        const string = deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .string_ty;
        if (deref_ty == typeck.TY_STR and args.len == 0 and std.mem.eql(u8, meth_name, "as_ref") and (hint_ty == typeck.TY_ERROR or self.tctx.derefAll(hint_ty) == typeck.TY_STR)) return self.loadThroughRefs(recv);
        if (deref_ty == typeck.TY_CHAR and args.len == 1 and std.mem.eql(u8, meth_name, "is_digit")) {
            const b = &self.b;
            const radix = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_U32));
            try self.emitBoundsCheck(try b.cmp(.cmp_ule, radix, try b.constU64(36)));
            const ch = try self.toScalar(try self.loadThroughRefs(recv));
            const digit = try self.radixDigit(ch, radix);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_ult, digit, radix) };
        }
        if (string or deref_ty == typeck.TY_STR) {
            if (args.len == 0 and std.mem.eql(u8, meth_name, "chars")) {
                const sl = try self.coerceToByteSlice(recv);
                const out = try self.emitEntryAlloca(24, 8);
                _ = try self.b.call(try self.helper(.chars), .void, &.{ out, sl.val, sl.len });
                const vec = Val{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_CHAR), .val = out };
                return self.iteratorHandle((try self.iteratorSource(vec, false)).?);
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "to_lowercase"))
                return self.transformBytes(.lowercase, recv);
            if (args.len == 1 and std.mem.eql(u8, meth_name, "repeat")) {
                const sl = try self.coerceToByteSlice(recv);
                const n = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
                const out = try self.emitEntryAlloca(24, 8);
                _ = try self.b.call(try self.helper(.repeat), .void, &.{ out, sl.val, sl.len, n });
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = out };
            }
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "borrow")) {
            if (recv.kind == .slice or deref_ty != recv.ty) return recv;
            if (recv_lv) |lv| return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, lv.ty, false), .val = lv.ptr };
            return self.referenceValue(recv, false);
        }
        const mutable_slice = std.mem.eql(u8, meth_name, "as_mut_slice");
        if (args.len == 0 and (mutable_slice or std.mem.eql(u8, meth_name, "as_slice")) and
            (recv.kind == .slice or string or (deref_ty < self.tctx.types.len and
                (self.tctx.types.items(.tag)[deref_ty] == .array or self.tctx.types.items(.tag)[deref_ty] == .vec_ty))))
        {
            var view = try self.coerceToByteSlice(recv);
            const elem = self.tctx.sliceElemType(view.ty) orelse return error.UnsupportedConstruct;
            view.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mutable_slice);
            return view;
        }
        if (string or deref_ty == typeck.TY_STR) {
            const whitespace = args.len == 0;
            const both = std.mem.eql(u8, meth_name, if (whitespace) "trim" else "trim_matches");
            const left = both or std.mem.eql(u8, meth_name, if (whitespace) "trim_start" else "trim_start_matches");
            const right = both or std.mem.eql(u8, meth_name, if (whitespace) "trim_end" else "trim_end_matches");
            if (args.len <= 1 and (left or right)) {
                var view = try self.coerceToByteSlice(recv);
                view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                const pattern = if (whitespace) null else try self.lowerExpr(args[0]);
                if (pattern) |arg| {
                    if (arg.ty != typeck.TY_CHAR) {
                        const ty = self.tctx.derefAll(arg.ty);
                        if (ty != typeck.TY_STR and (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .string_ty))
                            return error.UnsupportedConstruct;
                        const needle = try self.coerceToByteSlice(arg);
                        if (left) try self.trimSubstring(&view, needle, false);
                        if (right) try self.trimSubstring(&view, needle, true);
                        return view;
                    }
                }
                const boundary = try self.helper(.str_boundary);
                const ch = if (pattern) |arg| try self.toScalar(arg) else try self.b.constU64(0);
                if (left) {
                    const offset = try self.b.call(boundary, .u64, &.{ view.val, view.len, try self.b.constU64(if (whitespace) 0 else 3), ch });
                    view.val = try self.b.add(view.val, offset);
                    view.len = try self.b.sub(view.len, offset);
                }
                if (right) view.len = try self.b.call(boundary, .u64, &.{ view.val, view.len, try self.b.constU64(if (whitespace) 2 else 4), ch });
                return view;
            }
            if (args.len == 2 and std.mem.eql(u8, meth_name, "replace")) {
                const source = try self.coerceToByteSlice(recv);
                const pat = try self.coerceToByteSlice(try self.lowerExpr(args[0]));
                const repl = try self.coerceToByteSlice(try self.lowerExpr(args[1]));
                const out = try self.emitEntryAlloca(24, 8);
                _ = try self.b.call(try self.helper(.replace_str), .void, &.{ out, source.val, source.len, pat.val, pat.len, repl.val, repl.len });
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = out };
            }
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "join") and deref_ty < self.tctx.types.len) {
            const tag = self.tctx.types.items(.tag)[deref_ty];
            const elem = if (tag == .vec_ty or tag == .array) self.bufferElem(deref_ty) else self.tctx.sliceElemType(recv.ty) orelse typeck.TY_ERROR;
            if (elem == try self.tctx.internString(self.gpa) or elem == try self.tctx.internRef(self.gpa, typeck.TY_STR, false))
                return self.joinStrings(recv, elem, try self.lowerExpr(args[0]));
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "escape_bytes")) return self.transformBytes(.bstr_escape, recv);
        if (string and args.len == 0 and std.mem.eql(u8, meth_name, "to_string"))
            return .{ .kind = .agg_ptr, .ty = deref_ty, .val = recv.val };
        if ((string or recv.kind == .slice) and (std.mem.eql(u8, meth_name, "to_owned") or std.mem.eql(u8, meth_name, "to_string"))) {
            return self.copyBuffer(try self.tctx.internString(self.gpa), recv);
        }
        if (string or (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .vec_ty)) {
            const elem = self.bufferElem(deref_ty);
            if (std.mem.eql(u8, meth_name, "push") and args.len == 1) {
                const value = try self.lowerExprWithHint(args[0], elem);
                if (!string and self.refinesVecElem(elem, value.ty)) {
                    try self.pushVec(try self.inferVecReceiver(recv_node, recv, value.ty), value);
                } else if (string and (value.kind == .slice or self.tctx.derefAll(value.ty) == deref_ty)) {
                    try self.pathPush(.{ .kind = .agg_ptr, .val = recv.val, .ty = deref_ty }, value);
                } else if (string and value.ty != typeck.TY_U8) {
                    try self.pushChar(recv, try self.toScalar(value));
                } else try self.pushVec(recv, value);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if ((std.mem.eql(u8, meth_name, "extend") or std.mem.eql(u8, meth_name, "extend_from_slice") or std.mem.eql(u8, meth_name, "push_str")) and args.len == 1) {
                const source = if (elem == typeck.TY_ERROR)
                    try self.lowerExpr(args[0])
                else
                    try self.lowerExprWithHint(args[0], try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false));
                if (!string and std.mem.eql(u8, meth_name, "extend")) {
                    const iter: ?IterSpec = self.iterators.get(source.val) orelse
                        if (self.isArgs(self.tctx.derefAll(source.ty))) try self.iteratorSource(source, false) else null;
                    if (iter) |spec| {
                        const vec = try self.consumeIterator(spec, .{ .extend = .{ .kind = .agg_ptr, .ty = deref_ty, .val = recv.val } }, typeck.TY_VOID);
                        if (elem == typeck.TY_ERROR) _ = try self.inferVecReceiver(recv_node, recv, self.bufferElem(vec.ty));
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    }
                }
                if (elem == typeck.TY_ERROR) {
                    const slice = try self.coerceToByteSlice(source);
                    const inferred = self.tctx.sliceElemType(slice.ty) orelse return error.UnsupportedConstruct;
                    try self.extendVec(try self.inferVecReceiver(recv_node, recv, inferred), slice);
                } else {
                    try self.extendVec(recv, source);
                }
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if (std.mem.eql(u8, meth_name, "len")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 8) };
            if (std.mem.eql(u8, meth_name, "is_empty")) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.load64(recv.val, 8), try self.b.constU64(0)) };
            if (std.mem.eql(u8, meth_name, "as_bytes")) return self.coerceToByteSlice(recv);
            if (std.mem.eql(u8, meth_name, "pop") and args.len == 0) {
                const len = try self.b.load64(recv.val, 8);
                const opt_ty = try self.tctx.internOption(self.gpa, elem);
                const layout = self.tctx.layoutOf(opt_ty);
                const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                const has = try self.b.cmp(.cmp_ne, len, try self.b.constU64(0));
                try self.b.store64(slot, has, 0);
                const some_blk = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                try self.b.branch(has, some_blk, done_blk);
                self.b.switchToBlock(some_blk);
                try self.b.sealBlock(some_blk);
                const new_len = try self.b.sub(len, try self.b.constU64(1));
                try self.b.store64(recv.val, new_len, 8);
                const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
                const elem_v = try self.emitLoadTyped(try self.b.gep(try self.b.load64(recv.val, 0), new_len, stride), 0, elem);
                try self.emitStoreTyped(slot, 8, elem, elem_v);
                try self.b.jump(done_blk);
                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
            if (string and std.mem.eql(u8, meth_name, "as_str")) {
                var bytes = try self.coerceToByteSlice(recv);
                bytes.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                return bytes;
            }
            if (std.mem.eql(u8, meth_name, "clear")) {
                try self.b.store64(recv.val, try self.b.constU64(0), 8);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if (std.mem.eql(u8, meth_name, "clone")) return self.copyBuffer(deref_ty, recv);
        }

        // 4. Built-in array `.len()` / `.is_empty()`.
        if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .array) {
            const arr_len = self.tctx.types.items(.b)[deref_ty];
            if (std.mem.eql(u8, meth_name, "len")) {
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(arr_len) };
            }
            if (std.mem.eql(u8, meth_name, "is_empty")) {
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(if (arr_len == 0) 1 else 0) };
            }
        }

        // Option and Result share a tag followed by a single payload slot.
        if (args.len == 0 and deref_ty < self.tctx.types.len) {
            const is_mut = std.mem.eql(u8, meth_name, "as_mut");
            const variant = self.tctx.types.items(.tag)[deref_ty];
            if ((is_mut or std.mem.eql(u8, meth_name, "as_ref")) and (variant == .option_ty or variant == .result_ty)) {
                const inner_ref = try self.tctx.internRef(self.gpa, self.tctx.types.items(.a)[deref_ty], is_mut);
                const out_ty = if (variant == .option_ty)
                    try self.tctx.internOption(self.gpa, inner_ref)
                else
                    try self.tctx.internResult(self.gpa, inner_ref, try self.tctx.internRef(self.gpa, self.tctx.types.items(.b)[deref_ty], is_mut));
                const src_ptr = try self.toScalar(recv);
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, try self.b.load64(src_ptr, 0), 0);
                try self.b.store64(slot, try self.b.gep(src_ptr, try self.b.constU64(8), 1), 8);
                return .{ .kind = .agg_ptr, .ty = out_ty, .val = slot };
            }
        }

        // 5. Built-in `Option<T>` methods & combinators: `.is_some()`, `.is_none()`, `.unwrap()`, `.expect()`, `.unwrap_or()`, `.map()`, `.map_or()`, `.and_then()`.
        if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .option_ty) {
            const inner_ty = self.tctx.types.items(.a)[deref_ty];
            const opt_ptr = try self.toScalar(recv);
            if (std.mem.eql(u8, meth_name, "is_some")) {
                const tag_v = try self.b.load64(opt_ptr, 0);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)) };
            }
            if (std.mem.eql(u8, meth_name, "is_none")) {
                const tag_v = try self.b.load64(opt_ptr, 0);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)) };
            }
            if (std.mem.eql(u8, meth_name, "unwrap") or std.mem.eql(u8, meth_name, "expect")) {
                // Evaluate `expect(msg)` argument eagerly so side effects are preserved.
                for (args) |arg_n| _ = try self.lowerExpr(arg_n);
                if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
                const tag_v = try self.b.load64(opt_ptr, 0);
                try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)));
                return self.emitLoadTyped(opt_ptr, 8, inner_ty);
            }
            if ((std.mem.eql(u8, meth_name, "copied") or std.mem.eql(u8, meth_name, "cloned")) and args.len == 0) {
                const val_ty = self.tctx.derefType(inner_ty);
                if (val_ty == inner_ty) return recv;
                const out_ty = try self.tctx.internOption(self.gpa, val_ty);
                const layout = self.tctx.layoutOf(out_ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                const tag_v = try self.b.load64(opt_ptr, 0);
                try self.b.store64(slot, tag_v, 0);
                const some_blk = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)), some_blk, done_blk);
                self.b.switchToBlock(some_blk);
                try self.b.sealBlock(some_blk);
                const ref_ptr = try self.b.load64(opt_ptr, 8);
                const loaded = try self.emitLoadTyped(ref_ptr, 0, val_ty);
                const payload = if (std.mem.eql(u8, meth_name, "cloned")) try self.emitDeepClone(loaded, val_ty) else loaded;
                try self.emitStoreTyped(slot, 8, val_ty, payload);
                try self.b.jump(done_blk);
                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
                return .{ .kind = .agg_ptr, .ty = out_ty, .val = slot };
            }
            if (std.mem.eql(u8, meth_name, "unwrap_or_default") and args.len == 0) {
                return self.lowerUnwrapOr(opt_ptr, deref_ty, .default);
            }
            if (std.mem.eql(u8, meth_name, "unwrap_or_else") and args.len == 1) {
                return self.lowerUnwrapOr(opt_ptr, deref_ty, .{ .lazy = args[0] });
            }
            if (std.mem.eql(u8, meth_name, "unwrap_or") and args.len == 1) {
                return self.lowerUnwrapOr(opt_ptr, deref_ty, .{ .eager = args[0] });
            }
            if (std.mem.eql(u8, meth_name, "map") and args.len == 1) {
                return self.lowerOptionMap(opt_ptr, inner_ty, args[0], hint_ty);
            }
            if (std.mem.eql(u8, meth_name, "map_or") and args.len == 2) {
                return self.lowerOptionMapOr(opt_ptr, inner_ty, args[0], args[1], hint_ty);
            }
            if (std.mem.eql(u8, meth_name, "and_then") and args.len == 1) {
                return self.lowerOptionAndThen(opt_ptr, inner_ty, args[0], hint_ty);
            }
            if (std.mem.eql(u8, meth_name, "take") and args.len == 0) {
                const layout = self.tctx.layoutOf(deref_ty);
                const copy_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                try self.emitCopyBytes(copy_slot, opt_ptr, layout.size);
                try self.b.store64(opt_ptr, try self.b.constU64(0), 0);
                return .{ .kind = .agg_ptr, .ty = deref_ty, .val = copy_slot };
            }
            if ((std.mem.eql(u8, meth_name, "ok_or") or std.mem.eql(u8, meth_name, "ok_or_else")) and args.len == 1) {
                const is_else = std.mem.eql(u8, meth_name, "ok_or_else");
                const err_hint: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                    self.tctx.types.items(.b)[hint_ty]
                else
                    typeck.TY_ERROR;
                const eager_err: ?Val = if (!is_else) try self.lowerExprWithHint(args[0], err_hint) else null;
                const tag_v = try self.b.load64(opt_ptr, 0);
                const some_blk = try self.b.createBlock();
                const none_blk = try self.b.createBlock();
                const merge_blk = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)), some_blk, none_blk);

                self.b.switchToBlock(none_blk);
                try self.b.sealBlock(none_blk);
                const ev = if (eager_err) |e| e else try self.invokeInlineCallableZero(args[0], err_hint);
                const err_ty = if (err_hint != typeck.TY_ERROR) err_hint else ev.ty;
                const res_ty = try self.tctx.internResult(self.gpa, inner_ty, err_ty);
                const res_l = self.tctx.layoutOf(res_ty);
                const out_slot = try self.emitEntryAlloca(@max(res_l.size, 8), @max(res_l.@"align", 8));
                try self.b.store64(out_slot, try self.b.constU64(1), 0);
                if (err_ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, err_ty, ev);
                try self.b.jump(merge_blk);

                self.b.switchToBlock(some_blk);
                try self.b.sealBlock(some_blk);
                try self.b.store64(out_slot, try self.b.constU64(0), 0);
                if (inner_ty != typeck.TY_VOID) {
                    const iv = try self.emitLoadTyped(opt_ptr, 8, inner_ty);
                    try self.emitStoreTyped(out_slot, 8, inner_ty, iv);
                }
                try self.b.jump(merge_blk);

                self.b.switchToBlock(merge_blk);
                try self.b.sealBlock(merge_blk);
                return .{ .kind = .agg_ptr, .ty = res_ty, .val = out_slot };
            }
            if (std.mem.eql(u8, meth_name, "filter") and args.len == 1) {
                const layout = self.tctx.layoutOf(deref_ty);
                const out_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                try self.b.store64(out_slot, try self.b.constU64(0), 0);
                const tag_v = try self.b.load64(opt_ptr, 0);
                const check_blk = try self.b.createBlock();
                const keep_blk = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)), check_blk, done_blk);

                self.b.switchToBlock(check_blk);
                try self.b.sealBlock(check_blk);
                const ref_ptr = try self.b.gep(opt_ptr, try self.b.constU64(8), 1);
                const ref_ty = try self.tctx.internRef(self.gpa, inner_ty, false);
                const pred_v = try self.invokeInlineCallable(args[0], .{ .kind = .scalar, .ty = ref_ty, .val = ref_ptr }, typeck.TY_BOOL);
                try self.b.branch(try self.toScalar(pred_v), keep_blk, done_blk);

                self.b.switchToBlock(keep_blk);
                try self.b.sealBlock(keep_blk);
                try self.emitCopyBytes(out_slot, opt_ptr, layout.size);
                try self.b.jump(done_blk);

                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
                return .{ .kind = .agg_ptr, .ty = deref_ty, .val = out_slot };
            }
        }

        // 6. Built-in `Result<T, E>` methods & combinators: `.is_ok()`, `.is_err()`, `.unwrap()`, `.expect()`, `.ok()`, `.map()`.
        if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .result_ty) {
            const ok_ty = self.tctx.types.items(.a)[deref_ty];
            const err_ty = self.tctx.types.items(.b)[deref_ty];
            const res_ptr = try self.toScalar(recv);
            if (std.mem.eql(u8, meth_name, "unwrap_or_default") and args.len == 0) {
                return self.lowerUnwrapOr(res_ptr, deref_ty, .default);
            }
            if (std.mem.eql(u8, meth_name, "unwrap_or_else") and args.len == 1) {
                return self.lowerUnwrapOr(res_ptr, deref_ty, .{ .lazy = args[0] });
            }
            if (std.mem.eql(u8, meth_name, "is_ok")) {
                const tag_v = try self.b.load64(res_ptr, 0);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)) };
            }
            if (std.mem.eql(u8, meth_name, "is_err")) {
                const tag_v = try self.b.load64(res_ptr, 0);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)) };
            }
            if (std.mem.eql(u8, meth_name, "unwrap") or std.mem.eql(u8, meth_name, "expect")) {
                for (args) |arg_n| _ = try self.lowerExpr(arg_n);
                if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
                const tag_v = try self.b.load64(res_ptr, 0);
                try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)));
                if (ok_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                return self.emitLoadTyped(res_ptr, 8, ok_ty);
            }
            if (args.len == 0 and (std.mem.eql(u8, meth_name, "ok") or std.mem.eql(u8, meth_name, "err"))) {
                const want_err = std.mem.eql(u8, meth_name, "err");
                const payload_ty = if (want_err) err_ty else ok_ty;
                const tag_v = try self.b.load64(res_ptr, 0);
                const present = try self.b.cmp(if (want_err) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0));
                const opt_ty = try self.tctx.internOption(self.gpa, payload_ty);
                const layout = self.tctx.layoutOf(opt_ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.b.store64(slot, present, 0);
                if (payload_ty != typeck.TY_VOID) {
                    const ok_v = try self.emitLoadTyped(res_ptr, 8, payload_ty);
                    try self.emitStoreTyped(slot, 8, payload_ty, ok_v);
                }
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
            if (std.mem.eql(u8, meth_name, "unwrap_err") or std.mem.eql(u8, meth_name, "expect_err")) {
                for (args) |arg_n| _ = try self.lowerExpr(arg_n);
                if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
                const tag_v = try self.b.load64(res_ptr, 0);
                try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)));
                if (err_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                return self.emitLoadTyped(res_ptr, 8, err_ty);
            }
            const flatten = std.mem.eql(u8, meth_name, "and_then");
            if ((flatten or std.mem.eql(u8, meth_name, "map")) and args.len == 1) {
                return self.lowerResultMap(res_ptr, ok_ty, err_ty, args[0], hint_ty, flatten);
            }
            if (std.mem.eql(u8, meth_name, "map_err") and args.len == 1) {
                const err_hint: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                    self.tctx.types.items(.b)[hint_ty]
                else
                    typeck.TY_ERROR;
                const tag_v = try self.b.load64(res_ptr, 0);
                const ok_blk = try self.b.createBlock();
                const err_blk = try self.b.createBlock();
                const merge_blk = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)), ok_blk, err_blk);

                self.b.switchToBlock(err_blk);
                try self.b.sealBlock(err_blk);
                const old_err = if (err_ty == typeck.TY_VOID)
                    Val{ .kind = .void_val, .ty = typeck.TY_VOID }
                else
                    try self.emitLoadTyped(res_ptr, 8, err_ty);
                const mapped_err = try self.invokeInlineCallable(args[0], old_err, err_hint);
                const new_err_ty = if (err_hint != typeck.TY_ERROR) err_hint else mapped_err.ty;
                const out_res_ty = try self.tctx.internResult(self.gpa, ok_ty, new_err_ty);
                const out_l = self.tctx.layoutOf(out_res_ty);
                const out_slot = try self.emitEntryAlloca(@max(out_l.size, 8), @max(out_l.@"align", 8));
                try self.b.store64(out_slot, try self.b.constU64(1), 0);
                if (new_err_ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, new_err_ty, mapped_err);
                try self.b.jump(merge_blk);

                self.b.switchToBlock(ok_blk);
                try self.b.sealBlock(ok_blk);
                try self.b.store64(out_slot, try self.b.constU64(0), 0);
                if (ok_ty != typeck.TY_VOID) {
                    const ov = try self.emitLoadTyped(res_ptr, 8, ok_ty);
                    try self.emitStoreTyped(out_slot, 8, ok_ty, ov);
                }
                try self.b.jump(merge_blk);

                self.b.switchToBlock(merge_blk);
                try self.b.sealBlock(merge_blk);
                return .{ .kind = .agg_ptr, .ty = out_res_ty, .val = out_slot };
            }
        }

        // The ABI borrows the buffer as the method's fat self pointer.
        const text_target = string or deref_ty == typeck.TY_STR;
        if (text_target or self.tctx.sliceElemType(recv.ty) == typeck.TY_U8 or
            (self.tctx.types.items(.tag)[deref_ty] == .vec_ty and self.bufferElem(deref_ty) == typeck.TY_U8))
        {
            const owner = try self.ws.interner.intern(self.gpa, if (text_target) "str" else "[u8]");
            const method = try self.ws.interner.intern(self.gpa, meth_name);
            if (self.res.lookupMethodOrTraitDefault(owner, method)) |item| {
                const target = if (text_target) typeck.TY_STR else try self.tctx.internSlice(self.gpa, typeck.TY_U8);
                return self.emitGenericItemCall(item, target, recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
        }

        // 7. User-defined inherent method, trait impl method, inherited trait default method,
        //    OR blanket `impl<'a, M: Trait> Trait for &'a M` dispatch (checked BEFORE derived `.clone()`
        //    so custom `impl Clone` is never bypassed!).
        if (self.tctx.structNameSym(deref_ty)) |owner_sym| {
            const meth_sym = try self.ws.interner.intern(self.gpa, meth_name);
            if (self.res.lookupMethodOrTraitDefault(owner_sym, meth_sym)) |meth_item| {
                // Unwrap extra ref indirections (e.g. `&&M` -> `&M` for blanket `impl<'a, M: Matcher> Matcher for &'a M`)!
                var cur_ty = recv.ty;
                var cur_val = recv;
                while (cur_ty < self.tctx.types.len and
                    (self.tctx.types.items(.tag)[cur_ty] == .ref_imm or self.tctx.types.items(.tag)[cur_ty] == .ref_mut))
                {
                    const inner = self.tctx.types.items(.a)[cur_ty];
                    if (inner < self.tctx.types.len and
                        (self.tctx.types.items(.tag)[inner] == .ref_imm or self.tctx.types.items(.tag)[inner] == .ref_mut))
                    {
                        cur_val = .{ .kind = .scalar, .ty = inner, .val = try self.b.load64(try self.toScalar(cur_val), 0) };
                        cur_ty = inner;
                    } else break;
                }
                return self.emitGenericItemCall(meth_item, deref_ty, cur_val, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
            if (args.len == 1 and std.mem.eql(u8, meth_name, "write_all"))
                return self.emitWriterAll(recv, try self.coerceToByteSlice(try self.lowerExpr(args[0])));
        }

        // Blanket ToString also covers built-in Display types such as ParseFloatError.
        if (args.len == 0 and std.mem.eql(u8, meth_name, "to_string")) {
            const dest = try self.newBuffer(try self.tctx.internString(self.gpa));
            try self.formatValue(dest, recv, "");
            return dest;
        }

        if (args.len == 1 and (recv.kind == .agg_ptr or recv.kind == .slice or self.tctx.types.items(.tag)[deref_ty] == .enum_ty) and
            (std.mem.eql(u8, meth_name, "min") or std.mem.eql(u8, meth_name, "max")))
        {
            const rhs = try self.lowerExprWithHint(args[0], recv.ty);
            return self.selectExtremum(recv, rhs, std.mem.eql(u8, meth_name, "min"));
        }

        // 8. `.into()` via `impl From<Src> for Dst` or built-in conversions!
        if (std.mem.eql(u8, meth_name, "into") and args.len == 0) {
            if (hint_ty != typeck.TY_ERROR and hint_ty < self.tctx.types.len) {
                if (hint_ty == recv.ty) return recv;
                const htag = self.tctx.types.items(.tag)[hint_ty];
                if (self.isBoxedError(hint_ty)) return self.boxErrorMessage(hint_ty, recv);
                if (htag == .prim and self.tctx.isInt(hint_ty) and self.tctx.isInt(deref_ty)) {
                    const sv = try self.toScalar(recv);
                    return .{ .kind = .scalar, .ty = hint_ty, .val = sv };
                }
                if (htag == .option_ty) {
                    const inner_ty = self.tctx.types.items(.a)[hint_ty];
                    if (inner_ty == recv.ty) return self.emitOptionSome(recv, hint_ty);
                }
                const recv_is_str = self.tctx.derefAll(recv.ty) == typeck.TY_STR;
                const recv_is_bytes = self.tctx.sliceElemType(recv.ty) == typeck.TY_U8;
                if (htag == .string_ty and (recv_is_str or deref_ty == hint_ty)) {
                    return self.copyBuffer(hint_ty, recv);
                }
                if (htag == .vec_ty and self.tctx.types.items(.a)[hint_ty] == typeck.TY_U8 and
                    (recv_is_str or recv_is_bytes))
                {
                    return self.copyBuffer(hint_ty, recv);
                }
                if (self.tctx.structNameSym(hint_ty)) |target_sym| {
                    if (try self.callFromImpl(target_sym, hint_ty, recv)) |converted| return converted;
                }
            }
            return recv;
        }

        if (std.mem.eql(u8, meth_name, "clone") and args.len == 0)
            return self.emitDeepClone(recv, deref_ty);

        if (self.opts.print_error) {
            std.debug.print("  -> unknown method: .{s} on type tag={s} (ty={d}) in {s}\n", .{ meth_name, if (deref_ty < self.tctx.types.len) @tagName(self.tctx.types.items(.tag)[deref_ty]) else "invalid", deref_ty, self.ws.interner.get(self.ws.files.items(.path)[self.file_id]) });
        }
        return error.UnknownFunction;
    }

    /// Evaluates a 0-argument inline callable (closure `|| expr` or 0-arg local closure/fn).
    fn invokeInlineCallableZero(self: *FnLowerer, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const a = self.ast();
        const tag = a.nodes.items(.tag)[fn_node];
        if (tag == .expr_closure) {
            const cinfo = a.closureInfo(fn_node);
            return self.lowerExprWithHint(cinfo.body, hint_ty);
        }
        if (tag == .expr_path) {
            const segs = self.collectPathSegments(a.nodes.items(.lhs)[fn_node], a.nodes.items(.rhs)[fn_node]);
            if (segs.len == 1) {
                const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
                if (self.lookupLocal(sym)) |loc| {
                    const deref_ty = self.tctx.derefAll(loc.ty);
                    if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .closure_ty) {
                        const cid = self.tctx.types.items(.a)[deref_ty];
                        const env_v = try self.readLocal(loc);
                        if (self.out.closures.items[cid].parse_target != null) return error.UnsupportedConstruct;
                        const ret_ty = try self.inferClosureRetType(cid, &.{}, hint_ty);
                        const callee_id = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, cid, &.{}, ret_ty);
                        return self.emitPreEvaluatedCall(callee_id, env_v, &.{});
                    }
                }
            }
            if (try self.resolveFreeFnItem(segs)) |fn_item| {
                const callee_id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, fn_item, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
                return self.emitPreEvaluatedCall(callee_id, null, &.{});
            }
        }
        return error.UnsupportedConstruct;
    }

    fn emitDefaultValue(self: *FnLowerer, ty: TypeId) anyerror!Val {
        if (ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = ty };
        if (ty == typeck.TY_ERROR or ty >= self.tctx.types.len) return error.UnsupportedConstruct;
        const tag = self.tctx.types.items(.tag)[ty];
        if (tag == .struct_ty or tag == .enum_ty) {
            const owner = self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct;
            if (self.ws.interner.lookup("default")) |sym| {
                if (self.res.lookupMethod(owner, sym)) |method|
                    return self.emitGenericItemCall(method, ty, null, &.{}, null, ty);
            }
            const id = self.tctx.types.items(.a)[ty];
            const item = if (tag == .struct_ty) self.tctx.structs.items(.item_id)[id] else self.tctx.enums.items(.item_id)[id];
            if (item >= self.res.items.len) return error.UnsupportedConstruct;
            const syntax = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
            const node = self.res.items.items(.ast_node)[item];
            const derives = syntax.derive_flags.get(node) orelse return error.UnsupportedConstruct;
            if (!derives.default) return error.UnsupportedConstruct;
            if (tag == .enum_ty) {
                const variants = syntax.extra_data.items[syntax.nodes.items(.lhs)[node]..syntax.nodes.items(.rhs)[node]];
                const idx = self.tctx.enums.items(.default_variant_idx)[id];
                if (idx >= variants.len or !syntax.default_nodes.contains(variants[idx])) return error.UnsupportedConstruct;
            }
        }
        switch (self.tctx.types.items(.tag)[ty]) {
            .prim => {
                const zero = try self.b.constU64(0);
                if (self.tctx.isInt128(ty)) return .{ .kind = pairKind(self.tctx, ty), .ty = ty, .val = zero, .len = zero };
                return .{ .kind = .scalar, .ty = ty, .val = zero };
            },
            .array => {
                const layout = self.tctx.layoutOf(ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                const elem = self.tctx.types.items(.a)[ty];
                const count = self.tctx.types.items(.b)[ty];
                if (count > 32) return error.UnsupportedConstruct;
                const stride = self.tctx.layoutOf(elem).size;
                var i: u32 = 0;
                while (i < count) : (i += 1)
                    try self.emitStoreTyped(slot, i * stride, elem, try self.emitDefaultValue(elem));
                return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
            },
            .tuple => {
                const layout = self.tctx.layoutOf(ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                for (0..self.tctx.types.items(.b)[ty]) |i| {
                    const field = self.tupleField(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
                    try self.emitStoreTyped(slot, field.offset, field.ty, try self.emitDefaultValue(field.ty));
                }
                return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
            },
            .option_ty => return self.emitOptionNone(ty),
            .vec_ty => return self.newVec(self.tctx.types.items(.a)[ty]),
            .string_ty, .map_ty, .set_ty => return self.newBuffer(ty),
            .enum_ty => {
                const eid = self.tctx.types.items(.a)[ty];
                const v_start = self.tctx.enums.items(.variant_start)[eid];
                const v_count = self.tctx.enums.items(.variant_count)[eid];
                const def_idx = self.tctx.enums.items(.default_variant_idx)[eid];
                if (def_idx >= v_count) return error.UnsupportedConstruct;
                const vi = v_start + def_idx;
                if (self.tctx.enum_variants.items(.payload_len)[vi] != 0) return error.UnsupportedConstruct;
                const discr = self.tctx.enum_variants.items(.discr)[vi];
                const vloc = typeck.EnumVariantLoc{ .index = def_idx, .discr = discr, .payload_tys = &.{} };
                return self.emitEnumVariant(ty, vloc, &.{});
            },
            .struct_ty => {
                const layout = self.tctx.layoutOf(ty);
                const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                const sid = self.tctx.types.items(.a)[ty];
                const f_start = self.tctx.structs.items(.field_start)[sid];
                const f_len = self.tctx.structs.items(.field_len)[sid];
                for (0..f_len) |idx| {
                    const fi = f_start + idx;
                    const foff = self.tctx.fields.items(.offset)[fi];
                    const fty = self.tctx.fields.items(.ty)[fi];
                    // Preserve the nested field path when the only expression
                    // available to reportLocation is the outer default call.
                    errdefer if (self.opts.print_error) {
                        const field = self.tctx.fields.items(.name)[fi];
                        std.debug.print("  -> default for {s}.{s} (field {d}, type {d})\n", .{
                            self.ws.interner.get(self.tctx.structs.items(.name)[sid]),
                            if (field == .empty) "" else self.ws.interner.get(field),
                            idx, fty,
                        });
                    };
                    const fv = try self.emitDefaultValue(fty);
                    try self.emitStoreTyped(slot, foff, fty, fv);
                }
                return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
            },
            .ref_imm, .ref_mut => {
                const inner = self.tctx.derefType(ty);
                if (inner == typeck.TY_STR or (inner < self.tctx.types.len and self.tctx.types.items(.tag)[inner] == .slice))
                    return self.literalBytes("", ty);
                return error.UnsupportedConstruct;
            },
            else => return error.UnsupportedConstruct,
        }
    }

    /// Evaluates an inline callable argument (closure `|x| ...`, named fn `is_valid_cap_letter`,
    /// or enum variant constructor `LineMatchKind::Confirmed`) with a single `arg_val`!
    fn invokeInlineCallable(self: *FnLowerer, fn_node: NodeIndex, arg_val: Val, hint_ty: TypeId) anyerror!Val {
        return self.invokeInlineCallableArgs(fn_node, &.{arg_val}, hint_ty);
    }

    fn invokeInlineCallableArgs(self: *FnLowerer, fn_node: NodeIndex, values: []const Val, hint_ty: TypeId) anyerror!Val {
        if (values.len == 0 or values.len > 2) return error.UnsupportedConstruct;
        const a = self.ast();
        const tag = a.nodes.items(.tag)[fn_node];
        if (tag == .expr_closure) {
            const cinfo = a.closureInfo(fn_node);
            const saved_locals = self.locals.items.len;
            defer self.locals.shrinkRetainingCapacity(saved_locals);
            if (cinfo.param_count != values.len) return error.UnsupportedConstruct;
            for (values, 0..) |arg_val, i| {
                const pat = cinfo.param_pairs[2 * i];
                const pty_node = cinfo.param_pairs[2 * i + 1];
                const decl_ty: TypeId = if (pty_node != parser.null_node)
                    try withSyntax(self.ws, self.file_id, self.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, self.file_id, pty_node, &self.subst })
                else
                    arg_val.ty;
                try self.bindPattern(pat, arg_val, decl_ty);
            }
            return self.lowerExprWithHint(cinfo.body, hint_ty);
        }
        const arg_val = values[0];
        if (tag == .expr_path) {
            if (values.len == 1) {
                if (self.parsePathTarget(fn_node, hint_ty)) |target| return self.parseValue(target, arg_val);
            }
            const segs = self.collectPathSegments(a.nodes.items(.lhs)[fn_node], a.nodes.items(.rhs)[fn_node]);
            if (segs.len >= 2) {
                const owner = self.tokSlice(segs.toks[segs.len - 2]);
                const name = self.tokSlice(segs.toks[segs.len - 1]);
                if (values.len == 1 and std.mem.eql(u8, owner, "Mutex") and std.mem.eql(u8, name, "new"))
                    return self.newMutex(arg_val);
                if (values.len == 1 and isBorrowedPathConstructor(owner, name)) return self.borrowedPath(arg_val);
                if (values.len == 1 and std.mem.eql(u8, owner, "Into") and std.mem.eql(u8, name, "into")) {
                    if (hint_ty == arg_val.ty) return arg_val;
                    if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .string_ty) {
                        const source = try self.loadThroughRefs(arg_val);
                        if (self.tctx.derefAll(source.ty) == typeck.TY_STR or self.tctx.types.items(.tag)[source.ty] == .string_ty)
                            return self.copyBuffer(hint_ty, source);
                    }
                }
                if (primitiveFromName(owner)) |ty| {
                    if (values.len != 1) return error.UnsupportedConstruct;
                    if (std.mem.eql(u8, name, "from")) return self.convertPrimitive(arg_val, ty);
                    const arg = if (self.tctx.derefAll(arg_val.ty) == ty and arg_val.ty != ty)
                        try self.emitLoadTyped(arg_val.val, 0, ty)
                    else
                        arg_val;
                    if (arg.ty == ty) {
                        if (try self.integerMethod(arg, name, &.{})) |result| return result;
                    }
                }
                const is_self = std.mem.eql(u8, owner, "Self");
                const sym = if (is_self) self.tctx.structNameSym(self.self_ty) orelse .empty else try self.ws.interner.intern(self.gpa, owner);
                const ty = if (is_self) self.self_ty else if (self.res.lookupType(sym)) |ti|
                    self.tctx.item_to_type.get(ti) orelse typeck.TY_ERROR
                else
                    typeck.TY_ERROR;
                const method = try self.ws.interner.intern(self.gpa, name);
                if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .enum_ty) {
                    if (self.tctx.lookupEnumVariant(ty, method)) |variant| return self.emitEnumVariant(ty, variant, values);
                }
                if (ty != typeck.TY_ERROR) {
                    if (self.res.lookupMethodOrTraitDefault(sym, method)) |item| {
                        const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
                        const spec = self.out.fn_specs.items[id];
                        if (spec.param_len != values.len) return error.UnsupportedConstruct;
                        if (spec.params[0].is_self) return self.emitPreEvaluatedCall(id, arg_val, values[1..]);
                        return self.emitPreEvaluatedCall(id, null, values);
                    }
                }
            }
            // Local closure variable or free function (`is_valid_cap_letter`)!
            if (segs.len == 1) {
                const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
                if (self.lookupLocal(sym)) |loc| {
                    const deref_ty = self.tctx.derefAll(loc.ty);
                    if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .closure_ty) {
                        const cid = self.tctx.types.items(.a)[deref_ty];
                        const env_v = try self.readLocal(loc);
                        if (self.out.closures.items[cid].parse_target) |target| {
                            if (values.len != 1) return error.UnsupportedConstruct;
                            return self.parseValue(target, arg_val);
                        }
                        var types: [2]TypeId = undefined;
                        for (values, 0..) |value, i| types[i] = value.ty;
                        const ret_ty = try self.inferClosureRetType(cid, types[0..values.len], hint_ty);
                        const callee_id = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, cid, types[0..values.len], ret_ty);
                        return self.emitPreEvaluatedCall(callee_id, env_v, values);
                    }
                }
            }
            if (try self.resolveFreeFnItem(segs)) |fn_item| {
                const callee_id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, fn_item, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
                return self.emitPreEvaluatedCall(callee_id, null, values);
            }
        }
        return error.UnsupportedConstruct;
    }

    fn lowerUnwrapOr(self: *FnLowerer, ptr: ValueId, ty: TypeId, fallback: union(enum) { default, eager: NodeIndex, lazy: NodeIndex }) anyerror!Val {
        const inner_ty = self.tctx.types.items(.a)[ty];
        // Explicit defaults are eager. Default::default() runs only on None or Err.
        const eager: ?Val = if (fallback == .eager) try self.lowerExprWithHint(fallback.eager, inner_ty) else null;
        if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        if (inner_ty == typeck.TY_VOID and fallback != .lazy) return .{ .kind = .void_val, .ty = inner_ty };
        const tag_v = try self.b.load64(ptr, 0);
        const success = try self.b.cmp(if (self.tctx.types.items(.tag)[ty] == .option_ty) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0));
        const success_blk = try self.b.createBlock();
        const default_blk = try self.b.createBlock();
        const merge_blk = try self.b.createBlock();
        const res_var = self.allocVarId();
        const res_len_var = self.allocVarId();
        var agg_slot: ValueId = NONE;
        if (self.tctx.isAggregate(inner_ty)) {
            const layout = self.tctx.layoutOf(inner_ty);
            agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        }
        try self.b.branch(success, success_blk, default_blk);

        self.b.switchToBlock(success_blk);
        try self.b.sealBlock(success_blk);
        const payload = try self.emitLoadTyped(ptr, 8, inner_ty);
        if (inner_ty != typeck.TY_VOID) {
            if (agg_slot != NONE) {
                try self.emitStoreTyped(agg_slot, 0, inner_ty, payload);
            } else if (isPairKind(payload.kind)) {
                try self.b.writeVar(res_var, self.b.current_block, payload.val);
                try self.b.writeVar(res_len_var, self.b.current_block, payload.len);
            } else {
                try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(payload));
            }
        }
        try self.b.jump(merge_blk);

        self.b.switchToBlock(default_blk);
        try self.b.sealBlock(default_blk);
        const def_val = switch (fallback) {
            .default => try self.emitDefaultValue(inner_ty),
            .eager => eager.?,
            .lazy => |node| if (self.tctx.types.items(.tag)[ty] == .option_ty)
                try self.invokeInlineCallableZero(node, inner_ty)
            else
                try self.invokeInlineCallable(node, try self.emitLoadTyped(ptr, 8, self.tctx.types.items(.b)[ty]), inner_ty),
        };
        if (inner_ty != typeck.TY_VOID and !self.isTerminated()) {
            if (agg_slot != NONE) {
                try self.emitStoreTyped(agg_slot, 0, inner_ty, def_val);
            } else if (isPairKind(def_val.kind)) {
                try self.b.writeVar(res_var, self.b.current_block, def_val.val);
                try self.b.writeVar(res_len_var, self.b.current_block, def_val.len);
            } else {
                try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(def_val));
            }
        }
        if (!self.isTerminated()) try self.b.jump(merge_blk);

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);
        if (inner_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = inner_ty };
        if (agg_slot != NONE) return .{ .kind = .agg_ptr, .ty = inner_ty, .val = agg_slot };
        if (isPairType(self.tctx, inner_ty)) {
            return .{ .kind = pairKind(self.tctx, inner_ty), .ty = inner_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
        }
        return .{ .kind = .scalar, .ty = inner_ty, .val = try self.b.readVar(res_var, merge_blk) };
    }

    fn lowerOptionMap(self: *FnLowerer, opt_ptr: ValueId, inner_ty: TypeId, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const tag_v = try self.b.load64(opt_ptr, 0);
        const some_blk = try self.b.createBlock();
        const none_blk = try self.b.createBlock();
        const merge_blk = try self.b.createBlock();
        try self.b.branch(tag_v, some_blk, none_blk);

        const out_inner_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
            self.tctx.types.items(.a)[hint_ty]
        else
            typeck.TY_ERROR;

        self.b.switchToBlock(some_blk);
        try self.b.sealBlock(some_blk);
        const payload = try self.emitLoadTyped(opt_ptr, 8, inner_ty);
        const mapped = try self.invokeInlineCallable(fn_node, payload, out_inner_hint);
        const out_opt_ty = try self.tctx.internOption(self.gpa, mapped.ty);
        const layout = self.tctx.layoutOf(out_opt_ty);
        const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        if (!self.isTerminated()) {
            try self.b.store64(out_slot, try self.b.constU64(1), 0);
            try self.emitStoreTyped(out_slot, 8, mapped.ty, mapped);
            try self.b.jump(merge_blk);
        }

        self.b.switchToBlock(none_blk);
        try self.b.sealBlock(none_blk);
        try self.b.store64(out_slot, try self.b.constU64(0), 0);
        try self.b.jump(merge_blk);

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);
        return .{ .kind = .agg_ptr, .ty = out_opt_ty, .val = out_slot };
    }

    fn lowerOptionMapOr(self: *FnLowerer, opt_ptr: ValueId, inner_ty: TypeId, def_node: NodeIndex, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        // Rust `Option::map_or` evaluates `default` eagerly before branching on `Some`/`None`.
        const def_v = try self.lowerExprWithHint(def_node, hint_ty);
        if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        const tag_v = try self.b.load64(opt_ptr, 0);
        const some_blk = try self.b.createBlock();
        const none_blk = try self.b.createBlock();
        const merge_blk = try self.b.createBlock();
        const res_var = self.allocVarId();
        const res_len_var = self.allocVarId();
        var agg_slot: ValueId = NONE;
        try self.b.branch(tag_v, some_blk, none_blk);

        self.b.switchToBlock(some_blk);
        try self.b.sealBlock(some_blk);
        const payload = try self.emitLoadTyped(opt_ptr, 8, inner_ty);
        const mapped = try self.invokeInlineCallable(fn_node, payload, if (def_v.ty != typeck.TY_ERROR) def_v.ty else hint_ty);
        const res_ty = if (mapped.ty != typeck.TY_VOID and mapped.ty != typeck.TY_ERROR) mapped.ty else def_v.ty;
        const res_kind = if (mapped.kind != .void_val) mapped.kind else def_v.kind;
        if (res_kind == .agg_ptr) {
            const layout = self.tctx.layoutOf(res_ty);
            agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitStoreTyped(agg_slot, 0, res_ty, mapped);
        } else if (isPairKind(res_kind)) {
            try self.b.writeVar(res_var, self.b.current_block, mapped.val);
            try self.b.writeVar(res_len_var, self.b.current_block, mapped.len);
        } else if (res_kind == .scalar) {
            try self.b.writeVar(res_var, self.b.current_block, mapped.val);
        }
        if (!self.isTerminated()) try self.b.jump(merge_blk);

        self.b.switchToBlock(none_blk);
        try self.b.sealBlock(none_blk);
        if (agg_slot != NONE) {
            try self.emitStoreTyped(agg_slot, 0, res_ty, def_v);
        } else if (isPairKind(res_kind)) {
            try self.b.writeVar(res_var, self.b.current_block, def_v.val);
            try self.b.writeVar(res_len_var, self.b.current_block, def_v.len);
        } else if (res_kind == .scalar) {
            try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(def_v));
        }
        try self.b.jump(merge_blk);

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);
        if (agg_slot != NONE) return .{ .kind = .agg_ptr, .ty = res_ty, .val = agg_slot };
        if (isPairKind(res_kind)) {
            return .{ .kind = pairKind(self.tctx, res_ty), .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
        }
        if (res_kind == .scalar) return .{ .kind = .scalar, .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk) };
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    fn lowerOptionAndThen(self: *FnLowerer, opt_ptr: ValueId, inner_ty: TypeId, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const tag_v = try self.b.load64(opt_ptr, 0);
        const some_blk = try self.b.createBlock();
        const none_blk = try self.b.createBlock();
        const merge_blk = try self.b.createBlock();
        try self.b.branch(tag_v, some_blk, none_blk);

        self.b.switchToBlock(some_blk);
        try self.b.sealBlock(some_blk);
        const payload = try self.emitLoadTyped(opt_ptr, 8, inner_ty);
        const mapped = try self.invokeInlineCallable(fn_node, payload, hint_ty);
        const out_opt_ty = mapped.ty;
        const layout = self.tctx.layoutOf(out_opt_ty);
        const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        if (!self.isTerminated()) {
            try self.emitStoreTyped(out_slot, 0, out_opt_ty, mapped);
            try self.b.jump(merge_blk);
        }

        self.b.switchToBlock(none_blk);
        try self.b.sealBlock(none_blk);
        try self.b.store64(out_slot, try self.b.constU64(0), 0);
        try self.b.jump(merge_blk);

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);
        return .{ .kind = .agg_ptr, .ty = out_opt_ty, .val = out_slot };
    }

    fn lowerResultMap(self: *FnLowerer, res_ptr: ValueId, ok_ty: TypeId, err_ty: TypeId, fn_node: NodeIndex, hint_ty: TypeId, flatten: bool) anyerror!Val {
        const tag_v = try self.b.load64(res_ptr, 0);
        const is_ok = try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0));
        const ok_blk = try self.b.createBlock();
        const err_blk = try self.b.createBlock();
        const merge_blk = try self.b.createBlock();
        try self.b.branch(is_ok, ok_blk, err_blk);

        const out_ok_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
            self.tctx.types.items(.a)[hint_ty]
        else
            typeck.TY_ERROR;

        self.b.switchToBlock(ok_blk);
        try self.b.sealBlock(ok_blk);
        const payload = if (ok_ty == typeck.TY_VOID) Val{ .kind = .void_val, .ty = typeck.TY_VOID } else try self.emitLoadTyped(res_ptr, 8, ok_ty);
        const mapped = try self.invokeInlineCallable(fn_node, payload, if (flatten) hint_ty else out_ok_hint);
        if (flatten) {
            if (mapped.ty >= self.tctx.types.len or self.tctx.types.items(.tag)[mapped.ty] != .result_ty) return error.UnsupportedConstruct;
            const mapped_err = self.tctx.types.items(.b)[mapped.ty];
            if (mapped_err != err_ty and err_ty != typeck.TY_VOID) return error.UnsupportedConstruct;
        }
        const out_res_ty = if (flatten) mapped.ty else try self.tctx.internResult(self.gpa, mapped.ty, err_ty);
        const layout = self.tctx.layoutOf(out_res_ty);
        const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        if (!self.isTerminated()) {
            if (flatten) {
                try self.emitStoreTyped(out_slot, 0, mapped.ty, mapped);
            } else {
                try self.b.store64(out_slot, try self.b.constU64(0), 0);
                if (mapped.ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, mapped.ty, mapped);
            }
            try self.b.jump(merge_blk);
        }

        self.b.switchToBlock(err_blk);
        try self.b.sealBlock(err_blk);
        try self.b.store64(out_slot, try self.b.constU64(1), 0);
        if (err_ty != typeck.TY_VOID) {
            const ev = try self.emitLoadTyped(res_ptr, 8, err_ty);
            try self.emitStoreTyped(out_slot, 8, err_ty, ev);
        }
        try self.b.jump(merge_blk);

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);
        return .{ .kind = .agg_ptr, .ty = out_res_ty, .val = out_slot };
    }

    // Iterator handles refer to SSA variables local to this function. Collect
    // before inferring the callee's ABI so forwarding sees the concrete cursor.
    fn iteratorArgument(self: *FnLowerer, value: Val, item_hint: TypeId) anyerror!Val {
        var spec = self.iterators.get(value.val) orelse return value;
        spec.item_hint = item_hint;
        const vec = try self.consumeIterator(spec, .collect, typeck.TY_ERROR);
        return self.vecIntoIter(vec, self.bufferElem(vec.ty));
    }

    fn iteratorBoundItem(self: *FnLowerer, fi: FileId, bound: NodeIndex) !TypeId {
        const target_ast = &self.ws.files.items(.ast)[fi];
        if (bound == parser.null_node or target_ast.nodes.items(.tag)[bound] != .ty_path) return typeck.TY_ERROR;
        const start = target_ast.nodes.items(.lhs)[bound];
        const end = target_ast.nodes.items(.rhs)[bound];
        const target_src = self.ws.files.items(.src)[fi];
        const lex = &self.ws.files.items(.lexed)[fi];
        var i = start;
        while (i + 5 < end) : (i += 1) {
            const name = resolve.tokText(target_src, lex, i);
            if (!std.mem.eql(u8, name, "Iterator") and !std.mem.eql(u8, name, "IntoIterator")) continue;
            if (!std.mem.eql(u8, resolve.tokText(target_src, lex, i + 1), "<") or
                !std.mem.eql(u8, resolve.tokText(target_src, lex, i + 2), "Item") or
                !std.mem.eql(u8, resolve.tokText(target_src, lex, i + 3), "=")) continue;
            return typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, i + 4, end - 1, &.{});
        }
        return typeck.TY_ERROR;
    }

    fn genericIndex(params: typeck.GenericParamList, sym: SymId) ?usize {
        var index: usize = 0;
        for (0..params.len) |i| {
            if (params.is_const[i]) continue;
            if (index == 4) break;
            if (params.syms[i] == sym) return index;
            index += 1;
        }
        return null;
    }

    // A unary Fn bound can determine both Result payloads even when the
    // enclosing call has no expected type. Resolve these before fixing its ABI.
    fn inferCallbackResult(self: *FnLowerer, fi: FileId, node: NodeIndex, params: typeck.GenericParamList, types: *[4]TypeId) !void {
        const ast_target = &self.ws.files.items(.ast)[fi];
        const info = ast_target.fnInfo(node);
        if (info.body == parser.null_node or info.ret_ty == parser.null_node or
            ast_target.nodes.items(.tag)[info.ret_ty] != .ty_path) return;
        const end = ast_target.nodes.items(.main_tok)[info.body];
        var i = ast_target.nodes.items(.rhs)[info.ret_ty];
        const lex = &self.ws.files.items(.lexed)[fi];
        const tags = lex.tokens.items(.tag);
        const target_src = self.ws.files.items(.src)[fi];
        if (i >= end or tags[i] != .kw_where) return;
        while (i + 12 < end) : (i += 1) {
            if (tags[i + 1] != .colon or tags[i + 3] != .l_paren) continue;
            const trait = resolve.tokText(target_src, lex, i + 2);
            if (!std.mem.eql(u8, trait, "FnOnce") and !std.mem.eql(u8, trait, "FnMut") and !std.mem.eql(u8, trait, "Fn")) continue;
            const idx = genericIndex(params, self.ws.interner.lookup(resolve.tokText(target_src, lex, i)) orelse continue) orelse continue;
            const callable = types[idx];
            const kind = self.tctx.types.items(.tag)[callable];
            if (kind != .closure_ty and kind != .fn_ptr) continue;
            var close = i + 4;
            while (close < end and tags[close] != .r_paren and tags[close] != .comma) close += 1;
            if (close + 7 >= end or close == i + 4 or tags[close] != .r_paren or tags[close + 1] != .arrow or
                !std.mem.eql(u8, resolve.tokText(target_src, lex, close + 2), "Result") or tags[close + 3] != .lt or
                tags[close + 5] != .comma or tags[close + 7] != .gt) continue;
            const input = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, i + 4, close, &.{});
            if (input == typeck.TY_ERROR) continue;
            const data = self.tctx.types.items(.a)[callable];
            const ret = if (kind == .fn_ptr) blk: {
                if (self.tctx.types.items(.b)[callable] != 1) return error.UnsupportedConstruct;
                break :blk self.tctx.extra_types.items[data];
            } else try self.inferClosureRetType(data, &.{input}, typeck.TY_ERROR);
            if (self.tctx.types.items(.tag)[ret] != .result_ty) continue;
            for ([_]u32{ close + 4, close + 6 }, [_]TypeId{ self.tctx.types.items(.a)[ret], self.tctx.types.items(.b)[ret] }) |tok, ty| {
                const sym = self.ws.interner.lookup(resolve.tokText(target_src, lex, tok)) orelse continue;
                const slot = genericIndex(params, sym) orelse continue;
                if (types[slot] == typeck.TY_ERROR) types[slot] = ty;
            }
        }
    }

    /// Infer generic and impl Trait arguments before selecting the callee ABI.
    fn emitGenericItemCall(
        self: *FnLowerer,
        item_id: ItemId,
        self_ty: TypeId,
        self_recv: ?Val,
        arg_nodes: []const NodeIndex,
        turbofish: ?[2]u32,
        hint_ty: TypeId,
    ) anyerror!Val {
        const fi = self.res.items.items(.file_id)[item_id];
        const node = self.res.items.items(.ast_node)[item_id];
        const target_ast = &self.ws.files.items(.ast)[fi];
        const finfo = target_ast.fnInfo(node);
        const gparams = try typeck.extractFnGenericParams(self.gpa, self.ws, fi, node);

        var has_impl_trait = false;
        for (finfo.params) |pnode| {
            const p_rhs = target_ast.nodes.items(.rhs)[pnode];
            if (p_rhs != parser.null_node and target_ast.nodes.items(.tag)[p_rhs] == .ty_impl_trait) {
                has_impl_trait = true;
                break;
            }
        }

        // A constructor can depend on impl generics even when the function declares none.
        var owner_ty = self_ty;
        var owner_params: typeck.GenericParamList = .{};
        if (self_recv == null and self_ty < self.tctx.types.len and self.tctx.types.items(.tag)[self_ty] == .struct_ty) {
            const owner_item = self.tctx.structs.items(.item_id)[self.tctx.types.items(.a)[self_ty]];
            if (self.tctx.item_to_type.get(owner_item) == self_ty) {
                if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .struct_ty and
                    self.tctx.structs.items(.item_id)[self.tctx.types.items(.a)[hint_ty]] == owner_item)
                {
                    owner_ty = hint_ty;
                } else if (finfo.ret_ty != parser.null_node and arg_nodes.len != 0 and
                    target_ast.nodes.items(.tag)[finfo.ret_ty] == .ty_path)
                {
                    owner_params = try typeck.extractItemGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[owner_item], self.res.items.items(.ast_node)[owner_item]);
                }
            }
        }
        if (gparams.len == 0 and !has_impl_trait and owner_params.len == 0) {
            const callee_id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item_id, owner_ty, @splat(typeck.TY_ERROR));
            return self.emitDirectCall(callee_id, self_recv, arg_nodes);
        }

        var eval_args: [max_params]Val = undefined;
        if (arg_nodes.len > max_params) return error.TooManyParams;
        const n_args = arg_nodes.len;
        const params: []const typeck.FnParamSig = if (self.tctx.fn_sigs.get(item_id)) |sig|
            self.tctx.fnSigParams(sig)
        else
            &.{};
        const first_arg: usize = @intFromBool(params.len != 0 and params[0].is_self);
        for (0..n_args) |ai| {
            const pi = first_arg + ai;
            const arg_hint = if (pi < params.len and pi < finfo.params.len) blk: {
                const ty_node = target_ast.nodes.items(.rhs)[finfo.params[pi]];
                if (ty_node != parser.null_node and target_ast.nodes.items(.tag)[ty_node] == .ty_impl_trait)
                    break :blk params[pi].ty;
                break :blk typeck.TY_ERROR;
            } else typeck.TY_ERROR;
            eval_args[ai] = try self.lowerExprWithHint(arg_nodes[ai], arg_hint);
            if (pi < finfo.params.len and self.iterators.contains(eval_args[ai].val)) {
                const param = target_ast.nodes.items(.rhs)[finfo.params[pi]];
                if (param == parser.null_node) continue;
                const tag = target_ast.nodes.items(.tag)[param];
                const param_ty = if (pi < params.len) params[pi].ty else typeck.TY_ERROR;
                const cursor = self.tctx.types.items(.tag)[param_ty] == .vec_ty and self.tctx.types.items(.b)[param_ty] == 1;
                const generic = param_ty == typeck.TY_ERROR or self.tctx.types.items(.tag)[param_ty] == .generic_param or self.tctx.types.items(.tag)[param_ty] == .type_var;
                if (tag == .ty_impl_trait or (tag == .ty_path and (generic or cursor))) {
                    const item_hint = if (tag == .ty_impl_trait)
                        try self.iteratorBoundItem(fi, target_ast.nodes.items(.lhs)[param])
                    else if (cursor)
                        self.bufferElem(param_ty)
                    else
                        typeck.TY_ERROR;
                    eval_args[ai] = try self.iteratorArgument(eval_args[ai], item_hint);
                }
            }
        }

        var type_args: [4]TypeId = @splat(typeck.TY_ERROR);
        var const_args: [4]u64 = @splat(0);
        var has_const_arg: [4]bool = @splat(false);

        // 1. Parse explicit turbofish `::<1>`, `::<4>`, `::<u64>` if present.
        if (turbofish) |tf| {
            const tok_tags = self.lexed().tokens.items(.tag);
            var seg_s = tf[0];
            var k = tf[0];
            var depth: u32 = 0;
            var g_idx: usize = 0;
            var c_idx: usize = 0;
            var t_idx: usize = 0;
            while (k <= tf[1] and g_idx < gparams.len) : (k += 1) {
                const at_end = (k == tf[1]);
                if (!at_end) {
                    switch (tok_tags[k]) {
                        .lt, .l_paren, .l_bracket => depth += 1,
                        .gt, .r_paren, .r_bracket => depth -|= 1,
                        .shr => depth -|= 2,
                        else => {},
                    }
                }
                if (at_end or (depth == 0 and tok_tags[k] == .comma)) {
                    if (k > seg_s) {
                        if (gparams.is_const[g_idx]) {
                            if (c_idx < 4) {
                                const txt = self.tokSlice(seg_s);
                                if (typeck.parseRustInt(txt)) |v| {
                                    const_args[c_idx] = v;
                                    has_const_arg[c_idx] = true;
                                } else if (self.ws.interner.lookup(txt)) |csym| {
                                    if (self.subst.lookupConst(csym)) |v| {
                                        const_args[c_idx] = v;
                                        has_const_arg[c_idx] = true;
                                    }
                                }
                                c_idx += 1;
                            }
                        } else if (t_idx < 4) {
                            type_args[t_idx] = try self.resolveTypeSpan(seg_s, k);
                            t_idx += 1;
                        }
                        g_idx += 1;
                    }
                    seg_s = k + 1;
                }
            }
        }

        // 2. Infer const generic `N` from expected return type (`Result<[u8; 4], E>` or `[u8; 4]`)!
        if (hint_ty != typeck.TY_ERROR and hint_ty < self.tctx.types.len) {
            var target_arr_len: ?u64 = null;
            const htag = self.tctx.types.items(.tag)[hint_ty];
            if (htag == .array) {
                target_arr_len = self.tctx.types.items(.b)[hint_ty];
            } else if (htag == .result_ty) {
                const ok_ty = self.tctx.types.items(.a)[hint_ty];
                if (ok_ty < self.tctx.types.len and self.tctx.types.items(.tag)[ok_ty] == .array) {
                    target_arr_len = self.tctx.types.items(.b)[ok_ty];
                }
            } else if (htag == .option_ty) {
                const in_ty = self.tctx.types.items(.a)[hint_ty];
                if (in_ty < self.tctx.types.len and self.tctx.types.items(.tag)[in_ty] == .array) {
                    target_arr_len = self.tctx.types.items(.b)[in_ty];
                }
            }
            if (target_arr_len) |alen| {
                var c_idx: usize = 0;
                for (0..gparams.len) |gi| {
                    if (gparams.is_const[gi]) {
                        if (c_idx < 4 and !has_const_arg[c_idx]) {
                            const_args[c_idx] = alen;
                            has_const_arg[c_idx] = true;
                        }
                        c_idx += 1;
                    }
                }
            }
        }

        // 3. Bind explicit generic type params & `impl Trait` params from evaluated arguments!
        var explicit_type_param_count: usize = 0;
        for (0..gparams.len) |gi| {
            if (!gparams.is_const[gi]) explicit_type_param_count += 1;
        }
        var impl_trait_cursor: usize = explicit_type_param_count;
        var inferred_owner: typeck.TypeSubst = .{};
        var arg_cursor: usize = 0;
        for (finfo.params) |pnode| {
            const p_lhs = target_ast.nodes.items(.lhs)[pnode];
            const p_rhs = target_ast.nodes.items(.rhs)[pnode];
            if (p_lhs == parser.null_node) continue; // skip `self`
            if (arg_cursor >= n_args) break;
            const actual_ty = eval_args[arg_cursor].ty;
            arg_cursor += 1;
            if (p_rhs != parser.null_node and target_ast.nodes.items(.tag)[p_rhs] == .ty_impl_trait) {
                if (impl_trait_cursor >= type_args.len) return error.TooManyParams;
                type_args[impl_trait_cursor] = actual_ty;
                impl_trait_cursor += 1;
            } else if (p_rhs != parser.null_node and target_ast.nodes.items(.tag)[p_rhs] == .ty_path) {
                const ps = target_ast.nodes.items(.lhs)[p_rhs];
                const pe = target_ast.nodes.items(.rhs)[p_rhs];
                if (pe > ps) {
                    const ptxt = resolve.tokText(self.ws.files.items(.src)[fi], &self.ws.files.items(.lexed)[fi], pe - 1);
                    const psym = try self.ws.interner.intern(self.gpa, ptxt);
                    if (pe == ps + 1) {
                        for (0..owner_params.len) |gi| {
                            if (!owner_params.is_const[gi] and owner_params.syms[gi] == psym and inferred_owner.lookup(psym) == null)
                                inferred_owner.add(psym, actual_ty);
                        }
                    }
                    if (genericIndex(gparams, psym)) |slot| type_args[slot] = actual_ty;
                }
            }
        }

        for (type_args) |ty| {
            const kind = self.tctx.types.items(.tag)[ty];
            if (kind == .closure_ty or kind == .fn_ptr) {
                try self.inferCallbackResult(fi, node, gparams, &type_args);
                break;
            }
        }

        // A callback's output can be constrained only by the expected result,
        // e.g. a function taking F: FnOnce() -> T and returning Result<T, E>.
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty) {
            if (self.tctx.fn_sigs.get(item_id)) |sig| {
                if (self.tctx.types.items(.tag)[sig.ret_ty] == .result_ty) {
                    for ([_]TypeId{ self.tctx.types.items(.a)[sig.ret_ty], self.tctx.types.items(.b)[sig.ret_ty] }, [_]TypeId{ self.tctx.types.items(.a)[hint_ty], self.tctx.types.items(.b)[hint_ty] }) |formal, actual| {
                        if (self.tctx.types.items(.tag)[formal] != .generic_param or actual == typeck.TY_ERROR) continue;
                        var ti: usize = 0;
                        for (0..gparams.len) |gi| {
                            if (gparams.is_const[gi]) continue;
                            if (ti == type_args.len) break;
                            if (type_args[ti] == typeck.TY_ERROR and gparams.syms[gi].index() == self.tctx.types.items(.a)[formal])
                                type_args[ti] = actual;
                            ti += 1;
                        }
                    }
                }
            }
        }

        if (inferred_owner.len != 0) {
            const ret = try resolveLowerType(self.gpa, self.ws, self.res, self.tctx, fi, finfo.ret_ty, &inferred_owner);
            if (ret < self.tctx.types.len and self.tctx.types.items(.tag)[ret] == .struct_ty and
                self.tctx.structNameSym(ret) == self.tctx.structNameSym(self_ty))
                owner_ty = ret;
        }
        const callee_id = try ensureMonoFnWithConsts(self.gpa, self.ws, self.res, self.tctx, self.out, item_id, owner_ty, type_args, const_args);
        return self.emitPreEvaluatedCall(callee_id, self_recv, eval_args[0..n_args]);
    }

    fn emitFnPointerCall(self: *FnLowerer, ptr: Val, args: []const NodeIndex) anyerror!Val {
        if (args.len > max_params) return error.TooManyParams;
        if (args.len != self.tctx.types.items(.b)[ptr.ty]) return error.UnsupportedConstruct;
        const start = self.tctx.types.items(.a)[ptr.ty];
        var spec: MonoFnSpec = .{
            .kind = .fn_item,
            .item_id = NONE,
            .file_id = self.file_id,
            .self_ty = typeck.TY_ERROR,
            .ret_ty = self.tctx.extra_types.items[start],
            .param_len = @intCast(args.len),
        };
        var values: [max_params]Val = undefined;
        for (args, 0..) |arg, i| {
            const ty = self.tctx.extra_types.items[start + 1 + i];
            spec.params[i] = .{ .name = .empty, .ty = ty, .is_self = false, .self_is_ref = false };
            values[i] = try self.lowerExprWithHint(arg, ty);
        }
        const abi = try computeFnAbiFromSpec(self.tctx, NONE, NONE, &spec);
        return self.emitAbiCall(spec, abi, ptr.val, null, values[0..args.len]);
    }

    fn emitDirectCall(self: *FnLowerer, callee_id: FnId, self_recv: ?Val, arg_nodes: []const NodeIndex) anyerror!Val {
        const spec = self.out.fn_specs.items[callee_id];
        var eval_args: [max_params]Val = undefined;
        var n_eval: usize = 0;

        var arg_idx: usize = 0;
        for (spec.params[0..spec.param_len]) |p| {
            if (p.is_self) continue;
            if (arg_idx >= arg_nodes.len) break;
            eval_args[n_eval] = try self.lowerExprWithHint(arg_nodes[arg_idx], p.ty);
            if (p.ty < self.tctx.types.len and self.tctx.types.items(.tag)[p.ty] == .vec_ty and self.tctx.types.items(.b)[p.ty] == 1)
                eval_args[n_eval] = try self.iteratorArgument(eval_args[n_eval], self.bufferElem(p.ty));
            n_eval += 1;
            arg_idx += 1;
        }
        return self.emitPreEvaluatedCall(callee_id, self_recv, eval_args[0..n_eval]);
    }

    fn emitPreEvaluatedCall(self: *FnLowerer, callee_id: FnId, self_recv: ?Val, eval_args: []const Val) anyerror!Val {
        return self.emitAbiCall(self.out.fn_specs.items[callee_id], self.out.fn_abis.items[callee_id], null, self_recv, eval_args);
    }

    fn emitAbiCall(self: *FnLowerer, spec: MonoFnSpec, callee_abi: FnAbi, indirect: ?ValueId, self_recv: ?Val, eval_args: []const Val) anyerror!Val {
        var call_args: [max_ssa_params]ValueId = undefined;
        var n_args: usize = 0;

        var sret_slot: ValueId = NONE;
        if (callee_abi.has_sret) {
            const layout = self.tctx.layoutOf(callee_abi.ret_ty);
            sret_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            call_args[n_args] = sret_slot;
            n_args += 1;
        }

        var arg_idx: usize = 0;
        for (spec.params[0..spec.param_len]) |p| {
            if (p.ty == typeck.TY_VOID) {
                if (!p.is_self and arg_idx < eval_args.len) arg_idx += 1;
                continue;
            }
            const v: Val = if (p.is_self) blk: {
                break :blk self_recv orelse return error.UnsupportedConstruct;
            } else blk: {
                if (arg_idx >= eval_args.len) return error.UnsupportedConstruct;
                const a_val = eval_args[arg_idx];
                arg_idx += 1;
                break :blk a_val;
            };

            if (isPairType(self.tctx, p.ty)) {
                const sl = try self.coercePair(v, p.ty);
                if (!isPairKind(sl.kind)) return error.UnsupportedConstruct;
                call_args[n_args] = sl.val;
                call_args[n_args + 1] = sl.len;
                n_args += 2;
            } else if (self.tctx.isAggregate(p.ty) and !p.self_is_ref) {
                const layout = self.tctx.layoutOf(p.ty);
                const copy_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                try self.emitStoreTyped(copy_slot, 0, p.ty, v);
                call_args[n_args] = copy_slot;
                n_args += 1;
            } else {
                call_args[n_args] = try self.toScalar(v);
                n_args += 1;
            }
        }

        if (callee_abi.needsPack()) {
            const overflow = call_args[pack_index..n_args];
            const pack = try self.emitEntryAlloca(@intCast(overflow.len * 8), 8);
            for (overflow, 0..) |value, i| try self.b.store64(pack, value, @intCast(i * 8));
            call_args[pack_index] = pack;
        }
        const physical_args = call_args[0..callee_abi.physicalCount()];
        const ret_v = if (indirect) |addr|
            try self.b.callIndirect(addr, callee_abi.ssa_ret_type, physical_args)
        else
            try self.b.call(callee_abi.fn_id, callee_abi.ssa_ret_type, physical_args);
        if (callee_abi.has_sret) {
            if (isPairType(self.tctx, callee_abi.ret_ty)) {
                return self.emitLoadTyped(sret_slot, 0, callee_abi.ret_ty);
            }
            return .{ .kind = .agg_ptr, .ty = callee_abi.ret_ty, .val = sret_slot };
        }
        if (callee_abi.ssa_ret_type == .void) {
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        return .{ .kind = .scalar, .ty = callee_abi.ret_ty, .val = ret_v };
    }

    // =========================================================================
    // Unified Recursive Pattern Matching & Binding Engine
    // =========================================================================

    fn extractPatTupleStructLeafName(self: *const FnLowerer, pat_node: NodeIndex) []const u8 {
        const tok_tags = self.lexed().tokens.items(.tag);
        var t = self.ast().nodes.items(.main_tok)[pat_node];
        var last_id = t;
        while (t < tok_tags.len and tok_tags[t] != .l_paren and tok_tags[t] != .eof) : (t += 1) {
            if (tok_tags[t].isAnyKeywordOrIdent()) last_id = t;
        }
        return self.tokSlice(last_id);
    }

    fn extractPatStructLeafName(self: *const FnLowerer, pat_node: NodeIndex) []const u8 {
        const tok_tags = self.lexed().tokens.items(.tag);
        var t = self.ast().nodes.items(.main_tok)[pat_node];
        var last_id = t;
        while (t < tok_tags.len and tok_tags[t] != .l_brace and tok_tags[t] != .eof) : (t += 1) {
            if (tok_tags[t].isAnyKeywordOrIdent()) last_id = t;
        }
        return self.tokSlice(last_id);
    }

    fn lowerPatLitVal(self: *FnLowerer, pat_node: NodeIndex, target_ty: TypeId) anyerror!ValueId {
        const a = self.ast();
        const tok = a.nodes.items(.main_tok)[pat_node];
        const is_neg = a.nodes.items(.lhs)[pat_node] == 1;
        const lv = try self.toScalar(try self.lowerLiteral(tok, target_ty));
        return if (is_neg) try self.b.sub(try self.b.constU64(0), lv) else lv;
    }

    /// Returns `null` if pattern always matches (irrefutable), or boolean `ValueId` condition otherwise.
    fn emitPatCondition(self: *FnLowerer, pat_node: NodeIndex, scrut: Val) anyerror!?ValueId {
        if (pat_node == parser.null_node) return null;
        const a = self.ast();
        const ptag = a.nodes.items(.tag)[pat_node];
        const lhs = a.nodes.items(.lhs)[pat_node];
        const rhs = a.nodes.items(.rhs)[pat_node];
        const main_tok = a.nodes.items(.main_tok)[pat_node];

        const sty = self.tctx.derefAll(scrut.ty);
        const sty_tag = if (sty < self.tctx.types.len) self.tctx.types.items(.tag)[sty] else typeck.TypeTag.prim;

        switch (ptag) {
            .pat_wild, .pat_rest => return null,
            .pat_or => {
                const lc = (try self.emitPatCondition(lhs, scrut)) orelse return null;
                const rc = (try self.emitPatCondition(rhs, scrut)) orelse return null;
                return try self.b.bitOr(lc, rc);
            },
            .pat_lit => {
                const literal_tag = self.lexed().tokens.items(.tag)[main_tok];
                if (literal_tag == .str_lit or literal_tag == .raw_str_lit)
                    return try self.emitGenericEq(try self.coerceToByteSlice(scrut), try self.lowerLiteral(main_tok, scrut.ty));
                const lv = try self.lowerPatLitVal(pat_node, scrut.ty);
                return try self.b.cmp(.cmp_eq, try self.toScalar(scrut), lv);
            },
            .pat_range => {
                const r_op = self.lexed().tokens.items(.tag)[main_tok];
                const inclusive = (r_op == .dot_dot_eq or r_op == .dot_dot_dot);
                const sv = try self.toScalar(scrut);
                const signed = self.tctx.isSigned(scrut.ty);
                var cond: ?ValueId = null;
                if (lhs != parser.null_node) {
                    const lo_v = if (lhs < a.nodes.len and a.nodes.items(.tag)[lhs] == .pat_lit)
                        try self.lowerPatLitVal(lhs, scrut.ty)
                    else
                        try self.toScalar(try self.lowerLiteral(a.nodes.items(.main_tok)[lhs], scrut.ty));
                    cond = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, lo_v, sv);
                }
                if (rhs != parser.null_node) {
                    const hi_v = if (rhs < a.nodes.len and a.nodes.items(.tag)[rhs] == .pat_lit)
                        try self.lowerPatLitVal(rhs, scrut.ty)
                    else
                        try self.toScalar(try self.lowerLiteral(a.nodes.items(.main_tok)[rhs], scrut.ty));
                    const hi_c = if (inclusive)
                        try self.b.cmp(if (signed) .cmp_le else .cmp_ule, sv, hi_v)
                    else
                        try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, sv, hi_v);
                    cond = if (cond) |c| try self.b.bitAnd(c, hi_c) else hi_c;
                }
                return cond;
            },
            .pat_ref => {
                const derefed = try self.emitLoadTyped(try self.toScalar(scrut), 0, self.tctx.derefType(scrut.ty));
                return self.emitPatCondition(lhs, derefed);
            },
            .pat_tuple => {
                if (sty_tag != .tuple) return null;
                const inner_pats = a.extra_data.items[lhs..rhs];
                var cond: ?ValueId = null;
                for (inner_pats, 0..) |ip, i| {
                    if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                    const field = self.tupleField(sty, @intCast(i)) orelse break;
                    const fv = try self.emitLoadTyped(try self.toScalar(scrut), field.offset, field.ty);
                    if (try self.emitPatCondition(ip, fv)) |fc| {
                        cond = if (cond) |c| try self.b.bitAnd(c, fc) else fc;
                    }
                }
                return cond;
            },
            .pat_path, .pat_ident => {
                const txt = if (ptag == .pat_path and rhs > lhs) self.tokSlice(rhs - 1) else self.tokSlice(main_tok);
                if (sty_tag == .option_ty and std.mem.eql(u8, txt, "None")) {
                    const tag_v = try self.b.load64(try self.toScalar(scrut), 0);
                    return try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0));
                }
                const sym = try self.ws.interner.intern(self.gpa, txt);
                if (sty_tag == .enum_ty) {
                    const imported = if (ptag == .pat_ident or rhs == lhs +| 1) self.lookupScopedEnumVariant(sym) else null;
                    const variant = if (imported) |found| blk: {
                        if (found.enum_ty != sty) return error.UnsupportedConstruct;
                        break :blk found.vloc;
                    } else self.tctx.lookupEnumVariant(sty, sym);
                    if (variant) |vloc| {
                        const has_payload = self.tctx.enumHasPayload(sty);
                        const discr = if (has_payload)
                            try self.b.load64(try self.toScalar(scrut), 0)
                        else
                            try self.toScalar(scrut);
                        const expected: u64 = if (!has_payload and self.tctx.layoutOf(sty).size == 4)
                            @bitCast(@as(i64, @as(i32, @truncate(@as(i64, @bitCast(vloc.discr))))))
                        else
                            vloc.discr;
                        return try self.b.cmp(.cmp_eq, discr, try self.b.constU64(expected));
                    }
                }
                // Check scoped/global `const` patterns (e.g. `CALL => ...`, `RET => ...`, `PROTECTED => ...`, `START if guard => ...`)!
                if (ptag == .pat_path or (ptag == .pat_ident and lhs == parser.null_node and rhs == parser.null_node)) {
                    if (self.lookupScopedConst(sym)) |c_item| {
                        const cv = try self.lowerConstItem(c_item);
                        return try self.emitGenericEq(scrut, cv);
                    }
                    if (ptag == .pat_path and rhs >= lhs + 3) {
                        const segs = self.collectPathSegments(lhs, rhs);
                        if (segs.len >= 2) {
                            const owner_str = self.tokSlice(segs.toks[segs.len - 2]);
                            const owner_sym: SymId = if (std.mem.eql(u8, owner_str, "Self"))
                                self.tctx.structNameSym(self.self_ty) orelse .empty
                            else
                                try self.ws.interner.intern(self.gpa, owner_str);
                            if (owner_sym != .empty) {
                                if (self.res.lookupAssocConst(owner_sym, sym)) |c_item| {
                                    const cv = try self.lowerConstItem(c_item);
                                    return try self.emitGenericEq(scrut, cv);
                                }
                            }
                        }
                    }
                }
                // `x @ subpat` binding with sub-pattern condition!
                if (ptag == .pat_ident and lhs != parser.null_node) {
                    return self.emitPatCondition(lhs, scrut);
                }
                return null;
            },
            .pat_tuple_struct => {
                const vname = self.extractPatTupleStructLeafName(pat_node);
                const inner_pats = a.extra_data.items[lhs..rhs];
                if (sty_tag == .cow_ty) {
                    const owned = std.mem.eql(u8, vname, "Owned");
                    if (!owned and !std.mem.eql(u8, vname, "Borrowed")) return error.UnsupportedConstruct;
                    return try self.b.cmp(.cmp_eq, try self.b.load64(scrut.val, 0), try self.b.constU64(@intFromBool(owned)));
                }
                if (sty_tag == .option_ty and std.mem.eql(u8, vname, "Some")) {
                    const tag_v = try self.b.load64(try self.toScalar(scrut), 0);
                    const present = try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0));
                    if (inner_pats.len == 0) return present;

                    // A reference pattern must never dereference the payload of None.
                    const payload_blk = try self.b.createBlock();
                    const done_blk = try self.b.createBlock();
                    const matched = self.allocVarId();
                    try self.b.writeVar(matched, self.b.current_block, present);
                    try self.b.branch(present, payload_blk, done_blk);
                    self.b.switchToBlock(payload_blk);
                    try self.b.sealBlock(payload_blk);
                    const in_ty = self.tctx.types.items(.a)[sty];
                    const in_v = try self.emitLoadTyped(try self.toScalar(scrut), 8, in_ty);
                    if (try self.emitPatCondition(inner_pats[0], in_v)) |inner| {
                        try self.b.writeVar(matched, self.b.current_block, inner);
                    }
                    try self.b.jump(done_blk);
                    self.b.switchToBlock(done_blk);
                    try self.b.sealBlock(done_blk);
                    return try self.b.readVar(matched, done_blk);
                }
                if (sty_tag == .result_ty) {
                    const tag_v = try self.b.load64(try self.toScalar(scrut), 0);
                    if (std.mem.eql(u8, vname, "Ok")) {
                        var cond = try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0));
                        if (inner_pats.len > 0) {
                            const ok_ty = self.tctx.types.items(.a)[sty];
                            if (ok_ty != typeck.TY_VOID) {
                                const in_v = try self.emitLoadTyped(try self.toScalar(scrut), 8, ok_ty);
                                if (try self.emitPatCondition(inner_pats[0], in_v)) |ic| {
                                    cond = try self.b.bitAnd(cond, ic);
                                }
                            }
                        }
                        return cond;
                    }
                    if (std.mem.eql(u8, vname, "Err")) {
                        var cond = try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0));
                        if (inner_pats.len > 0) {
                            const err_ty = self.tctx.types.items(.b)[sty];
                            if (err_ty != typeck.TY_VOID) {
                                const in_v = try self.emitLoadTyped(try self.toScalar(scrut), 8, err_ty);
                                if (try self.emitPatCondition(inner_pats[0], in_v)) |ic| {
                                    cond = try self.b.bitAnd(cond, ic);
                                }
                            }
                        }
                        return cond;
                    }
                }
                if (sty_tag == .enum_ty) {
                    const vsym = try self.ws.interner.intern(self.gpa, vname);
                    if (self.tctx.lookupEnumVariant(sty, vsym)) |vloc| {
                        const discr = if (self.tctx.enumHasPayload(sty))
                            try self.b.load64(try self.toScalar(scrut), 0)
                        else
                            try self.toScalar(scrut);
                        const tag_ok = try self.b.cmp(.cmp_eq, discr, try self.b.constU64(vloc.discr));
                        if (!self.tctx.enumHasPayload(sty) or inner_pats.len == 0) return tag_ok;
                        // Short-circuit sub-pattern checks only when discriminant matches!
                        const chk_blk = try self.b.createBlock();
                        const done_blk = try self.b.createBlock();
                        const res_v = self.allocVarId();
                        try self.b.writeVar(res_v, self.b.current_block, try self.b.constU64(0));
                        try self.b.branch(tag_ok, chk_blk, done_blk);
                        self.b.switchToBlock(chk_blk);
                        try self.b.sealBlock(chk_blk);
                        var sub_ok = try self.b.constU64(1);
                        var off: u32 = 8;
                        for (inner_pats, 0..) |ip, idx| {
                            if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                            const pt = if (idx < vloc.payload_tys.len) vloc.payload_tys[idx] else typeck.TY_U64;
                            const fl = self.tctx.layoutOf(pt);
                            const al = @max(fl.@"align", 1);
                            off = (off +| (al - 1)) & ~(al - 1);
                            const pv = try self.emitLoadTyped(try self.toScalar(scrut), off, pt);
                            if (try self.emitPatCondition(ip, pv)) |ic| {
                                sub_ok = try self.b.bitAnd(sub_ok, ic);
                            }
                            off +|= fl.size;
                        }
                        try self.b.writeVar(res_v, self.b.current_block, sub_ok);
                        try self.b.jump(done_blk);
                        self.b.switchToBlock(done_blk);
                        try self.b.sealBlock(done_blk);
                        return try self.b.readVar(res_v, done_blk);
                    }
                }
                return null;
            },
            .pat_struct => {
                const vname = self.extractPatStructLeafName(pat_node);
                const inner_pats = a.extra_data.items[lhs..rhs];
                if (sty_tag == .enum_ty) {
                    const vsym = try self.ws.interner.intern(self.gpa, vname);
                    if (self.tctx.lookupEnumVariant(sty, vsym)) |vloc| {
                        const discr = if (self.tctx.enumHasPayload(sty))
                            try self.b.load64(try self.toScalar(scrut), 0)
                        else
                            try self.toScalar(scrut);
                        const tag_ok = try self.b.cmp(.cmp_eq, discr, try self.b.constU64(vloc.discr));
                        if (!self.tctx.enumHasPayload(sty) or inner_pats.len == 0) return tag_ok;
                        const chk_blk = try self.b.createBlock();
                        const done_blk = try self.b.createBlock();
                        const res_v = self.allocVarId();
                        try self.b.writeVar(res_v, self.b.current_block, try self.b.constU64(0));
                        try self.b.branch(tag_ok, chk_blk, done_blk);
                        self.b.switchToBlock(chk_blk);
                        try self.b.sealBlock(chk_blk);
                        var sub_ok = try self.b.constU64(1);
                        for (inner_pats) |fp| {
                            const ftag = a.nodes.items(.tag)[fp];
                            if (ftag == .pat_rest) continue;
                            if (ftag != .pat_field) continue;
                            const fname = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[fp]));
                            const sub_pat = a.nodes.items(.lhs)[fp];
                            var off: u32 = 8;
                            for (vloc.payload_tys, 0..) |pt, pidx| {
                                const pl = self.tctx.layoutOf(pt);
                                const al = @max(pl.@"align", 1);
                                off = (off +| (al - 1)) & ~(al - 1);
                                if (pidx < vloc.field_names.len and vloc.field_names[pidx] == fname) {
                                    const pv = try self.emitLoadTyped(try self.toScalar(scrut), off, pt);
                                    if (try self.emitPatCondition(sub_pat, pv)) |ic| {
                                        sub_ok = try self.b.bitAnd(sub_ok, ic);
                                    }
                                    break;
                                }
                                off +|= pl.size;
                            }
                        }
                        try self.b.writeVar(res_v, self.b.current_block, sub_ok);
                        try self.b.jump(done_blk);
                        self.b.switchToBlock(done_blk);
                        try self.b.sealBlock(done_blk);
                        return try self.b.readVar(res_v, done_blk);
                    }
                }
                if (sty_tag == .struct_ty) {
                    var cond: ?ValueId = null;
                    for (inner_pats) |fp| {
                        const ftag = a.nodes.items(.tag)[fp];
                        if (ftag == .pat_rest or ftag != .pat_field) continue;
                        const fname = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[fp]));
                        const sub_pat = a.nodes.items(.lhs)[fp];
                        if (self.tctx.lookupStructField(sty, fname)) |floc| {
                            const fv = try self.emitLoadTyped(try self.toScalar(scrut), floc.offset, floc.ty);
                            if (try self.emitPatCondition(sub_pat, fv)) |fc| {
                                cond = if (cond) |c| try self.b.bitAnd(c, fc) else fc;
                            }
                        }
                    }
                    return cond;
                }
                return null;
            },
            else => return null,
        }
    }

    /// Binds all variables in `pat_node` against `val` (including `ref byte`, `&b`, `Some(x)`, `Ok(x)`, `Err(e)`, struct & enum payloads).
    fn bindPattern(self: *FnLowerer, pat_node: NodeIndex, val: Val, declared_ty: TypeId) anyerror!void {
        if (pat_node == parser.null_node) return;
        const a = self.ast();
        const ptag = a.nodes.items(.tag)[pat_node];
        const lhs = a.nodes.items(.lhs)[pat_node];
        const rhs = a.nodes.items(.rhs)[pat_node];
        const main_tok = a.nodes.items(.main_tok)[pat_node];

        const sty = self.tctx.derefAll(val.ty);
        const sty_tag = if (sty < self.tctx.types.len) self.tctx.types.items(.tag)[sty] else typeck.TypeTag.prim;

        switch (ptag) {
            .pat_wild, .pat_lit, .pat_range, .pat_rest => {},
            .pat_or => {
                // If an or-pattern carries bindings (e.g. `A(x) | B(x)`), check if the first alternative matches
                // and bind from whichever alternative matched; for binding-free or-patterns (`4 | 11 | 13`), no-op.
                if (self.patHasBindings(lhs)) {
                    const left_cond = try self.emitPatCondition(lhs, val);
                    if (left_cond) |lc| {
                        const l_blk = try self.b.createBlock();
                        const r_blk = try self.b.createBlock();
                        const m_blk = try self.b.createBlock();
                        try self.b.branch(lc, l_blk, r_blk);
                        const saved = self.locals.items.len;
                        self.b.switchToBlock(l_blk);
                        try self.b.sealBlock(l_blk);
                        try self.bindPattern(lhs, val, declared_ty);
                        const l_added = self.locals.items[saved..];
                        // Both paths must initialize the same bindings. In particular,
                        // Box values live in entry slots, even when never borrowed.
                        const shared_vars = try self.gpa.dupe(LocalBinding, l_added);
                        defer self.gpa.free(shared_vars);
                        try self.b.jump(m_blk);
                        self.locals.shrinkRetainingCapacity(saved);
                        self.b.switchToBlock(r_blk);
                        try self.b.sealBlock(r_blk);
                        try self.bindPattern(rhs, val, declared_ty);
                        for (shared_vars) |loc| {
                            const index = self.localIndex(loc.name) orelse return error.UnsupportedConstruct;
                            if (index < saved) return error.UnsupportedConstruct;
                            const right = self.locals.items[index];
                            if (right.ty != loc.ty) return error.UnsupportedConstruct;
                            const rv = try self.readLocal(right);
                            switch (loc.kind) {
                                .scalar_var => try self.b.writeVar(loc.slot_a, self.b.current_block, rv.val),
                                .slice_var, .dyn_var, .int128_var => {
                                    try self.b.writeVar(loc.slot_a, self.b.current_block, rv.val);
                                    try self.b.writeVar(loc.slot_b, self.b.current_block, rv.len);
                                },
                                .scalar_slot => try self.b.store64(loc.slot_a, rv.val, 0),
                                .slice_slot, .dyn_slot, .int128_slot, .agg_slot => try self.emitStoreTyped(loc.slot_a, 0, loc.ty, rv),
                            }
                        }
                        try self.b.jump(m_blk);
                        self.locals.shrinkRetainingCapacity(saved);
                        self.b.switchToBlock(m_blk);
                        try self.b.sealBlock(m_blk);
                        try self.locals.appendSlice(self.gpa, shared_vars);
                    } else {
                        try self.bindPattern(lhs, val, declared_ty);
                    }
                }
            },
            .pat_slice => {
                const base_ty = self.tctx.derefAll(val.ty);
                const is_fixed_array = base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .array;
                const fixed_len: u32 = if (is_fixed_array) self.tctx.types.items(.b)[base_ty] else 0;
                const sl = try self.coerceToByteSlice(val);
                const elem = self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
                const elem_stride = @max(self.tctx.layoutOf(elem).size, 1);
                const pats = a.extra_data.items[lhs..rhs];
                var rest: ?usize = null;
                for (pats, 0..) |pat, i| {
                    if (a.nodes.items(.tag)[pat] == .pat_rest) rest = i;
                }
                const count = pats.len - @as(usize, @intFromBool(rest != null));
                const statically_ok = is_fixed_array and (if (rest == null) count == fixed_len else count <= fixed_len);
                if (!statically_ok) {
                    try self.emitBoundsCheck(try self.b.cmp(if (rest == null) .cmp_eq else .cmp_ule, try self.b.constU64(count), sl.len));
                }
                for (pats, 0..) |pat, i| {
                    if (rest == i) continue;
                    if (i < (rest orelse pats.len)) {
                        try self.bindPayloadPattern(pat, sl.val, @intCast(i * elem_stride), elem);
                    } else if (is_fixed_array) {
                        const idx = fixed_len - (pats.len - i);
                        try self.bindPayloadPattern(pat, sl.val, @intCast(idx * elem_stride), elem);
                    } else {
                        const index = try self.b.sub(sl.len, try self.b.constU64(pats.len - i));
                        const ptr = try self.b.gep(sl.val, index, elem_stride);
                        try self.bindPayloadPattern(pat, ptr, 0, elem);
                    }
                }
            },
            .pat_tuple => {
                if (sty_tag != .tuple) return error.UnsupportedConstruct;
                const tuple = try self.loadThroughRefs(val);
                for (a.extra_data.items[lhs..rhs], 0..) |pat, i| {
                    if (a.nodes.items(.tag)[pat] == .pat_rest) break;
                    const field = self.tupleField(sty, @intCast(i)) orelse return error.UnsupportedConstruct;
                    if (val.ty == sty) {
                        try self.bindPayloadPattern(pat, tuple.val, field.offset, field.ty);
                    } else {
                        // Matching a borrowed tuple borrows each field, even through &&T.
                        const ptr = if (field.offset == 0) tuple.val else try self.b.gep(tuple.val, try self.b.constU64(field.offset), 1);
                        const ref_ty = try self.tctx.internRef(self.gpa, field.ty, false);
                        try self.bindPattern(pat, .{ .kind = .scalar, .ty = ref_ty, .val = ptr }, ref_ty);
                    }
                }
            },
            .pat_ref => {
                // `|&b|` or `Some(&s)`: dereference pointer value and bind inner pattern!
                const inner_ty = self.tctx.derefType(val.ty);
                const derefed = try self.emitLoadTyped(try self.toScalar(val), 0, inner_ty);
                try self.bindPattern(lhs, derefed, inner_ty);
            },
            .pat_ident => {
                const name = try self.ws.interner.intern(self.gpa, self.tokSlice(main_tok));
                if (sty_tag == .enum_ty and lhs == parser.null_node) {
                    if (self.lookupScopedEnumVariant(name)) |found| {
                        if (found.enum_ty == sty) return;
                    }
                }
                try self.bindVal(name, val, declared_ty);
                if (lhs != parser.null_node) try self.bindPattern(lhs, val, declared_ty);
            },
            .pat_path => {
                if (rhs > lhs) {
                    const txt = self.tokSlice(rhs - 1);
                    if (std.mem.eql(u8, txt, "None") or std.mem.eql(u8, txt, "_")) return;
                    const sym = try self.ws.interner.intern(self.gpa, txt);
                    // Don't bind unit enum variants or constants as variables!
                    if (sty_tag == .enum_ty and self.tctx.lookupEnumVariant(sty, sym) != null) return;
                    if (self.lookupScopedConst(sym) != null) return;
                    try self.bindVal(sym, val, declared_ty);
                }
            },
            .pat_tuple_struct => {
                const vname = self.extractPatTupleStructLeafName(pat_node);
                const inner_pats = a.extra_data.items[lhs..rhs];
                if (inner_pats.len == 0) return;

                if (sty_tag == .cow_ty) {
                    const payload_ty = if (std.mem.eql(u8, vname, "Owned")) try self.cowOwnedType(sty) else (try self.coerceToByteSlice(val)).ty;
                    return self.bindPayloadPattern(inner_pats[0], val.val, 8, payload_ty);
                }
                if (sty_tag == .option_ty and std.mem.eql(u8, vname, "Some")) {
                    const inner_ty = self.tctx.types.items(.a)[sty];
                    try self.bindPayloadPattern(inner_pats[0], try self.toScalar(val), 8, inner_ty);
                    return;
                }
                if (sty_tag == .result_ty) {
                    if (std.mem.eql(u8, vname, "Ok")) {
                        const ok_ty = self.tctx.types.items(.a)[sty];
                        if (ok_ty == typeck.TY_VOID) {
                            try self.bindPattern(inner_pats[0], .{ .kind = .void_val, .ty = typeck.TY_VOID }, typeck.TY_VOID);
                        } else {
                            try self.bindPayloadPattern(inner_pats[0], try self.toScalar(val), 8, ok_ty);
                        }
                        return;
                    }
                    if (std.mem.eql(u8, vname, "Err")) {
                        const err_ty = self.tctx.types.items(.b)[sty];
                        if (err_ty == typeck.TY_VOID) {
                            try self.bindPattern(inner_pats[0], .{ .kind = .void_val, .ty = typeck.TY_VOID }, typeck.TY_VOID);
                        } else {
                            try self.bindPayloadPattern(inner_pats[0], try self.toScalar(val), 8, err_ty);
                        }
                        return;
                    }
                }
                if (sty_tag == .enum_ty) {
                    const vsym = try self.ws.interner.intern(self.gpa, vname);
                    if (self.tctx.lookupEnumVariant(sty, vsym)) |vloc| {
                        var off: u32 = 8;
                        for (inner_pats, 0..) |ip, idx| {
                            if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                            const pt = if (idx < vloc.payload_tys.len) vloc.payload_tys[idx] else typeck.TY_U64;
                            const fl = self.tctx.layoutOf(pt);
                            const al = @max(fl.@"align", 1);
                            off = (off +| (al - 1)) & ~(al - 1);
                            try self.bindPayloadPattern(ip, try self.toScalar(val), off, pt);
                            off +|= fl.size;
                        }
                    }
                }
                if (sty_tag == .struct_ty) {
                    for (inner_pats, 0..) |ip, idx| {
                        if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                        const floc = self.tctx.lookupStructFieldByIndex(sty, @intCast(idx)) orelse break;
                        try self.bindPayloadPattern(ip, try self.toScalar(val), floc.offset, floc.ty);
                    }
                }
            },
            .pat_struct => {
                const vname = self.extractPatStructLeafName(pat_node);
                const inner_pats = a.extra_data.items[lhs..rhs];
                if (sty_tag == .enum_ty) {
                    const vsym = try self.ws.interner.intern(self.gpa, vname);
                    if (self.tctx.lookupEnumVariant(sty, vsym)) |vloc| {
                        for (inner_pats) |fp| {
                            const ftag = a.nodes.items(.tag)[fp];
                            if (ftag == .pat_rest) continue;
                            const fname = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[fp]));
                            const sub_pat = if (ftag == .pat_field) a.nodes.items(.lhs)[fp] else fp;
                            var off: u32 = 8;
                            for (vloc.payload_tys, 0..) |pt, pidx| {
                                const pl = self.tctx.layoutOf(pt);
                                const al = @max(pl.@"align", 1);
                                off = (off +| (al - 1)) & ~(al - 1);
                                if (pidx < vloc.field_names.len and vloc.field_names[pidx] == fname) {
                                    try self.bindPayloadPattern(sub_pat, try self.toScalar(val), off, pt);
                                    break;
                                }
                                off +|= pl.size;
                            }
                        }
                    }
                } else if (sty_tag == .struct_ty) {
                    for (inner_pats) |fp| {
                        const ftag = a.nodes.items(.tag)[fp];
                        if (ftag == .pat_rest) continue;
                        const fname = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[fp]));
                        const sub_pat = if (ftag == .pat_field) a.nodes.items(.lhs)[fp] else fp;
                        if (self.tctx.lookupStructField(sty, fname)) |floc| {
                            try self.bindPayloadPattern(sub_pat, try self.toScalar(val), floc.offset, floc.ty);
                        }
                    }
                }
            },
            else => {},
        }
    }

    fn patHasBindings(self: *const FnLowerer, pat_node: NodeIndex) bool {
        if (pat_node == parser.null_node) return false;
        const a = self.ast();
        const tag = a.nodes.items(.tag)[pat_node];
        const lhs = a.nodes.items(.lhs)[pat_node];
        const rhs = a.nodes.items(.rhs)[pat_node];
        return switch (tag) {
            .pat_wild, .pat_lit, .pat_range, .pat_rest => false,
            .pat_ident => true,
            .pat_ref => self.patHasBindings(lhs),
            .pat_field => self.patHasBindings(lhs),
            .pat_or => self.patHasBindings(lhs) or self.patHasBindings(rhs),
            .pat_tuple, .pat_tuple_struct, .pat_struct => blk: {
                for (a.extra_data.items[lhs..rhs]) |sub| {
                    if (self.patHasBindings(sub)) break :blk true;
                }
                break :blk false;
            },
            .pat_path => blk: {
                if (rhs <= lhs) break :blk false;
                const txt = self.tokSlice(rhs - 1);
                if (txt.len == 0 or (txt[0] >= 'A' and txt[0] <= 'Z') or std.mem.eql(u8, txt, "_")) break :blk false;
                break :blk true;
            },
            else => false,
        };
    }

    /// Binds a payload field at `(base_ptr + offset)`, supporting `ref byte` (`(rhs & 2) != 0`)
    /// by taking the in-place address `base_ptr + offset` without copying!
    fn bindPayloadPattern(self: *FnLowerer, pat_node: NodeIndex, base_ptr: ValueId, offset: u32, payload_ty: TypeId) anyerror!void {
        const a = self.ast();
        if (a.nodes.items(.tag)[pat_node] == .pat_ident) {
            const flags = a.nodes.items(.rhs)[pat_node];
            if (flags != parser.null_node and (flags & 2) != 0) {
                // `ref x` / `ref mut x`: bind pointer to `(base_ptr + offset)` directly!
                const is_mut = (flags & 1) != 0;
                const ref_ptr = if (offset == 0) base_ptr else try self.b.gep(base_ptr, try self.b.constU64(offset), 1);
                const ref_ty = try self.tctx.internRef(self.gpa, payload_ty, is_mut);
                const name = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[pat_node]));
                try self.bindVal(name, .{ .kind = .scalar, .ty = ref_ty, .val = ref_ptr }, ref_ty);
                return;
            }
        }
        const loaded = try self.emitLoadTyped(base_ptr, offset, payload_ty);
        try self.bindPattern(pat_node, loaded, payload_ty);
    }

    // =========================================================================
    // Control Flow (`if` / `if let` / `match` / `while` / `for` / `loop`)
    // =========================================================================

    fn lowerIfExpr(self: *FnLowerer, span_s: u32, span_e: u32, hint_ty: TypeId) anyerror!Val {
        const elems = self.ast().extra_data.items[span_s..span_e];
        const cond_node = elems[0];
        const then_node = elems[1];
        const else_node = elems[2];

        const a = self.ast();
        const is_if_let = a.nodes.items(.tag)[cond_node] == .expr_let_cond;

        const then_blk = try self.b.createBlock();
        const else_blk = try self.b.createBlock();
        const merge_blk = try self.b.createBlock();

        var if_let_pat: NodeIndex = parser.null_node;
        var if_let_scrut: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };

        if (is_if_let) {
            if_let_pat = a.nodes.items(.lhs)[cond_node];
            const rhs_expr = a.nodes.items(.rhs)[cond_node];
            if_let_scrut = try self.lowerExpr(rhs_expr);
            if (try self.emitPatCondition(if_let_pat, if_let_scrut)) |cond_v| {
                try self.b.branch(cond_v, then_blk, else_blk);
            } else {
                try self.b.jump(then_blk);
            }
        } else {
            const cond_v = try self.lowerExpr(cond_node);
            try self.b.branch(try self.toScalar(cond_v), then_blk, else_blk);
        }

        const res_var = self.allocVarId();
        const res_len_var = self.allocVarId();
        var agg_slot: ValueId = NONE;
        var result_ty: TypeId = typeck.TY_VOID;
        var result_kind: ValKind = .void_val;
        var any_reaches_merge = false;

        if (hint_ty != typeck.TY_ERROR and self.tctx.isAggregate(hint_ty)) {
            const layout = self.tctx.layoutOf(hint_ty);
            agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            result_ty = hint_ty;
            result_kind = .agg_ptr;
        }

        self.b.switchToBlock(then_blk);
        try self.b.sealBlock(then_blk);
        const saved_then_locals = self.locals.items.len;
        if (is_if_let) {
            try self.bindPattern(if_let_pat, if_let_scrut, if_let_scrut.ty);
        }
        const then_v = try self.coercePair(try self.lowerExprWithHint(then_node, hint_ty), hint_ty);
        self.locals.shrinkRetainingCapacity(saved_then_locals);
        if (!self.isTerminated()) {
            any_reaches_merge = true;
            if (then_v.kind == .agg_ptr) {
                if (agg_slot == NONE) {
                    const layout = self.tctx.layoutOf(then_v.ty);
                    agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                    result_ty = then_v.ty;
                    result_kind = .agg_ptr;
                }
                try self.emitStoreTyped(agg_slot, 0, result_ty, then_v);
            } else if (isPairKind(then_v.kind)) {
                try self.b.writeVar(res_var, self.b.current_block, then_v.val);
                try self.b.writeVar(res_len_var, self.b.current_block, then_v.len);
                result_ty = then_v.ty;
                result_kind = then_v.kind;
            } else if (then_v.kind == .scalar) {
                try self.b.writeVar(res_var, self.b.current_block, then_v.val);
                result_ty = then_v.ty;
                result_kind = .scalar;
            }
            try self.b.jump(merge_blk);
        }

        self.b.switchToBlock(else_blk);
        try self.b.sealBlock(else_blk);
        if (else_node != parser.null_node) {
            const else_hint: TypeId = if (hint_ty != typeck.TY_ERROR)
                hint_ty
            else if (result_ty != typeck.TY_VOID and result_ty != typeck.TY_U64)
                result_ty
            else
                typeck.TY_ERROR;
            const else_v = try self.coercePair(try self.lowerExprWithHint(else_node, else_hint), else_hint);
            if (!self.isTerminated()) {
                any_reaches_merge = true;
                if (else_v.kind == .agg_ptr) {
                    if (agg_slot == NONE) {
                        const layout = self.tctx.layoutOf(else_v.ty);
                        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                        result_ty = else_v.ty;
                        result_kind = .agg_ptr;
                    }
                    try self.emitStoreTyped(agg_slot, 0, result_ty, else_v);
                } else if (isPairKind(else_v.kind)) {
                    try self.b.writeVar(res_var, self.b.current_block, else_v.val);
                    try self.b.writeVar(res_len_var, self.b.current_block, else_v.len);
                    if (result_kind == .void_val) {
                        result_ty = else_v.ty;
                        result_kind = else_v.kind;
                    }
                } else if (else_v.kind == .scalar) {
                    try self.b.writeVar(res_var, self.b.current_block, else_v.val);
                    if (result_kind == .void_val) {
                        result_ty = else_v.ty;
                        result_kind = .scalar;
                    } else if (result_ty == typeck.TY_U64 and else_v.ty != typeck.TY_U64 and self.tctx.isInt(else_v.ty)) {
                        result_ty = else_v.ty;
                    }
                }
                try self.b.jump(merge_blk);
            }
        } else {
            any_reaches_merge = true;
            if (result_kind == .scalar) {
                try self.b.writeVar(res_var, self.b.current_block, try self.b.constU64(0));
            } else if (isPairKind(result_kind)) {
                const z = try self.b.constU64(0);
                try self.b.writeVar(res_var, self.b.current_block, z);
                try self.b.writeVar(res_len_var, self.b.current_block, z);
            }
            try self.b.jump(merge_blk);
        }

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);

        if (!any_reaches_merge) {
            try self.emitReturnVal(.{ .kind = .void_val, .ty = typeck.TY_VOID });
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
        if (result_kind == .agg_ptr) return .{ .kind = .agg_ptr, .ty = result_ty, .val = agg_slot };
        if (isPairKind(result_kind)) {
            return .{ .kind = pairKind(self.tctx, result_ty), .ty = result_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
        }
        if (result_kind == .scalar) return .{ .kind = .scalar, .ty = result_ty, .val = try self.b.readVar(res_var, merge_blk) };
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    fn lowerMatchExpr(self: *FnLowerer, span_s: u32, span_e: u32, hint_ty: TypeId) anyerror!Val {
        const a = self.ast();
        const items = a.extra_data.items[span_s..span_e];
        if (items.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

        const scrut = try self.lowerExpr(items[0]);
        var arms = items[1..];
        while (arms.len != 0 and a.cfg_disabled_nodes.contains(arms[arms.len - 1])) arms = arms[0 .. arms.len - 1];
        if (arms.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

        const merge_blk = try self.b.createBlock();
        const res_var = self.allocVarId();
        const res_len_var = self.allocVarId();
        var agg_slot: ValueId = NONE;
        var res_ty: TypeId = typeck.TY_VOID;
        var res_kind: ValKind = .void_val;
        var any_merged = false;

        if (hint_ty != typeck.TY_ERROR and self.tctx.isAggregate(hint_ty)) {
            const layout = self.tctx.layoutOf(hint_ty);
            agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            res_ty = hint_ty;
            res_kind = .agg_ptr;
        }

        for (arms, 0..) |arm_node, arm_idx| {
            if (a.cfg_disabled_nodes.contains(arm_node)) continue;
            const pat_node = a.nodes.items(.lhs)[arm_node];
            const body_node = a.nodes.items(.rhs)[arm_node];
            const guard_opt = a.match_arm_guards.get(arm_node);
            const is_last = (arm_idx + 1 == arms.len);

            const arm_blk = try self.b.createBlock();
            const next_blk = if (!is_last or guard_opt != null) try self.b.createBlock() else merge_blk;

            var is_unconditional = (is_last and guard_opt == null);
            const pat_cond: ?ValueId = if (is_unconditional) null else try self.emitPatCondition(pat_node, scrut);
            if (guard_opt) |guard_expr| {
                const guard_blk = try self.b.createBlock();
                if (pat_cond) |cond_v| {
                    try self.b.branch(cond_v, guard_blk, next_blk);
                } else {
                    try self.b.jump(guard_blk);
                }
                self.b.switchToBlock(guard_blk);
                try self.b.sealBlock(guard_blk);
                const saved_g = self.locals.items.len;
                try self.bindPattern(pat_node, scrut, scrut.ty);
                const gv = try self.toScalar(try self.lowerExprWithHint(guard_expr, typeck.TY_BOOL));
                self.locals.shrinkRetainingCapacity(saved_g);
                if (!self.isTerminated()) {
                    try self.b.branch(gv, arm_blk, next_blk);
                }
            } else if (pat_cond) |cond_v| {
                try self.b.branch(cond_v, arm_blk, next_blk);
            } else {
                is_unconditional = true;
                try self.b.jump(arm_blk);
            }

            self.b.switchToBlock(arm_blk);
            try self.b.sealBlock(arm_blk);
            const saved_locals = self.locals.items.len;
            try self.bindPattern(pat_node, scrut, scrut.ty);
            const bv = try self.coercePair(try self.lowerExprWithHint(body_node, if (res_ty != typeck.TY_VOID) res_ty else hint_ty), if (res_ty != typeck.TY_VOID) res_ty else hint_ty);
            self.locals.shrinkRetainingCapacity(saved_locals);

            if (!self.isTerminated()) {
                any_merged = true;
                if (bv.kind == .agg_ptr) {
                    if (agg_slot == NONE) {
                        const layout = self.tctx.layoutOf(bv.ty);
                        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                        res_ty = bv.ty;
                        res_kind = .agg_ptr;
                    }
                    try self.emitStoreTyped(agg_slot, 0, res_ty, bv);
                } else if (isPairKind(bv.kind)) {
                    try self.b.writeVar(res_var, self.b.current_block, bv.val);
                    try self.b.writeVar(res_len_var, self.b.current_block, bv.len);
                    res_ty = bv.ty;
                    res_kind = bv.kind;
                } else if (bv.kind == .scalar) {
                    try self.b.writeVar(res_var, self.b.current_block, bv.val);
                    res_ty = bv.ty;
                    res_kind = .scalar;
                }
                try self.b.jump(merge_blk);
            }

            if (is_unconditional) {
                if (!is_last) {
                    self.b.switchToBlock(next_blk);
                    try self.b.sealBlock(next_blk);
                    try self.b.jump(merge_blk);
                }
                break;
            }
            if (!is_last or guard_opt != null) {
                self.b.switchToBlock(next_blk);
                try self.b.sealBlock(next_blk);
                if (is_last) {
                    try self.b.jump(merge_blk);
                }
            }
        }

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);
        if (!any_merged) {
            try self.emitReturnVal(.{ .kind = .void_val, .ty = typeck.TY_VOID });
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
        if (res_kind == .agg_ptr) return .{ .kind = .agg_ptr, .ty = res_ty, .val = agg_slot };
        if (isPairKind(res_kind)) {
            return .{ .kind = pairKind(self.tctx, res_ty), .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
        }
        if (res_kind == .scalar) return .{ .kind = .scalar, .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk) };
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    fn lowerWhileExpr(self: *FnLowerer, cond_node: NodeIndex, body_node: NodeIndex) anyerror!Val {
        const hdr_blk = try self.b.createBlock();
        const body_blk = try self.b.createBlock();
        const exit_blk = try self.b.createBlock();

        try self.b.jump(hdr_blk);

        self.b.switchToBlock(hdr_blk);
        const ast_nodes = self.ast().nodes;
        const pat = if (ast_nodes.items(.tag)[cond_node] == .expr_let_cond) ast_nodes.items(.lhs)[cond_node] else parser.null_node;
        const cond_v = try self.lowerExpr(if (pat != parser.null_node) ast_nodes.items(.rhs)[cond_node] else cond_node);
        const passed = if (pat != parser.null_node)
            (try self.emitPatCondition(pat, cond_v)) orelse try self.b.constU64(1)
        else
            try self.toScalar(cond_v);
        try self.b.branch(passed, body_blk, exit_blk);

        self.b.switchToBlock(body_blk);
        try self.b.sealBlock(body_blk);
        const saved = self.locals.items.len;
        defer self.locals.shrinkRetainingCapacity(saved);
        if (pat != parser.null_node) try self.bindPattern(pat, cond_v, cond_v.ty);
        try self.loops.append(self.gpa, .{
            .continue_blk = hdr_blk,
            .break_blk = exit_blk,
            .break_var = null,
            .break_ty = typeck.TY_VOID,
            .has_break_val = false,
        });
        _ = try self.lowerBlock(body_node);
        _ = self.loops.pop();
        if (!self.isTerminated()) {
            try self.b.jump(hdr_blk);
        }

        try self.b.sealBlock(hdr_blk);
        self.b.switchToBlock(exit_blk);
        try self.b.sealBlock(exit_blk);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    // The parser represents plain bindings as single-segment paths and
    // modified bindings (mut/ref/@) as identifiers.
    fn bindingSym(self: *FnLowerer, pat: NodeIndex) Allocator.Error!SymId {
        if (pat == parser.null_node) return .empty;
        const a = self.ast();
        if (a.nodes.items(.tag)[pat] != .pat_ident and
            (a.nodes.items(.tag)[pat] != .pat_path or a.nodes.items(.rhs)[pat] != a.nodes.items(.lhs)[pat] + 1)) return .empty;
        return self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[pat]));
    }

    fn loopBindingHint(self: *FnLowerer, pat: NodeIndex, body: NodeIndex) Allocator.Error!TypeId {
        const a = self.ast();
        const sym = try self.bindingSym(pat);
        if (sym == .empty) return typeck.TY_ERROR;
        const stmts = a.extra_data.items[a.nodes.items(.lhs)[body]..a.nodes.items(.rhs)[body]];
        return (try self.inferLocalUses(sym, .other, stmts)) orelse typeck.TY_ERROR;
    }

    fn isSimpleUnrollableSubtree(self: *const FnLowerer, root: NodeIndex) bool {
        if (root == parser.null_node) return true;
        const a = self.ast();
        const tags = a.nodes.items(.tag);
        const lhss = a.nodes.items(.lhs);
        const rhss = a.nodes.items(.rhs);
        var stack: [64]NodeIndex = undefined;
        var sp: usize = 0;
        stack[sp] = root;
        sp += 1;
        while (sp > 0) {
            sp -= 1;
            const n = stack[sp];
            if (n == parser.null_node) continue;
            const t = tags[n];
            switch (t) {
                .expr_break, .expr_continue, .expr_return, .expr_for, .expr_while, .expr_loop, .expr_if, .expr_match, .expr_try => return false,
                .expr_block, .expr_tuple, .expr_array, .expr_struct_lit => {
                    for (a.extra_data.items[lhss[n]..rhss[n]]) |ch| {
                        if (sp >= stack.len) return false;
                        stack[sp] = ch;
                        sp += 1;
                    }
                },
                .expr_call, .expr_method_call => return false,
                .stmt_let => {
                    const info = a.letInfo(n);
                    if (info.init_expr != parser.null_node) {
                        if (sp >= stack.len) return false;
                        stack[sp] = info.init_expr;
                        sp += 1;
                    }
                },
                .stmt_expr, .stmt_expr_semi, .expr_unary, .expr_paren, .expr_cast, .expr_field => {
                    if (lhss[n] != parser.null_node) {
                        if (sp >= stack.len) return false;
                        stack[sp] = lhss[n];
                        sp += 1;
                    }
                },
                .expr_binary, .expr_assign, .expr_index => {
                    if (sp + 2 > stack.len) return false;
                    stack[sp] = lhss[n];
                    stack[sp + 1] = rhss[n];
                    sp += 2;
                },
                else => {},
            }
        }
        return true;
    }

    fn lowerForExpr(self: *FnLowerer, span_s: u32, span_e: u32) anyerror!Val {
        const a = self.ast();
        const elems = a.extra_data.items[span_s..span_e];
        const pat_node = elems[0];
        const iter_node = elems[1];
        const body_node = elems[2];

        // 2. For `for x in [[...], ...]` (arrays of untyped byte arrays) or `for op in [0x01, ...]`,
        //    if the array literal elements are untyped integer literals used as `&[u8]` in `body`, hint `u8`!
        if (a.nodes.items(.tag)[iter_node] != .expr_range) {
            var iter_hint: TypeId = typeck.TY_ERROR;
            if (a.nodes.items(.tag)[iter_node] == .expr_array) {
                const el_s = a.nodes.items(.lhs)[iter_node];
                const el_e = a.nodes.items(.rhs)[iter_node];
                const elem_hint = if (a.nodes.items(.tag)[pat_node] == .pat_tuple) blk: {
                    const pats = a.extra_data.items[a.nodes.items(.lhs)[pat_node]..a.nodes.items(.rhs)[pat_node]];
                    const fields = try self.gpa.alloc(TypeId, pats.len);
                    defer self.gpa.free(fields);
                    var known = false;
                    for (pats, fields) |pat, *field| {
                        if (a.nodes.items(.tag)[pat] == .pat_rest) break :blk typeck.TY_ERROR;
                        field.* = try self.loopBindingHint(pat, body_node);
                        known = known or field.* != typeck.TY_ERROR;
                    }
                    break :blk if (known) try self.tctx.internTuple(self.gpa, fields) else typeck.TY_ERROR;
                } else try self.loopBindingHint(pat_node, body_node);
                if (elem_hint != typeck.TY_ERROR) {
                    iter_hint = try self.tctx.internArray(self.gpa, elem_hint, el_e - el_s);
                } else if (el_e > el_s and a.nodes.items(.tag)[a.extra_data.items[el_s]] == .expr_array) {
                    // Array of untyped literal arrays (e.g. `[[0x49, 0x89, 0xc7], ...]`) -> default inner elem to `u8` if all literals fit in `u8`!
                    var all_u8 = true;
                    for (a.extra_data.items[el_s..el_e]) |sub_arr| {
                        if (a.nodes.items(.tag)[sub_arr] != .expr_array) {
                            all_u8 = false;
                            break;
                        }
                        const ss = a.nodes.items(.lhs)[sub_arr];
                        const se = a.nodes.items(.rhs)[sub_arr];
                        for (a.extra_data.items[ss..se]) |lit_n| {
                            if (a.nodes.items(.tag)[lit_n] != .expr_literal) {
                                all_u8 = false;
                                break;
                            }
                            const iv = typeck.parseRustInt(self.tokSlice(a.nodes.items(.main_tok)[lit_n])) orelse 256;
                            if (iv > 255) {
                                all_u8 = false;
                                break;
                            }
                        }
                        if (!all_u8) break;
                    }
                    if (all_u8) {
                        const first_sub = a.extra_data.items[el_s];
                        const sub_len: u32 = a.nodes.items(.rhs)[first_sub] - a.nodes.items(.lhs)[first_sub];
                        const inner_arr = try self.tctx.internArray(self.gpa, typeck.TY_U8, sub_len);
                        iter_hint = try self.tctx.internArray(self.gpa, inner_arr, el_e - el_s);
                    }
                }
            }
            const source = try self.lowerExprWithHint(iter_node, iter_hint);
            const iter = self.iterators.get(source.val) orelse
                (try self.iteratorSource(source, false)) orelse return error.UnsupportedConstruct;
            return self.consumeIterator(iter, .{ .body = .{ .pat = pat_node, .block = body_node } }, typeck.TY_VOID);
        }
        const r_tok = a.nodes.items(.main_tok)[iter_node];
        const inclusive = self.lexed().tokens.items(.tag)[r_tok] == .dot_dot_eq;
        const r_lhs = a.nodes.items(.lhs)[iter_node];
        const r_rhs = a.nodes.items(.rhs)[iter_node];

        // Unroll tiny constant ranges (`for i in 0..5 { ... }`) with simple straight-line bodies
        // (no break/continue/return/nested loops), eliminating loop control and exposing constant offsets to SROA.
        if (!inclusive and r_lhs != parser.null_node and r_rhs != parser.null_node and
            a.nodes.items(.tag)[r_lhs] == .expr_literal and a.nodes.items(.tag)[r_rhs] == .expr_literal and
            a.nodes.items(.tag)[body_node] == .expr_block)
        {
            if (typeck.parseRustInt(self.tokSlice(a.nodes.items(.main_tok)[r_lhs]))) |lo_u| {
                if (typeck.parseRustInt(self.tokSlice(a.nodes.items(.main_tok)[r_rhs]))) |hi_u| {
                    const b_s = a.nodes.items(.lhs)[body_node];
                    const b_e = a.nodes.items(.rhs)[body_node];
                    if (hi_u > lo_u and hi_u - lo_u <= 5 and b_e - b_s <= 6 and
                        self.isSimpleUnrollableSubtree(body_node))
                    {
                        const start_hint = try self.lowerExpr(r_lhs);
                        const idx_ty = if (start_hint.ty != typeck.TY_ERROR) start_hint.ty else typeck.TY_USIZE;
                        var k: u64 = lo_u;
                        while (k < hi_u) : (k += 1) {
                            const saved = self.locals.items.len;
                            try self.bindPattern(pat_node, .{ .kind = .scalar, .ty = idx_ty, .val = try self.b.constU64(k) }, idx_ty);
                            _ = try self.lowerExpr(body_node);
                            self.locals.shrinkRetainingCapacity(saved);
                        }
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    }
                }
            }
        }

        const start_val = try self.lowerExpr(r_lhs);
        const end_val = try self.lowerExprWithHint(r_rhs, start_val.ty);
        const idx_ty = if (start_val.ty != typeck.TY_ERROR) start_val.ty else typeck.TY_USIZE;
        const signed = self.tctx.isSigned(idx_ty);

        const idx_var = self.allocVarId();
        const start_v = try self.toScalar(start_val);
        try self.b.writeVar(idx_var, self.b.current_block, start_v);
        const end_v = try self.toScalar(end_val);

        const hdr_blk = try self.b.createBlock();
        const body_blk = try self.b.createBlock();
        const step_blk = try self.b.createBlock();
        const exit_blk = try self.b.createBlock();

        if (inclusive) {
            const init_ok = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, start_v, end_v);
            try self.b.branch(init_ok, hdr_blk, exit_blk);

            self.b.switchToBlock(hdr_blk);
            try self.b.jump(body_blk);
        } else {
            try self.b.jump(hdr_blk);
            self.b.switchToBlock(hdr_blk);
            const cur_i = try self.b.readVar(idx_var, hdr_blk);
            const cond = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, cur_i, end_v);
            try self.b.branch(cond, body_blk, exit_blk);
        }

        self.b.switchToBlock(body_blk);
        try self.b.sealBlock(body_blk);
        const saved_locals = self.locals.items.len;
        const var_name = try withSyntax(self.ws, self.file_id, self.macro_ast, typeck.extractPatNameSym, .{ self.gpa, self.ws, self.file_id, pat_node });
        if (var_name != .empty) {
            try self.locals.append(self.gpa, .{
                .name = var_name,
                .kind = .scalar_var,
                .ty = idx_ty,
                .slot_a = idx_var,
            });
        }
        try self.loops.append(self.gpa, .{
            .continue_blk = step_blk,
            .break_blk = exit_blk,
            .break_var = null,
            .break_ty = typeck.TY_VOID,
            .has_break_val = false,
        });
        _ = try self.lowerBlock(body_node);
        _ = self.loops.pop();
        self.locals.shrinkRetainingCapacity(saved_locals);
        if (!self.isTerminated()) {
            try self.b.jump(step_blk);
        }

        self.b.switchToBlock(step_blk);
        try self.b.sealBlock(step_blk);
        const i_before = try self.b.readVar(idx_var, step_blk);
        if (inclusive) {
            const at_end = try self.b.cmp(.cmp_eq, i_before, end_v);
            const inc_blk = try self.b.createBlock();
            try self.b.branch(at_end, exit_blk, inc_blk);

            self.b.switchToBlock(inc_blk);
            try self.b.sealBlock(inc_blk);
            const one = try self.b.constU64(1);
            const next_i = try self.b.add(i_before, one);
            try self.b.writeVar(idx_var, inc_blk, next_i);
            try self.b.jump(hdr_blk);
        } else {
            const one = try self.b.constU64(1);
            const next_i = try self.b.add(i_before, one);
            try self.b.writeVar(idx_var, step_blk, next_i);
            try self.b.jump(hdr_blk);
        }

        try self.b.sealBlock(hdr_blk);
        self.b.switchToBlock(exit_blk);
        try self.b.sealBlock(exit_blk);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    fn lowerLoopExpr(self: *FnLowerer, body_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        _ = hint_ty;
        const hdr_blk = try self.b.createBlock();
        const exit_blk = try self.b.createBlock();
        const bvar = self.allocVarId();

        try self.b.jump(hdr_blk);

        self.b.switchToBlock(hdr_blk);
        try self.loops.append(self.gpa, .{
            .continue_blk = hdr_blk,
            .break_blk = exit_blk,
            .break_var = bvar,
            .break_ty = typeck.TY_VOID,
            .has_break_val = false,
        });
        _ = try self.lowerBlock(body_node);
        const lctx = self.loops.pop().?;
        if (!self.isTerminated()) {
            try self.b.jump(hdr_blk);
        }

        try self.b.sealBlock(hdr_blk);
        self.b.switchToBlock(exit_blk);
        try self.b.sealBlock(exit_blk);
        if (lctx.has_break_val) {
            return .{ .kind = .scalar, .ty = lctx.break_ty, .val = try self.b.readVar(bvar, exit_blk) };
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    fn formatOk(self: *FnLowerer) !Val {
        const result_ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, typeck.TY_I64);
        return self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, result_ty);
    }

    fn literalBytes(self: *FnLowerer, bytes: []const u8, ty: TypeId) !Val {
        const off = try self.out.module.addRodata(self.gpa, bytes);
        return .{
            .kind = .slice,
            .ty = ty,
            .val = try self.b.strPtr(off, @intCast(bytes.len)),
            .len = try self.b.constU64(bytes.len),
        };
    }

    fn formatLiteral(self: *FnLowerer, dest: Val, bytes: []const u8) !void {
        if (bytes.len != 0) try self.extendVec(dest, try self.literalBytes(bytes, typeck.TY_SLICE_U8));
    }

    fn formatInteger(self: *FnLowerer, dest: Val, value: Val, spec: []const u8) !void {
        const suffix = if (spec.len == 0) 0 else spec[spec.len - 1];
        const hex = suffix == 'x' or suffix == 'X';
        const decimal_pad = spec.len > 1 and spec[0] == '0' and !hex;
        if (!hex and !decimal_pad and spec.len != 0 and !std.mem.eql(u8, spec, "?")) return error.UnsupportedConstruct;
        const width = if (hex and spec.len > 1)
            try std.fmt.parseInt(u16, spec[0 .. spec.len - 1], 10)
        else if (decimal_pad)
            try std.fmt.parseInt(u16, spec[1..], 10)
        else
            1;
        const b = &self.b;
        const zero = try b.constU64(0);
        const radix = try b.constU64(if (hex) 16 else 10);
        const wide = value.kind == .int128;
        var initial_hi = value.len;
        var initial = value.val;
        const bits = self.tctx.layoutOf(value.ty).size * 8;
        if (hex and bits < 64) {
            initial = try b.bitAnd(initial, try b.constU64((@as(u64, 1) << @intCast(bits)) - 1));
        } else if (!hex and self.tctx.isSigned(value.ty)) {
            const neg = try b.cmp(.cmp_lt, if (wide) initial_hi else initial, zero);
            if (wide) {
                const magnitude = try self.select128(neg, try self.negate128(value), value);
                initial = magnitude.val;
                initial_hi = magnitude.len;
            } else {
                initial = try b.select(.u64, neg, try b.sub(zero, initial), initial);
            }
            const sign = try self.emitEntryAlloca(1, 1);
            try b.store8(sign, try b.constU64('-'), 0);
            try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = sign, .len = neg });
        }

        // Generate digits backwards so the entire result needs one append.
        const capacity = @max(width, 39);
        const buf = try self.emitEntryAlloca(capacity, 1);
        const end = try b.add(buf, try b.constU64(capacity));
        const lo = self.allocVarId();
        const hi = self.allocVarId();
        const cursor = self.allocVarId();
        try b.writeVar(lo, b.current_block, initial);
        if (wide) try b.writeVar(hi, b.current_block, initial_hi);
        try b.writeVar(cursor, b.current_block, end);
        const loop = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(loop);
        b.switchToBlock(loop);
        const n = try b.readVar(lo, loop);
        const ptr = try b.sub(try b.readVar(cursor, loop), try b.constU64(1));
        var next: ValueId = undefined;
        var remaining: ValueId = undefined;
        var digit: ValueId = undefined;
        if (wide) {
            // Divide high to low. A remainder below 16 plus the next
            // 32-bit limb always fits in a single machine word.
            const upper = try b.readVar(hi, loop);
            const rest = try b.udiv(upper, radix);
            const shift = try b.constU64(32);
            const carry = try b.sub(upper, try b.mul(rest, radix));
            const middle = try b.bitOr(try b.shl(carry, shift), try b.lsr(n, shift));
            const q = try b.udiv(middle, radix);
            const low = try b.bitOr(try b.shl(try b.sub(middle, try b.mul(q, radix)), shift), try b.bitAnd(n, try b.constU64(0xffff_ffff)));
            const tail = try b.udiv(low, radix);
            digit = try b.sub(low, try b.mul(tail, radix));
            next = try b.bitOr(try b.shl(q, shift), tail);
            try b.writeVar(hi, loop, rest);
            remaining = try b.bitOr(next, rest);
        } else {
            next = try b.udiv(n, radix);
            digit = try b.sub(n, try b.mul(next, radix));
            remaining = next;
        }
        const letter = try b.constU64(if (suffix == 'X') 'A' - 10 else 'a' - 10);
        const base = try b.select(.u64, try b.cmp(.cmp_ult, digit, try b.constU64(10)), try b.constU64('0'), letter);
        try b.store8(ptr, try b.add(base, digit), 0);
        try b.writeVar(lo, loop, next);
        try b.writeVar(cursor, loop, ptr);
        const len = try b.sub(end, ptr);
        const pad = try b.cmp(.cmp_ult, len, try b.constU64(width));
        try b.branch(try b.bitOr(pad, try b.cmp(.cmp_ne, remaining, zero)), loop, done);
        try b.sealBlock(loop);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = len });
    }

    fn isBoxedError(self: *FnLowerer, ty: TypeId) bool {
        if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .box_ty) return false;
        const trait_sym = self.tctx.dynTraitSym(self.tctx.derefType(ty)) orelse return false;
        return std.mem.eql(u8, self.ws.interner.get(trait_sym), "Error");
    }

    // A message converted to Box<dyn Error> owns its bytes independently
    // of the source frame. Keep the String header on the heap as well.
    fn boxErrorMessage(self: *FnLowerer, ty: TypeId, source: Val) anyerror!Val {
        const string_ty = try self.tctx.internAnyhowError(self.gpa, self.ws);
        const message = try self.eraseError(source, string_ty);
        const size = self.tctx.layoutOf(string_ty).size;
        const ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(size)});
        try self.emitStoreTyped(ptr, 0, string_ty, message);
        return .{ .kind = .scalar, .ty = ty, .val = ptr };
    }

    fn formatMethod(self: *FnLowerer, ty: TypeId, trait_name: []const u8) anyerror!FnId {
        const owner = self.tctx.structNameSym(ty) orelse return error.UnknownFunction;
        const trait_sym = self.ws.interner.lookup(trait_name) orelse return error.UnknownFunction;
        const method = self.res.format_methods.get(.{ .owner = owner, .trait_name = trait_sym }) orelse return error.UnknownFunction;
        return ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, method, ty, @splat(typeck.TY_ERROR));
    }

    fn debugString(self: *FnLowerer, dest: Val, value: Val) !void {
        const bytes = try self.coerceToByteSlice(value);
        try self.formatLiteral(dest, "\"");
        const b = &self.b;
        const cursor = self.allocVarId();
        try b.writeVar(cursor, b.current_block, try b.constU64(0));
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(cursor, head);
        try b.branch(try b.cmp(.cmp_ult, i, bytes.len), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const ptr = try b.gep(bytes.val, i, 1);
        const ch = try b.load8(ptr, 0);
        const ascii = try b.createBlock();
        const high = try b.createBlock();
        const scalar = try b.createBlock();
        const invalid = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, ch, try b.constU64(128)), ascii, high);
        b.switchToBlock(high);
        try b.sealBlock(high);
        // Validate exactly one candidate scalar. A truncated suffix is invalid
        // and each of its bytes is escaped independently, as for OsStr.
        const wide = try b.select(.u64, try b.cmp(.cmp_ult, ch, try b.constU64(0xf0)), try b.constU64(3), try b.constU64(4));
        const width = try b.select(.u64, try b.cmp(.cmp_ult, ch, try b.constU64(0xe0)), try b.constU64(2), wide);
        const remaining = try b.sub(bytes.len, i);
        const bounded = try b.select(.u64, try b.cmp(.cmp_ult, remaining, width), remaining, width);
        const valid = try b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ ptr, bounded });
        try b.branch(valid, scalar, invalid);
        b.switchToBlock(scalar);
        try b.sealBlock(scalar);
        try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = bounded });
        try b.writeVar(cursor, b.current_block, try b.add(i, bounded));
        try b.jump(head);
        b.switchToBlock(invalid);
        try b.sealBlock(invalid);
        try self.formatLiteral(dest, "\\x");
        try self.formatInteger(dest, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = ch }, "02X");
        try b.writeVar(cursor, b.current_block, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        b.switchToBlock(ascii);
        try b.sealBlock(ascii);
        var start = ptr;
        var len = try b.constU64(1);
        inline for ("\x00\n\r\t\\\"", "0nrt\\\"") |raw, escaped| {
            const escape = try self.literalBytes(&.{ '\\', escaped }, typeck.TY_SLICE_U8);
            const matches = try b.cmp(.cmp_eq, ch, try b.constU64(raw));
            start = try b.select(.u64, matches, escape.val, start);
            len = try b.select(.u64, matches, escape.len, len);
        }
        try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = start, .len = len });
        try b.writeVar(cursor, b.current_block, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try self.formatLiteral(dest, "\"");
    }

    fn debugSequence(self: *FnLowerer, dest: Val, value: Val) anyerror!void {
        const slice = try self.coerceToByteSlice(value);
        const elem = self.tctx.sliceElemType(slice.ty) orelse return error.UnsupportedConstruct;
        const stride = @max(1, self.tctx.layoutOf(elem).size);
        try self.formatLiteral(dest, "[");
        const b = &self.b;
        const index = self.allocVarId();
        const zero = try b.constU64(0);
        try b.writeVar(index, b.current_block, zero);
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(index, head);
        try b.branch(try b.cmp(.cmp_ult, i, slice.len), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        var separator = try self.literalBytes(", ", typeck.TY_SLICE_U8);
        separator.len = try b.select(.u64, try b.cmp(.cmp_eq, i, zero), zero, separator.len);
        try self.extendVec(dest, separator);
        const item = try self.emitLoadTyped(try b.gep(slice.val, i, stride), 0, elem);
        try self.formatValue(dest, item, "?");
        try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try self.formatLiteral(dest, "]");
    }

    // Scale the binary significand exactly before rounding to nearest-even.
    // A floating multiply can turn a value just below a tie into a tie.
    fn formatFixed(self: *FnLowerer, dest: Val, bits: ValueId, spec: []const u8) anyerror!void {
        const prefix: usize = if (std.mem.startsWith(u8, spec, "0.")) 2 else if (std.mem.startsWith(u8, spec, ".")) 1 else return error.UnsupportedConstruct;
        const precision = try std.fmt.parseInt(u8, spec[prefix..], 10);
        if (precision > 9) return error.UnsupportedConstruct;
        const b = &self.b;
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        var sign = try self.literalBytes("-", typeck.TY_SLICE_U8);
        sign.len = try b.lsr(bits, try b.constU64(63));
        try self.extendVec(dest, sign);
        const exponent = try b.bitAnd(try b.lsr(bits, try b.constU64(52)), try b.constU64(2047));
        try self.emitBoundsCheck(try b.cmp(.cmp_ult, exponent, try b.constU64(1075)));
        const mantissa = try b.bitOr(try b.bitAnd(bits, try b.constU64((1 << 52) - 1)), try b.constU64(1 << 52));
        var factor: u64 = 1;
        for (0..precision) |_| factor *= 10;
        const scale = try b.constU64(factor);
        const product = pair128(typeck.TY_U128, try b.mul(mantissa, scale), try b.umulh(mantissa, scale));
        // Leave one guard bit. Products have at most 83 bits, so tiny values round to zero.
        const distance = try b.sub(try b.constU64(1074), exponent);
        const limit = try b.constU64(83);
        const shift = pair128(typeck.TY_U128, try b.select(.u64, try b.cmp(.cmp_ult, distance, limit), distance, limit), zero);
        const twice = try self.wideBinary(.shr, product, shift);
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, twice.len, one));
        const restored = try self.wideBinary(.shl, twice, shift);
        const sticky = try b.bitOr(try b.bitXor(restored.val, product.val), try b.bitXor(restored.len, product.len));
        const whole = try b.bitOr(try b.lsr(twice.val, one), try b.shl(twice.len, try b.constU64(63)));
        const up = try b.bitAnd(try b.bitAnd(twice.val, one), try b.bitOr(whole, try b.cmp(.cmp_ne, sticky, zero)));
        const rounded = try b.add(whole, up);
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, whole, rounded));
        try self.formatInteger(dest, .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try b.udiv(rounded, scale) }, "");
        if (precision == 0) return;
        try self.formatLiteral(dest, ".");
        const pad = [_]u8{ '0', '0' + precision };
        try self.formatInteger(dest, .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try b.urem(rounded, scale) }, &pad);
    }

    fn formatValue(self: *FnLowerer, dest: Val, arg: Val, spec: []const u8) anyerror!void {
        // Preserve Box<dyn Error>'s owned message when formatting a borrowed field.
        var value = arg;
        while (value.kind == .scalar and self.tctx.derefType(value.ty) != value.ty) {
            if (self.isBoxedError(value.ty))
                return self.extendVec(dest, .{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = value.val });
            value = try self.emitLoadTyped(value.val, 0, self.tctx.derefType(value.ty));
        }
        const ty = self.tctx.derefAll(value.ty);
        if (ty == typeck.TY_BOOL) {
            const yes = try self.literalBytes("true", typeck.TY_SLICE_U8);
            const no = try self.literalBytes("false", typeck.TY_SLICE_U8);
            return self.extendVec(dest, .{
                .kind = .slice,
                .ty = typeck.TY_SLICE_U8,
                .val = try self.b.select(.u64, value.val, yes.val, no.val),
                .len = try self.b.select(.u64, value.val, yes.len, no.len),
            });
        }
        if (self.tctx.types.items(.tag)[ty] == .generic_param) {
            const name = self.ws.interner.get(@fromBackingInt(@intCast(self.tctx.types.items(.a)[ty])));
            const messages: []const []const u8 = if (std.mem.eql(u8, name, "ParseIntError"))
                &.{ "cannot parse integer from empty string", "invalid digit found in string", "number too large to fit in target type", "number too small to fit in target type" }
            else if (std.mem.eql(u8, name, "ParseFloatError"))
                &.{ "cannot parse float from empty string", "invalid float literal" }
            else
                return error.UnsupportedConstruct;
            var text = try self.literalBytes(messages[0], typeck.TY_SLICE_U8);
            for (messages[1..], 1..) |msg, code| {
                const other = try self.literalBytes(msg, typeck.TY_SLICE_U8);
                const matches = try self.b.cmp(.cmp_eq, value.val, try self.b.constU64(code));
                text.val = try self.b.select(.u64, matches, other.val, text.val);
                text.len = try self.b.select(.u64, matches, other.len, text.len);
            }
            return self.extendVec(dest, text);
        }
        if (ty == typeck.TY_CHAR) return self.pushChar(dest, value.val);
        if (self.tctx.isInt(ty)) return self.formatInteger(dest, value, spec);
        if (self.tctx.isFloat(ty)) return self.formatFixed(dest, value.val, spec);
        if (std.mem.eql(u8, spec, "?")) switch (self.tctx.types.items(.tag)[ty]) {
            .array, .slice, .vec_ty => return self.debugSequence(dest, value),
            else => {},
        };
        if (ty == typeck.TY_STR or self.tctx.types.items(.tag)[ty] == .string_ty) {
            if (std.mem.eql(u8, spec, "?")) return self.debugString(dest, value);
            return self.extendVec(dest, value);
        }
        if (self.tctx.structNameSym(ty) != null) {
            const trait_name: []const u8 = if (std.mem.eql(u8, spec, "?")) "Debug" else "Display";
            const id = try self.formatMethod(ty, trait_name);
            const formatter = try self.tctx.internRef(self.gpa, try self.tctx.internString(self.gpa), true);
            const result = try self.emitPreEvaluatedCall(id, value, &.{.{ .kind = .scalar, .ty = formatter, .val = dest.val }});
            if (self.tctx.types.items(.tag)[result.ty] == .result_ty)
                try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, try self.b.load64(result.val, 0), try self.b.constU64(0)));
            return;
        }
        return error.UnsupportedConstruct;
    }

    fn lowerFormat(self: *FnLowerer, args: []const NodeIndex, mode: enum { format, write, writeln }) anyerror!Val {
        const write = mode != .format;
        const index: usize = @intFromBool(write);
        if (args.len <= index and !(mode == .writeln and args.len == 1)) return error.UnsupportedConstruct;
        const writer = if (write) try self.loadThroughRefs(try self.lowerExpr(args[0])) else null;
        // Only String and Vec<u8> can be formatted into directly. An io::Write
        // receiver owns its layout and must receive bytes through its methods.
        const stream = if (writer) |w| self.out.output_stream_ty == w.ty else false;
        const direct: ?Val = if (writer) |w| if (stream) null else switch (self.tctx.types.items(.tag)[w.ty]) {
            .string_ty => w,
            .vec_ty => switch (self.bufferElem(w.ty)) {
                typeck.TY_U8 => w,
                typeck.TY_ERROR => try self.inferVecReceiver(args[0], w, typeck.TY_U8),
                else => return error.UnsupportedConstruct,
            },
            else => null,
        } else null;
        const dest = direct orelse try self.newBuffer(try self.tctx.internString(self.gpa));
        if (args.len > index) try self.formatInto(dest, args[index..]);
        if (mode == .writeln) try self.formatLiteral(dest, "\n");
        const receiver = writer orelse return dest;
        if (direct != null) return self.formatOk();
        const bytes = try self.coerceToByteSlice(dest);
        if (stream) return self.lowerWrite(receiver, bytes);
        if (self.tctx.types.items(.tag)[receiver.ty] == .struct_ty) return self.emitWriterAll(receiver, bytes);
        return error.UnsupportedConstruct;
    }

    fn formatInto(self: *FnLowerer, dest: Val, args: []const NodeIndex) anyerror!void {
        const tok = self.ast().nodes.items(.main_tok)[args[0]];
        const tag = self.lexed().tokens.items(.tag)[tok];
        if (tag != .str_lit and tag != .raw_str_lit) return error.UnsupportedConstruct;
        const fmt = try unescapeStringLit(self.gpa, self.tokSlice(tok), tag);
        defer self.gpa.free(fmt);
        // Named arguments are bindings, not assignments. Evaluate each expression
        // once in source order even when a field is repeated or reordered.
        const values = try self.gpa.alloc(struct { name: SymId, value: Val }, args.len - 1);
        defer self.gpa.free(values);
        for (args[1..], values) |node, *entry| {
            const nodes = self.ast().nodes;
            if (nodes.items(.tag)[node] == .expr_assign) {
                if (self.lexed().tokens.items(.tag)[nodes.items(.main_tok)[node]] != .eq) return error.UnsupportedConstruct;
                entry.name = try self.localPathSym(nodes.items(.lhs)[node]);
                if (entry.name == .empty) return error.UnsupportedConstruct;
                entry.value = try self.lowerExpr(nodes.items(.rhs)[node]);
            } else {
                entry.* = .{ .name = .empty, .value = try self.lowerExpr(node) };
            }
        }
        var pos: usize = 0;
        var start: usize = 0;
        while (start < fmt.len) {
            var open = start;
            while (open < fmt.len and fmt[open] != '{' and fmt[open] != '}') open += 1;
            if (open == fmt.len) break;
            try self.formatLiteral(dest, fmt[start..open]);
            if (open + 1 < fmt.len and fmt[open + 1] == fmt[open]) {
                try self.formatLiteral(dest, fmt[open..][0..1]);
                start = open + 2;
                continue;
            }
            if (fmt[open] != '{') return error.UnsupportedConstruct;
            const close = std.mem.indexOfScalarPos(u8, fmt, open + 1, '}') orelse return error.UnsupportedConstruct;
            const field = fmt[open + 1 .. close];
            const split = std.mem.indexOfScalar(u8, field, ':') orelse field.len;
            const arg = if (split == 0) blk: {
                if (pos >= values.len or values[pos].name != .empty) return error.UnsupportedConstruct;
                pos += 1;
                break :blk values[pos - 1].value;
            } else blk: {
                const sym = try self.ws.interner.intern(self.gpa, field[0..split]);
                for (values) |entry| if (entry.name == sym) break :blk entry.value;
                break :blk try self.readLocal(self.lookupLocal(sym) orelse return error.UnsupportedConstruct);
            };
            try self.formatValue(dest, arg, if (split < field.len) field[split + 1 ..] else "");
            start = close + 1;
        }
        try self.formatLiteral(dest, fmt[start..]);
    }

    fn lowerMacroExpr(self: *FnLowerer, start: u32, end: u32, hint_ty: TypeId) anyerror!Val {
        var bang = start;
        while (bang < end and self.lexed().tokens.items(.tag)[bang] != .bang) bang += 1;
        if (bang == start or bang + 3 > end) return error.UnsupportedConstruct;
        const name = self.tokSlice(bang - 1);
        const first = bang + 2;
        const limit = end - 1;
        const eql = std.mem.eql;
        if (eql(u8, name, "panic") or eql(u8, name, "unreachable") or eql(u8, name, "todo")) {
            try self.emitTrap(101);
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
        if (eql(u8, name, "cfg")) {
            if (first == limit) return error.UnsupportedConstruct;
            const key = self.tokSlice(first);
            const enabled = if (limit == first + 1)
                eql(u8, key, "unix") or eql(u8, key, "debug_assertions") or (eql(u8, key, "test") and self.ws.include_tests)
            else if (limit == first + 3 and eql(u8, self.tokSlice(first + 1), "="))
                (eql(u8, key, "target_os") and eql(u8, self.tokSlice(first + 2), "\"macos\"")) or
                    (eql(u8, key, "target_arch") and eql(u8, self.tokSlice(first + 2), "\"aarch64\""))
            else
                false;
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(@intFromBool(enabled)) };
        }
        if (eql(u8, name, "matches")) {
            var mp = try parser.parseMatchesFromTokens(self.gpa, self.src(), &self.lexed().tokens, first, limit);
            defer mp.deinit(self.gpa);
            if (mp.ast.summary.error_count != 0) return error.UnsupportedConstruct;
            try self.out.macro_asts.ensureUnusedCapacity(self.gpa, 1);
            const tree = try self.gpa.create(parser.Ast);
            tree.* = mp.ast;
            mp.ast = .{};
            self.out.macro_asts.appendAssumeCapacity(tree);
            const saved = self.macro_ast;
            self.macro_ast = tree;
            defer self.macro_ast = saved;

            const scrut = try self.lowerExpr(mp.expr);
            const pcond = try self.emitPatCondition(mp.pat, scrut);
            if (mp.guard == parser.null_node) {
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = pcond orelse try self.b.constU64(1) };
            }
            const g_blk = try self.b.createBlock();
            const d_blk = try self.b.createBlock();
            const res_v = self.allocVarId();
            try self.b.writeVar(res_v, self.b.current_block, try self.b.constU64(0));
            if (pcond) |pc| {
                try self.b.branch(pc, g_blk, d_blk);
            } else {
                try self.b.jump(g_blk);
            }
            self.b.switchToBlock(g_blk);
            try self.b.sealBlock(g_blk);
            const saved_loc = self.locals.items.len;
            try self.bindPattern(mp.pat, scrut, scrut.ty);
            const gv = try self.toScalar(try self.lowerExprWithHint(mp.guard, typeck.TY_BOOL));
            self.locals.shrinkRetainingCapacity(saved_loc);
            try self.b.writeVar(res_v, self.b.current_block, gv);
            try self.b.jump(d_blk);
            self.b.switchToBlock(d_blk);
            try self.b.sealBlock(d_blk);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(res_v, d_blk) };
        }
        const assertion = if (std.mem.startsWith(u8, name, "debug_")) name[6..] else name;
        const plain = eql(u8, assertion, "assert");
        const ne = eql(u8, assertion, "assert_ne");
        const vector = eql(u8, name, "vec");
        const write = eql(u8, name, "write") or eql(u8, name, "writeln");
        const stderr = eql(u8, name, "eprint") or eql(u8, name, "eprintln") or eql(u8, name, "eprintln_locked");
        const print = stderr or eql(u8, name, "print") or eql(u8, name, "println");
        const bail = eql(u8, name, "bail");
        const anyhow = bail or eql(u8, name, "anyhow");
        if (!anyhow and !print and !write and !eql(u8, name, "format") and !vector and !plain and !ne and !eql(u8, assertion, "assert_eq"))
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };

        var parsed = try parser.parseExprsFromTokens(self.gpa, self.src(), &self.lexed().tokens, first, limit);
        defer parsed.deinit(self.gpa);
        const args = parsed.args.items;
        if (parsed.ast.summary.error_count != 0 or (parsed.is_repeat and (!vector or args.len != 2))) return error.UnsupportedConstruct;
        // A closure's body may be lowered later, after the macro call has returned.
        try self.out.macro_asts.ensureUnusedCapacity(self.gpa, 1);
        const tree = try self.gpa.create(parser.Ast);
        tree.* = parsed.ast;
        parsed.ast = .{};
        self.out.macro_asts.appendAssumeCapacity(tree);
        const saved = self.macro_ast;
        self.macro_ast = tree;
        defer self.macro_ast = saved;

        if (anyhow) {
            const tag = self.lexed().tokens.items(.tag)[first];
            const value = if (args.len == 1 and tag != .str_lit and tag != .raw_str_lit)
                try self.lowerExpr(args[0])
            else
                try self.lowerFormat(args, .format);
            const failure = try self.eraseError(value, try self.tctx.internAnyhowError(self.gpa, self.ws));
            if (!bail) return failure;
            try self.emitReturnVal(try self.emitResultErr(failure, self.abi.ret_ty));
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
        if (print) {
            const buf = if (args.len == 0) try self.newBuffer(try self.tctx.internString(self.gpa)) else try self.lowerFormat(args, .format);
            if (!eql(u8, name, "print") and !eql(u8, name, "eprint")) try self.formatLiteral(buf, "\n");
            const data = try self.coerceToByteSlice(buf);
            const result = try self.emitEntryAlloca(16, 8);
            _ = try self.b.call(try self.helper(.fd_write_all), .void, &.{ result, try self.b.constU64(if (stderr) 2 else 1), data.val, data.len });
            try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, try self.b.load64(result, 0), try self.b.constU64(0)));
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (write) return self.lowerFormat(args, if (eql(u8, name, "writeln")) .writeln else .write);
        if (eql(u8, name, "format")) return self.lowerFormat(args, .format);
        if (vector) {
            const elem_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                self.tctx.sliceElemType(hint_ty) orelse typeck.TY_ERROR;
            if (args.len == 0) return self.newVec(elem_hint);
            const value = try self.lowerExprWithHint(args[0], elem_hint);
            const elem = if (elem_hint == typeck.TY_ERROR) value.ty else elem_hint;
            const vec = try self.newVec(elem);
            if (parsed.is_repeat) {
                const count = try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_USIZE));
                _ = try self.reserveVec(vec, elem, count);
                if (value.kind == .scalar) {
                    const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
                    const base_ptr = try self.b.load64(vec.val, 0);
                    const iv = self.allocVarId();
                    try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
                    const header = try self.b.createBlock();
                    const body = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    try self.b.jump(header);
                    self.b.switchToBlock(header);
                    const cur = try self.b.readVar(iv, header);
                    try self.b.branch(try self.b.cmp(.cmp_ult, cur, count), body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    try self.emitStoreTyped(try self.b.gep(base_ptr, cur, stride), 0, elem, value);
                    try self.b.writeVar(iv, self.b.current_block, try self.b.add(cur, try self.b.constU64(1)));
                    try self.b.jump(header);
                    try self.b.sealBlock(header);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    try self.b.store64(vec.val, count, 8);
                } else {
                    const header = try self.b.createBlock();
                    const body = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    try self.b.jump(header);
                    self.b.switchToBlock(header);
                    try self.b.branch(try self.b.cmp(.cmp_ult, try self.b.load64(vec.val, 8), count), body, done);
                    self.b.switchToBlock(body);
                    try self.b.sealBlock(body);
                    try self.pushVec(vec, try self.emitDeepClone(value, elem));
                    try self.b.jump(header);
                    try self.b.sealBlock(header);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                }
            } else {
                try self.pushVec(vec, value);
                for (args[1..]) |arg| try self.pushVec(vec, try self.lowerExprWithHint(arg, elem));
            }
            return vec;
        }
        if (args.len == 0 or (!plain and args.len < 2)) return error.UnsupportedConstruct;
        const left = try self.lowerExpr(args[0]);
        const right = if (plain) left else try self.lowerExprWithHint(args[1], left.ty);
        const cond = if (plain) try self.toScalar(left) else try self.emitGenericEq(left, right);
        try self.emitBoundsCheck(try self.b.cmp(if (ne) .cmp_eq else .cmp_ne, cond, try self.b.constU64(0)));
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    const PathSegs = struct {
        toks: [8]u32 = undefined,
        len: usize = 0,
    };

    fn collectPathSegments(self: *const FnLowerer, start_tok: u32, end_tok: u32) PathSegs {
        const tok_tags = self.lexed().tokens.items(.tag);
        var out: PathSegs = .{};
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
};

// ============================================================================
// AST Pre-Scan for Captured and Borrowed Locals
// ============================================================================

fn collectSlotLocalsInBody(
    gpa: Allocator,
    ws: *workspace.Workspace,
    file_id: FileId,
    ast: *const parser.Ast,
    body_node: NodeIndex,
    out: *std.AutoHashMapUnmanaged(SymId, void),
) Allocator.Error!void {
    if (body_node == parser.null_node) return;
    const lexed = &ws.files.items(.lexed)[file_id];
    const tags = ast.nodes.items(.tag);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);

    var stack: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer stack.deinit(gpa);
    try stack.append(gpa, body_node);

    while (stack.items.len > 0) {
        const n = stack.pop().?;
        if (n == parser.null_node or n >= tags.len) continue;
        const tag = tags[n];
        if (tag == .expr_unary and lexed.tokens.items(.tag)[ast.nodes.items(.main_tok)[n]] == .amp) {
            var operand = lhss[n];
            while (operand < tags.len and tags[operand] == .expr_paren) operand = lhss[operand];
            if (operand < tags.len and tags[operand] == .expr_path and rhss[operand] == lhss[operand] + 1) {
                const name = resolve.tokText(ws.files.items(.src)[file_id], lexed, lhss[operand]);
                try out.put(gpa, try ws.interner.intern(gpa, name), {});
            }
        }
        if (tag == .expr_closure) {
            const cinfo = ast.closureInfo(n);
            try collectIdentRefsInSubtree(gpa, ws, file_id, ast, cinfo.body, out);
            continue;
        }
        try pushNodeChildren(gpa, ast, n, lhss[n], rhss[n], &stack);
    }
}

fn collectIdentRefsInSubtree(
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
        if (tag == .expr_macro_call) {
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

fn pushNodeChildren(
    gpa: Allocator,
    ast: *const parser.Ast,
    n: NodeIndex,
    lhs: u32,
    rhs: u32,
    stack: *std.ArrayListUnmanaged(NodeIndex),
) Allocator.Error!void {
    switch (ast.nodes.items(.tag)[n]) {
        .expr_block, .expr_array, .expr_tuple, .expr_if, .expr_match, .expr_for, .expr_struct_lit => {
            if (lhs <= rhs and rhs <= ast.extra_data.items.len) {
                for (ast.extra_data.items[lhs..rhs]) |child| try stack.append(gpa, child);
            }
        },
        .expr_call, .expr_method_call => {
            try stack.append(gpa, lhs);
            const args = ast.callArgs(n);
            for (args) |a| try stack.append(gpa, a);
        },
        .stmt_let => {
            const info = ast.letInfo(n);
            if (info.else_block != parser.null_node) try stack.append(gpa, info.else_block);
            try stack.append(gpa, info.init_expr);
        },
        .expr_closure => {
            try stack.append(gpa, rhs);
        },
        .expr_match_arm => {
            try stack.append(gpa, lhs);
            try stack.append(gpa, rhs);
            if (ast.match_arm_guards.get(n)) |g| try stack.append(gpa, g);
        },
        .expr_binary, .expr_assign, .expr_index, .expr_array_repeat, .expr_while, .expr_let_cond, .expr_range => {
            try stack.append(gpa, lhs);
            try stack.append(gpa, rhs);
        },
        .expr_unary, .expr_cast, .expr_field, .expr_paren, .expr_try, .expr_return, .expr_break, .expr_loop, .expr_unsafe_block, .expr_const_block, .expr_try_block, .stmt_expr, .stmt_expr_semi => {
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

fn buildParamIrTypes(tctx: *const typeck.TypeContext, spec: *const MonoFnSpec, abi: FnAbi) [max_ssa_params]IrType {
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

fn lowerFunction(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    spec: MonoFnSpec,
    abi: FnAbi,
    opts: LowerOptions,
) !ssa.Function {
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
        .b = try ssa.SsaBuilder.init(gpa, ws.interner.get(name_sym), param_ir_types[0..abi.physicalCount()], abi.ssa_ret_type),
        .alloca_blk = 0,
        .body_entry = 1,
    };
    defer lowerer.deinit();
    errdefer lowerer.reportLocation(node);

    if (res.declaring_block.get(spec.item_id)) |block| try lowerer.bindBlockItems(block);
    const finfo = lowerer.ast().fnInfo(node);
    try collectSlotLocalsInBody(gpa, ws, fi, lowerer.ast(), finfo.body, &lowerer.slot_locals);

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
        if (p.ty == typeck.TY_VOID) continue;
        if (p.pat_node != parser.null_node and lowerer.ast().nodes.items(.tag)[p.pat_node] != .pat_ident) {
            const pair = isPairType(tctx, p.ty);
            const param_val = Val{
                .kind = if (pair) pairKind(tctx, p.ty) else if (tctx.isAggregate(p.ty)) .agg_ptr else .scalar,
                .ty = p.ty,
                .val = incoming[ssa_p],
                .len = if (pair) incoming[ssa_p + 1] else NONE,
            };
            ssa_p += if (pair) @as(u8, 2) else 1;
            try lowerer.bindPattern(p.pat_node, param_val, p.ty);
            continue;
        }
        const flags = if (p.pat_node != parser.null_node) lowerer.ast().nodes.items(.rhs)[p.pat_node] else parser.null_node;
        const needs_slot = lowerer.slot_locals.contains(p.name) or tctx.types.items(.tag)[p.ty] == .box_ty or
            (flags != parser.null_node and flags & 1 != 0);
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
                try lowerer.b.writeVar(pv, alloca_blk, p_val);
                try lowerer.b.writeVar(lv, alloca_blk, l_val);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = pairLocal(tctx, p.ty, false), .ty = p.ty, .slot_a = pv, .slot_b = lv });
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
                try lowerer.b.writeVar(vid, alloca_blk, p_val);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = .scalar_var, .ty = p.ty, .slot_a = vid });
            }
        }
    }

    const body_val = try lowerer.lowerBlockWithHint(finfo.body, abi.ret_ty);
    if (!lowerer.isTerminated()) {
        try lowerer.emitReturnVal(body_val);
    }

    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.jump(body_entry);
    try lowerer.b.sealBlock(body_entry);

    return lowerer.b.finish();
}

fn lowerClosureFunction(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    spec: MonoFnSpec,
    abi: FnAbi,
    opts: LowerOptions,
) !ssa.Function {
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
        .b = try ssa.SsaBuilder.init(gpa, "__blaze_closure", param_ir_types[0..abi.physicalCount()], abi.ssa_ret_type),
        .alloca_blk = 0,
        .body_entry = 1,
    };
    defer lowerer.deinit();

    lowerer.macro_ast = crec.macro_ast;
    errdefer lowerer.reportLocation(crec.node);
    lowerer.use_aliases = try crec.use_aliases.clone(gpa);
    lowerer.local_glob_enums = try crec.local_glob_enums.clone(gpa);
    const cinfo = lowerer.ast().closureInfo(crec.node);
    try collectSlotLocalsInBody(gpa, ws, fi, lowerer.ast(), cinfo.body, &lowerer.slot_locals);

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

    // Param 0 points at the environment, possibly inside a Box.
    const env_ptr = incoming[ssa_p];
    ssa_p += 1;

    var explicit_p_a: [max_params]ValueId = @splat(NONE);
    var explicit_p_b: [max_params]ValueId = @splat(NONE);
    for (spec.params[1..spec.param_len], 0..) |p, pi| {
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

    // Materialize captured outer variables from `env_ptr` into `lowerer.locals`.
    for (crec.captures.items) |cf| {
        // FnMut calls must update the same capture storage on every invocation.
        const slot_ptr = if (cf.by_slot_ptr)
            try lowerer.b.load64(env_ptr, cf.field_offset)
        else
            try lowerer.b.gep(env_ptr, try lowerer.b.constU64(cf.field_offset), 1);
        const lkind: LocalKind = if (cf.is_pair) pairLocal(tctx, cf.ty, true) else if (tctx.isAggregate(cf.ty)) .agg_slot else .scalar_slot;
        try lowerer.locals.append(gpa, .{ .name = cf.name, .kind = lkind, .ty = cf.ty, .slot_a = slot_ptr });
    }

    // Bind explicit closure parameters (starting at `spec.params[1..]`).
    for (spec.params[1..spec.param_len], 0..) |p, pi| {
        if (p.ty == typeck.TY_VOID) continue;
        if (isPairType(tctx, p.ty)) {
            const pv = explicit_p_a[pi];
            const lv = explicit_p_b[pi];
            const pvar = lowerer.allocVarId();
            const lvar = lowerer.allocVarId();
            try lowerer.b.writeVar(pvar, alloca_blk, pv);
            try lowerer.b.writeVar(lvar, alloca_blk, lv);
            try lowerer.locals.append(gpa, .{ .name = p.name, .kind = pairLocal(tctx, p.ty, false), .ty = p.ty, .slot_a = pvar, .slot_b = lvar });
        } else if (tctx.isAggregate(p.ty)) {
            if (p.pat_node != parser.null_node and lowerer.ast().nodes.items(.tag)[p.pat_node] == .pat_tuple) {
                try lowerer.bindPattern(p.pat_node, .{ .kind = .agg_ptr, .ty = p.ty, .val = explicit_p_a[pi] }, p.ty);
            } else {
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = .agg_slot, .ty = p.ty, .slot_a = explicit_p_a[pi] });
            }
        } else {
            const p_val = explicit_p_a[pi];
            if (p.pat_node != parser.null_node and lowerer.ast().nodes.items(.tag)[p.pat_node] == .pat_ref) {
                try lowerer.bindPattern(p.pat_node, .{ .kind = .scalar, .ty = p.ty, .val = p_val }, p.ty);
            } else {
                const vid = lowerer.allocVarId();
                try lowerer.b.writeVar(vid, alloca_blk, p_val);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = .scalar_var, .ty = p.ty, .slot_a = vid });
            }
        }
    }

    lowerer.b.switchToBlock(body_entry);
    const body_val = try lowerer.lowerExprWithHint(cinfo.body, abi.ret_ty);
    if (!lowerer.isTerminated()) {
        try lowerer.emitReturnVal(body_val);
    }

    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.jump(body_entry);
    try lowerer.b.sealBlock(body_entry);

    return lowerer.b.finish();
}

// ============================================================================
// Literal & Primitive Helpers
// ============================================================================

fn inferIntLitType(raw: []const u8, hint_ty: TypeId) TypeId {
    if (std.mem.endsWith(u8, raw, "u128")) return typeck.TY_U128;
    if (std.mem.endsWith(u8, raw, "i128")) return typeck.TY_I128;

    if (std.mem.endsWith(u8, raw, "usize")) return typeck.TY_USIZE;
    if (std.mem.endsWith(u8, raw, "isize")) return typeck.TY_ISIZE;
    if (std.mem.endsWith(u8, raw, "u64")) return typeck.TY_U64;
    if (std.mem.endsWith(u8, raw, "i64")) return typeck.TY_I64;
    if (std.mem.endsWith(u8, raw, "u32")) return typeck.TY_U32;
    if (std.mem.endsWith(u8, raw, "i32")) return typeck.TY_I32;
    if (std.mem.endsWith(u8, raw, "u16")) return typeck.TY_U16;
    if (std.mem.endsWith(u8, raw, "i16")) return typeck.TY_I16;
    if (std.mem.endsWith(u8, raw, "u8")) return typeck.TY_U8;
    if (std.mem.endsWith(u8, raw, "i8")) return typeck.TY_I8;
    if (hint_ty == typeck.TY_U128 or hint_ty == typeck.TY_I128) return hint_ty;
    if (hint_ty >= typeck.TY_U8 and hint_ty <= typeck.TY_ISIZE) return hint_ty;
    return typeck.TY_U64;
}

fn primitiveFromName(name: []const u8) ?TypeId {
    if (std.mem.eql(u8, name, "f32")) return typeck.TY_F32;
    if (std.mem.eql(u8, name, "f64")) return typeck.TY_F64;
    if (std.mem.eql(u8, name, "u128")) return typeck.TY_U128;
    if (std.mem.eql(u8, name, "i128")) return typeck.TY_I128;

    if (std.mem.eql(u8, name, "u8")) return typeck.TY_U8;
    if (std.mem.eql(u8, name, "u16")) return typeck.TY_U16;
    if (std.mem.eql(u8, name, "u32")) return typeck.TY_U32;
    if (std.mem.eql(u8, name, "u64")) return typeck.TY_U64;
    if (std.mem.eql(u8, name, "usize")) return typeck.TY_USIZE;
    if (std.mem.eql(u8, name, "i8")) return typeck.TY_I8;
    if (std.mem.eql(u8, name, "i16")) return typeck.TY_I16;
    if (std.mem.eql(u8, name, "i32")) return typeck.TY_I32;
    if (std.mem.eql(u8, name, "i64")) return typeck.TY_I64;
    if (std.mem.eql(u8, name, "isize")) return typeck.TY_ISIZE;
    return null;
}

fn parseByteOrCharLit(raw: []const u8) u64 {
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

fn unescapeStringLit(gpa: Allocator, raw: []const u8, ttag: lexer.TokenTag) ![]u8 {
    if (ttag == .raw_str_lit or ttag == .raw_byte_str_lit) {
        const first_q = std.mem.indexOfScalar(u8, raw, '"') orelse return gpa.dupe(u8, "");
        const last_q = std.mem.lastIndexOfScalar(u8, raw, '"') orelse return gpa.dupe(u8, "");
        if (last_q <= first_q) return gpa.dupe(u8, "");
        return gpa.dupe(u8, raw[first_q + 1 .. last_q]);
    }
    const first_q = std.mem.indexOfScalar(u8, raw, '"') orelse return gpa.dupe(u8, "");
    const last_q = std.mem.lastIndexOfScalar(u8, raw, '"') orelse return gpa.dupe(u8, "");
    if (last_q <= first_q) return gpa.dupe(u8, "");
    const inner = raw[first_q + 1 .. last_q];
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    errdefer buf.deinit(gpa);
    try buf.ensureTotalCapacity(gpa, inner.len);
    var i: usize = 0;
    while (i < inner.len) : (i += 1) {
        if (inner[i] == '\\' and i + 1 < inner.len) {
            i += 1;
            switch (inner[i]) {
                '\n', '\r' => {
                    if (inner[i] == '\r') {
                        if (i + 1 >= inner.len or inner[i + 1] != '\n') return error.InvalidLiteral;
                        i += 1;
                    }
                    while (i + 1 < inner.len and (inner[i + 1] == ' ' or inner[i + 1] == '\t')) i += 1;
                },
                'n' => try buf.append(gpa, '\n'),
                'r' => try buf.append(gpa, '\r'),
                't' => try buf.append(gpa, '\t'),
                '0' => try buf.append(gpa, 0),
                '\\' => try buf.append(gpa, '\\'),
                '"' => try buf.append(gpa, '"'),
                '\'' => try buf.append(gpa, '\''),
                'x' => {
                    if (i + 2 < inner.len) {
                        const v = std.fmt.parseInt(u8, inner[i + 1 .. i + 3], 16) catch 0;
                        try buf.append(gpa, v);
                        i += 2;
                    }
                },
                else => try buf.append(gpa, inner[i]),
            }
        } else {
            try buf.append(gpa, inner[i]);
        }
    }
    return buf.toOwnedSlice(gpa);
}

test "filtered tests run through the panic boundary and preserve pair values" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "pairs",
        \\fn twice(x: u128) -> u128 { x + x }
        \\fn parts(text: &str) -> Vec<&str> {
        \\    let mut results = vec![];
        \\    results.push(&text[1..3]);
        \\    results
        \\}
        \\struct Steps { pos: usize }
        \\impl Iterator for Steps {
        \\    type Item = usize;
        \\    fn next(&mut self) -> Option<usize> {
        \\        if self.pos == 3 { return None; }
        \\        self.pos += 1;
        \\        Some(self.pos)
        \\    }
        \\}
        \\trait Score { fn score(&self) -> usize; }
        \\struct Point { x: usize }
        \\impl Score for Point { fn score(&self) -> usize { self.x } }
        \\fn score_of(p: &dyn Score) -> usize { p.score() }
        \\#[test] fn check_dispatch() {
        \\    let p = Point { x: 42 };
        \\    assert_eq!(score_of(&p), 42);
        \\}
        \\#[test] fn check_bytes() {
        \\    let mut s = String::from("ab");
        \\    s.push_str("ca");
        \\    assert_eq!(s.as_str(), "abca");
        \\    assert_eq!(s.as_bytes().rfind_byte(b'a').unwrap(), 3);
        \\    assert_eq!(memchr::memchr_iter(b'a', s.as_bytes()).count(), 2);
        \\    assert!(std::fs::read("").is_err());
        \\    assert!(std::fs::read_to_string("build.zig").is_ok());
        \\    assert!(std::fs::write("", b"abc").is_err());
        \\    assert!(std::io::stderr().write_all(b"").is_ok());
        \\    assert_eq!(std::env::args().count(), 1);
        \\    assert_eq!(std::env::args().next().unwrap().as_str(), "<memory>");
        \\}
        \\#[test] #[should_panic] fn check_failure() { assert_ne!(1, 1); }
        \\#[test] fn check_wide() {
        \\    assert!(u128::MAX.checked_add(1).is_none());
        \\    assert_eq!(i128::MIN.saturating_sub(1), i128::MIN);
        \\    assert_eq!(-17i128 / 5i128, -3i128);
        \\    assert_eq!(3u128.pow(4), 81u128);
        \\    let n = 1u128 << 80;
        \\    assert_eq!(twice(n) / 2u128, n);
        \\    assert_eq!(n % 3u128, 1u128);
        \\}
        \\fn owned_row(iter: impl Iterator<Item = String>) -> Vec<String> {
        \\    iter.collect()
        \\}
        \\#[test] fn check_vectors() {
        \\    let words = vec![String::from("a"), String::from("b")];
        \\    let mut rows = vec![vec![]];
        \\    for _ in 0..2 {
        \\        let mut next = Vec::new();
        \\        for row in rows {
        \\            for word in &words {
        \\                let mut copy = row.clone();
        \\                copy.push(word);
        \\                next.push(copy);
        \\            }
        \\        }
        \\        rows = next;
        \\    }
        \\    assert_eq!(rows.len(), 4);
        \\    for row in &rows {
        \\        let owned = owned_row(row.into_iter().map(Into::into));
        \\        assert_eq!(owned.len(), 2);
        \\    }
        \\    assert_eq!(rows[1][0].as_str(), "a");
        \\    assert_eq!(rows[1][1].as_str(), "b");
        \\    assert_eq!(parts("abc"), vec!["bc"]);
        \\    let steps = Steps { pos: 0 };
        \\    assert_eq!(steps.count(), 3);
        \\    let ranges = vec![1usize..4usize, 5usize..8usize];
        \\    assert_eq!(ranges[1].start, 5);
        \\    assert_eq!(ranges, vec![1usize..4usize, 5usize..8usize]);
        \\    let text = "abc";
        \\    assert_eq!(text.as_bytes().get(1..).unwrap(), b"bc");
        \\    let (x, y) = (4usize, 7usize);
        \\    assert_eq!(x + y, 11);
        \\    let mut v: Vec<usize> = vec![3, 4];
        \\    v.push(5);
        \\    assert_eq!(v[2], 5);
        \\    assert_eq!(v.iter().copied().sum::<usize>(), 12);
        \\    let w: Vec<usize> = v.iter().rev().copied().map(|n| n + 1).collect();
        \\    assert_eq!(w, vec![6usize, 5usize, 4usize]);
        \\}
        \\#[test] #[ignore] fn check_ignored() { panic!(); }
        \\#[test] fn unrelated() { panic!(); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 5);
    try runLoweredTests(&ws, "wide$", 1);
}

test "ripgrep searcher lines with upstream Match" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    const root = "/Volumes/Projects/tmp/big-repos/ripgrep/crates/";
    var dir = std.Io.Dir.openDirAbsolute(io, root, .{}) catch |err| switch (err) {
        error.FileNotFound => return error.SkipZigTest,
        else => return err,
    };
    defer dir.close(io);
    const lines = try dir.readFileAlloc(io, "searcher/src/lines.rs", gpa, .limited(1024 * 1024));
    defer gpa.free(lines);
    const matcher = try dir.readFileAlloc(io, "matcher/src/lib.rs", gpa, .limited(1024 * 1024));
    defer gpa.free(matcher);
    const source = try std.mem.concat(gpa, u8, &.{ matcher, "\nmod lines {\n", lines, "\n}\n" });
    defer gpa.free(source);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, io, "searcher", source, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "lines::tests::", 13);
}

fn runLoweredTests(ws: *workspace.Workspace, filter: []const u8, expected: usize) !void {
    const jit = @import("../codegen/jit.zig");
    const arm = @import("../codegen/aarch64.zig");
    const opt = @import("../ir/opt.zig");
    const gpa = std.testing.allocator;
    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, ws, &res);
    defer tc.deinit(gpa);
    var empty = try lowerWorkspace(gpa, ws, &res, &tc, .{ .test_mode = true, .test_filter = "absent" });
    defer empty.deinit(gpa);
    try std.testing.expectEqual(0, empty.module.functions.items.len);
    var out = try lowerWorkspace(gpa, ws, &res, &tc, .{
        .test_mode = true,
        .test_filter = filter,
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer out.deinit(gpa);
    try std.testing.expectEqual(expected, out.test_fns.items.len);
    _ = try opt.optimizeModule(gpa, &out.module);
    try opt.validateModule(gpa, &out.module);
    var compiled = try arm.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    for (out.test_fns.items) |entry| {
        const result = try arena.callTest(entry.fn_id);
        errdefer std.debug.print("failed {s}\n", .{entry.name});
        if (entry.should_panic) {
            try std.testing.expectEqual(jit.TestOutcome{ .panicked = 101 }, result);
        } else {
            try std.testing.expect(result == .passed);
        }
    }
}

// Generic arguments live in token spans. Recover tuple boundaries before
// resolving their fields, since the path resolver only handles unit tuples.
fn resolveLowerType(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tc: *typeck.TypeContext, fi: FileId, node: NodeIndex, subst: *const typeck.TypeSubst) Allocator.Error!TypeId {
    const ty = try typeck.resolveTypeNodeWithSubst(gpa, ws, res, tc, fi, node, subst);
    if (node == parser.null_node) return ty;
    const nodes = &ws.files.items(.ast)[fi].nodes;
    if (nodes.items(.tag)[node] != .ty_path) return ty;
    const tag = tc.types.items(.tag)[ty];
    if (tag != .option_ty and tag != .vec_ty) return ty;
    const tokens = ws.files.items(.lexed)[fi].tokens.items(.tag);
    const saved = nodes.get(node);
    var i = saved.lhs;
    while (i < saved.rhs and tokens[i] != .lt) i += 1;
    if (i + 4 >= saved.rhs or tokens[i + 1] != .l_paren or tokens[saved.rhs - 2] != .r_paren) return ty;
    defer nodes.set(node, saved);
    var fields: std.ArrayListUnmanaged(TypeId) = .empty;
    defer fields.deinit(gpa);
    i += 2;
    var start = i;
    var depth: u32 = 0;
    while (i <= saved.rhs - 2) : (i += 1) {
        if (depth == 0 and (tokens[i] == .comma or tokens[i] == .r_paren)) {
            if (i > start) {
                nodes.items(.lhs)[node] = start;
                nodes.items(.rhs)[node] = i;
                try fields.append(gpa, try typeck.resolveTypeNodeWithSubst(gpa, ws, res, tc, fi, node, subst));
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

test "string boundaries and non-overlapping replacements" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "strings",
        \\#[test] fn check_trim() {
        \\    assert_eq!("　 <<abc>>  ".trim().trim_start_matches('<').trim_end_matches('>'), "abc");
        \\    assert_eq!("   ".trim(), "");
        \\    assert_eq!("　abc ".to_owned().trim_start(), "abc ");
        \\    assert_eq!(" abc　".to_owned().trim_end(), " abc");
        \\    assert_eq!("ααxα".trim_matches('α'), "x");
        \\    assert_eq!("ababxab".to_owned().trim_matches("ab"), "x");
        \\    assert_eq!("abc".trim_start_matches(""), "abc");
        \\}
        \\#[test] fn check_replace() {
        \\    assert_eq!("aaabcaa".replace("aa", "X").as_str(), "XabcX");
        \\    assert_eq!("ab".replace("", "-").as_str(), "-a-b-");
        \\}
        \\#[test] fn check_words() {
        \\    assert_eq!(" a　bc  d ".split_whitespace().count(), 3);
        \\    assert_eq!("a=>b=>".split("=>").count(), 3);
        \\    let parts: Vec<String> = " <a> => <b> ".replace("b","c").split("=>").map(|part| part.trim().trim_start_matches('<').trim_end_matches('>').to_owned()).collect();
        \\    assert_eq!(parts.len(), 2);
        \\    assert_eq!(parts[1].as_str(), "c");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "owned vector cursor persists across calls" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "cursor",
        \\type Cursor = std::vec::IntoIter<usize>;
        \\fn make(v: Vec<usize>) -> Cursor { v.into_iter() }
        \\fn boxed<'a>(v: Vec<usize>) -> Box<dyn Iterator<Item = usize> + 'a> {
        \\    Box::new(v.into_iter().map(|n| n + 1))
        \\}
        \\fn drain(it: impl Iterator<Item = usize>) -> Cursor {
        \\    it.collect::<Vec<_>>().into_iter()
        \\}
        \\fn forward<I: IntoIterator<Item = usize>>(it: I) -> Cursor {
        \\    drain(it.into_iter().map(Into::into))
        \\}
        \\#[test] fn check_cursor() -> Result<(), usize> {
        \\    let mut sum = 0usize;
        \\    for n in boxed(vec![1usize, 2usize]) { sum += n; }
        \\    assert_eq!(sum, 5usize);
        \\    let mut forwarded = forward((1usize..4usize).map(|n| n + 1));
        \\    assert_eq!(forwarded.next(), Some(2usize));
        \\    assert_eq!(forwarded.count(), 2usize);
        \\    let mut it = make(vec![2usize, 4usize, 6usize, 8usize]);
        \\    assert_eq!(it.next(), Some(2usize));
        \\    assert_eq!(it.as_slice().len(), 3usize);
        \\    assert_eq!(it.clone().count(), 3usize);
        \\    assert_eq!(it.size_hint().0, 3usize);
        \\    let rest: Vec<usize> = it.clone().collect();
        \\    assert_eq!(rest.iter().position(|&n| n == 6usize), Some(1usize));
        \\    let mut total = 0usize;
        \\    for n in it.clone() { total += n; }
        \\    assert_eq!(total, 18usize);
        \\    assert_eq!(it.nth(1), Some(6usize));
        \\    assert_eq!(it.next(), Some(8usize));
        \\    assert!(it.next().is_none());
        \\    Ok(())
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "anyhow chain preserves the underlying io error across return" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "causes",
        \\fn fail() -> anyhow::Result<u8> {
        \\    Err(anyhow::Error::new(std::io::Error::from_raw_os_error(32)))
        \\}
        \\fn broken() -> bool {
        \\    match fail() {
        \\        Ok(_) => false,
        \\        Err(err) => {
        \\            for cause in err.chain() {
        \\                if let Some(ioerr) = cause.downcast_ref::<std::io::Error>() {
        \\                    if ioerr.kind() == std::io::ErrorKind::BrokenPipe { return true; }
        \\                }
        \\            }
        \\            eprintln!("{:#}", err);
        \\            false
        \\        }
        \\    }
        \\}
        \\#[test] fn check_cause() {
        \\    assert!(broken());
        \\    let message = anyhow::anyhow!("plain");
        \\    assert!(message.downcast_ref::<std::io::Error>().is_none());
        \\    let zero = anyhow::Error::new(std::io::Error::from_raw_os_error(0));
        \\    assert!(zero.downcast_ref::<std::io::Error>().is_some());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "generic parser callbacks accept qualified FromStr and closures" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "callbacks",
        \\use std::str::FromStr;
        \\fn apply<F, T, E>(text: &str, f: F) -> Result<T, E>
        \\where F: FnOnce(&str) -> Result<T, E> { f(text) }
        \\#[test] fn check_callbacks() {
        \\    assert_eq!(apply("-1.25e1", <f32 as FromStr>::from_str).unwrap(), -12.5f32);
        \\    assert_eq!(apply("+.25", <f64 as FromStr>::from_str).unwrap(), 0.25f64);
        \\    let err = apply("1e-", <f64 as FromStr>::from_str).unwrap_err();
        \\    assert_eq!(err.to_string(), "invalid float literal");
        \\    let bad = apply("-10", |s| match s { "11" => Ok(0_i32), _ => Err("bad") });
        \\    assert_eq!(bad.unwrap_err(), "bad");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "boxed error messages and explicit Display delegation" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "messages",
        \\enum Report {
        \\    Context(u64, Box<dyn std::error::Error + Send + Sync + 'static>),
        \\    Message(Box<dyn std::error::Error + Send + Sync + 'static>),
        \\}
        \\impl From<String> for Report {
        \\    fn from(s: String) -> Self { Report::Context(1, s.into()) }
        \\}
        \\impl<'a> From<&'a str> for Report {
        \\    fn from(s: &'a str) -> Self { Report::Message(s.into()) }
        \\}
        \\impl std::fmt::Display for Report {
        \\    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        \\        match self {
        \\            Report::Context(_, msg) | Report::Message(msg) => write!(f, "{}", msg),
        \\        }
        \\    }
        \\}
        \\impl std::fmt::Debug for Report {
        \\    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        \\        std::fmt::Display::fmt(self, f)
        \\    }
        \\}
        \\fn report(s: &str) -> Report { Report::Message(s.into()) }
        \\#[test] fn check_message() {
        \\    assert_eq!(Report::from("owned".to_owned()).to_string(), "owned");
        \\    assert_eq!(Report::from("borrowed").to_string(), "borrowed");
        \\    assert_eq!(format!("{:?}", report("failed")), "failed");
        \\    let e: Box<dyn std::error::Error> = "-10".parse::<u32>().unwrap_err().into();
        \\    assert_eq!(format!("{}", &e), "invalid digit found in string");
        \\    let bad: Box<dyn std::error::Error> = "bad".into();
        \\    assert_eq!(format!("{}", bad), "bad");
        \\    assert_eq!(format!("{:?}", "x"), "\"x\"");
        \\    assert_eq!(format!("{} {}", 'o', 111u32), "o 111");
        \\    assert_eq!(format!("{:?}", vec!["a", "b"]), "[\"a\", \"b\"]");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "default io writes advance the slice and propagate writer errors" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "writer",
        \\use std::io::Write;
        \\struct Sink { pos: usize, limit: usize, interrupt: bool }
        \\impl Write for Sink {
        \\    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        \\        assert!(!buf.is_empty());
        \\        if self.interrupt {
        \\            self.interrupt = false;
        \\            return Err(std::io::Error::from_raw_os_error(4));
        \\        }
        \\        if self.pos == self.limit { return Ok(0); }
        \\        if self.pos > self.limit { return Err(std::io::Error::from_raw_os_error(32)); }
        \\        assert_eq!(buf[0], b"abc1.250000!\n"[self.pos]);
        \\        self.pos += 1;
        \\        Ok(1)
        \\    }
        \\    fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
        \\}
        \\#[test] fn check_writer() {
        \\    let mut sink = Sink { pos: 0, limit: 13, interrupt: true };
        \\    sink.write_all(b"abc").unwrap();
        \\    assert!(!sink.interrupt);
        \\    let w = &mut sink;
        \\    write!(w, "{secs:0.6}", secs = 1.25f64).unwrap();
        \\    writeln!(w, "!").unwrap();
        \\    assert_eq!(w.pos, 13);
        \\    w.write_all(b"").unwrap();
        \\    assert_eq!(w.write_all(b"x").unwrap_err().kind(), std::io::ErrorKind::WriteZero);
        \\    w.limit = 0;
        \\    let err = write!(w, "x").unwrap_err();
        \\    assert_eq!(err.kind(), std::io::ErrorKind::BrokenPipe);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "time conversions, equal instants and named fixed precision fields" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "time",
        \\use std::time::{Duration, Instant};
        \\#[test] fn check_time() {
        \\    let start = Instant::now();
        \\    assert_eq!(start.duration_since(start), Duration::ZERO);
        \\    assert_eq!(start.checked_duration_since(start).unwrap().as_nanos(), 0u128);
        \\    assert_eq!(start.saturating_duration_since(start).as_secs(), 0);
        \\    let d = Duration::new(2, 1_004_005_600);
        \\    assert_eq!(d.as_secs(), 3);
        \\    assert_eq!(d.as_millis(), 3004u128);
        \\    assert_eq!(d.as_micros(), 3004005u128);
        \\    assert_eq!(d.subsec_nanos(), 4005600);
        \\    assert_eq!(Duration::from_secs(1).as_nanos(), 1000000000u128);
        \\    assert_eq!(Duration::from_millis(500).as_secs_f32(), 0.5f32);
        \\    assert_eq!(Duration::from_micros(1200).subsec_millis(), 1);
        \\    assert_eq!(Duration::from_nanos(1200).subsec_micros(), 1);
        \\    assert_eq!(format!("{secs:0.6}s {n}", n = d.as_secs(), secs = d.as_secs_f64()), "3.004006s 3");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "scoped mutex mapping, atomic updates and boxed mutable captures" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sync",
        \\use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        \\#[test] fn check_lock() {
        \\    let m = Some(3usize).map(std::sync::Mutex::new).unwrap();
        \\    {
        \\        let mut guard = m.lock().unwrap();
        \\        *guard += 4usize;
        \\    }
        \\    let guard = m.lock().unwrap();
        \\    assert_eq!(*guard, 7usize);
        \\}
        \\#[test] fn check_atomic() {
        \\    let flag = AtomicBool::new(false);
        \\    flag.store(true, Ordering::Release);
        \\    assert!(flag.load(Ordering::Acquire));
        \\    assert!(flag.swap(false, Ordering::SeqCst));
        \\    assert!(!flag.load(Ordering::Relaxed));
        \\    let count = AtomicUsize::new(4);
        \\    assert_eq!(count.fetch_add(3, Ordering::AcqRel), 4usize);
        \\    assert_eq!(count.load(Ordering::SeqCst), 7usize);
        \\}
        \\#[test] fn check_box() {
        \\    let mut n = 1usize;
        \\    let mut f = Box::new(move |x: usize| -> usize { n += x; n });
        \\    assert_eq!(f(2usize), 3usize);
        \\    assert_eq!(f(4usize), 7usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "deferred join drains messages from cloned senders in order" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "channel",
        \\#[test] fn check_channel() {
        \\    let (tx, rx) = std::sync::mpsc::channel::<usize>();
        \\    let reader = std::thread::spawn(move || -> usize {
        \\        let mut digits = 0usize;
        \\        for digit in rx.iter() { digits = digits * 10usize + digit; }
        \\        digits
        \\    });
        \\    let other = tx.clone();
        \\    tx.send(4usize).unwrap();
        \\    drop(tx);
        \\    other.send(2usize).unwrap();
        \\    drop(other);
        \\    assert_eq!(reader.join().unwrap(), 42usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "scoped recursive defaults, shared static initialization and argv extension" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "flags",
        \\mod markers { pub struct Format; }
        \\#[derive(Default)] struct Format { bytes: Vec<u8>, path: std::path::PathBuf }
        \\#[derive(Default)] enum Choice { First, #[default] Second }
        \\enum Mode { Off, On }
        \\impl Default for Mode { fn default() -> Self { Mode::On } }
        \\#[derive(Default)] struct Flags {
        \\    format: Format, choice: Choice, mode: Mode, special: Option<u8>,
        \\    quiet: bool, count: usize, text: String, keys: std::collections::BTreeSet<u8>,
        \\}
        \\fn shared(n: usize) -> &'static usize {
        \\    use std::sync::OnceLock;
        \\    static VALUE: OnceLock<usize> = OnceLock::new();
        \\    VALUE.get_or_init(|| n)
        \\}
        \\#[test] fn check_flags() {
        \\    let mut flags = Flags::default();
        \\    assert!(!flags.quiet);
        \\    assert_eq!(flags.count, 0);
        \\    assert!(flags.format.bytes.is_empty());
        \\    assert!(flags.special.take().is_none());
        \\    assert!(matches!(flags.choice, Choice::Second));
        \\    assert!(matches!(flags.mode, Mode::On));
        \\    let format: Format = Default::default();
        \\    assert!(format.bytes.is_empty());
        \\    assert_eq!(*shared(7), 7);
        \\    assert_eq!(*shared(9), 7);
        \\    static OTHER: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
        \\    assert!(OTHER.get().is_none());
        \\    assert!(OTHER.set(3).is_ok());
        \\    assert_eq!(OTHER.set(4).unwrap_err(), 4);
        \\    assert_eq!(*OTHER.get().unwrap(), 3);
        \\    let mut args: Vec<std::ffi::OsString> = Vec::new();
        \\    args.extend(std::env::args_os().skip(1));
        \\    assert!(args.is_empty());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
