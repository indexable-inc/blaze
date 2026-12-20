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
    test_filter: ?[]const u8 = null,
    test_panic_addr: u64 = 0,
    mode: LowerMode = .native,
    /// When true, emits a `_blaze_entry` wrapper function that calls `main()` and
    /// exits cleanly via Darwin `SYS_exit` (syscall 1) for standalone Mach-O executables.
    emit_macho_entry: bool = false,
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
    params: [8]MonoParamSpec = undefined,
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
    macro_ast: ?*const parser.Ast = null,
    file_id: FileId,
    scope: resolve.ScopeId = 0,
    node: NodeIndex,
    self_ty: TypeId,
    subst: typeck.TypeSubst,
    env_struct_ty: TypeId,
    closure_ty: TypeId,
    captures: std.ArrayListUnmanaged(CaptureField) = .empty,

    fn deinit(self: *ClosureRecord, gpa: Allocator) void {
        self.captures.deinit(gpa);
    }
};

pub const FnAbi = struct {
    item_id: ItemId,
    fn_id: FnId,
    has_sret: bool,
    ret_ty: TypeId,
    ssa_param_count: u8,
    ssa_ret_type: IrType,
};

pub const LoweredTest = struct {
    fn_id: FnId,
    /// Borrowed from ResolveResult.
    name: []const u8,
    should_panic: bool,
    ignored: bool,
};

const Helper = enum { vec_reserve_elem, fs_read, fs_write, fd_write_all, memrchr, memchr_count, udiv128, box_alloc, args_next };

const VtableKey = struct { concrete_ty: TypeId, trait_sym: SymId };

pub const LoweredModule = struct {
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

    vec_reserve_fn: ?FnId = null,
    vec_push_fn: ?FnId = null,
    vec_extend_fn: ?FnId = null,
    args_iter_ty: ?TypeId = null,
    byte_matches_ty: ?TypeId = null,
    output_stream_ty: ?TypeId = null,
    parse_u32_fn: ?FnId = null,
    bytes_eq_fn: ?FnId = null,
    validate_utf8_fn: ?FnId = null,

    pub fn deinit(self: *LoweredModule, gpa: Allocator) void {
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

const Val = struct {
    kind: ValKind,
    ty: TypeId,
    val: ValueId = NONE,
    len: ValueId = NONE,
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
                if (std.mem.indexOf(u8, entry.qualified_name, filter) == null) continue;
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
                const func = try lowerFunction(gpa, ws, res, tctx, &out, spec, abi, opts);
                out.module.functions.items[fn_id] = func;
            },
            .closure => {
                const func = try lowerClosureFunction(gpa, ws, res, tctx, &out, spec, abi, opts);
                out.module.functions.items[fn_id] = func;
            },
            .runtime_helper => {}, // Already materialized when reserved!
        }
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
    var subst = typeck.TypeSubst{
        .self_ty = concrete_self,
        .self_owner_sym = tctx.structNameSym(concrete_self) orelse .empty,
    };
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
            if (spec.param_len >= 8) return error.TooManyParams;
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
            if (spec.param_len >= 8) return error.TooManyParams;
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
            if (res.lookupType(owner_sym)) |ti| {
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
    const abi = computeFnAbiFromSpec(tctx, item_id, fn_id, &spec);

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
        if (spec.param_len >= 8) return error.TooManyParams;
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
    const abi = computeFnAbiFromSpec(tctx, NONE, fn_id, &spec);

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

fn ensureParseU32Fn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.parse_u32_fn) |id| return id;
    const func = try runtime_helpers.emitParseU32(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, 3, .void);
    out.parse_u32_fn = id;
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

fn computeFnAbiFromSpec(tctx: *const typeck.TypeContext, item_id: ItemId, fn_id: FnId, spec: *const MonoFnSpec) FnAbi {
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
    macro_ast: ?*const parser.Ast = null,
    loops: std.ArrayListUnmanaged(LoopCtx) = .empty,
    /// Names of local variables referenced inside any closure in this function -> backed by stack slots.
    closure_captured: std.AutoHashMapUnmanaged(SymId, void) = .empty,

    fn deinit(self: *FnLowerer) void {
        self.b.deinit();
        self.locals.deinit(self.gpa);
        self.loops.deinit(self.gpa);
        self.iterators.deinit(self.gpa);
        self.adapters.deinit(self.gpa);
        self.closure_captured.deinit(self.gpa);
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
        var i = self.locals.items.len;
        while (i > 0) {
            i -= 1;
            if (self.locals.items[i].name == name) return self.locals.items[i];
        }
        return null;
    }

    fn lookupScopedConst(self: *const FnLowerer, sym: SymId) ?ItemId {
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
        if (self.tctx.isInt128(ty)) return self.widen(v, ty);
        if (self.tctx.isFatDyn(ty) and v.kind != .dyn_obj) return self.coerceToDynTrait(v, ty);
        return v;
    }

    fn bindVal(self: *FnLowerer, name: SymId, input: Val, declared_ty: TypeId) !void {
        const val = try self.coercePair(input, declared_ty);
        if (name == .empty) return;
        const eff_ty = if (declared_ty != typeck.TY_ERROR and declared_ty != typeck.TY_VOID) declared_ty else val.ty;
        const needs_slot = self.closure_captured.contains(name);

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
                // Copy aggregate into a dedicated local stack slot so mutations don't alias temporaries.
                const layout = self.tctx.layoutOf(eff_ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                if (self.iterators.get(val.val)) |spec| try self.iterators.put(self.gpa, slot, spec);
                try self.emitCopyBytes(slot, val.val, layout.size);
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = .agg_slot,
                    .ty = eff_ty,
                    .slot_a = slot,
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
            4 => try self.b.load32(ptr, offset),
            else => try self.b.load64(ptr, offset),
        };
        const is_repr_c_unit_enum = ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .enum_ty and !self.tctx.enumHasPayload(ty) and layout.size == 4;
        const extended = if (self.tctx.isSigned(ty))
            try self.signExtendFromType(v, ty)
        else if (is_repr_c_unit_enum)
            try self.signExtendFromType(v, typeck.TY_I32)
        else
            v;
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
            4 => try self.b.store32(ptr, v, offset),
            else => try self.b.store64(ptr, v, offset),
        }
    }

    fn toScalar(self: *FnLowerer, v: Val) !ValueId {
        return switch (v.kind) {
            .scalar, .agg_ptr, .slice, .int128, .dyn_obj => v.val,
            .void_val => self.b.constU64(0),
        };
    }

    fn helper(self: *FnLowerer, which: Helper) !FnId {
        if (self.out.helpers.get(which)) |id| return id;
        const func = try switch (which) {
            .vec_reserve_elem => runtime_helpers.emitVecReserveElem(self.gpa),
            .fs_read => runtime_helpers.emitFsRead(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
            .fs_write => runtime_helpers.emitFsWrite(self.gpa),
            .fd_write_all => runtime_helpers.emitFdWriteAll(self.gpa),
            .memrchr => runtime_helpers.emitMemrchr(self.gpa),
            .memchr_count => runtime_helpers.emitMemchrCount(self.gpa),
            .udiv128 => runtime_helpers.emitUdiv128(self.gpa),
            .box_alloc => runtime_helpers.emitBoxAlloc(self.gpa),
            .args_next => runtime_helpers.emitArgsNext(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
        };
        const id = try appendRuntimeHelper(self.gpa, self.out, func, func.param_count, func.ret_type);
        self.out.helpers.set(which, id);
        return id;
    }

    fn emitTrap(self: *FnLowerer, exit_code: u64) !void {
        if (self.isTerminated()) return;
        if (self.opts.test_panic_addr != 0) {
            const target = try self.b.constTyped(.ptr, self.opts.test_panic_addr);
            _ = try self.b.callIndirect(target, .void, &.{try self.b.constU64(exit_code)});
        } else if (self.opts.mode == .native) {
            const code_v = try self.b.constU64(exit_code);
            _ = try self.b.syscall(1, &.{code_v}); // Darwin SYS_exit
        }
        try self.b.ret(if (self.abi.ssa_ret_type == .void) null else try self.b.constU64(0));
    }

    fn emitBoundsCheck(self: *FnLowerer, cond_ok: ValueId) !void {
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

    /// Infers the element type of an untyped `[0; N]` or `[a, b, ...]` local binding from
    /// subsequent uses (`Ok(var)` against `abi.ret_ty`, `from_le_bytes(var)`, `copy_from_slice`,
    /// or `f(&var)` where `f` takes `&[T]`).
    fn inferArrayInitHint(self: *FnLowerer, var_sym: SymId, init_node: NodeIndex, stmts: []const NodeIndex) Allocator.Error!?TypeId {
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
        for (stmts) |s| try stack.append(self.gpa, s);
        while (stack.items.len > 0 and elem_ty == null) {
            const n = stack.pop().?;
            if (n == parser.null_node or n >= tags.len) continue;
            switch (tags[n]) {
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
                            if (try self.resolveFreeFnItem(segs)) |f_item| {
                                if (self.tctx.fn_sigs.get(f_item)) |fsig| {
                                    const params = self.tctx.fnSigParams(fsig);
                                    for (cargs, 0..) |ca, ai| {
                                        if (ai >= params.len) break;
                                        var inner = ca;
                                        if (tags[inner] == .expr_unary) inner = lhss[inner];
                                        if (tags[inner] == .expr_path and rhss[inner] > lhss[inner] and std.mem.eql(u8, self.tokSlice(rhss[inner] - 1), target_name)) {
                                            if (self.tctx.sliceElemType(params[ai].ty)) |se| {
                                                elem_ty = se;
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                },
                .expr_method_call => {
                    const mname = self.tokSlice(a.nodes.items(.main_tok)[n]);
                    if (std.mem.eql(u8, mname, "copy_from_slice")) {
                        var recv = lhss[n];
                        if (tags[recv] == .expr_index) recv = lhss[recv];
                        if (tags[recv] == .expr_path and rhss[recv] > lhss[recv] and std.mem.eql(u8, self.tokSlice(rhss[recv] - 1), target_name)) {
                            elem_ty = typeck.TY_U8;
                            break;
                        }
                    }
                },
                .expr_macro_call => {
                    const m_start = a.nodes.items(.main_tok)[n];
                    const m_end = rhss[n];
                    const ttags = self.lexed().tokens.items(.tag);
                    var ti = m_start;
                    while (ti + 3 < m_end) : (ti += 1) {
                        if (ttags[ti] == .ident and ttags[ti + 1] == .l_paren) {
                            var arg_i = ti + 2;
                            if (arg_i < m_end and ttags[arg_i] == .amp) arg_i += 1;
                            if (arg_i < m_end and ttags[arg_i] == .kw_mut) arg_i += 1;
                            if (arg_i < m_end and ttags[arg_i] == .ident and std.mem.eql(u8, self.tokSlice(arg_i), target_name)) {
                                var segs = PathSegs{};
                                segs.toks[0] = ti;
                                segs.len = 1;
                                if (try self.resolveFreeFnItem(segs)) |f_item| {
                                    if (self.tctx.fn_sigs.get(f_item)) |fsig| {
                                        const params = self.tctx.fnSigParams(fsig);
                                        if (params.len > 0) {
                                            if (self.tctx.sliceElemType(params[0].ty)) |se| {
                                                elem_ty = se;
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                },
                else => {},
            }
            try pushNodeChildren(self.gpa, a, n, lhss[n], rhss[n], &stack);
        }
        if (elem_ty) |et| {
            if (tags[init_node] == .expr_macro_call) return try self.tctx.internVec(self.gpa, et);
            return try self.tctx.internSlice(self.gpa, et);
        }
        return null;
    }

    fn lowerBlock(self: *FnLowerer, block_node: NodeIndex) anyerror!Val {
        return self.lowerBlockWithHint(block_node, typeck.TY_ERROR);
    }

    fn lowerBlockWithHint(self: *FnLowerer, block_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const saved_locals = self.locals.items.len;
        defer self.locals.shrinkRetainingCapacity(saved_locals);

        const a = self.ast();
        const span_s = a.nodes.items(.lhs)[block_node];
        const span_e = a.nodes.items(.rhs)[block_node];
        const stmts = a.extra_data.items[span_s..span_e];

        // Propagate the expected vector element type back to the binding returned
        // by this block. Only the last binding of a shadowed name is visible.
        var returned_binding = parser.null_node;
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty and stmts.len != 0) {
            const tail = stmts[stmts.len - 1];
            if (a.nodes.items(.tag)[tail] == .stmt_expr) {
                const expr = a.nodes.items(.lhs)[tail];
                if (a.nodes.items(.tag)[expr] == .expr_path) {
                    const name = self.tokSlice(a.nodes.items(.lhs)[expr]);
                    for (stmts) |stmt| {
                        if (a.nodes.items(.tag)[stmt] != .stmt_let) continue;
                        const pat = a.letInfo(stmt).pat;
                        const sym = try withSyntax(self.ws, self.file_id, self.macro_ast, typeck.extractPatNameSym, .{ self.gpa, self.ws, self.file_id, pat });
                        if (sym != .empty and std.mem.eql(u8, name, self.ws.interner.get(sym))) returned_binding = stmt;
                    }
                }
            }
        }

        var last_val: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        for (stmts, 0..) |stmt, idx| {
            if (self.isTerminated()) break;
            const stag = a.nodes.items(.tag)[stmt];
            const is_last = (idx + 1 == stmts.len);
            switch (stag) {
                .stmt_let => {
                    const info = a.letInfo(stmt);
                    const decl_ty: TypeId = if (info.ty != parser.null_node)
                        try withSyntax(self.ws, self.file_id, self.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, self.file_id, info.ty, &self.subst })
                    else
                        typeck.TY_ERROR;
                    var init_hint: TypeId = if (stmt == returned_binding and decl_ty == typeck.TY_ERROR) hint_ty else decl_ty;
                    if (decl_ty == typeck.TY_ERROR and info.init_expr != parser.null_node) {
                        const itag = a.nodes.items(.tag)[info.init_expr];
                        const var_sym = try withSyntax(self.ws, self.file_id, self.macro_ast, typeck.extractPatNameSym, .{ self.gpa, self.ws, self.file_id, info.pat });
                        if (var_sym != .empty) {
                            if (itag == .expr_path) {
                                const ps = a.nodes.items(.lhs)[info.init_expr];
                                const pe = a.nodes.items(.rhs)[info.init_expr];
                                if (pe > ps and std.mem.eql(u8, self.tokSlice(pe - 1), "None")) {
                                    if (try self.inferNoneOptionHint(var_sym, stmts[idx + 1 ..])) |inferred| init_hint = inferred;
                                }
                            } else if (itag == .expr_array_repeat or itag == .expr_array or itag == .expr_macro_call) {
                                if (try self.inferArrayInitHint(var_sym, info.init_expr, stmts[idx + 1 ..])) |inferred| init_hint = inferred;
                            }
                        }
                    }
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
                        try self.bindPattern(info.pat, init_val, decl_ty);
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
                    const v = try self.lowerExprWithHint(expr, if (is_last) hint_ty else typeck.TY_ERROR);
                    if (is_last) last_val = v;
                },
                .stmt_item => {
                    const item_node = a.nodes.items(.lhs)[stmt];
                    if (item_node != parser.null_node and a.nodes.items(.tag)[item_node] == .item_const) {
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
        return self.coercePair(last_val, hint_ty);
    }

    // =========================================================================
    // Expression Lowering
    // =========================================================================

    fn lowerExpr(self: *FnLowerer, node: NodeIndex) anyerror!Val {
        return self.lowerExprWithHint(node, typeck.TY_ERROR);
    }

    fn lowerExprWithHint(self: *FnLowerer, node: NodeIndex, hint_ty: TypeId) anyerror!Val {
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
            .expr_path => return self.lowerPathExpr(lhs, rhs, hint_ty),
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
        if (hint_ty != typeck.TY_ERROR and self.abi.ret_ty < self.tctx.types.len) {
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
            .byte_lit => {
                const bval = parseByteOrCharLit(text);
                return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.constU64(bval) };
            },
            .char_lit => {
                const cval = parseByteOrCharLit(text);
                return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(cval) };
            },
            .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit => {
                const bytes = try unescapeStringLit(self.gpa, text, ttag);
                defer self.gpa.free(bytes);
                const off = try self.out.module.addRodata(self.gpa, bytes);
                const ptr = try self.b.strPtr(off, @intCast(bytes.len));
                const len_v = try self.b.constU64(bytes.len);
                const ty: TypeId = if (ttag == .byte_str_lit or ttag == .raw_byte_str_lit)
                    typeck.TY_SLICE_U8
                else
                    try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                return .{ .kind = .slice, .ty = ty, .val = ptr, .len = len_v };
            },
            else => return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.constU64(0) },
        }
    }

    fn lowerPathExpr(self: *FnLowerer, start_tok: u32, end_tok: u32, hint_ty: TypeId) !Val {
        const segs = self.collectPathSegments(start_tok, end_tok);
        if (segs.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

        const last_str = self.tokSlice(segs.toks[segs.len - 1]);

        if (segs.len >= 2) {
            if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 2]))) |ty| {
                if (self.tctx.isInt128(ty)) {
                    const signed = ty == typeck.TY_I128;
                    if (std.mem.eql(u8, last_str, "MIN")) return self.const128(ty, if (signed) 1 << 127 else 0);
                    if (std.mem.eql(u8, last_str, "MAX")) return self.const128(ty, if (signed) (1 << 127) - 1 else std.math.maxInt(u128));
                }
            }
        }

        // Single-segment local variable, const generic param, scoped const, glob enum variant, or Option::None.

        if (segs.len == 1) {
            if (std.mem.eql(u8, last_str, "None")) {
                return self.emitOptionNone(hint_ty);
            }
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
            if (self.res.lookupType(owner_sym)) |type_item| {
                if (self.tctx.item_to_type.get(type_item)) |ety| {
                    if (ety < self.tctx.types.len and self.tctx.types.items(.tag)[ety] == .enum_ty) {
                        if (self.tctx.lookupEnumVariant(ety, const_sym)) |vloc| {
                            return self.emitEnumVariant(ety, vloc, &.{});
                        }
                    }
                }
            }
        }

        return error.UnknownVariable;
    }

    fn emitEnumVariant(self: *FnLowerer, enum_ty: TypeId, vloc: typeck.EnumVariantLoc, arg_vals: []const Val) !Val {
        const discr_v = try self.b.constU64(vloc.discr);
        if (!self.tctx.enumHasPayload(enum_ty)) {
            return .{ .kind = .scalar, .ty = enum_ty, .val = discr_v };
        }
        const layout = self.tctx.layoutOf(enum_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.b.store64(slot, discr_v, 0);
        // Zero payload area if unit variant (ensures clean equality/copy).
        if (arg_vals.len == 0 and layout.size > 8) {
            const z = try self.b.constU64(0);
            var off: u32 = 8;
            while (off + 8 <= layout.size) : (off += 8) {
                try self.b.store64(slot, z, off);
            }
        } else {
            var off: u32 = 8;
            for (arg_vals, 0..) |av, idx| {
                const pt = if (idx < vloc.payload_tys.len) vloc.payload_tys[idx] else av.ty;
                const pl = self.tctx.layoutOf(pt);
                const al = @max(pl.@"align", 1);
                off = (off +| (al - 1)) & ~(al - 1);
                try self.emitStoreTyped(slot, off, pt, av);
                off +|= pl.size;
            }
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
            self.file_id = fi;
            self.scope = self.res.items.items(.scope)[item_id];
            self.macro_ast = null;
            defer {
                self.file_id = saved_fi;
                self.scope = saved_scope;
                self.macro_ast = saved_macro;
            }
            const decl_ty: TypeId = if (ty_node != parser.null_node)
                try resolveLowerType(self.gpa, self.ws, self.res, self.tctx, fi, ty_node, &self.subst)
            else
                typeck.TY_ERROR;
            return self.lowerExprWithHint(init_expr, decl_ty);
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
            try self.emitStoreTyped(slot, 8, err_ty, err_val);
        }
        return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
    }

    fn lowerUnary(self: *FnLowerer, op_tok: u32, rhs_node: NodeIndex, is_mut_flag: u32, hint_ty: TypeId) anyerror!Val {
        const op_tag = self.lexed().tokens.items(.tag)[op_tok];
        switch (op_tag) {
            .minus => {
                const v = try self.lowerExprWithHint(rhs_node, hint_ty);
                if (v.kind == .int128) return self.negate128(v);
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
                    const idx_val = try self.lowerExpr(idx_node);
                    if (idx_val.kind == .agg_ptr) {
                        if (self.tctx.types.items(.tag)[idx_val.ty] == .range_ty) {
                            return self.lowerSliceWithBounds(base_node, try self.b.load64(idx_val.val, 0), try self.b.load64(idx_val.val, 8));
                        }
                        const start_sym = try self.ws.interner.intern(self.gpa, "start");
                        const end_sym = try self.ws.interner.intern(self.gpa, "end");
                        if (self.tctx.lookupStructField(idx_val.ty, start_sym)) |sf| {
                            if (self.tctx.lookupStructField(idx_val.ty, end_sym)) |ef| {
                                const start_v = try self.toScalar(try self.emitLoadTyped(idx_val.val, sf.offset, sf.ty));
                                const end_v = try self.toScalar(try self.emitLoadTyped(idx_val.val, ef.offset, ef.ty));
                                return self.lowerSliceWithBounds(base_node, start_v, end_v);
                            }
                        }
                    }
                    // Otherwise regular `&arr[i]` element reference (reusing already-evaluated `idx_val` so side effects run once!).
                    const idx_v = try self.toScalar(idx_val);
                    const elem_lv = try self.lowerIndexAddrWithVal(base_node, idx_v);
                    const ref_ty = try self.tctx.internRef(self.gpa, elem_lv.ty, is_mut);
                    return .{ .kind = .scalar, .ty = ref_ty, .val = elem_lv.ptr };
                }

                // Rvalue static promotion for constant byte arrays like `&[b'\r', b'\n']` (so returning from fn never dangles!).
                if (rtag == .expr_array) {
                    if (self.tctx.sliceElemType(hint_ty)) |elem| {
                        if (elem != typeck.TY_U8) return self.coerceToByteSlice(try self.lowerExprWithHint(rhs_node, hint_ty));
                    }
                    if (try self.tryLowerConstByteArraySlice(rhs_node)) |promoted| {
                        return promoted;
                    }
                }

                if (try self.tryLowerLvalueAddr(rhs_node)) |lv| {
                    if (lv.ty < self.tctx.types.len and self.tctx.types.items(.tag)[lv.ty] == .array) {
                        const elem_ty = self.tctx.types.items(.a)[lv.ty];
                        const arr_len = self.tctx.types.items(.b)[lv.ty];
                        const sl_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem_ty), is_mut);
                        return .{ .kind = .slice, .ty = sl_ty, .val = lv.ptr, .len = try self.b.constU64(arr_len) };
                    }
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
                    if (v.ty < self.tctx.types.len and self.tctx.types.items(.tag)[v.ty] == .array) {
                        const elem_ty = self.tctx.types.items(.a)[v.ty];
                        const arr_len = self.tctx.types.items(.b)[v.ty];
                        const sl_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem_ty), is_mut);
                        return .{ .kind = .slice, .ty = sl_ty, .val = v.val, .len = try self.b.constU64(arr_len) };
                    }
                    const ref_ty = try self.tctx.internRef(self.gpa, v.ty, is_mut);
                    return .{ .kind = .scalar, .ty = ref_ty, .val = v.val };
                }
                const l = self.tctx.layoutOf(v.ty);
                const slot = try self.emitEntryAlloca(l.size, l.@"align");
                try self.emitStoreTyped(slot, 0, v.ty, v);
                const ref_ty = try self.tctx.internRef(self.gpa, v.ty, is_mut);
                return .{ .kind = .scalar, .ty = ref_ty, .val = slot };
            },
            .star => {
                const inner_hint: TypeId = if (self.tctx.sliceElemType(hint_ty)) |elem|
                    try self.tctx.internSlice(self.gpa, elem)
                else if (hint_ty != typeck.TY_ERROR)
                    self.tctx.derefType(hint_ty)
                else
                    typeck.TY_ERROR;
                const v = try self.lowerExprWithHint(rhs_node, inner_hint);
                const inner_ty = self.tctx.derefType(v.ty);
                return self.emitLoadTyped(try self.toScalar(v), 0, inner_ty);
            },
            else => return self.lowerExpr(rhs_node),
        }
    }

    fn tryLowerConstByteArraySlice(self: *FnLowerer, arr_node: NodeIndex) !?Val {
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
        const len_v = try self.b.constU64(bytes.items.len);
        return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = len_v };
    }

    fn lowerSliceWithBounds(self: *FnLowerer, base_node: NodeIndex, start_v: ValueId, end_v: ValueId) anyerror!Val {
        return self.sliceAccess(try self.lowerExpr(base_node), parser.null_node, .{ start_v, end_v }, false);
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

    fn wideBinary(self: *FnLowerer, op: lexer.TokenTag, lhs: Val, rhs: Val) anyerror!Val {
        const b = &self.b;
        const ty = if (lhs.kind == .int128) lhs.ty else rhs.ty;
        const signed = ty == typeck.TY_I128;
        const x = try self.widen(lhs, ty);
        const y = try self.widen(rhs, ty);
        switch (op) {
            .plus, .plus_eq => return pair128(ty, try b.add(x.val, y.val), try b.add(try b.add(x.len, y.len), try b.addsC(x.val, y.val))),
            .minus, .minus_eq => return pair128(ty, try b.sub(x.val, y.val), try b.sub(try b.sub(x.len, y.len), try b.subsB(x.val, y.val))),
            .star, .star_eq => {
                const cross = try b.add(try b.mul(x.len, y.val), try b.mul(x.val, y.len));
                return pair128(ty, try b.mul(x.val, y.val), try b.add(cross, try b.umulh(x.val, y.val)));
            },
            .amp, .amp_eq => return pair128(ty, try b.bitAnd(x.val, y.val), try b.bitAnd(x.len, y.len)),
            .pipe, .pipe_eq => return pair128(ty, try b.bitOr(x.val, y.val), try b.bitOr(x.len, y.len)),
            .caret, .caret_eq => return pair128(ty, try b.bitXor(x.val, y.val), try b.bitXor(x.len, y.len)),
            .shl, .shl_eq, .shr, .shr_eq => {
                const z = try b.constU64(0);
                const n = try b.bitAnd(y.val, try b.constU64(63));
                const large = try b.bitAnd(y.val, try b.constU64(64));
                const back = try b.sub(try b.constU64(64), n);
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
                    const min = try self.emitValueEq(x, try self.const128(ty, 1 << 127));
                    const neg_one = try self.emitValueEq(y, try self.const128(ty, std.math.maxInt(u128)));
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

    fn integerMethod(self: *FnLowerer, x: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
        const b = &self.b;
        const eq = std.mem.eql;
        const bits: u8 = @intCast(@max(@as(u32, 1), self.tctx.layoutOf(x.ty).size) * 8);
        const signed = self.tctx.isSigned(x.ty);

        // 0-argument integer methods: `to_le_bytes`, `to_be_bytes`, `leading_zeros`, `trailing_zeros`, `count_ones`
        if (args.len == 0) {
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

        if (x.kind != .int128) {
            if (eq(u8, name, "min") or eq(u8, name, "max")) {
                const av = try self.toScalar(x);
                const bv = try self.toScalar(try self.lowerExprWithHint(arg, x.ty));
                const cmp_op: Op = if (signed) .cmp_lt else .cmp_ult;
                const a_lt_b = try b.cmp(cmp_op, av, bv);
                const res = if (eq(u8, name, "min")) try b.select(.u64, a_lt_b, av, bv) else try b.select(.u64, a_lt_b, bv, av);
                return .{ .kind = .scalar, .ty = x.ty, .val = res };
            }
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
        const op: lexer.TokenTag = if (eq(u8, name, "checked_add") or eq(u8, name, "wrapping_add") or eq(u8, name, "saturating_add")) .plus else if (eq(u8, name, "checked_sub") or eq(u8, name, "wrapping_sub") or eq(u8, name, "saturating_sub")) .minus else if (eq(u8, name, "checked_mul") or eq(u8, name, "wrapping_mul")) .star else return null;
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
        const r = try self.wideBinary(op, x, y);
        if (std.mem.startsWith(u8, name, "wrapping_")) return r;
        const z = try b.constU64(0);
        const overflow = if (op == .star) try self.mulOverflow128(x, y) else if (signed) blk: {
            const changed = try b.bitXor(x.len, r.len);
            const other = try b.bitXor(y.len, if (op == .plus) r.len else x.len);
            break :blk try b.cmp(.cmp_lt, try b.bitAnd(changed, other), z);
        } else (try self.wideBinary(.lt, if (op == .plus) r else x, if (op == .plus) x else y)).val;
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
            if (lv.kind == .slice or rv.kind == .slice or lv.kind == .agg_ptr or rv.kind == .agg_ptr) {
                var eq_v = try self.emitValueEq(lv, rv);
                if (op_tag == .bang_eq) {
                    const z = try self.b.constU64(0);
                    eq_v = try self.b.cmp(.cmp_eq, eq_v, z);
                }
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = eq_v };
            }
        }

        const a_val = try self.toScalar(lv);
        const b_val = try self.toScalar(rv);
        const res_ty = if (lv.ty != typeck.TY_ERROR) lv.ty else rv.ty;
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
    fn emitValueEq(self: *FnLowerer, lv_in: Val, rv_in: Val) anyerror!ValueId {
        if (lv_in.kind == .int128 or rv_in.kind == .int128) return (try self.wideBinary(.eq_eq, lv_in, rv_in)).val;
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
        const ty = self.tctx.derefAll(lv.ty);
        if (ty >= self.tctx.types.len) return self.b.cmp(.cmp_eq, try self.toScalar(lv), try self.toScalar(rv));
        const tag = self.tctx.types.items(.tag)[ty];
        if (lv.kind == .slice or rv.kind == .slice or tag == .vec_ty or tag == .string_ty or tag == .array) {
            return self.sequenceEq(try self.coerceToByteSlice(lv), try self.coerceToByteSlice(rv));
        }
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
                    try self.emitValueEq(try self.emitLoadTyped(lp, 8, ok_ty), try self.emitLoadTyped(rp, 8, ok_ty));
                try self.b.writeVar(res_var, self.b.current_block, ok_eq);
                try self.b.jump(done_blk);

                self.b.switchToBlock(err_blk);
                try self.b.sealBlock(err_blk);
                const err_eq = if (err_ty == typeck.TY_VOID)
                    try self.b.constU64(1)
                else
                    try self.emitValueEq(try self.emitLoadTyped(lp, 8, err_ty), try self.emitLoadTyped(rp, 8, err_ty));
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
                    equal = try self.b.bitAnd(equal, try self.emitValueEq(left, right));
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
                const in_eq = try self.emitValueEq(l_in, r_in);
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
                    const feq = try self.emitValueEq(lf, rf);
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
                try self.b.writeVar(res_var, self.b.current_block, try self.b.constU64(0));
                try self.b.branch(same_tag, payload_blk, done_blk);

                self.b.switchToBlock(payload_blk);
                try self.b.sealBlock(payload_blk);
                try self.b.writeVar(res_var, payload_blk, try self.b.constU64(1));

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
                        acc = try self.b.bitAnd(acc, try self.emitValueEq(lf, rf));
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

    fn sequenceEq(self: *FnLowerer, left: Val, right: Val) anyerror!ValueId {
        const elem = self.tctx.sliceElemType(left.ty) orelse typeck.TY_U8;
        if (elem == typeck.TY_U8) {
            const eq_fn = try ensureBytesEqFn(self.gpa, self.out);
            return self.b.call(eq_fn, .u64, &.{ left.val, left.len, right.val, right.len });
        }
        const other = self.tctx.sliceElemType(right.ty) orelse typeck.TY_U8;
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
        const same = try self.emitValueEq(try self.emitLoadTyped(lp, 0, elem), try self.emitLoadTyped(rp, 0, other));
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

    fn reserveVec(self: *FnLowerer, vec: Val, elem: TypeId, count: ValueId) !void {
        const stride = try self.b.constU64(@max(1, self.tctx.layoutOf(elem).size));
        _ = try self.b.call(try self.helper(.vec_reserve_elem), .void, &.{ vec.val, stride, count });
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
        try self.reserveVec(vec, elem, one);
        const len = try self.b.load64(vec.val, 8);
        const dest = try self.b.gep(try self.b.load64(vec.val, 0), len, @max(1, self.tctx.layoutOf(elem).size));
        try self.emitStoreTyped(dest, 0, elem, value);
        try self.b.store64(vec.val, try self.b.add(len, one), 8);
    }

    fn pushChar(self: *FnLowerer, vec: Val, cp: ValueId) !void {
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
        try self.extendVec(vec, .{ .kind = .slice, .val = buf, .len = width, .ty = typeck.TY_SLICE_U8 });
    }

    fn cloneElement(self: *FnLowerer, elem: TypeId, value: Val) anyerror!Val {
        return switch (self.tctx.types.items(.tag)[elem]) {
            .vec_ty, .string_ty => self.copyBuffer(elem, value),
            else => value,
        };
    }

    fn copyBuffer(self: *FnLowerer, ty: TypeId, source: Val) !Val {
        const vec = try self.newBuffer(ty);
        try self.extendVec(vec, source);
        return vec;
    }

    fn extendVec(self: *FnLowerer, vec: Val, source: Val) !void {
        const sl = try self.coerceToByteSlice(source);
        const elem = self.bufferElem(vec.ty);
        if (elem == typeck.TY_U8) {
            _ = try self.b.call(try ensureVecExtendFn(self.gpa, self.out), .void, &.{ vec.val, sl.val, sl.len });
            return;
        }
        try self.reserveVec(vec, elem, sl.len);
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
        const copied = try self.cloneElement(elem, .{ .kind = .agg_ptr, .ty = elem, .val = src_elem });
        try self.emitCopyBytes(try self.b.gep(dest, i, stride), copied.val, stride);
        try self.b.writeVar(index, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
        try self.b.jump(check);
        try self.b.sealBlock(check);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
        try self.b.store64(vec.val, try self.b.add(len, sl.len), 8);
    }

    fn coerceToByteSlice(self: *FnLowerer, v: Val) !Val {
        if (v.kind == .slice) return v;
        const dty = self.tctx.derefAll(v.ty);
        if (dty < self.tctx.types.len) {
            const tag = self.tctx.types.items(.tag)[dty];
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
                if (loc.kind == .agg_slot) {
                    return .{ .ptr = loc.slot_a, .ty = loc.ty };
                }
                if (loc.kind == .scalar_slot) {
                    if (isPtrType(self.tctx, loc.ty)) {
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
                const idx_v = try self.toScalar(try self.lowerExpr(rhs));
                return try self.lowerIndexAddrWithVal(lhs, idx_v);
            },
            else => return null,
        }
    }

    fn lowerIndexAddrWithVal(self: *FnLowerer, base_node: NodeIndex, idx_v: ValueId) anyerror!LvalueAddr {
        const base = try self.coerceToByteSlice(try self.lowerExpr(base_node));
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
        cur.ty = self.tctx.derefAll(cur.ty);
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
        const a = self.ast();
        const ltag = a.nodes.items(.tag)[lhs_node];

        // Case 1: Local variable assignment (`x = ...`, `x += ...`).
        if (ltag == .expr_path) {
            const segs = self.collectPathSegments(a.nodes.items(.lhs)[lhs_node], a.nodes.items(.rhs)[lhs_node]);
            if (segs.len == 1) {
                const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
                if (self.lookupLocal(sym)) |loc| {
                    const rhs = try self.lowerExprWithHint(rhs_node, loc.ty);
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
            const rv = try self.lowerExprWithHint(rhs_node, lv.ty);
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
        if (self.tctx.isInt128(target_ty)) return self.widen(v, target_ty);
        var s = if (v.kind == .int128) v.val else try self.toScalar(v);
        switch (target_ty) {
            typeck.TY_U8 => {
                const mask = try self.b.constU64(0xFF);
                s = try self.b.bitAnd(s, mask);
            },
            typeck.TY_U16 => {
                const mask = try self.b.constU64(0xFFFF);
                s = try self.b.bitAnd(s, mask);
            },
            typeck.TY_U32 => {
                const mask = try self.b.constU64(0xFFFF_FFFF);
                s = try self.b.bitAnd(s, mask);
            },
            typeck.TY_I8 => {
                const sh = try self.b.constU64(56);
                s = try self.b.asr(try self.b.shl(s, sh), sh);
            },
            typeck.TY_I16 => {
                const sh = try self.b.constU64(48);
                s = try self.b.asr(try self.b.shl(s, sh), sh);
            },
            typeck.TY_I32 => {
                const sh = try self.b.constU64(32);
                s = try self.b.asr(try self.b.shl(s, sh), sh);
            },
            typeck.TY_BOOL => {
                const z = try self.b.constU64(0);
                s = try self.b.cmp(.cmp_ne, s, z);
            },
            else => {},
        }
        return .{ .kind = .scalar, .ty = target_ty, .val = s };
    }

    fn lowerFieldExpr(self: *FnLowerer, field_tok: u32, recv_node: NodeIndex) anyerror!Val {
        const base_lv: LvalueAddr = (try self.tryLowerLvalueAddr(recv_node)) orelse blk: {
            const rv = try self.lowerExpr(recv_node);
            break :blk LvalueAddr{ .ptr = try self.toScalar(rv), .ty = self.tctx.derefType(rv.ty) };
        };
        const target = (try self.applyFieldOffset(base_lv, field_tok)) orelse return error.UnsupportedConstruct;
        return self.emitLoadTyped(target.ptr, 0, target.ty);
    }

    fn lowerIndexExpr(self: *FnLowerer, base_node: NodeIndex, idx_node: NodeIndex) anyerror!Val {
        if (self.ast().nodes.items(.tag)[idx_node] == .expr_range) return self.lowerSliceRange(base_node, idx_node);
        const idx = try self.lowerExpr(idx_node);
        if (idx.kind == .agg_ptr) {
            if (self.tctx.types.items(.tag)[idx.ty] == .range_ty) {
                return self.lowerSliceWithBounds(base_node, try self.b.load64(idx.val, 0), try self.b.load64(idx.val, 8));
            }
            const start = self.tctx.lookupStructField(idx.ty, try self.ws.interner.intern(self.gpa, "start")) orelse return error.UnsupportedConstruct;
            const end = self.tctx.lookupStructField(idx.ty, try self.ws.interner.intern(self.gpa, "end")) orelse return error.UnsupportedConstruct;
            return self.lowerSliceWithBounds(base_node, try self.b.load64(idx.val, start.offset), try self.b.load64(idx.val, end.offset));
        }
        const addr = try self.lowerIndexAddrWithVal(base_node, try self.toScalar(idx));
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
        if (seg_len >= 2) {
            const owner_str = self.tokSlice(seg_toks[seg_len - 2]);
            const enum_ty_opt: ?TypeId = if (std.mem.eql(u8, owner_str, "Self") and self.self_ty < self.tctx.types.len and self.tctx.types.items(.tag)[self.self_ty] == .enum_ty)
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
                    const layout = self.tctx.layoutOf(ety);
                    const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                    try self.b.store64(slot, try self.b.constU64(vloc.discr), 0);
                    // Zero payload bytes before writing fields so padding is clean.
                    if (layout.size > 8) {
                        const z = try self.b.constU64(0);
                        var zoff: u32 = 8;
                        while (zoff + 8 <= layout.size) : (zoff += 8) try self.b.store64(slot, z, zoff);
                    }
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
            if (i == 0 and !has_hint and v.ty != typeck.TY_ERROR) {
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

    fn lowerArrayRepeat(self: *FnLowerer, val_node: NodeIndex, count_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        var elem_ty: TypeId = typeck.TY_ERROR;
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .array) {
            elem_ty = self.tctx.types.items(.a)[hint_ty];
        } else if (self.tctx.sliceElemType(hint_ty)) |se| {
            elem_ty = se;
        }
        const raw_count = typeck.evalConstU64(self.ws, self.res, self.file_id, count_node, &self.subst, 0) orelse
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
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, payload, typeck.TY_U64), .val = slot };
    }

    fn lowerWrite(self: *FnLowerer, destination: Val, data: Val) !Val {
        const slot = try self.emitEntryAlloca(16, 8);
        if (destination.kind == .slice) {
            _ = try self.b.call(try self.helper(.fs_write), .void, &.{ slot, destination.val, destination.len, data.val, data.len });
        } else {
            const fd = try self.b.load64(destination.val, 0);
            _ = try self.b.call(try self.helper(.fd_write_all), .void, &.{ slot, fd, data.val, data.len });
        }
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, typeck.TY_U64), .val = slot };
    }

    fn lowerCall(self: *FnLowerer, call_node: NodeIndex, callee_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const a = self.ast();
        const args = a.callArgs(call_node);
        if (a.nodes.items(.tag)[callee_node] != .expr_path) return error.UnsupportedConstruct;

        const segs = self.collectPathSegments(a.nodes.items(.lhs)[callee_node], a.nodes.items(.rhs)[callee_node]);
        if (segs.len == 0) return error.UnknownFunction;

        const last_str = self.tokSlice(segs.toks[segs.len - 1]);

        // 0. Invoking a local closure variable (`append(i, dst)`, `name_to_index(name)`, `matched(m)`)!
        if (segs.len == 1) {
            const sym = try self.ws.interner.intern(self.gpa, last_str);
            if (self.lookupLocal(sym)) |loc| {
                const deref_ty = self.tctx.derefAll(loc.ty);
                if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .closure_ty) {
                    const env_val = try self.readLocal(loc);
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
            if (std.mem.eql(u8, owner, "Vec") and (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "with_capacity"))) {
                var elem: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty) self.tctx.types.items(.a)[hint_ty] else typeck.TY_U8;
                if (owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt) {
                    // Reuse the type resolver for the turbofish token span.
                    var nodes = self.ast().nodes;
                    const saved = nodes.get(callee_node);
                    defer nodes.set(callee_node, saved);
                    nodes.items(.tag)[callee_node] = .ty_path;
                    nodes.items(.lhs)[callee_node] = owner_tok + 3;
                    const close = segs.toks[segs.len - 1] - 2;
                    nodes.items(.rhs)[callee_node] = close + @as(u32, @intFromBool(self.lexed().tokens.items(.tag)[close] == .shr));
                    elem = try withSyntax(self.ws, self.file_id, self.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, self.file_id, callee_node, &self.subst });
                    if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
                }
                const vec = try self.newVec(elem);
                if (args.len == 1) try self.reserveVec(vec, elem, try self.toScalar(try self.lowerExpr(args[0])));
                return vec;
            }
            if (std.mem.eql(u8, owner, "Box") and std.mem.eql(u8, last_str, "new") and args.len == 1) {
                const inner_hint: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .box_ty)
                    self.tctx.types.items(.a)[hint_ty]
                else
                    typeck.TY_ERROR;
                const iv = try self.lowerExprWithHint(args[0], inner_hint);
                const inner_ty = if (inner_hint != typeck.TY_ERROR) inner_hint else iv.ty;
                const layout = self.tctx.layoutOf(inner_ty);
                const heap_ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(@max(layout.size, 8))});
                try self.emitStoreTyped(heap_ptr, 0, inner_ty, iv);
                return .{ .kind = .scalar, .ty = try self.tctx.internBox(self.gpa, inner_ty), .val = heap_ptr };
            }
            if (std.mem.eql(u8, owner, "String")) {
                const string = try self.tctx.internString(self.gpa);
                if (std.mem.eql(u8, last_str, "new")) return self.newBuffer(string);
                if (args.len == 1 and std.mem.eql(u8, last_str, "from")) return self.copyBuffer(string, try self.lowerExpr(args[0]));
                if (args.len == 1 and std.mem.eql(u8, last_str, "from_utf8")) {
                    const vec = try self.lowerExprWithHint(args[0], try self.tctx.internVec(self.gpa, typeck.TY_U8));
                    const bytes = try self.coerceToByteSlice(vec);
                    const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ bytes.val, bytes.len });
                    const slot = try self.emitEntryAlloca(32, 8);
                    try self.b.store64(slot, try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0)), 0);
                    try self.b.store64(slot, try self.b.select(.u64, valid, bytes.val, try self.b.constU64(84)), 8);
                    try self.b.store64(slot, bytes.len, 16);
                    try self.b.store64(slot, try self.b.load64(vec.val, 16), 24);
                    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, string, typeck.TY_U64), .val = slot };
                }
            }
        }

        // 2b. `core::mem::size_of::<T>()` / `core::mem::align_of::<T>()` compile-time layout folding!
        if (args.len == 0 and (std.mem.eql(u8, last_str, "size_of") or std.mem.eql(u8, last_str, "align_of"))) {
            const c_end = a.nodes.items(.rhs)[callee_node];
            const last_tok = segs.toks[segs.len - 1];
            const tok_tags = self.lexed().tokens.items(.tag);
            var lt_pos: ?u32 = null;
            var k = last_tok + 1;
            while (k < c_end and k < tok_tags.len) : (k += 1) {
                if (tok_tags[k] == .lt) {
                    lt_pos = k;
                    break;
                }
            }
            if (lt_pos) |lt| {
                var nodes = self.ast().nodes;
                const saved = nodes.get(callee_node);
                defer nodes.set(callee_node, saved);
                nodes.items(.tag)[callee_node] = .ty_path;
                nodes.items(.lhs)[callee_node] = lt + 1;
                nodes.items(.rhs)[callee_node] = if (c_end > lt + 1) c_end - 1 else c_end;
                const target_ty = try withSyntax(self.ws, self.file_id, self.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, self.file_id, callee_node, &self.subst });
                const layout = self.tctx.layoutOf(target_ty);
                const val = if (std.mem.eql(u8, last_str, "size_of")) layout.size else layout.@"align";
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(val) };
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
            const utf8_fn = try ensureValidateUtf8Fn(self.gpa, self.out);
            const is_valid = try self.b.call(utf8_fn, .u64, &.{ bv.val, bv.len });
            const str_ref_ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            const res_ty = try self.tctx.internResult(self.gpa, str_ref_ty, typeck.TY_U64);
            const slot = try self.emitEntryAlloca(24, 8);
            // Result tag: 0 = Ok, 1 = Err
            const tag_v = try self.b.cmp(.cmp_eq, is_valid, try self.b.constU64(0));
            try self.b.store64(slot, tag_v, 0);
            try self.b.store64(slot, bv.val, 8);
            try self.b.store64(slot, bv.len, 16);
            return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
        }

        if (segs.len >= 2) {
            const ns = self.tokSlice(segs.toks[segs.len - 2]);
            if (std.mem.eql(u8, ns, "fs")) {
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
            if (args.len == 0 and std.mem.eql(u8, ns, "env") and std.mem.eql(u8, last_str, "args")) {
                const g = try self.b.globalAddr(0);
                const argc = try self.b.load64(g, 0);
                const argv = try self.b.load64(g, 8);
                return self.ioObject(&self.out.args_iter_ty, "__Args", &.{ "argc", "argv", "idx" }, &.{ argc, argv, try self.b.constU64(0) });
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

        // 7. Built-in `usize::from(x)` / `u64::from(x)` / `i64::from(x)` & `from_le_bytes` / `from_be_bytes`!
        if (segs.len >= 2 and args.len == 1) {
            const ty_name = self.tokSlice(segs.toks[segs.len - 2]);
            if (primitiveFromName(ty_name)) |pty| {
                if (std.mem.eql(u8, last_str, "from")) {
                    const v = try self.lowerExpr(args[0]);
                    if (self.tctx.isInt128(pty)) return self.widen(v, pty);
                    var s = try self.toScalar(v);
                    if (self.tctx.isSigned(v.ty) and self.tctx.isSigned(pty)) {
                        s = try self.signExtendFromType(s, v.ty);
                    }
                    return .{ .kind = .scalar, .ty = pty, .val = s };
                }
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
            const sym = try self.ws.interner.intern(self.gpa, last_str);
            if (self.res.lookupType(sym)) |type_item| {
                if (self.tctx.item_to_type.get(type_item)) |sty| {
                    if (self.tctx.types.items(.tag)[sty] == .struct_ty) {
                        const layout = self.tctx.layoutOf(sty);
                        const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                        for (args, 0..) |arg_node, idx| {
                            const floc = self.tctx.lookupStructFieldByIndex(sty, @intCast(idx)) orelse continue;
                            const av = try self.lowerExprWithHint(arg_node, floc.ty);
                            try self.emitStoreTyped(slot, floc.offset, floc.ty, av);
                        }
                        return .{ .kind = .agg_ptr, .ty = sty, .val = slot };
                    }
                }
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
                            var eval_args: [8]Val = undefined;
                            const n_ev = @min(args.len, 8);
                            for (0..n_ev) |ai| {
                                const pt = if (ai < vloc.payload_tys.len) vloc.payload_tys[ai] else typeck.TY_ERROR;
                                eval_args[ai] = try self.lowerExprWithHint(args[ai], pt);
                            }
                            return self.emitEnumVariant(ety, vloc, eval_args[0..n_ev]);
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
                    else if (self.res.lookupType(owner_sym)) |ti|
                        self.tctx.item_to_type.get(ti) orelse typeck.TY_ERROR
                    else
                        typeck.TY_ERROR;
                    return self.emitGenericItemCall(meth_item, owner_ty, null, args, null, hint_ty);
                }
                // Synthesized `#[derive(Default)]` `Type::default()` / `Self::default()`!
                if (args.len == 0 and std.mem.eql(u8, last_str, "default")) {
                    const owner_ty: TypeId = if (std.mem.eql(u8, owner_str, "Self"))
                        self.self_ty
                    else if (self.res.lookupType(owner_sym)) |ti|
                        self.tctx.item_to_type.get(ti) orelse typeck.TY_ERROR
                    else
                        typeck.TY_ERROR;
                    if (owner_ty != typeck.TY_ERROR) return self.emitDefaultValue(owner_ty);
                }
            }
        }

        // 11. Free function call (scoped via `use` imports first, then module/crate path, then global `fn_map`)!
        if (try self.resolveFreeFnItem(segs)) |fn_item| {
            return self.emitGenericItemCall(fn_item, typeck.TY_ERROR, null, args, null, hint_ty);
        }

        return error.UnknownFunction;
    }

    fn resolveFreeFnItem(self: *FnLowerer, segs: PathSegs) !?ItemId {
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
                if (self.res.crate_scopes.get(first_sym)) |cs| {
                    cur_scope = cs;
                    start_idx = 1;
                } else {
                    const my_scope = self.res.file_scopes.items[self.file_id];
                    if (self.res.lookupInScope(my_scope, first_sym)) |m_item| {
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
        var eval_args: [8]Val = undefined;
        var arg_tys: [8]TypeId = undefined;
        const n_args = @min(arg_nodes.len, 7);
        for (0..n_args) |i| {
            eval_args[i] = try self.lowerExpr(arg_nodes[i]);
            arg_tys[i] = eval_args[i].ty;
        }
        const ret_ty = try self.inferClosureRetType(closure_id, arg_tys[0..n_args], hint_ty);
        const callee_id = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, closure_id, arg_tys[0..n_args], ret_ty);
        return self.emitPreEvaluatedCall(callee_id, env_val, eval_args[0..n_args]);
    }

    /// Infers concrete return type of a monomorphized closure before creating its SSA `FnAbi`.
    fn inferClosureRetType(self: *FnLowerer, closure_id: u32, arg_tys: []const TypeId, hint_ty: TypeId) anyerror!TypeId {
        const crec = &self.out.closures.items[closure_id];
        const c_ast = crec.macro_ast orelse &self.ws.files.items(.ast)[crec.file_id];
        const cinfo = c_ast.closureInfo(crec.node);

        if (cinfo.ret_ty != parser.null_node) {
            return withSyntax(self.ws, crec.file_id, crec.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, crec.file_id, cinfo.ret_ty, &crec.subst });
        }
        if (hint_ty != typeck.TY_ERROR and hint_ty != typeck.TY_VOID) return hint_ty;

        return self.inferAstExprType(crec.file_id, cinfo.body, crec, arg_tys);
    }

    fn inferAstExprType(self: *FnLowerer, fi: FileId, node: NodeIndex, crec: *const ClosureRecord, arg_tys: []const TypeId) anyerror!TypeId {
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
                if (stmts.len == 0) return typeck.TY_VOID;
                const last = stmts[stmts.len - 1];
                if (a.nodes.items(.tag)[last] == .stmt_expr) {
                    return self.inferAstExprType(fi, a.nodes.items(.lhs)[last], crec, arg_tys);
                }
                return typeck.TY_VOID;
            },
            .expr_paren => return self.inferAstExprType(fi, lhs, crec, arg_tys),
            .expr_literal => {
                const tt = l.tokens.items(.tag)[main_tok];
                return switch (tt) {
                    .kw_true, .kw_false => typeck.TY_BOOL,
                    .byte_lit => typeck.TY_U8,
                    .byte_str_lit, .raw_byte_str_lit => typeck.TY_SLICE_U8,
                    .str_lit, .raw_str_lit => self.tctx.internRef(self.gpa, typeck.TY_STR, false),
                    else => typeck.TY_U64,
                };
            },
            .expr_binary => {
                const tt = l.tokens.items(.tag)[main_tok];
                return switch (tt) {
                    .eq_eq, .bang_eq, .lt, .lt_eq, .gt, .gt_eq, .amp_amp, .pipe_pipe => typeck.TY_BOOL,
                    else => self.inferAstExprType(fi, lhs, crec, arg_tys),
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
                            const ok_t = if (args.len >= 1) try self.inferAstExprType(fi, args[0], crec, arg_tys) else typeck.TY_VOID;
                            return self.tctx.internResult(self.gpa, ok_t, typeck.TY_VOID);
                        }
                        if (std.mem.eql(u8, last_nm, "Err")) {
                            const err_t = if (args.len >= 1) try self.inferAstExprType(fi, args[0], crec, arg_tys) else typeck.TY_VOID;
                            return self.tctx.internResult(self.gpa, typeck.TY_VOID, err_t);
                        }
                        if (std.mem.eql(u8, last_nm, "Some")) {
                            const in_t = if (args.len >= 1) try self.inferAstExprType(fi, args[0], crec, arg_tys) else typeck.TY_USIZE;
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
                                    return self.inferClosureRetType(inner_cid, arg_tys, typeck.TY_ERROR);
                                }
                            }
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
                const base_ty = try self.inferAstExprType(fi, lhs, crec, arg_tys);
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
                const t1 = try self.inferAstExprType(fi, elems[1], crec, arg_tys);
                if (elems.len >= 3 and elems[2] != parser.null_node) {
                    const t2 = try self.inferAstExprType(fi, elems[2], crec, arg_tys);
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
                if (items.len >= 2) {
                    return self.inferAstExprType(fi, a.nodes.items(.rhs)[items[1]], crec, arg_tys);
                }
                return typeck.TY_VOID;
            },
            .expr_path => {
                if (rhs > lhs) {
                    const nm = resolve.tokText(s, l, rhs - 1);
                    if (std.mem.eql(u8, nm, "None")) return self.tctx.internOption(self.gpa, typeck.TY_USIZE);
                    const nsym = try self.ws.interner.intern(self.gpa, nm);
                    for (crec.captures.items) |cf| {
                        if (cf.name == nsym) return cf.ty;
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
        const abi = computeFnAbiFromSpec(self.tctx, item, NONE, &spec);
        var eval_args: [8]Val = undefined;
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
        elements,
        chunks_exact: ValueId,
        windows: ValueId,
        split: struct { pred: NodeIndex, done: VarId },
    };

    const IterSpec = struct {
        source: Val,
        next_fn: ?ItemId = null,
        index: VarId,
        end: VarId,
        reverse: bool = false,
        borrow: bool = false,
        last: ?usize = null,
        mode: IterMode = .elements,
        flat_map_fn: ?NodeIndex = null,
    };

    const Adapter = struct {
        previous: ?usize,
        op: union(enum) { map: NodeIndex, filter: NodeIndex, copy: bool, enumerate: struct { counter: VarId, reverse: bool } },
    };

    const Consumer = union(enum) {
        next,
        count,
        sum,
        collect,
        body: struct { pat: NodeIndex, block: NodeIndex },
    };

    fn iteratorCounter(self: *FnLowerer) !VarId {
        const id = self.allocVarId();
        try self.b.writeVar(id, self.b.current_block, try self.b.constU64(0));
        return id;
    }

    fn iteratorSource(self: *FnLowerer, recv: Val, borrow: bool) !?IterSpec {
        const ty = self.tctx.derefAll(recv.ty);
        if (ty >= self.tctx.types.len) return null;
        var source = recv;
        var next_fn: ?ItemId = null;
        if (recv.kind != .slice) {
            switch (self.tctx.types.items(.tag)[ty]) {
                .array => source.len = try self.b.constU64(self.tctx.types.items(.b)[ty]),
                .vec_ty => {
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
        return .{ .source = source, .end = end, .index = try self.iteratorCounter(), .next_fn = next_fn, .borrow = borrow or ty != recv.ty or recv.kind == .slice };
    }

    fn iteratorMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex, hint: TypeId) anyerror!?Val {
        const eql = std.mem.eql;
        const previous = self.iterators.get(recv.val);
        const start = eql(u8, name, "iter") or eql(u8, name, "into_iter");
        const is_chunks = eql(u8, name, "chunks_exact") and args.len == 1;
        const is_windows = eql(u8, name, "windows") and args.len == 1;
        const is_split = eql(u8, name, "split") and args.len == 1;
        const is_flat_map = eql(u8, name, "flat_map") and args.len == 1;
        const consumer: ?Consumer = if (eql(u8, name, "count")) .count else if (eql(u8, name, "sum")) .sum else if (eql(u8, name, "collect")) .collect else if (previous != null and eql(u8, name, "next")) .next else null;
        const enumerate = eql(u8, name, "enumerate");
        const reverse = eql(u8, name, "rev");
        const copy = eql(u8, name, "copied") or eql(u8, name, "cloned");
        const map = eql(u8, name, "map");
        const filter = eql(u8, name, "filter");
        if (!start and !is_chunks and !is_windows and !is_split and !is_flat_map and consumer == null and !enumerate and !reverse and !copy and !map and !filter) return null;
        var spec = previous orelse (try self.iteratorSource(recv, eql(u8, name, "iter") or is_chunks or is_windows or is_split)) orelse return null;
        if (consumer) |c| return try self.consumeIterator(spec, c, hint);
        if (is_chunks) {
            const n_v = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, n_v, try self.b.constU64(0)));
            spec.mode = .{ .chunks_exact = n_v };
        } else if (is_windows) {
            const n_v = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, n_v, try self.b.constU64(0)));
            spec.mode = .{ .windows = n_v };
        } else if (is_split) {
            const done_v = self.allocVarId();
            try self.b.writeVar(done_v, self.b.current_block, try self.b.constU64(0));
            spec.mode = .{ .split = .{ .pred = args[0], .done = done_v } };
        } else if (is_flat_map) {
            spec.flat_map_fn = args[0];
        } else if (reverse) {
            if (spec.next_fn != null) return error.UnsupportedConstruct;
            spec.reverse = !spec.reverse;
        } else if (!start) {
            if ((map or filter) and args.len != 1) return error.UnsupportedConstruct;
            try self.adapters.append(self.gpa, .{
                .previous = spec.last,
                .op = if (enumerate) .{ .enumerate = .{ .counter = try self.iteratorCounter(), .reverse = spec.reverse } } else if (copy) .{ .copy = eql(u8, name, "cloned") } else if (map) .{ .map = args[0] } else .{ .filter = args[0] },
            });
            spec.last = self.adapters.items.len - 1;
        }
        // A local iterator carries its cursor in Braun variables. Its unique handle
        // identifies the source and immutable adapter chain during lowering.
        const marker = try self.emitEntryAlloca(8, 8);
        try self.b.store64(marker, try self.b.constU64(0), 0);
        try self.iterators.put(self.gpa, marker, spec);
        return Val{ .kind = .agg_ptr, .ty = try self.tctx.internTuple(self.gpa, &.{typeck.TY_USIZE}), .val = marker };
    }

    fn applyAdapters(self: *FnLowerer, spec: IterSpec, last: ?usize, input: Val, header: BlockId) anyerror!Val {
        const stage = self.adapters.items[last orelse return input];
        const item = try self.applyAdapters(spec, stage.previous, input, header);
        switch (stage.op) {
            .map => |node| return self.invokeInlineCallable(node, item, typeck.TY_ERROR),
            .copy => |clone| {
                const ty = self.tctx.derefType(item.ty);
                const value = try self.emitLoadTyped(item.val, 0, ty);
                if (clone) {
                    const tag = self.tctx.types.items(.tag)[ty];
                    if (tag == .vec_ty or tag == .string_ty) return self.copyBuffer(ty, value);
                    if (self.tctx.structNameSym(ty)) |owner| {
                        if (self.ws.interner.lookup("clone")) |sym| {
                            if (self.res.lookupMethodOrTraitDefault(owner, sym)) |method|
                                return self.emitGenericItemCall(method, ty, item, &.{}, null, typeck.TY_ERROR);
                        }
                    }
                }
                return value;
            },
            .filter => |node| {
                const layout = self.tctx.layoutOf(item.ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.emitStoreTyped(slot, 0, item.ty, item);
                const pred = try self.invokeInlineCallable(node, .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, item.ty, false), .val = slot }, typeck.TY_BOOL);
                const accepted = try self.b.createBlock();
                try self.b.branch(try self.toScalar(pred), accepted, header);
                self.b.switchToBlock(accepted);
                try self.b.sealBlock(accepted);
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
                const ty = try self.tctx.internTuple(self.gpa, &.{ typeck.TY_USIZE, item.ty });
                const layout = self.tctx.layoutOf(ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.b.store64(slot, i, 0);
                try self.emitStoreTyped(slot, std.mem.alignForward(u32, 8, self.tctx.layoutOf(item.ty).@"align"), item.ty, item);
                return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
            },
        }
    }

    fn consumeIterator(self: *FnLowerer, spec: IterSpec, consumer: Consumer, hint: TypeId) anyerror!Val {
        const header = try self.b.createBlock();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        const acc = try self.iteratorCounter();
        const acc_hi = if (consumer == .sum) try self.iteratorCounter() else NONE;
        var result: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        if (consumer == .collect) result = try self.newVec(typeck.TY_U8);
        try self.b.jump(header);
        self.b.switchToBlock(header);
        const sequence = spec.source;
        var item: Val = undefined;
        if (spec.next_fn) |next| {
            const opt = try self.emitGenericItemCall(next, self.tctx.derefAll(sequence.ty), sequence, &.{}, null, typeck.TY_ERROR);
            if (self.tctx.types.items(.tag)[opt.ty] != .option_ty) return error.UnsupportedConstruct;
            try self.b.branch(try self.b.load64(opt.val, 0), body, done);
            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            item = try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
        } else {
            const elem = self.tctx.sliceElemType(sequence.ty) orelse self.tctx.types.items(.a)[self.tctx.derefAll(sequence.ty)];
            const elem_stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
            const slice_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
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
                    const ptr = try self.b.gep(sequence.val, pos, elem_stride);
                    item = if (spec.borrow) .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, false), .val = ptr } else try self.emitLoadTyped(ptr, 0, elem);
                },
                .chunks_exact => |chunk_n| {
                    const i = try self.b.readVar(spec.index, header);
                    const end = try self.b.readVar(spec.end, header);
                    const rem = try self.b.sub(end, i);
                    const has = try self.b.bitAnd(try self.b.cmp(.cmp_ule, i, end), try self.b.cmp(.cmp_ule, chunk_n, rem));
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
                    const pred_v = try self.invokeInlineCallable(sp.pred, .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, false), .val = eptr }, typeck.TY_BOOL);
                    try self.b.branch(try self.toScalar(pred_v), hit_sep, scan_step);
                    self.b.switchToBlock(scan_step);
                    try self.b.sealBlock(scan_step);
                    try self.b.writeVar(cur_v, scan_step, try self.b.add(cur, try self.b.constU64(1)));
                    try self.b.jump(scan_hdr);
                    try self.b.sealBlock(scan_hdr);
                    self.b.switchToBlock(hit_sep);
                    try self.b.sealBlock(hit_sep);
                    try self.b.writeVar(seg_end_v, hit_sep, cur);
                    try self.b.writeVar(spec.index, hit_sep, try self.b.add(cur, try self.b.constU64(1)));
                    try self.b.jump(emit_blk);
                    self.b.switchToBlock(hit_end);
                    try self.b.sealBlock(hit_end);
                    try self.b.writeVar(seg_end_v, hit_end, end);
                    try self.b.writeVar(sp.done, hit_end, try self.b.constU64(1));
                    try self.b.jump(emit_blk);
                    self.b.switchToBlock(emit_blk);
                    try self.b.sealBlock(emit_blk);
                    const seg_end = try self.b.readVar(seg_end_v, emit_blk);
                    item = .{ .kind = .slice, .ty = slice_ty, .val = try self.b.gep(sequence.val, start_i, elem_stride), .len = try self.b.sub(seg_end, start_i) };
                },
            }
        }
        item = try self.applyAdapters(spec, spec.last, item, header);
        if (spec.flat_map_fn) |fm_node| {
            const sub_raw = try self.invokeInlineCallable(fm_node, item, typeck.TY_ERROR);
            const sub = try self.coerceToByteSlice(sub_raw);
            const sub_elem = self.tctx.sliceElemType(sub.ty) orelse typeck.TY_U8;
            const sub_stride = @max(@as(u32, 1), self.tctx.layoutOf(sub_elem).size);
            if (consumer == .collect) {
                result.ty = try self.tctx.internVec(self.gpa, sub_elem);
                try self.extendVec(result, sub);
            } else {
                const fm_hdr = try self.b.createBlock();
                const fm_body = try self.b.createBlock();
                const fm_done = try self.b.createBlock();
                const fi_v = self.allocVarId();
                try self.b.writeVar(fi_v, self.b.current_block, try self.b.constU64(0));
                try self.b.jump(fm_hdr);
                self.b.switchToBlock(fm_hdr);
                const fi = try self.b.readVar(fi_v, fm_hdr);
                try self.b.branch(try self.b.cmp(.cmp_ult, fi, sub.len), fm_body, fm_done);
                self.b.switchToBlock(fm_body);
                try self.b.sealBlock(fm_body);
                const sub_item = try self.emitLoadTyped(try self.b.gep(sub.val, fi, sub_stride), 0, sub_elem);
                switch (consumer) {
                    .body => |loop| {
                        const saved = self.locals.items.len;
                        defer self.locals.shrinkRetainingCapacity(saved);
                        try self.bindPattern(loop.pat, sub_item, sub_item.ty);
                        _ = try self.lowerBlock(loop.block);
                    },
                    .sum, .count => {
                        const value: Val = if (consumer == .count) .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(1) } else sub_item;
                        const total = try self.b.readVar(acc, self.b.current_block);
                        try self.b.writeVar(acc, self.b.current_block, try self.b.add(total, value.val));
                    },
                    else => {},
                }
                try self.b.writeVar(fi_v, self.b.current_block, try self.b.add(fi, try self.b.constU64(1)));
                try self.b.jump(fm_hdr);
                try self.b.sealBlock(fm_hdr);
                self.b.switchToBlock(fm_done);
                try self.b.sealBlock(fm_done);
            }
            if (!self.isTerminated()) try self.b.jump(header);
            try self.b.sealBlock(header);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            if (consumer == .count or consumer == .sum) {
                const ty = if (consumer == .count) typeck.TY_USIZE else if (self.tctx.isInt(hint)) hint else sub_elem;
                result = .{ .kind = .scalar, .ty = ty, .val = try self.b.readVar(acc, done) };
            }
            return result;
        }
        switch (consumer) {
            .body => |loop| {
                const saved = self.locals.items.len;
                defer self.locals.shrinkRetainingCapacity(saved);
                try self.bindPattern(loop.pat, item, item.ty);
                try self.loops.append(self.gpa, .{ .continue_blk = header, .break_blk = done, .break_var = null, .break_ty = typeck.TY_VOID, .has_break_val = false });
                defer _ = self.loops.pop();
                _ = try self.lowerBlock(loop.block);
            },
            .sum, .count => {
                const value: Val = if (consumer == .count) .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(1) } else if (self.tctx.derefType(item.ty) != item.ty) try self.emitLoadTyped(item.val, 0, self.tctx.derefType(item.ty)) else item;
                const total = try self.b.readVar(acc, self.b.current_block);
                if (value.kind == .int128) {
                    const hi = try self.b.readVar(acc_hi, self.b.current_block);
                    const sum = try self.wideBinary(.plus, pair128(value.ty, total, hi), value);
                    try self.b.writeVar(acc_hi, self.b.current_block, sum.len);
                }
                try self.b.writeVar(acc, self.b.current_block, try self.b.add(total, value.val));
            },
            .collect => {
                result.ty = try self.tctx.internVec(self.gpa, item.ty);
                try self.pushVec(result, item);
            },
            .next => {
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
        if (consumer == .count or consumer == .sum) {
            const ty = if (consumer == .count) typeck.TY_USIZE else if (self.tctx.isInt(hint)) hint else self.tctx.derefType(item.ty);
            result = .{ .kind = .scalar, .ty = ty, .val = try self.b.readVar(acc, done) };
            if (self.tctx.isInt128(ty)) result = pair128(ty, result.val, try self.b.readVar(acc_hi, done));
        }
        return result;
    }

    fn lowerMethodCall(self: *FnLowerer, call_node: NodeIndex, name_tok: u32, recv_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const meth_name = self.tokSlice(name_tok);
        const args = self.ast().methodCallArgs(call_node);

        // Evaluate receiver carefully: if it's an lvalue aggregate, preserve its address so `&mut self` mutates in place!
        const recv_hint: TypeId = if (std.mem.eql(u8, meth_name, "concat") and args.len == 0) blk: {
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
        if (self.tctx.isInt(recv.ty)) {
            if (try self.integerMethod(recv, meth_name, args)) |result| return result;
        }
        // Auto-deref `&int` receiver for methods like `w.to_le_bytes()` inside `.iter().flat_map(|w| w.to_le_bytes())`!
        const deref_int_ty = self.tctx.derefAll(recv.ty);
        if (deref_int_ty != recv.ty and self.tctx.isInt(deref_int_ty)) {
            const loaded_int = try self.emitLoadTyped(try self.toScalar(recv), 0, deref_int_ty);
            if (try self.integerMethod(loaded_int, meth_name, args)) |result| return result;
        }

        if (try self.iteratorMethod(recv, meth_name, args, hint_ty)) |result| return result;
        if (recv.kind == .dyn_obj) return self.emitDynCall(recv, meth_name, args);
        // Iterating over a slice of trait references yields &&dyn Trait.
        const pointee = self.tctx.derefType(recv.ty);
        if (recv.kind == .scalar and self.tctx.isFatDyn(pointee)) {
            return self.emitDynCall(try self.emitLoadTyped(recv.val, 0, pointee), meth_name, args);
        }

        const io_ty = self.tctx.derefAll(recv.ty);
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
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, typeck.TY_U64), .val = slot };
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "flush")) {
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, try self.b.constU64(0), 0);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, typeck.TY_U64), .val = slot };
            }
        }
        if (self.out.args_iter_ty == io_ty) {
            if (args.len == 0 and std.mem.eql(u8, meth_name, "count")) {
                const argc = try self.b.load64(recv.val, 0);
                const idx = try self.b.load64(recv.val, 16);
                const rem = try self.b.select(.u64, try self.b.cmp(.cmp_ult, idx, argc), try self.b.sub(argc, idx), try self.b.constU64(0));
                try self.b.store64(recv.val, argc, 16);
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = rem };
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "next")) {
                const str_ty = try self.tctx.internString(self.gpa);
                const opt_ty = try self.tctx.internOption(self.gpa, str_ty);
                const slot = try self.emitEntryAlloca(32, 8);
                _ = try self.b.call(try self.helper(.args_next), .void, &.{ slot, recv.val });
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
            if (args.len == 1 and std.mem.eql(u8, meth_name, "skip")) {
                const n = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
                const argc = try self.b.load64(recv.val, 0);
                const idx = try self.b.load64(recv.val, 16);
                const next_idx = try self.b.add(idx, n);
                const clamped = try self.b.select(.u64, try self.b.cmp(.cmp_ult, next_idx, argc), next_idx, argc);
                try self.b.store64(recv.val, clamped, 16);
                return recv;
            }
            if (args.len == 1 and std.mem.eql(u8, meth_name, "nth")) {
                const n = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
                const argc = try self.b.load64(recv.val, 0);
                const idx = try self.b.load64(recv.val, 16);
                const next_idx = try self.b.add(idx, n);
                const clamped = try self.b.select(.u64, try self.b.cmp(.cmp_ult, next_idx, argc), next_idx, argc);
                try self.b.store64(recv.val, clamped, 16);
                const str_ty = try self.tctx.internString(self.gpa);
                const opt_ty = try self.tctx.internOption(self.gpa, str_ty);
                const slot = try self.emitEntryAlloca(32, 8);
                _ = try self.b.call(try self.helper(.args_next), .void, &.{ slot, recv.val });
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "collect")) {
                const str_ty = try self.tctx.internString(self.gpa);
                const vec = try self.newVec(str_ty);
                const opt_slot = try self.emitEntryAlloca(32, 8);
                const hdr = try self.b.createBlock();
                const body = try self.b.createBlock();
                const done = try self.b.createBlock();
                try self.b.jump(hdr);
                self.b.switchToBlock(hdr);
                _ = try self.b.call(try self.helper(.args_next), .void, &.{ opt_slot, recv.val });
                try self.b.branch(try self.b.load64(opt_slot, 0), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const s_val = try self.emitLoadTyped(opt_slot, 8, str_ty);
                try self.pushVec(vec, s_val);
                try self.b.jump(hdr);
                try self.b.sealBlock(hdr);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                return vec;
            }
        }
        // `Range::contains(&x)` / `RangeInclusive::contains(&x)`!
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
            const ge_lo = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, lo, x_s);
            const le_hi = try self.b.cmp(if (inclusive) (if (signed) .cmp_le else .cmp_ule) else (if (signed) .cmp_lt else .cmp_ult), x_s, hi);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.bitAnd(ge_lo, le_hi) };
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
            (recv.kind == .slice or (io_ty < self.tctx.types.len and self.tctx.types.items(.tag)[io_ty] == .vec_ty and self.tctx.types.items(.a)[io_ty] == typeck.TY_U8)))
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
                if ((std.mem.eql(u8, meth_name, "starts_with") or std.mem.eql(u8, meth_name, "ends_with")) and args.len == 1) {
                    const sl = try self.coerceToByteSlice(recv);
                    const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                    const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                    const needle = try self.coerceToByteSlice(try self.lowerExprWithHint(args[0], sl.ty));
                    const is_end = std.mem.eql(u8, meth_name, "ends_with");
                    const long_enough = try self.b.cmp(.cmp_ule, needle.len, sl.len);
                    const cmp_blk = try self.b.createBlock();
                    const done_blk = try self.b.createBlock();
                    const res_v = self.allocVarId();
                    try self.b.writeVar(res_v, self.b.current_block, try self.b.constU64(0));
                    try self.b.branch(long_enough, cmp_blk, done_blk);
                    self.b.switchToBlock(cmp_blk);
                    try self.b.sealBlock(cmp_blk);
                    const sub_ptr = if (is_end) try self.b.gep(sl.val, try self.b.sub(sl.len, needle.len), stride) else sl.val;
                    const sub_sl = Val{ .kind = .slice, .ty = sl.ty, .val = sub_ptr, .len = needle.len };
                    try self.b.writeVar(res_v, self.b.current_block, try self.sequenceEq(sub_sl, needle));
                    try self.b.jump(done_blk);
                    self.b.switchToBlock(done_blk);
                    try self.b.sealBlock(done_blk);
                    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(res_v, done_blk) };
                }
                if (std.mem.eql(u8, meth_name, "copy_from_slice") and args.len == 1) {
                    const dst = try self.coerceToByteSlice(recv);
                    const src_sl = try self.coerceToByteSlice(try self.lowerExprWithHint(args[0], dst.ty));
                    try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, dst.len, src_sl.len));
                    const elem_ty = self.tctx.sliceElemType(dst.ty) orelse typeck.TY_U8;
                    const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                    const total_bytes = try self.b.mul(dst.len, try self.b.constU64(stride));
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
                    const bv = try self.b.load8(try self.b.gep(src_sl.val, cur, 1), 0);
                    try self.b.store8(try self.b.gep(dst.val, cur, 1), bv, 0);
                    try self.b.writeVar(iv, self.b.current_block, try self.b.add(cur, try self.b.constU64(1)));
                    try self.b.jump(hdr);
                    try self.b.sealBlock(hdr);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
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
            if (std.mem.eql(u8, meth_name, "parse") and args.len == 0) {
                const parse_fn = try ensureParseU32Fn(self.gpa, self.out);
                const res_ty = try self.tctx.internResult(self.gpa, typeck.TY_U32, typeck.TY_U64);
                const sret = try self.emitEntryAlloca(16, 8);
                _ = try self.b.call(parse_fn, .void, &.{ sret, recv.val, recv.len });
                return .{ .kind = .agg_ptr, .ty = res_ty, .val = sret };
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
        if ((string or recv.kind == .slice) and (std.mem.eql(u8, meth_name, "to_owned") or std.mem.eql(u8, meth_name, "to_string"))) {
            return self.copyBuffer(try self.tctx.internString(self.gpa), recv);
        }
        if (string or (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .vec_ty)) {
            const elem = self.bufferElem(deref_ty);
            if (std.mem.eql(u8, meth_name, "push") and args.len == 1) {
                const value = try self.lowerExprWithHint(args[0], elem);
                if (string and value.ty != typeck.TY_U8) {
                    try self.pushChar(recv, try self.toScalar(value));
                } else try self.pushVec(recv, value);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if ((std.mem.eql(u8, meth_name, "extend") or std.mem.eql(u8, meth_name, "extend_from_slice") or std.mem.eql(u8, meth_name, "push_str")) and args.len == 1) {
                const slice_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
                try self.extendVec(recv, try self.lowerExprWithHint(args[0], slice_ty));
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if (std.mem.eql(u8, meth_name, "len")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 8) };
            if (std.mem.eql(u8, meth_name, "is_empty")) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.load64(recv.val, 8), try self.b.constU64(0)) };
            if (std.mem.eql(u8, meth_name, "as_slice") or std.mem.eql(u8, meth_name, "as_mut_slice") or std.mem.eql(u8, meth_name, "as_bytes")) return self.coerceToByteSlice(recv);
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
            if (std.mem.eql(u8, meth_name, "unwrap_or") and args.len == 1) {
                return self.lowerOptionUnwrapOr(opt_ptr, inner_ty, args[0]);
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
            if (std.mem.eql(u8, meth_name, "ok") and args.len == 0) {
                const tag_v = try self.b.load64(res_ptr, 0);
                const is_ok = try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0));
                const opt_ty = try self.tctx.internOption(self.gpa, ok_ty);
                const layout = self.tctx.layoutOf(opt_ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.b.store64(slot, is_ok, 0);
                if (ok_ty != typeck.TY_VOID) {
                    const ok_v = try self.emitLoadTyped(res_ptr, 8, ok_ty);
                    try self.emitStoreTyped(slot, 8, ok_ty, ok_v);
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
            if (std.mem.eql(u8, meth_name, "map") and args.len == 1) {
                return self.lowerResultMap(res_ptr, ok_ty, err_ty, args[0], hint_ty);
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
        }

        // 8. Derived `.clone()` (deep-copies `Vec<u8>` backing storage; copies Copy/Clone structs & enums)!
        if (std.mem.eql(u8, meth_name, "clone") and args.len == 0) {
            if (self.tctx.isAggregate(deref_ty)) {
                const layout = self.tctx.layoutOf(deref_ty);
                const copy_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.emitCopyBytes(copy_slot, try self.toScalar(recv), layout.size);
                return .{ .kind = .agg_ptr, .ty = deref_ty, .val = copy_slot };
            }
            return recv;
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
        if (ty >= self.tctx.types.len) return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(0) };
        switch (self.tctx.types.items(.tag)[ty]) {
            .prim => return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(0) },
            .option_ty => return self.emitOptionNone(ty),
            .vec_ty => return self.newVec(self.tctx.types.items(.a)[ty]),
            .string_ty => return self.newBuffer(ty),
            .enum_ty => {
                const eid = self.tctx.types.items(.a)[ty];
                const v_start = self.tctx.enums.items(.variant_start)[eid];
                const v_count = self.tctx.enums.items(.variant_count)[eid];
                const def_idx = @min(self.tctx.enums.items(.default_variant_idx)[eid], if (v_count > 0) v_count - 1 else 0);
                const vi = v_start + def_idx;
                const discr = self.tctx.enum_variants.items(.discr)[vi];
                const vloc = typeck.EnumVariantLoc{ .index = def_idx, .discr = discr, .payload_tys = &.{} };
                return self.emitEnumVariant(ty, vloc, &.{});
            },
            .struct_ty => {
                // If the struct has an explicit `Default::default()` impl, prefer it!
                if (self.tctx.structNameSym(ty)) |osym| {
                    if (self.ws.interner.lookup("default")) |dsym| {
                        if (self.res.lookupMethod(osym, dsym)) |meth_item| {
                            return self.emitGenericItemCall(meth_item, ty, null, &.{}, null, ty);
                        }
                    }
                }
                const layout = self.tctx.layoutOf(ty);
                const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                const sid = self.tctx.types.items(.a)[ty];
                const f_start = self.tctx.structs.items(.field_start)[sid];
                const f_len = self.tctx.structs.items(.field_len)[sid];
                for (0..f_len) |idx| {
                    const fi = f_start + idx;
                    const foff = self.tctx.fields.items(.offset)[fi];
                    const fty = self.tctx.fields.items(.ty)[fi];
                    const fv = try self.emitDefaultValue(fty);
                    try self.emitStoreTyped(slot, foff, fty, fv);
                }
                return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
            },
            else => return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(0) },
        }
    }

    /// Evaluates an inline callable argument (closure `|x| ...`, named fn `is_valid_cap_letter`,
    /// or enum variant constructor `LineMatchKind::Confirmed`) with a single `arg_val`!
    fn invokeInlineCallable(self: *FnLowerer, fn_node: NodeIndex, arg_val: Val, hint_ty: TypeId) anyerror!Val {
        const a = self.ast();
        const tag = a.nodes.items(.tag)[fn_node];
        if (tag == .expr_closure) {
            const cinfo = a.closureInfo(fn_node);
            const saved_locals = self.locals.items.len;
            defer self.locals.shrinkRetainingCapacity(saved_locals);
            if (cinfo.param_count >= 1) {
                const pat = cinfo.param_pairs[0];
                const pty_node = cinfo.param_pairs[1];
                const decl_ty: TypeId = if (pty_node != parser.null_node)
                    try withSyntax(self.ws, self.file_id, self.macro_ast, resolveLowerType, .{ self.gpa, self.ws, self.res, self.tctx, self.file_id, pty_node, &self.subst })
                else
                    arg_val.ty;
                try self.bindPattern(pat, arg_val, decl_ty);
            }
            return self.lowerExprWithHint(cinfo.body, hint_ty);
        }
        if (tag == .expr_path) {
            const segs = self.collectPathSegments(a.nodes.items(.lhs)[fn_node], a.nodes.items(.rhs)[fn_node]);
            if (segs.len >= 2) {
                // Enum variant constructor `LineMatchKind::Confirmed` passed as fn!
                const enum_sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 2]));
                if (self.res.lookupType(enum_sym)) |ti| {
                    if (self.tctx.item_to_type.get(ti)) |ety| {
                        if (ety < self.tctx.types.len and self.tctx.types.items(.tag)[ety] == .enum_ty) {
                            const var_sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 1]));
                            if (self.tctx.lookupEnumVariant(ety, var_sym)) |vloc| {
                                return self.emitEnumVariant(ety, vloc, &.{arg_val});
                            }
                        }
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
                        const ret_ty = try self.inferClosureRetType(cid, &.{arg_val.ty}, hint_ty);
                        const callee_id = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, cid, &.{arg_val.ty}, ret_ty);
                        return self.emitPreEvaluatedCall(callee_id, env_v, &.{arg_val});
                    }
                }
            }
            if (try self.resolveFreeFnItem(segs)) |fn_item| {
                const callee_id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, fn_item, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
                return self.emitPreEvaluatedCall(callee_id, null, &.{arg_val});
            }
        }
        return error.UnsupportedConstruct;
    }

    fn lowerOptionUnwrapOr(self: *FnLowerer, opt_ptr: ValueId, inner_ty: TypeId, def_node: NodeIndex) anyerror!Val {
        // Rust `Option::unwrap_or` evaluates `default` eagerly before branching on `Some`/`None`.
        const def_val = try self.lowerExprWithHint(def_node, inner_ty);
        if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        const tag_v = try self.b.load64(opt_ptr, 0);
        const some_blk = try self.b.createBlock();
        const none_blk = try self.b.createBlock();
        const merge_blk = try self.b.createBlock();
        const res_var = self.allocVarId();
        const res_len_var = self.allocVarId();
        var agg_slot: ValueId = NONE;
        if (self.tctx.isAggregate(inner_ty)) {
            const layout = self.tctx.layoutOf(inner_ty);
            agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        }
        try self.b.branch(tag_v, some_blk, none_blk);

        self.b.switchToBlock(some_blk);
        try self.b.sealBlock(some_blk);
        const some_val = try self.emitLoadTyped(opt_ptr, 8, inner_ty);
        if (agg_slot != NONE) {
            try self.emitStoreTyped(agg_slot, 0, inner_ty, some_val);
        } else if (isPairKind(some_val.kind)) {
            try self.b.writeVar(res_var, self.b.current_block, some_val.val);
            try self.b.writeVar(res_len_var, self.b.current_block, some_val.len);
        } else {
            try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(some_val));
        }
        try self.b.jump(merge_blk);

        self.b.switchToBlock(none_blk);
        try self.b.sealBlock(none_blk);
        if (agg_slot != NONE) {
            try self.emitStoreTyped(agg_slot, 0, inner_ty, def_val);
        } else if (isPairKind(def_val.kind)) {
            try self.b.writeVar(res_var, self.b.current_block, def_val.val);
            try self.b.writeVar(res_len_var, self.b.current_block, def_val.len);
        } else {
            try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(def_val));
        }
        try self.b.jump(merge_blk);

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);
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

    fn lowerResultMap(self: *FnLowerer, res_ptr: ValueId, ok_ty: TypeId, err_ty: TypeId, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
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
        const mapped = try self.invokeInlineCallable(fn_node, payload, out_ok_hint);
        const out_res_ty = try self.tctx.internResult(self.gpa, mapped.ty, err_ty);
        const layout = self.tctx.layoutOf(out_res_ty);
        const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        if (!self.isTerminated()) {
            try self.b.store64(out_slot, try self.b.constU64(0), 0);
            if (mapped.ty != typeck.TY_VOID) {
                try self.emitStoreTyped(out_slot, 8, mapped.ty, mapped);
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

    /// Monomorphizes & calls a function/method item (handling generic type params `<A, N>`,
    /// const generics `<const N: usize>`, AND `impl Fn(...)` parameters!).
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

        // Fast path: non-generic function/method with no `impl Trait` params!
        if (gparams.len == 0 and !has_impl_trait) {
            const callee_id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item_id, self_ty, @splat(typeck.TY_ERROR));
            return self.emitDirectCall(callee_id, self_recv, arg_nodes);
        }

        var eval_args: [8]Val = undefined;
        const n_args = @min(arg_nodes.len, 8);
        for (0..n_args) |ai| {
            eval_args[ai] = try self.lowerExpr(arg_nodes[ai]);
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
        var arg_cursor: usize = 0;
        for (finfo.params) |pnode| {
            const p_lhs = target_ast.nodes.items(.lhs)[pnode];
            const p_rhs = target_ast.nodes.items(.rhs)[pnode];
            if (p_lhs == parser.null_node) continue; // skip `self`
            if (arg_cursor >= n_args) break;
            const actual_ty = eval_args[arg_cursor].ty;
            arg_cursor += 1;
            if (p_rhs != parser.null_node and target_ast.nodes.items(.tag)[p_rhs] == .ty_impl_trait) {
                if (impl_trait_cursor < 4) {
                    type_args[impl_trait_cursor] = actual_ty;
                    impl_trait_cursor += 1;
                }
            } else if (p_rhs != parser.null_node and target_ast.nodes.items(.tag)[p_rhs] == .ty_path) {
                const ps = target_ast.nodes.items(.lhs)[p_rhs];
                const pe = target_ast.nodes.items(.rhs)[p_rhs];
                if (pe > ps) {
                    const ptxt = resolve.tokText(self.ws.files.items(.src)[fi], &self.ws.files.items(.lexed)[fi], pe - 1);
                    const psym = try self.ws.interner.intern(self.gpa, ptxt);
                    var t_i: usize = 0;
                    for (0..gparams.len) |gi| {
                        if (gparams.is_const[gi]) continue;
                        if (gparams.syms[gi] == psym and t_i < 4) {
                            type_args[t_i] = actual_ty;
                        }
                        t_i += 1;
                    }
                }
            }
        }

        const callee_id = try ensureMonoFnWithConsts(self.gpa, self.ws, self.res, self.tctx, self.out, item_id, self_ty, type_args, const_args);
        return self.emitPreEvaluatedCall(callee_id, self_recv, eval_args[0..n_args]);
    }

    fn emitDirectCall(self: *FnLowerer, callee_id: FnId, self_recv: ?Val, arg_nodes: []const NodeIndex) anyerror!Val {
        const spec = self.out.fn_specs.items[callee_id];
        var eval_args: [8]Val = undefined;
        var n_eval: usize = 0;

        var arg_idx: usize = 0;
        for (spec.params[0..spec.param_len]) |p| {
            if (p.is_self) continue;
            if (arg_idx >= arg_nodes.len) break;
            eval_args[n_eval] = try self.lowerExprWithHint(arg_nodes[arg_idx], p.ty);
            n_eval += 1;
            arg_idx += 1;
        }
        return self.emitPreEvaluatedCall(callee_id, self_recv, eval_args[0..n_eval]);
    }

    fn emitPreEvaluatedCall(self: *FnLowerer, callee_id: FnId, self_recv: ?Val, eval_args: []const Val) anyerror!Val {
        return self.emitAbiCall(self.out.fn_specs.items[callee_id], self.out.fn_abis.items[callee_id], null, self_recv, eval_args);
    }

    fn emitAbiCall(self: *FnLowerer, spec: MonoFnSpec, callee_abi: FnAbi, indirect: ?ValueId, self_recv: ?Val, eval_args: []const Val) anyerror!Val {
        var call_args: [8]ValueId = undefined;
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
                if (n_args + 2 > 8) return error.TooManyParams;
                const sl = if (self.tctx.isFatSlice(p.ty) and v.kind != .slice)
                    try self.coerceToByteSlice(v)
                else
                    try self.coercePair(v, p.ty);
                if (!isPairKind(sl.kind)) return error.UnsupportedConstruct;
                call_args[n_args] = sl.val;
                call_args[n_args + 1] = sl.len;
                n_args += 2;
            } else if (self.tctx.isAggregate(p.ty) and !p.self_is_ref) {
                if (n_args + 1 > 8) return error.TooManyParams;
                const layout = self.tctx.layoutOf(p.ty);
                const copy_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                try self.emitStoreTyped(copy_slot, 0, p.ty, v);
                call_args[n_args] = copy_slot;
                n_args += 1;
            } else {
                if (n_args + 1 > 8) return error.TooManyParams;
                call_args[n_args] = try self.toScalar(v);
                n_args += 1;
            }
        }

        const ret_v = if (indirect) |addr|
            try self.b.callIndirect(addr, callee_abi.ssa_ret_type, call_args[0..n_args])
        else
            try self.b.call(callee_abi.fn_id, callee_abi.ssa_ret_type, call_args[0..n_args]);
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
                    if (self.tctx.lookupEnumVariant(sty, sym)) |vloc| {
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
                        return try self.emitValueEq(scrut, cv);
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
                                    return try self.emitValueEq(scrut, cv);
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
                if (sty_tag == .option_ty and std.mem.eql(u8, vname, "Some")) {
                    const tag_v = try self.b.load64(try self.toScalar(scrut), 0);
                    var cond = try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0));
                    if (inner_pats.len > 0) {
                        const in_ty = self.tctx.types.items(.a)[sty];
                        const in_v = try self.emitLoadTyped(try self.toScalar(scrut), 8, in_ty);
                        if (try self.emitPatCondition(inner_pats[0], in_v)) |ic| {
                            cond = try self.b.bitAnd(cond, ic);
                        }
                    }
                    return cond;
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
                        // Promote each newly bound scalar var to a shared Braun VarId across both arms.
                        var shared_vars: [8]LocalBinding = undefined;
                        const n_b = @min(l_added.len, 8);
                        for (0..n_b) |bi| {
                            shared_vars[bi] = l_added[bi];
                            if (l_added[bi].kind == .scalar_var) {
                                const sv = self.allocVarId();
                                try self.b.writeVar(sv, self.b.current_block, try self.b.readVar(l_added[bi].slot_a, self.b.current_block));
                                shared_vars[bi].slot_a = sv;
                            }
                        }
                        try self.b.jump(m_blk);
                        self.locals.shrinkRetainingCapacity(saved);
                        self.b.switchToBlock(r_blk);
                        try self.b.sealBlock(r_blk);
                        try self.bindPattern(rhs, val, declared_ty);
                        for (0..n_b) |bi| {
                            if (shared_vars[bi].kind == .scalar_var) {
                                if (self.lookupLocal(shared_vars[bi].name)) |rl| {
                                    const rv = try self.toScalar(try self.readLocal(rl));
                                    try self.b.writeVar(shared_vars[bi].slot_a, self.b.current_block, rv);
                                }
                            }
                        }
                        try self.b.jump(m_blk);
                        self.locals.shrinkRetainingCapacity(saved);
                        self.b.switchToBlock(m_blk);
                        try self.b.sealBlock(m_blk);
                        for (0..n_b) |bi| try self.locals.append(self.gpa, shared_vars[bi]);
                    } else {
                        try self.bindPattern(lhs, val, declared_ty);
                    }
                }
            },
            .pat_tuple => {
                if (sty_tag != .tuple) return error.UnsupportedConstruct;
                for (a.extra_data.items[lhs..rhs], 0..) |pat, i| {
                    if (a.nodes.items(.tag)[pat] == .pat_rest) break;
                    const field = self.tupleField(sty, @intCast(i)) orelse return error.UnsupportedConstruct;
                    try self.bindPayloadPattern(pat, val.val, field.offset, field.ty);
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
        const arms = items[1..];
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
                if (el_e > el_s and a.nodes.items(.tag)[a.extra_data.items[el_s]] == .expr_array) {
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
        if (!vector and !plain and !ne and !eql(u8, assertion, "assert_eq"))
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

        if (vector) {
            const elem_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                typeck.TY_ERROR;
            if (args.len == 0) return self.newVec(if (elem_hint == typeck.TY_ERROR) typeck.TY_U8 else elem_hint);
            const value = try self.lowerExprWithHint(args[0], elem_hint);
            const elem = if (elem_hint == typeck.TY_ERROR) value.ty else elem_hint;
            const vec = try self.newVec(elem);
            if (parsed.is_repeat) {
                const count = try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_USIZE));
                try self.reserveVec(vec, elem, count);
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
                    try self.pushVec(vec, try self.cloneElement(elem, value));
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
        const cond = if (plain) try self.toScalar(left) else try self.emitValueEq(left, right);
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
// AST Pre-Scan for Closure Captures
// ============================================================================

fn collectClosureCapturedVarsInBody(
    gpa: Allocator,
    ws: *workspace.Workspace,
    file_id: FileId,
    ast: *const parser.Ast,
    body_node: NodeIndex,
    out: *std.AutoHashMapUnmanaged(SymId, void),
) Allocator.Error!void {
    if (body_node == parser.null_node) return;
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

fn buildParamIrTypes(tctx: *const typeck.TypeContext, spec: *const MonoFnSpec, abi: FnAbi) ![8]IrType {
    var param_ir_types: [8]IrType = @splat(.void);
    var p_idx: usize = 0;
    if (abi.has_sret) {
        param_ir_types[p_idx] = .ptr;
        p_idx += 1;
    }
    for (spec.params[0..spec.param_len]) |p| {
        if (p.ty == typeck.TY_VOID) continue;
        if (isPairType(tctx, p.ty)) {
            if (p_idx + 2 > 8) return error.TooManyParams;
            param_ir_types[p_idx] = if (tctx.isInt128(p.ty)) .u64 else .ptr;
            param_ir_types[p_idx + 1] = if (tctx.isFatDyn(p.ty)) .ptr else .u64;
            p_idx += 2;
        } else {
            if (p_idx + 1 > 8) return error.TooManyParams;
            param_ir_types[p_idx] = if (isPtrType(tctx, p.ty) or tctx.isAggregate(p.ty)) .ptr else .u64;
            p_idx += 1;
        }
    }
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
    const param_ir_types = try buildParamIrTypes(tctx, &spec, abi);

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
        .b = try ssa.SsaBuilder.init(gpa, ws.interner.get(name_sym), param_ir_types[0..abi.ssa_param_count], abi.ssa_ret_type),
        .alloca_blk = 0,
        .body_entry = 1,
    };
    defer lowerer.deinit();

    const finfo = lowerer.ast().fnInfo(node);
    try collectClosureCapturedVarsInBody(gpa, ws, fi, lowerer.ast(), finfo.body, &lowerer.closure_captured);

    const alloca_blk = try lowerer.b.createBlock();
    const body_entry = try lowerer.b.createBlock();
    lowerer.alloca_blk = alloca_blk;
    lowerer.body_entry = body_entry;
    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.sealBlock(alloca_blk);

    var ssa_p: u8 = 0;
    if (abi.has_sret) {
        lowerer.sret_ptr = try lowerer.b.param(ssa_p);
        ssa_p += 1;
    }
    for (spec.params[0..spec.param_len]) |p| {
        if (p.ty == typeck.TY_VOID) continue;
        const flags = if (p.pat_node != parser.null_node and lowerer.ast().nodes.items(.tag)[p.pat_node] == .pat_ident) lowerer.ast().nodes.items(.rhs)[p.pat_node] else parser.null_node;
        const needs_slot = lowerer.closure_captured.contains(p.name) or (flags != parser.null_node and flags & 1 != 0);
        if (isPairType(tctx, p.ty)) {
            const p_val = try lowerer.b.param(ssa_p);
            const l_val = try lowerer.b.param(ssa_p + 1);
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
            const p_val = try lowerer.b.param(ssa_p);
            ssa_p += 1;
            try lowerer.locals.append(gpa, .{ .name = p.name, .kind = .agg_slot, .ty = p.ty, .slot_a = p_val });
        } else {
            const p_val = try lowerer.b.param(ssa_p);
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

    lowerer.b.switchToBlock(body_entry);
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
    const param_ir_types = try buildParamIrTypes(tctx, &spec, abi);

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
        .b = try ssa.SsaBuilder.init(gpa, "__blaze_closure", param_ir_types[0..abi.ssa_param_count], abi.ssa_ret_type),
        .alloca_blk = 0,
        .body_entry = 1,
    };
    defer lowerer.deinit();

    lowerer.macro_ast = crec.macro_ast;
    const cinfo = lowerer.ast().closureInfo(crec.node);
    try collectClosureCapturedVarsInBody(gpa, ws, fi, lowerer.ast(), cinfo.body, &lowerer.closure_captured);

    const alloca_blk = try lowerer.b.createBlock();
    const body_entry = try lowerer.b.createBlock();
    lowerer.alloca_blk = alloca_blk;
    lowerer.body_entry = body_entry;
    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.sealBlock(alloca_blk);

    // Materialize ALL incoming SSA params first (contiguous at entry before any env loads).
    var ssa_p: u8 = 0;
    if (abi.has_sret) {
        lowerer.sret_ptr = try lowerer.b.param(ssa_p);
        ssa_p += 1;
    }

    // Param 0 is always `env_ptr` pointing to the stack-allocated closure environment struct!
    const env_ptr = try lowerer.b.param(ssa_p);
    ssa_p += 1;

    var explicit_p_a: [8]ValueId = @splat(NONE);
    var explicit_p_b: [8]ValueId = @splat(NONE);
    for (spec.params[1..spec.param_len], 0..) |p, pi| {
        if (p.ty == typeck.TY_VOID) continue;
        if (isPairType(tctx, p.ty)) {
            explicit_p_a[pi] = try lowerer.b.param(ssa_p);
            explicit_p_b[pi] = try lowerer.b.param(ssa_p + 1);
            ssa_p += 2;
        } else {
            explicit_p_a[pi] = try lowerer.b.param(ssa_p);
            ssa_p += 1;
        }
    }

    // Materialize captured outer variables from `env_ptr` into `lowerer.locals`.
    for (crec.captures.items) |cf| {
        if (cf.by_slot_ptr) {
            const slot_ptr = try lowerer.b.load64(env_ptr, cf.field_offset);
            const lkind: LocalKind = if (cf.is_pair) pairLocal(tctx, cf.ty, true) else if (tctx.isAggregate(cf.ty)) .agg_slot else .scalar_slot;
            try lowerer.locals.append(gpa, .{ .name = cf.name, .kind = lkind, .ty = cf.ty, .slot_a = slot_ptr });
        } else if (cf.is_pair) {
            const pv = try lowerer.b.load64(env_ptr, cf.field_offset);
            const lv = try lowerer.b.load64(env_ptr, cf.field_offset + 8);
            const pvar = lowerer.allocVarId();
            const lvar = lowerer.allocVarId();
            try lowerer.b.writeVar(pvar, alloca_blk, pv);
            try lowerer.b.writeVar(lvar, alloca_blk, lv);
            try lowerer.locals.append(gpa, .{ .name = cf.name, .kind = pairLocal(tctx, cf.ty, false), .ty = cf.ty, .slot_a = pvar, .slot_b = lvar });
        } else {
            const sv = try lowerer.b.load64(env_ptr, cf.field_offset);
            const vid = lowerer.allocVarId();
            try lowerer.b.writeVar(vid, alloca_blk, sv);
            try lowerer.locals.append(gpa, .{ .name = cf.name, .kind = .scalar_var, .ty = cf.ty, .slot_a = vid });
        }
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
        \\    assert_eq!(std::env::args().count(), 0);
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
        \\#[test] fn check_vectors() {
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
