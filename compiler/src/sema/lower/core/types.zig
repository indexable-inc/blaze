const lower = @import("../../lower.zig");
const demand_lower = @import("../demand_lower.zig");
const std = lower.std;
const Allocator = lower.Allocator;
const parser = lower.parser;
const ssa = lower.ssa;
const workspace = lower.workspace;
const resolve = lower.resolve;
const typeck = lower.typeck;
const SymId = lower.SymId;
const ItemId = lower.ItemId;
const FileId = lower.FileId;
const NodeIndex = lower.NodeIndex;
const TypeId = lower.TypeId;
const ValueId = lower.ValueId;
const BlockId = lower.BlockId;
const FnId = lower.FnId;
const VarId = lower.VarId;
const IrType = lower.IrType;
const NONE = lower.NONE;

pub const LowerMode = enum {
    native,
    sfi,
};

pub const Diagnostic = typeck.Diagnostic;
pub const writeJsonDiagnostic = typeck.writeJsonDiagnostic;

pub const LowerOptions = struct {
    guest_env: ?*const std.process.Environ.Map = null,
    jobs: u32 = 0,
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

pub const ClosureAbi = enum { environment, owned_environment, function_pointer };

pub const ClosureCallKey = struct {
    abi: ClosureAbi,
    closure_id: u32,
    arg_tys: [4]TypeId = @splat(typeck.TY_ERROR),
    ret_ty: TypeId = typeck.TY_VOID,
};

pub const MonoParamSpec = struct {
    generic: SymId = .empty,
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
    closure_abi: ClosureAbi = .environment,
    params: [max_params]MonoParamSpec = undefined,
    param_len: u8 = 0,
    ret_ty: TypeId = typeck.TY_VOID,

    // The unused tail of the fixed parameter array is undefined. Avoid
    // moving it through worker scratch, publication and serial snapshots.
    pub fn copyTo(self: *const MonoFnSpec, dest: *MonoFnSpec) void {
        inline for (comptime std.meta.fieldNames(MonoFnSpec)) |field| {
            if (comptime !std.mem.eql(u8, field, "params")) @field(dest, field) = @field(self, field);
        }
        @memcpy(dest.params[0..self.param_len], self.params[0..self.param_len]);
    }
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
    pub const published: FnId = 1 << 31;
    pub const StructuralKey = struct { op: StructuralOp, ty: TypeId };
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
    wave_parent: ?*const LoweredModule = null,
    array_methods_start: usize = 0,
    body_scan_cache: std.AutoHashMapUnmanaged(ItemId, BodyScanSlice) = .empty,
    body_scan_syms: std.ArrayListUnmanaged(SymId) = .empty,
    bound_methods: std.AutoHashMapUnmanaged(@import("../../trait_index.zig").BoundGoal, ItemId) = .empty,
    selected_methods: std.AutoHashMapUnmanaged(@import("../../trait_index.zig").MethodGoal, ItemId) = .empty,
    fast_mono_cache: std.AutoHashMapUnmanaged(u64, FnId) = .empty,
    diagnostics: std.ArrayListUnmanaged(Diagnostic) = .empty,
    diag_strings: std.ArrayListUnmanaged([]u8) = .empty,
    reported_single: bool = false,

    into_iter_items: std.AutoHashMapUnmanaged(struct { file: FileId, node: NodeIndex }, ItemId) = .empty,

    // Parsed once per reached declaration, shared by its specializations.
    // The retained syntax trees are owned by macro_asts.
    parsed_bodies: std.AutoHashMapUnmanaged(ItemId, struct { tree: *parser.Ast, block: NodeIndex }) = .empty,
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
    structural_fns: std.AutoHashMapUnmanaged(StructuralKey, FnId) = .empty,
    closure_fn_map: std.AutoHashMapUnmanaged(ClosureCallKey, FnId) = .empty,
    closures: std.ArrayListUnmanaged(ClosureRecord) = .empty,
    work_queue: std.ArrayListUnmanaged(FnId) = .empty,

    // Global word 24 points to a zero-filled arena shared by all statics.
    static_offsets: std.AutoHashMapUnmanaged(ItemId, StaticSlot) = .empty,
    getter_names: std.ArrayListUnmanaged([]u8) = .empty,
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

    pub fn prepareClosure(self: *LoweredModule, gpa: Allocator) !void {
        const parent = self.wave_parent orelse return;
        if (self.closures.items.ptr == parent.closures.items.ptr) self.closures = try parent.closures.clone(gpa);
    }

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
        for (self.getter_names.items) |name| gpa.free(name);
        self.getter_names.deinit(gpa);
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
        self.parsed_bodies.deinit(gpa);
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
        self.bound_methods.deinit(gpa);
        self.selected_methods.deinit(gpa);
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
    generic: SymId = .empty,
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

pub fn isPtrType(tctx: *const typeck.TypeContext, ty: TypeId) bool {
    if (ty >= tctx.types.len) return false;
    return switch (tctx.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .box_ty => !isPairType(tctx, ty),
        else => false,
    };
}

pub const TestPath = struct { offset: u32, len: u32 };
