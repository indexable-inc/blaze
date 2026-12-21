const std = @import("std");
const cas = @import("../../cas.zig");
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const generics_mod = @import("generics.zig");
const GenericParamList = generics_mod.GenericParamList;

pub const SymId = cas.SymId;
pub const ItemId = resolve.ItemId;
pub const FileId = workspace.FileId;
pub const NodeIndex = parser.NodeIndex;
pub const TypeId = u32;

pub const dir_entry_size = 48;
pub const MetadataField = enum(u32) {
    mode = 0,
    size = 8,
    atime = 16,
    mtime = 32,
    dev = 64,
    ino = 72,
    nlink = 80,
    uid = 88,
    gid = 96,
    rdev = 104,
    ctime = 112,
    blksize = 120,
    blocks = 128,

    pub fn ty(field: MetadataField) TypeId {
        return switch (field) {
            .mode, .uid, .gid => TY_U32,
            .atime, .mtime, .ctime => TY_I64,
            .size, .dev, .ino, .nlink, .rdev, .blksize, .blocks => TY_U64,
        };
    }
};
pub const NONE: u32 = std.math.maxInt(u32);

// Pre-interned canonical primitive TypeIds.
pub const TY_VOID: TypeId = 0; // ()
pub const TY_NEVER: TypeId = 1; // !
pub const TY_BOOL: TypeId = 2; // bool
pub const TY_U8: TypeId = 3;
pub const TY_U16: TypeId = 4;
pub const TY_U32: TypeId = 5;
pub const TY_U64: TypeId = 6;
pub const TY_USIZE: TypeId = 7;
pub const TY_I8: TypeId = 8;
pub const TY_I16: TypeId = 9;
pub const TY_I32: TypeId = 10;
pub const TY_I64: TypeId = 11;
pub const TY_ISIZE: TypeId = 12;
pub const TY_F32: TypeId = 13;
pub const TY_F64: TypeId = 14;
pub const TY_STR: TypeId = 15; // str (unsized; &str is ref_imm(TY_STR))
pub const TY_SLICE_U8: TypeId = 16; // &[u8]
pub const TY_ERROR: TypeId = 17;
pub const TY_U128: TypeId = 18;
pub const TY_I128: TypeId = 19;
pub const TY_CHAR: TypeId = 20;
pub const TY_INSTANT: TypeId = 21;
pub const TY_DURATION: TypeId = 22;
pub const TY_ORDERING: TypeId = 23;
pub const TY_FP_CATEGORY: TypeId = 24;
pub const TY_ATOMIC_ORDERING: TypeId = 25;

pub const RangeKind = enum(u32) {
    exclusive,
    inclusive,
    full,
    from,
    to,
    to_inclusive,

    pub fn hasStart(self: RangeKind) bool {
        return self == .exclusive or self == .inclusive or self == .from;
    }

    pub fn hasEnd(self: RangeKind) bool {
        return self != .full and self != .from;
    }

    pub fn isInclusive(self: RangeKind) bool {
        return self == .inclusive or self == .to_inclusive;
    }
};

pub const TypeTag = enum(u8) {
    prim = 0,
    ref_imm = 1,
    ref_mut = 2,
    ptr_const = 3,
    ptr_mut = 4,
    slice = 5, // unsized [T]
    array = 6, // [T; N]: a = elem TypeId, b = N
    tuple = 7, // a = extra_types start, b = len
    struct_ty = 8, // a = StructId, b = 0
    enum_ty = 9, // a = EnumId, b = 0
    option_ty = 10, // a = inner TypeId, b = 0
    result_ty = 11, // a = ok TypeId, b = err TypeId
    fn_ptr = 12, // a = extra_types start ([ret_ty, p0, p1, ...]), b = param_count
    type_var = 13, // a = union-find var id, b = 0
    vec_ty = 14, // a = elem TypeId, b = 0 Vec, 1 IntoIter (extra allocation base), 2 VecDeque (extra head)
    closure_ty = 15, // Monomorphized closure: a = closure_id, b = env_struct_ty
    generic_param = 16, // Unsubstituted generic type param: a = SymId index, b = 0
    string_ty = 17,
    dyn_trait = 18, // a = trait SymId, b = declaration + 1 (Iterator uses bound Item TypeId + 1)
    range_ty = 19, // a = element TypeId, b = RangeKind
    box_ty = 20, // a = inner TypeId, b = 0 for Box, 1 for shared Arc/Rc
    map_ty = 21, // BTreeMap<K, V> / HashMap<K, V>: a = key TypeId, b = val TypeId (24B: { ptr, len, cap })
    set_ty = 22, // BTreeSet<K> / HashSet<K>: a = key TypeId, b = 0 (24B: { ptr, len, cap })
    cow_ty = 23, // a = element TypeId, b = 0 for slice/str, 1 for sized T
    read_dir_ty = 24, // std::fs::ReadDir (32B: { ptr, len, cap, idx })
    dir_entry_ty = 25, // std::fs::DirEntry (48B: { path_ptr, path_len, path_cap, name_off, d_type, d_ino })
    metadata_ty = 26, // Metadata (Unix fields and three timespecs), or FileType (a=1, mode only)
    cell_ty = 27, // Cell<T> has the layout of T with addressable storage.
    mutex_ty = 28, // State word followed by T. b = 0 Mutex, 1 RwLock, 2 RefCell.
    weak_ty = 33, // Nullable shared payload pointer, never implicitly dereferenced.
    once_lock_ty = 30, // State word followed by T.
    lazy_lock_ty = 32, // Same cell layout, initializer supplied by the static.
    atomic_ty = 29, // Addressable bool, integer, or raw pointer on the single-thread target.
    via = 34, // a = base type, b = witness index
    dyn_callable = 31, // a = fn_ptr signature, b = trait symbol. Fat pointer { env, code }.
};

pub const TypeRow = struct {
    tag: TypeTag,
    a: u32,
    b: u32,
    hash: u64,
};

pub const Layout = struct {
    size: u32,
    @"align": u32,
};

pub const FieldRow = struct {
    name: SymId,
    ty: TypeId,
    offset: u32,
    size: u32,
    @"align": u32,
};

pub const LayoutState = enum(u8) {
    pending = 0,
    computing = 1,
    done = 2,
    unpublished = 3,
};

pub const StructId = u32;
pub const StructRow = struct {
    item_id: ItemId,
    name: SymId,
    is_tuple: bool,
    is_union: bool = false,
    is_repr_c: bool = false,
    field_start: u32,
    field_len: u32,
    size: u32,
    @"align": u32,
    layout_state: LayoutState,
    subst: TypeSubst = .{},
};

pub const EnumId = u32;
pub const EnumVariantRow = struct {
    name: SymId,
    discr: u64,
    payload_start: u32,
    payload_len: u32,
    is_struct: bool = false,
};

pub fn unitEnumType(repr: parser.Repr) TypeId {
    return switch (repr.integer orelse return if (repr.is_c) TY_I32 else TY_U64) {
        .u8 => TY_U8,
        .u16 => TY_U16,
        .u32 => TY_U32,
        .u64 => TY_U64,
        .usize => TY_USIZE,
        .i8 => TY_I8,
        .i16 => TY_I16,
        .i32 => TY_I32,
        .i64 => TY_I64,
        .isize => TY_ISIZE,
    };
}

pub const EnumRow = struct {
    item_id: ItemId,
    name: SymId,
    variant_start: u32,
    variant_count: u32,
    has_payload: bool,
    unit_ty: TypeId = TY_U64,
    default_variant_idx: u32 = 0,
    size: u32,
    @"align": u32,
    layout_state: LayoutState,
    subst: TypeSubst = .{},
};

pub const GenericTypeKey = struct {
    pub const inline_type_args = 4;
    pub const max_type_args = 32;
    pub const max_const_args = 8;

    item_id: ItemId,
    type_args: [inline_type_args]TypeId = @splat(TY_ERROR),
    extra_type_args: [max_type_args - inline_type_args]TypeId = @splat(TY_ERROR),
    const_args: [max_const_args]u64 = @splat(0),

    pub fn setTypeArg(self: *GenericTypeKey, idx: usize, ty: TypeId) void {
        if (idx < self.type_args.len) {
            self.type_args[idx] = ty;
        } else if (idx < self.type_args.len + self.extra_type_args.len) {
            self.extra_type_args[idx - self.type_args.len] = ty;
        }
    }

    pub fn getTypeArg(self: *const GenericTypeKey, idx: usize) TypeId {
        if (idx < self.type_args.len) return self.type_args[idx];
        if (idx < self.type_args.len + self.extra_type_args.len) return self.extra_type_args[idx - self.type_args.len];
        return TY_ERROR;
    }

    pub fn setConstArg(self: *GenericTypeKey, idx: usize, val: u64) void {
        if (idx < self.const_args.len) self.const_args[idx] = val;
    }

    pub fn getConstArg(self: *const GenericTypeKey, idx: usize) u64 {
        return if (idx < self.const_args.len) self.const_args[idx] else 0;
    }
};

pub const EnumVariantLoc = struct {
    index: u32,
    discr: u64,
    payload_tys: []const TypeId,
    field_names: []const SymId = &.{},
    is_struct: bool = false,
};

pub const TypeSubst = struct {
    pub const max_type_params = 32;
    pub const max_const_params = 8;

    aliases: ?*const resolve.UseAliases = null,
    scope: ?resolve.ScopeId = null,
    block: NodeIndex = parser.null_node,
    self_ty: TypeId = TY_ERROR,
    self_owner_sym: SymId = .empty,
    impl_item: ?ItemId = null,
    params: [max_type_params]SymId = @splat(.empty),
    args: [max_type_params]TypeId = @splat(TY_ERROR),
    len: u8 = 0,
    const_params: [max_const_params]SymId = @splat(.empty),
    const_args: [max_const_params]u64 = @splat(0),
    const_len: u8 = 0,

    fn blockTarget(self: *const TypeSubst, sym: SymId) ?resolve.UseTarget {
        const aliases = self.aliases orelse return null;
        var i = aliases.items.len;
        while (i > 0) {
            i -= 1;
            const alias = aliases.items[i];
            if (alias.name == sym) return alias.target;
        }
        return null;
    }

    pub fn lookupBlockUse(self: *const TypeSubst, sym: SymId) ?ItemId {
        const target = self.blockTarget(sym) orelse return null;
        return if (target == .item) target.item else null;
    }

    pub fn lookupBlockBuiltin(self: *const TypeSubst, sym: SymId) ?resolve.ResolveResult.BuiltinAlias {
        const target = self.blockTarget(sym) orelse return null;
        return if (target == .builtin) target.builtin else null;
    }

    pub fn setItemScope(self: *TypeSubst, res: *const resolve.ResolveResult, item: ItemId) void {
        self.impl_item = if (res.items.items(.impl_node)[item] != parser.null_node) item else null;
        self.aliases = null;
        self.scope = res.items.items(.scope)[item];
        self.block = res.declaring_block.get(item) orelse parser.null_node;
    }

    pub fn lookup(self: *const TypeSubst, sym: SymId) ?TypeId {
        for (0..self.len) |i| {
            if (self.params[i] == sym) return self.args[i];
        }
        return null;
    }

    pub fn add(self: *TypeSubst, sym: SymId, ty: TypeId) void {
        if (self.len < self.params.len and sym != .empty) {
            self.params[self.len] = sym;
            self.args[self.len] = ty;
            self.len += 1;
        }
    }

    pub fn lookupConst(self: *const TypeSubst, sym: SymId) ?u64 {
        for (0..self.const_len) |i| {
            if (self.const_params[i] == sym) return self.const_args[i];
        }
        return null;
    }

    pub fn addConst(self: *TypeSubst, sym: SymId, val: u64) void {
        if (self.const_len < self.const_params.len and sym != .empty) {
            self.const_params[self.const_len] = sym;
            self.const_args[self.const_len] = val;
            self.const_len += 1;
        }
    }
};

// Each impl token in an input type introduces a distinct, unnameable generic.
// Type paths resolve their arguments from token spans, so both AST and path
// resolution use the same token identity.
pub const InputGenerics = struct {
    syms: [TypeSubst.max_type_params]SymId = @splat(.empty),
    len: u8 = 0,

    pub fn slice(self: *const InputGenerics) []const SymId {
        return self.syms[0..@min(self.len, self.syms.len)];
    }

    pub fn record(self: *InputGenerics, sym: SymId) void {
        // One past capacity marks overflow until signature collection can report TooManyParams.
        if (self.len > self.syms.len) return;
        for (self.syms[0..self.len]) |seen| if (seen == sym) return;
        if (self.len < self.syms.len) self.syms[self.len] = sym;
        self.len += 1;
    }
};

pub const FnParamSig = struct {
    bound_hint: TypeId = TY_ERROR,
    name: SymId,
    ty: TypeId,
    is_self: bool,
    self_is_ref: bool,
    self_is_mut: bool,
};

pub const FnSig = struct {
    item_id: ItemId,
    param_start: u32,
    param_len: u32,
    ret_ty: TypeId,
    owner_type_id: TypeId,
    fixed_alias: bool = false,
    inputs: []const SymId = &.{},

    pub fn withInputs(self: FnSig, declared: GenericParamList) error{TooManyParams}!GenericParamList {
        if (self.inputs.len == 0) return declared;
        var all = declared;
        var count: usize = self.inputs.len;
        for (declared.is_const[0..declared.len]) |is_const| {
            if (!is_const) count += 1;
        }
        if (count > TypeSubst.max_type_params or all.len + self.inputs.len > all.syms.len) return error.TooManyParams;
        for (self.inputs) |sym| {
            all.syms[all.len] = sym;
            all.len += 1;
        }
        return all;
    }
};

// Item IDs are dense and most items are functions. Index signatures directly.
pub const Signatures = struct {
    rows: []?FnSig = &.{},

    pub fn get(self: Signatures, item: ItemId) ?FnSig {
        return if (item < self.rows.len) self.rows[item] else null;
    }
};

pub const FieldLoc = struct {
    index: u32,
    offset: u32,
    ty: TypeId,
};

pub const Diagnostic = struct {
    kind: []const u8,
    symbol: []const u8 = "",
    file: []const u8 = "",
    line: u32 = 0,
    col: u32 = 0,
    fn_name: []const u8 = "",
    message: []const u8 = "",
};

pub fn writeJsonDiagnostic(writer: anytype, diag: Diagnostic) !void {
    try std.json.Stringify.value(diag, .{}, writer);
    try writer.writeByte('\n');
}
