//! Hash-Consed `u32` Type Interner, Flat `u32` Union-Find Inference, and Exact Layout Calculator.
//!
//! Silicon-floor invariants:
//! - Every canonical type has a unique dense 32-bit `TypeId` stored in `std.MultiArrayList(TypeRow)`
//!   with a flat power-of-2 open-addressed hash-consing table.
//! - Flat `u32` union-find (`uf_parent`, `uf_bound`) with path compression for local inference.
//! - Exact field-offset, size, and alignment layout calculation for structs, tuple structs,
//!   fixed arrays `[T; N]`, fat slices `&[T]`/`&str`, `Option<T>`, `Result<T, E>`, and fn pointers.

const std = @import("std");
const Allocator = std.mem.Allocator;
const cas = @import("../cas.zig");
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser.zig");
const workspace = @import("workspace.zig");
const resolve = @import("resolve.zig");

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

    fn named(name: []const u8) ?RangeKind {
        inline for (.{ "Range", "RangeInclusive", "RangeFull", "RangeFrom", "RangeTo", "RangeToInclusive" }, 0..) |spelling, index| {
            if (std.mem.eql(u8, name, spelling)) return @fromBackingInt(@intCast(index));
        }
        return null;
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

fn unitEnumType(repr: parser.Repr) TypeId {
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
    item_id: ItemId,
    type_args: [4]TypeId = @splat(TY_ERROR),
    extra_type_args: [4]TypeId = @splat(TY_ERROR),
    const_args: [4]u64 = @splat(0),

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
};

pub const EnumVariantLoc = struct {
    index: u32,
    discr: u64,
    payload_tys: []const TypeId,
    field_names: []const SymId = &.{},
    is_struct: bool = false,
};

pub const TypeSubst = struct {
    aliases: ?*const resolve.UseAliases = null,
    scope: ?resolve.ScopeId = null,
    block: NodeIndex = parser.null_node,
    self_ty: TypeId = TY_ERROR,
    self_owner_sym: SymId = .empty,
    impl_item: ?ItemId = null,
    params: [8]SymId = @splat(.empty),
    args: [8]TypeId = @splat(TY_ERROR),
    len: u8 = 0,
    const_params: [4]SymId = @splat(.empty),
    const_args: [4]u64 = @splat(0),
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
        if (self.len < 8 and sym != .empty) {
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
        if (self.const_len < 4 and sym != .empty) {
            self.const_params[self.const_len] = sym;
            self.const_args[self.const_len] = val;
            self.const_len += 1;
        }
    }
};

// Each impl token in an input type introduces a distinct, unnameable generic.
// Type paths resolve their arguments from token spans, so both AST and path
// resolution use the same token identity.
const InputGenerics = struct {
    syms: [4]SymId = @splat(.empty),
    len: u8 = 0,

    fn record(self: *InputGenerics, sym: SymId) void {
        // One past capacity marks overflow until lowering can report TooManyParams.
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
    inputs: InputGenerics = .{},

    pub fn withInputs(self: FnSig, declared: GenericParamList) error{TooManyParams}!GenericParamList {
        if (self.inputs.len == 0) return declared;
        var all = declared;
        var count: usize = self.inputs.len;
        for (declared.is_const[0..declared.len]) |is_const| {
            if (!is_const) count += 1;
        }
        if (count > 4 or all.len + self.inputs.len > all.syms.len) return error.TooManyParams;
        for (self.inputs.syms[0..self.inputs.len]) |sym| {
            all.syms[all.len] = sym;
            all.len += 1;
        }
        return all;
    }
};

// Item IDs are dense and most items are functions. Index signatures directly.
const Signatures = struct {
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

pub const TypeContext = struct {
    const SignatureName = struct { name: []const u8 = "", scope: resolve.ScopeId = 0, ty: TypeId = TY_ERROR };
    types: std.MultiArrayList(TypeRow) = .{},
    extra_types: std.ArrayListUnmanaged(TypeId) = .empty,
    /// Open-addressed hash-consing table storing `type_id + 1` (0 = empty).
    slots: []u32 = &.{},

    // Only Iterator stores a type rather than a declaration in dyn_trait.b.
    iterator_sym: ?SymId = null,

    // Flat u32 union-find for local type variable inference.
    uf_parent: std.ArrayListUnmanaged(u32) = .empty,
    uf_bound: std.ArrayListUnmanaged(TypeId) = .empty,

    // Struct, field, enum, and function signature SoA tables.
    structs: std.MultiArrayList(StructRow) = .{},
    fields: std.MultiArrayList(FieldRow) = .{},
    enums: std.MultiArrayList(EnumRow) = .{},
    enum_variants: std.MultiArrayList(EnumVariantRow) = .{},
    enum_payload_tys: std.ArrayListUnmanaged(TypeId) = .empty,
    enum_payload_field_names: std.ArrayListUnmanaged(SymId) = .empty,
    path_component: ?TypeId = null,
    bound_names: ?[4]SymId = null,
    bounds: std.AutoHashMapUnmanaged(TypeId, TypeId) = .empty,
    var_error: ?TypeId = null,
    nonzero_usize: ?TypeId = null,
    io_sink: ?TypeId = null,
    io_repeat: ?TypeId = null,
    host_types: [std.enums.values(HostType).len]?TypeId = @splat(null),
    ipv6_addr: ?TypeId = null,
    neon_types: [std.enums.values(resolve.NeonType).len]?TypeId = @splat(null),
    alloc_layout: ?TypeId = null,
    ffi_void: ?TypeId = null,
    fn_params: std.ArrayListUnmanaged(FnParamSig) = .empty,
    fn_sigs: Signatures = .{},
    item_to_type: std.AutoHashMapUnmanaged(ItemId, TypeId) = .empty,
    alias_depth: u8 = 0,
    wrapping_name: ?SymId = null,
    channel_names: [2]?SymId = @splat(null),
    generic_type_cache: std.AutoHashMapUnmanaged(GenericTypeKey, TypeId) = .empty,

    diagnostics: std.ArrayListUnmanaged(Diagnostic) = .empty,
    diag_strings: std.heap.ArenaAllocator.State = .{},
    signature_name: SymId = .empty,

    error_count: u32 = 0,
    provisional_layout: bool = false,

    // Borrowed only during pass 4, after all aliases and nominal IDs are fixed.
    collecting_inputs: ?InputGenerics = null,
    signature_names: []SignatureName = &.{},

    const HostType = resolve.HostType;

    pub fn neonType(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, name: []const u8) !?TypeId {
        const kind = std.meta.stringToEnum(resolve.NeonType, name) orelse return null;
        const slot = &self.neon_types[@backingInt(kind)];
        if (slot.*) |ty| return ty;
        _ = ws;
        const elem: TypeId = switch (kind) {
            .uint8x8_t, .uint8x16_t => TY_U8,
            .int8x8_t, .int8x16_t => TY_I8,
            .uint16x4_t, .uint16x8_t => TY_U16,
            .int16x4_t, .int16x8_t => TY_I16,
            .uint32x2_t, .uint32x4_t => TY_U32,
            .int32x2_t, .int32x4_t => TY_I32,
            .uint64x1_t, .uint64x2_t => TY_U64,
            .int64x1_t, .int64x2_t => TY_I64,
        };
        const bytes: u32 = switch (kind) {
            .uint8x8_t, .int8x8_t, .uint16x4_t, .int16x4_t, .uint32x2_t, .int32x2_t, .uint64x1_t, .int64x1_t => 8,
            .uint8x16_t, .int8x16_t, .uint16x8_t, .int16x8_t, .uint32x4_t, .int32x4_t, .uint64x2_t, .int64x2_t => 16,
        };
        slot.* = try self.internArray(gpa, elem, bytes / self.layoutOf(elem).size);
        return slot.*;
    }

    pub fn internAllocLayout(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        if (self.alloc_layout) |ty| return ty;
        const names = [_]SymId{ try ws.interner.intern(gpa, "size"), try ws.interner.intern(gpa, "align") };
        const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::alloc::Layout"), &names, &.{ TY_USIZE, TY_USIZE });
        self.alloc_layout = ty;
        return ty;
    }

    pub const IoAdapter = enum { Empty, Sink, Repeat };

    pub fn internIoAdapter(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, kind: IoAdapter) !TypeId {
        // Empty uses the same two-word cursor and Read vtable as &[u8].
        const slot = switch (kind) {
            .Empty => return TY_SLICE_U8,
            .Sink => &self.io_sink,
            .Repeat => &self.io_repeat,
        };
        if (slot.*) |ty| return ty;
        const ty = if (kind == .Sink)
            try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::io::Sink"), &.{}, &.{})
        else
            try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::io::Repeat"), &.{.empty}, &.{TY_U8});
        slot.* = ty;
        return ty;
    }

    pub fn hostType(self: *const TypeContext, kind: HostType) ?TypeId {
        return self.host_types[@backingInt(kind)];
    }

    pub const OpenField = enum(u32) {
        read,
        write,
        append,
        truncate,
        create,
        create_new,
        mode,
        custom_flags,

        const names = blk: {
            var result: [std.enums.values(OpenField).len][]const u8 = undefined;
            for (std.enums.values(OpenField), 0..) |field, i| result[i] = @tagName(field);
            break :blk result;
        };

        pub fn offset(self: OpenField) u32 {
            return @backingInt(self) * 8;
        }
    };

    pub fn internHost(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, kind: HostType) Allocator.Error!TypeId {
        const name = if (kind == .Scope) "std::thread::Scope" else @tagName(kind);
        const slot = &self.host_types[@backingInt(kind)];
        if (slot.*) |ty| return ty;
        const names: []const []const u8 = switch (kind) {
            .OpenOptions => &OpenField.names,
            .Scope => &.{},
            .Command => &.{ "argv", "stdin", "stdout", "stderr" },
            .Child => &.{ "pid", "stdin", "stdout", "stderr", "status" },
            .Output => &.{ "status", "stdout", "stderr" },
            .ExitStatus => &.{"status"},
            .OwnedFd, .BorrowedFd, .Stdin, .StdinLock, .Stdout, .StdoutLock, .Stderr, .StderrLock, .File, .ChildStdin, .ChildStdout, .ChildStderr, .Stdio => &.{"fd"},
        };
        var fields: [OpenField.names.len]SymId = undefined;
        var types: [fields.len]TypeId = @splat(TY_U64);
        for (names, 0..) |field, i| fields[i] = try ws.interner.intern(gpa, field);
        switch (kind) {
            .OwnedFd, .BorrowedFd => types[0] = TY_I32,
            .Command => types[0] = try self.internVec(gpa, try self.internString(gpa)),
            .Child => {
                for ([_]HostType{ .ChildStdin, .ChildStdout, .ChildStderr }, 1..) |stream, i|
                    types[i] = try self.internOption(gpa, try self.internHost(gpa, ws, stream));
                types[4] = try self.internOption(gpa, TY_U64);
            },
            .Output => {
                types[0] = try self.internHost(gpa, ws, .ExitStatus);
                types[1] = try self.internVec(gpa, TY_U8);
                types[2] = types[1];
            },
            .OpenOptions, .Scope, .ExitStatus, .Stdin, .StdinLock, .Stdout, .StdoutLock, .Stderr, .StderrLock, .File, .ChildStdin, .ChildStdout, .ChildStderr, .Stdio => {},
        }
        slot.* = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, name), fields[0..names.len], types[0..names.len]);
        return slot.*.?;
    }

    pub fn internChars(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        var key = GenericTypeKey{ .item_id = NONE };
        key.const_args[0] = 3; // Host types 0..2 are IO adapters.
        if (self.generic_type_cache.get(key)) |ty| return ty;
        const names = [_]SymId{ try ws.interner.intern(gpa, "ptr"), try ws.interner.intern(gpa, "len"), try ws.interner.intern(gpa, "pos") };
        const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::str::Chars"), &names, &.{ TY_U64, TY_USIZE, TY_USIZE });
        try self.generic_type_cache.put(gpa, key, ty);
        return ty;
    }

    pub fn internCharIndices(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        var key = GenericTypeKey{ .item_id = NONE };
        key.const_args[0] = 5;
        if (self.generic_type_cache.get(key)) |ty| return ty;
        const names = [_]SymId{ try ws.interner.intern(gpa, "ptr"), try ws.interner.intern(gpa, "len"), try ws.interner.intern(gpa, "pos") };
        const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::str::CharIndices"), &names, &.{ TY_U64, TY_USIZE, TY_USIZE });
        try self.generic_type_cache.put(gpa, key, ty);
        return ty;
    }

    pub fn internSyncOnce(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        var key = GenericTypeKey{ .item_id = NONE };
        key.const_args[0] = 6;
        if (self.generic_type_cache.get(key)) |ty| return ty;
        const names = [_]SymId{try ws.interner.intern(gpa, "state")};
        const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::sync::Once"), &names, &.{TY_U64});
        try self.generic_type_cache.put(gpa, key, ty);
        return ty;
    }

    pub fn wrappingInner(self: *const TypeContext, ty: TypeId) ?TypeId {
        const name = self.wrapping_name orelse return null;
        if (ty >= self.types.len or self.types.items(.tag)[ty] != .struct_ty) return null;
        const sid = self.types.items(.a)[ty];
        if (self.structs.items(.name)[sid] != name) return null;
        return self.fields.items(.ty)[self.structs.items(.field_start)[sid]];
    }

    pub fn internWrapping(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
        const name = self.wrapping_name orelse try ws.interner.intern(gpa, "$std::num::Wrapping");
        self.wrapping_name = name;
        return self.internWrappingType(gpa, name, inner);
    }

    fn internWrappingType(self: *TypeContext, gpa: Allocator, name: SymId, inner: TypeId) !TypeId {
        var key = GenericTypeKey{ .item_id = NONE };
        key.const_args[0] = 7;
        key.setTypeArg(0, inner);
        if (self.generic_type_cache.get(key)) |ty| return ty;
        const ty = try self.createAnonStruct(gpa, name, &.{.empty}, &.{inner});
        self.structs.items(.is_tuple)[self.types.items(.a)[ty]] = true;
        try self.generic_type_cache.put(gpa, key, ty);
        return ty;
    }

    pub fn internPeekable(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId, item: TypeId) !TypeId {
        var key = GenericTypeKey{ .item_id = NONE };
        key.const_args[0] = 4;
        key.setTypeArg(0, inner);
        key.setTypeArg(1, item);
        if (self.generic_type_cache.get(key)) |ty| return ty;
        const names = [_]SymId{ try ws.interner.intern(gpa, "inner"), try ws.interner.intern(gpa, "has_peeked"), try ws.interner.intern(gpa, "peeked") };
        const cached = try self.internOption(gpa, item);
        const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::iter::Peekable"), &names, &.{ inner, TY_U64, cached });
        try self.generic_type_cache.put(gpa, key, ty);
        return ty;
    }

    pub fn internTake(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
        var key = GenericTypeKey{ .item_id = NONE };
        key.setTypeArg(0, inner);
        key.const_args[0] = 1; // Distinguish Take<R> from BufReader<R>.
        if (self.generic_type_cache.get(key)) |ty| return ty;
        const names = [_]SymId{ try ws.interner.intern(gpa, "limit"), try ws.interner.intern(gpa, "inner") };
        const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::io::Take"), &names, &.{ TY_U64, inner });
        try self.generic_type_cache.put(gpa, key, ty);
        return ty;
    }

    pub fn internBufWriter(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
        var key = GenericTypeKey{ .item_id = NONE };
        key.setTypeArg(0, inner);
        key.const_args[0] = 2; // BufReader and Take use 0 and 1.
        if (self.generic_type_cache.get(key)) |ty| return ty;
        const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::io::BufWriter"), &.{ try ws.interner.intern(gpa, "buf_ptr"), try ws.interner.intern(gpa, "len"), try ws.interner.intern(gpa, "cap"), try ws.interner.intern(gpa, "inner") }, &.{ TY_U64, TY_USIZE, TY_USIZE, inner });
        try self.generic_type_cache.put(gpa, key, ty);
        return ty;
    }

    pub fn internBufReader(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
        // Host generic types have no source item.
        var key = GenericTypeKey{ .item_id = NONE };
        key.setTypeArg(0, inner);
        if (self.generic_type_cache.get(key)) |ty| return ty;
        var names: [5]SymId = undefined;
        for ([_][]const u8{ "buf", "pos", "end", "cap", "inner" }, 0..) |field, i|
            names[i] = try ws.interner.intern(gpa, field);
        const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::io::BufReader"), &names, &.{ TY_U64, TY_USIZE, TY_USIZE, TY_USIZE, inner });
        try self.generic_type_cache.put(gpa, key, ty);
        return ty;
    }

    pub fn init(gpa: Allocator) !TypeContext {
        var self = TypeContext{};
        errdefer self.deinit(gpa);
        try self.types.ensureTotalCapacity(gpa, 128);
        try self.rehash(gpa, 128);

        // Intern canonical primitive TypeIds in exact enum order.
        for (0..TY_ATOMIC_ORDERING + 1) |i| {
            const id = try self.internRaw(gpa, .prim, @intCast(i), 0);
            std.debug.assert(id == i);
        }
        return self;
    }

    fn recordError(self: *TypeContext, gpa: Allocator, ws: *const workspace.Workspace, fi: FileId, tok: u32, kind: []const u8, message: []const u8) Allocator.Error!void {
        var arena = self.diag_strings.promote(gpa);
        defer self.diag_strings = arena.state;
        const alloc = arena.allocator();
        const src = ws.files.items(.src)[fi];
        const lexed = &ws.files.items(.lexed)[fi];
        var diag = Diagnostic{
            .kind = kind,
            .message = message,
            .file = try alloc.dupe(u8, ws.interner.get(ws.files.items(.path)[fi])),
            .fn_name = try alloc.dupe(u8, ws.interner.get(self.signature_name)),
        };
        if (tok < lexed.tokens.len) {
            const prefix = src[0..lexed.tokens.items(.start)[tok]];
            diag.line = @intCast(1 + std.mem.countScalar(u8, prefix, '\n'));
            const start = if (std.mem.lastIndexOfScalar(u8, prefix, '\n')) |i| i + 1 else 0;
            diag.col = @intCast(1 + prefix.len - start);
            diag.symbol = try alloc.dupe(u8, resolve.tokText(src, lexed, tok));
        }
        try self.diagnostics.append(gpa, diag);
        self.error_count += 1;
    }

    pub fn deinit(self: *TypeContext, gpa: Allocator) void {
        self.diagnostics.deinit(gpa);
        self.diag_strings.promote(gpa).deinit();
        self.types.deinit(gpa);
        self.extra_types.deinit(gpa);
        if (self.slots.len > 0) gpa.free(self.slots);
        self.uf_parent.deinit(gpa);
        self.uf_bound.deinit(gpa);
        self.structs.deinit(gpa);
        self.fields.deinit(gpa);
        self.bounds.deinit(gpa);
        self.enums.deinit(gpa);
        self.enum_variants.deinit(gpa);
        self.enum_payload_tys.deinit(gpa);
        self.enum_payload_field_names.deinit(gpa);
        self.fn_params.deinit(gpa);
        gpa.free(self.fn_sigs.rows);
        self.item_to_type.deinit(gpa);
        self.generic_type_cache.deinit(gpa);
        self.* = .{};
    }

    // &Path shares the byte view ABI of &str but compares whole components.
    pub fn internPathRef(self: *TypeContext, gpa: Allocator, is_mut: bool) !TypeId {
        return self.internRaw(gpa, if (is_mut) .ref_mut else .ref_imm, TY_STR, 1);
    }

    pub fn isPathRef(self: *const TypeContext, ty: TypeId) bool {
        return self.isFatSlice(ty) and self.types.items(.tag)[ty] != .box_ty and self.types.items(.a)[ty] == TY_STR and self.types.items(.b)[ty] == 1;
    }

    pub fn internRef(self: *TypeContext, gpa: Allocator, inner: TypeId, is_mut: bool) !TypeId {
        if (!is_mut and inner == TY_U8) {
            // Note: `&u8` is ref_imm(u8), `&[u8]` is ref_imm(slice(u8)) == TY_SLICE_U8!
        }
        if (!is_mut) {
            const tags = self.types.items(.tag);
            const as = self.types.items(.a);
            if (tags[inner] == .slice and as[inner] == TY_U8) {
                return TY_SLICE_U8;
            }
        }
        return self.internRaw(gpa, if (is_mut) .ref_mut else .ref_imm, inner, 0);
    }

    pub fn internPtr(self: *TypeContext, gpa: Allocator, inner: TypeId, is_mut: bool) !TypeId {
        return self.internRaw(gpa, if (is_mut) .ptr_mut else .ptr_const, inner, 0);
    }

    pub fn internSlice(self: *TypeContext, gpa: Allocator, elem: TypeId) !TypeId {
        return self.internRaw(gpa, .slice, elem, 0);
    }

    pub fn internArray(self: *TypeContext, gpa: Allocator, elem: TypeId, len: u32) !TypeId {
        return self.internRaw(gpa, .array, elem, len);
    }

    pub fn internOption(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return self.internRaw(gpa, .option_ty, inner, 0);
    }

    pub fn internResult(self: *TypeContext, gpa: Allocator, ok_ty: TypeId, err_ty: TypeId) !TypeId {
        return self.internRaw(gpa, .result_ty, ok_ty, err_ty);
    }

    pub fn internPathComponent(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        if (self.path_component) |ty| return ty;
        // Unix paths have no Windows prefix. Only Normal carries a borrowed OsStr.
        const ty = try self.internLastPayloadEnum(gpa, ws, "Component", &.{ "RootDir", "CurDir", "ParentDir", "Normal" }, try self.internRef(gpa, TY_STR, false));
        self.path_component = ty;
        return ty;
    }

    pub fn internNonZeroUsize(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        if (self.nonzero_usize) |ty| return ty;
        const name = try ws.interner.intern(gpa, "std::num::NonZeroUsize");
        const ty = try self.createAnonStruct(gpa, name, &.{.empty}, &.{TY_USIZE});
        self.nonzero_usize = ty;
        return ty;
    }

    pub fn internVarError(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        if (self.var_error) |ty| return ty;
        const os = try self.internOwnedBuffer(gpa, try ws.interner.intern(gpa, "OsString"));
        const ty = try self.internLastPayloadEnum(gpa, ws, "VarError", &.{ "NotPresent", "NotUnicode" }, os);
        self.var_error = ty;
        return ty;
    }

    fn internLastPayloadEnum(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, owner: []const u8, comptime names: []const []const u8, inner: TypeId) !TypeId {
        var variants: [names.len]SymId = undefined;
        for (names, &variants) |name, *sym| sym.* = try ws.interner.intern(gpa, name);
        return self.internPayloadEnum(gpa, try ws.interner.intern(gpa, owner), &variants, inner, names.len - 1, names.len);
    }

    pub fn internBound(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, elem: TypeId) !TypeId {
        if (self.bound_names == null) self.bound_names = .{
            try ws.interner.intern(gpa, "Bound"),
            try ws.interner.intern(gpa, "Included"),
            try ws.interner.intern(gpa, "Excluded"),
            try ws.interner.intern(gpa, "Unbounded"),
        };
        return self.boundType(gpa, elem);
    }

    fn boundType(self: *TypeContext, gpa: Allocator, elem: TypeId) Allocator.Error!TypeId {
        if (self.bounds.get(elem)) |ty| return ty;
        const names = self.bound_names.?;
        const ty = try self.internPayloadEnum(gpa, names[0], names[1..], elem, 0, 2);
        try self.bounds.put(gpa, elem, ty);
        return ty;
    }

    pub fn boundElem(self: *const TypeContext, ty: TypeId) ?TypeId {
        const names = self.bound_names orelse return null;
        if (ty >= self.types.len or self.types.items(.tag)[ty] != .enum_ty) return null;
        const eid = self.types.items(.a)[ty];
        if (self.enums.items(.item_id)[eid] != NONE or self.enums.items(.name)[eid] != names[0]) return null;
        return self.enum_payload_tys.items[self.enum_variants.items(.payload_start)[self.enums.items(.variant_start)[eid]]];
    }

    fn internPayloadEnum(self: *TypeContext, gpa: Allocator, owner: SymId, names: []const SymId, inner: TypeId, begin: usize, end: usize) Allocator.Error!TypeId {
        const payload: u32 = @intCast(self.enum_payload_tys.items.len);
        try self.enum_payload_tys.append(gpa, inner);
        try self.enum_payload_field_names.append(gpa, .empty);
        const first: u32 = @intCast(self.enum_variants.len);
        for (names, 0..) |name, i| {
            try self.enum_variants.append(gpa, .{
                .name = name,
                .discr = i,
                .payload_start = payload,
                .payload_len = @intFromBool(i >= begin and i < end),
            });
        }
        const eid: EnumId = @intCast(self.enums.len);
        try self.enums.append(gpa, .{
            .item_id = NONE,
            .name = owner,
            .variant_start = first,
            .variant_count = @intCast(names.len),
            .has_payload = true,
            .size = 0,
            .@"align" = 1,
            .layout_state = .pending,
        });
        const ty = try self.internRaw(gpa, .enum_ty, eid, 0);
        _ = self.layoutOf(ty);
        return ty;
    }

    pub fn internString(self: *TypeContext, gpa: Allocator) !TypeId {
        return self.internRaw(gpa, .string_ty, 0, 0);
    }

    // Preserve nominal method dispatch for owned buffers sharing the String layout.
    pub fn internOwnedBuffer(self: *TypeContext, gpa: Allocator, owner: SymId) !TypeId {
        return self.internRaw(gpa, .string_ty, owner.index(), 0);
    }

    pub fn internAnyhowError(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        return self.internOwnedBuffer(gpa, try ws.interner.intern(gpa, "anyhow::Error"));
    }

    pub fn internIoError(self: *TypeContext, gpa: Allocator) !TypeId {
        // Same layout as the signed OS error code, distinct nominal identity.
        return self.internRaw(gpa, .prim, TY_I64, 1);
    }

    pub fn isIoError(self: *const TypeContext, ty: TypeId) bool {
        return ty < self.types.len and self.types.items(.tag)[ty] == .prim and
            self.types.items(.a)[ty] == TY_I64 and self.types.items(.b)[ty] == 1;
    }

    pub fn internDynTrait(self: *TypeContext, gpa: Allocator, trait_sym: SymId, decl: ?ItemId) !TypeId {
        return self.internRaw(gpa, .dyn_trait, trait_sym.index(), if (decl) |id| id + 1 else 0);
    }

    pub fn internRange(self: *TypeContext, gpa: Allocator, elem: TypeId) !TypeId {
        return self.internRangeKind(gpa, elem, .exclusive);
    }

    pub fn internRangeKind(self: *TypeContext, gpa: Allocator, elem: TypeId, kind: RangeKind) !TypeId {
        return self.internRaw(gpa, .range_ty, if (kind == .full) TY_VOID else elem, @backingInt(kind));
    }

    pub fn rangeKind(self: *const TypeContext, ty: TypeId) RangeKind {
        return @fromBackingInt(@intCast(self.types.items(.b)[ty]));
    }

    pub fn rangeStride(self: *TypeContext, ty: TypeId) u32 {
        return self.layoutOf(ty).size / 2;
    }

    pub fn internVecIter(self: *TypeContext, gpa: Allocator, elem: TypeId) !TypeId {
        return self.internRaw(gpa, .vec_ty, elem, 1);
    }

    pub fn internVec(self: *TypeContext, gpa: Allocator, elem: TypeId) !TypeId {
        return self.internRaw(gpa, .vec_ty, elem, 0);
    }

    pub fn internDeque(self: *TypeContext, gpa: Allocator, elem: TypeId) !TypeId {
        return self.internRaw(gpa, .vec_ty, elem, 2);
    }

    pub fn internOnce(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return self.internRaw(gpa, .once_lock_ty, inner, 0);
    }

    pub fn internLock(self: *TypeContext, gpa: Allocator, inner: TypeId, rw: bool) !TypeId {
        return self.internRaw(gpa, .mutex_ty, inner, @intFromBool(rw));
    }

    pub fn internRefCell(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return self.internRaw(gpa, .mutex_ty, inner, 2);
    }

    pub fn internWeak(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return self.internRaw(gpa, .weak_ty, inner, 0);
    }

    pub fn internAtomic(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return self.internRaw(gpa, .atomic_ty, inner, 0);
    }

    // All storage wrappers have T's layout. Keep their method sets distinct.
    pub fn internManuallyDrop(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return self.internRaw(gpa, .cell_ty, inner, 3);
    }

    pub fn isManuallyDrop(self: *const TypeContext, ty: TypeId) bool {
        return ty < self.types.len and self.types.items(.tag)[ty] == .cell_ty and self.types.items(.b)[ty] == 3;
    }

    pub fn internMaybeUninit(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return self.internRaw(gpa, .cell_ty, inner, 1);
    }

    pub fn isMaybeUninit(self: *const TypeContext, ty: TypeId) bool {
        return ty < self.types.len and self.types.items(.tag)[ty] == .cell_ty and self.types.items(.b)[ty] == 1;
    }

    pub fn internCell(self: *TypeContext, gpa: Allocator, inner: TypeId, unsafe_cell: bool) !TypeId {
        return self.internRaw(gpa, .cell_ty, inner, if (unsafe_cell) 2 else 0);
    }

    pub const join_handle_name = "std::thread::JoinHandle";

    pub fn internJoinHandle(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, ret_ty: TypeId) !TypeId {
        const signature = try self.internFnPtr(gpa, ret_ty, &.{});
        const marker = try ws.interner.intern(gpa, join_handle_name);
        return self.internBox(gpa, try self.internRaw(gpa, .dyn_callable, signature, marker.index()));
    }

    pub fn internBox(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return self.internRaw(gpa, .box_ty, inner, 0);
    }

    pub fn internArc(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return self.internRaw(gpa, .box_ty, inner, 1);
    }

    pub fn internMap(self: *TypeContext, gpa: Allocator, key_ty: TypeId, val_ty: TypeId) !TypeId {
        return self.internRaw(gpa, .map_ty, key_ty, val_ty);
    }

    pub fn internSet(self: *TypeContext, gpa: Allocator, key_ty: TypeId) !TypeId {
        return self.internRaw(gpa, .set_ty, key_ty, 0);
    }

    pub fn internCow(self: *TypeContext, gpa: Allocator, elem_ty: TypeId) !TypeId {
        return self.internRaw(gpa, .cow_ty, elem_ty, 0);
    }

    pub fn internCowScalar(self: *TypeContext, gpa: Allocator, ty: TypeId) !TypeId {
        return self.internRaw(gpa, .cow_ty, ty, 1);
    }

    pub fn internReadDir(self: *TypeContext, gpa: Allocator) !TypeId {
        return self.internRaw(gpa, .read_dir_ty, 0, 0);
    }

    pub fn internDirEntry(self: *TypeContext, gpa: Allocator) !TypeId {
        return self.internRaw(gpa, .dir_entry_ty, 0, 0);
    }

    pub fn internMetadata(self: *TypeContext, gpa: Allocator) !TypeId {
        return self.internRaw(gpa, .metadata_ty, 0, 0);
    }

    pub fn internFileType(self: *TypeContext, gpa: Allocator) !TypeId {
        return self.internRaw(gpa, .metadata_ty, 1, 0);
    }

    pub fn internSystemTime(self: *TypeContext, gpa: Allocator) !TypeId {
        // Lexicographic order, including instants before the Unix epoch.
        return self.internTuple(gpa, &.{ TY_I64, TY_U64 });
    }

    pub fn internClosure(self: *TypeContext, gpa: Allocator, closure_id: u32, env_struct_ty: TypeId) !TypeId {
        return self.internRaw(gpa, .closure_ty, closure_id, env_struct_ty);
    }

    pub fn internGenericParam(self: *TypeContext, gpa: Allocator, sym: SymId) !TypeId {
        return self.internRaw(gpa, .generic_param, sym.index(), 0);
    }

    /// Creates an anonymous struct type (used for zero-cost monomorphized closure environments).
    pub fn createAnonStruct(self: *TypeContext, gpa: Allocator, name: SymId, field_names: []const SymId, field_tys: []const TypeId) !TypeId {
        const sid: StructId = @intCast(self.structs.len);
        const f_start: u32 = @intCast(self.fields.len);
        for (field_names, field_tys) |fn_sym, fty| {
            try self.fields.append(gpa, .{
                .name = fn_sym,
                .ty = fty,
                .offset = 0,
                .size = 0,
                .@"align" = 1,
            });
        }
        try self.structs.append(gpa, .{
            .item_id = NONE,
            .name = name,
            .is_tuple = false,
            .field_start = f_start,
            .field_len = @intCast(field_tys.len),
            .size = 0,
            .@"align" = 1,
            .layout_state = .pending,
        });
        const tid = try self.internRaw(gpa, .struct_ty, sid, 0);
        _ = self.layoutOf(tid);
        return tid;
    }

    pub fn internIpv6Addr(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        if (self.ipv6_addr) |ty| return ty;
        const sym = try ws.interner.intern(gpa, "$net::Ipv6Addr");
        const octets = try self.internArray(gpa, TY_U8, 16);
        const ty = try self.createAnonStruct(gpa, sym, &.{sym}, &.{octets});
        self.ipv6_addr = ty;
        return ty;
    }

    pub fn channelEndpoint(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, name: []const u8, elem: TypeId) !TypeId {
        const sender = std.mem.eql(u8, name, "Sender");
        const slot = &self.channel_names[@intFromBool(sender)];
        const sym = slot.* orelse try ws.interner.intern(gpa, if (sender) "$mpsc::Sender" else "$mpsc::Receiver");
        slot.* = sym;
        return self.internChannelEndpoint(gpa, sym, elem);
    }

    fn internChannelEndpoint(self: *TypeContext, gpa: Allocator, sym: SymId, elem: TypeId) Allocator.Error!TypeId {
        var key = GenericTypeKey{ .item_id = NONE };
        key.const_args[0] = if (sym == self.channel_names[1]) 8 else 9;
        key.setTypeArg(0, elem);
        if (self.generic_type_cache.get(key)) |ty| return ty;
        const ptr = try self.internPtr(gpa, try self.internVec(gpa, elem), true);
        const ty = try self.createAnonStruct(gpa, sym, &.{sym}, &.{ptr});
        try self.generic_type_cache.put(gpa, key, ty);
        return ty;
    }

    pub fn channelElem(self: *const TypeContext, ty: TypeId) ?TypeId {
        if (ty >= self.types.len or self.types.items(.tag)[ty] != .struct_ty) return null;
        const sid = self.types.items(.a)[ty];
        const sym = self.structs.items(.name)[sid];
        if (sym != self.channel_names[0] and sym != self.channel_names[1]) return null;
        const ptr = self.fields.items(.ty)[self.structs.items(.field_start)[sid]];
        return self.types.items(.a)[self.types.items(.a)[ptr]];
    }

    pub fn internTuple(self: *TypeContext, gpa: Allocator, elems: []const TypeId) !TypeId {
        if (elems.len == 0) return TY_VOID;
        const start: u32 = @intCast(self.extra_types.items.len);
        try self.extra_types.appendSlice(gpa, elems);
        return self.internRaw(gpa, .tuple, start, @intCast(elems.len));
    }

    pub fn internFnPtr(self: *TypeContext, gpa: Allocator, ret_ty: TypeId, params: []const TypeId) !TypeId {
        const start: u32 = @intCast(self.extra_types.items.len);
        try self.extra_types.append(gpa, ret_ty);
        try self.extra_types.appendSlice(gpa, params);
        return self.internRaw(gpa, .fn_ptr, start, @intCast(params.len));
    }

    fn internRaw(self: *TypeContext, gpa: Allocator, tag: TypeTag, a: u32, b: u32) Allocator.Error!TypeId {
        if (self.slots.len == 0) try self.rehash(gpa, 128);
        if ((self.types.len + 1) * 10 >= self.slots.len * 7) {
            try self.rehash(gpa, self.slots.len * 2);
        }

        const h = self.hashTypeKey(tag, a, b);
        const mask = self.slots.len - 1;
        var pos: usize = @truncate(h & mask);

        const tags = self.types.items(.tag);
        const as = self.types.items(.a);
        const bs = self.types.items(.b);
        const hashes = self.types.items(.hash);

        while (true) {
            const slot = self.slots[pos];
            if (slot == 0) break;
            const tid = slot - 1;
            if (hashes[tid] == h and tags[tid] == tag and self.typeRowEql(tag, as[tid], bs[tid], a, b)) {
                return tid;
            }
            pos = (pos + 1) & mask;
        }

        const new_id: TypeId = @intCast(self.types.len);
        try self.types.append(gpa, .{ .tag = tag, .a = a, .b = b, .hash = h });
        self.slots[pos] = new_id + 1;
        return new_id;
    }

    fn hashTypeKey(self: *const TypeContext, tag: TypeTag, a: u32, b: u32) u64 {
        const pair = [_]u32{ a, b };
        const words: []const u32 = switch (tag) {
            .tuple => self.extra_types.items[a .. a + b],
            .fn_ptr => self.extra_types.items[a .. a + 1 + b],
            else => return std.hash.Wyhash.hash(@backingInt(tag), std.mem.asBytes(&pair)),
        };
        return std.hash.Wyhash.hash(@backingInt(tag), std.mem.sliceAsBytes(words));
    }

    fn typeRowEql(self: *const TypeContext, tag: TypeTag, a1: u32, b1: u32, a2: u32, b2: u32) bool {
        switch (tag) {
            .tuple => {
                if (b1 != b2) return false;
                return std.mem.eql(TypeId, self.extra_types.items[a1 .. a1 + b1], self.extra_types.items[a2 .. a2 + b2]);
            },
            .fn_ptr => {
                if (b1 != b2) return false;
                return std.mem.eql(TypeId, self.extra_types.items[a1 .. a1 + 1 + b1], self.extra_types.items[a2 .. a2 + 1 + b2]);
            },
            else => return a1 == a2 and b1 == b2,
        }
    }

    fn rehash(self: *TypeContext, gpa: Allocator, new_cap: usize) Allocator.Error!void {
        const cap = std.math.ceilPowerOfTwo(usize, @max(128, new_cap)) catch std.math.maxInt(usize);
        const new_slots = try gpa.alloc(u32, cap);
        @memset(new_slots, 0);
        const mask = cap - 1;
        const hashes = self.types.items(.hash);
        for (0..self.types.len) |i| {
            var pos: usize = @truncate(hashes[i] & mask);
            while (new_slots[pos] != 0) pos = (pos + 1) & mask;
            new_slots[pos] = @intCast(i + 1);
        }
        if (self.slots.len > 0) gpa.free(self.slots);
        self.slots = new_slots;
    }

    // --- Flat u32 Union-Find Inference ---

    pub fn freshVar(self: *TypeContext, gpa: Allocator) !TypeId {
        const vid: u32 = @intCast(self.uf_parent.items.len);
        try self.uf_parent.append(gpa, vid);
        try self.uf_bound.append(gpa, NONE);
        return self.internRaw(gpa, .type_var, vid, 0);
    }

    pub fn ufFind(self: *TypeContext, v_in: u32) u32 {
        var v = v_in;
        while (self.uf_parent.items[v] != v) {
            const p = self.uf_parent.items[v];
            self.uf_parent.items[v] = self.uf_parent.items[p];
            v = p;
        }
        return v;
    }

    pub fn resolveType(self: *TypeContext, ty_in: TypeId) TypeId {
        var ty = ty_in;
        var steps: u32 = 0;
        while (steps < 32 and ty < self.types.len) : (steps += 1) {
            if (self.types.items(.tag)[ty] != .type_var) return ty;
            const root = self.ufFind(self.types.items(.a)[ty]);
            const bound = self.uf_bound.items[root];
            if (bound == NONE) return ty;
            ty = bound;
        }
        return ty;
    }

    fn occursIn(self: *TypeContext, root: u32, ty: TypeId) bool {
        return self.occursInDepth(root, ty, 0);
    }

    fn occursInDepth(self: *TypeContext, root: u32, input: TypeId, depth: u32) bool {
        // Reject a binding if we cannot prove the variable absent.
        if (depth >= 64) return true;
        const ty = self.resolveType(input);
        if (ty >= self.types.len) return true;
        const tag = self.types.items(.tag)[ty];
        const a = self.types.items(.a)[ty];
        const b = self.types.items(.b)[ty];
        switch (tag) {
            .type_var => return self.ufFind(a) == root,
            .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .slice, .array, .option_ty, .vec_ty, .range_ty, .box_ty, .set_ty, .cow_ty, .cell_ty, .mutex_ty, .weak_ty, .once_lock_ty, .lazy_lock_ty, .atomic_ty, .dyn_callable => return self.occursInDepth(root, a, depth + 1),
            .result_ty, .map_ty => return self.occursInDepth(root, a, depth + 1) or
                self.occursInDepth(root, b, depth + 1),
            .closure_ty => return self.occursInDepth(root, b, depth + 1),
            .dyn_trait => return b != 0 and self.iterator_sym != null and self.iterator_sym.?.index() == a and
                self.occursInDepth(root, b - 1, depth + 1),
            .tuple, .fn_ptr => {
                const count = b + @as(u32, @intFromBool(tag == .fn_ptr));
                for (self.extra_types.items[a .. a + count]) |child| {
                    if (self.occursInDepth(root, child, depth + 1)) return true;
                }
            },
            .struct_ty, .enum_ty => {
                // Synthetic wrappers store their arguments directly in fields.
                if (tag == .struct_ty and self.structs.items(.item_id)[a] == NONE) {
                    const start = self.structs.items(.field_start)[a];
                    const len = self.structs.items(.field_len)[a];
                    for (self.fields.items(.ty)[start .. start + len]) |field| {
                        if (self.occursInDepth(root, field, depth + 1)) return true;
                    }
                }
                if (self.boundElem(ty)) |elem| return self.occursInDepth(root, elem, depth + 1);
                // Follow arguments, never recursive nominal definitions.
                const subst = self.nominalSubst(ty).?;
                for (subst.args[0..subst.len]) |arg| {
                    if (self.occursInDepth(root, arg, depth + 1)) return true;
                }
            },
            .prim, .generic_param, .string_ty, .read_dir_ty, .dir_entry_ty, .metadata_ty => {},
        }
        return false;
    }

    pub fn unify(self: *TypeContext, a_in: TypeId, b_in: TypeId) bool {
        const a = self.resolveType(a_in);
        const b = self.resolveType(b_in);
        if (a == b) return true;
        if (a == TY_ERROR or b == TY_ERROR or a == TY_NEVER or b == TY_NEVER) return true;

        const tags = self.types.items(.tag);
        const as = self.types.items(.a);
        const bs = self.types.items(.b);

        if (tags[a] == .type_var) {
            const ra = self.ufFind(as[a]);
            if (tags[b] == .type_var) {
                const rb = self.ufFind(as[b]);
                if (ra != rb) self.uf_parent.items[ra] = rb;
            } else {
                if (self.occursIn(ra, b)) return false;
                self.uf_bound.items[ra] = b;
            }
            return true;
        }
        if (tags[b] == .type_var) {
            const rb = self.ufFind(as[b]);
            if (self.occursIn(rb, a)) return false;
            self.uf_bound.items[rb] = a;
            return true;
        }
        if (tags[a] == tags[b]) {
            return switch (tags[a]) {
                .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .weak_ty, .slice, .atomic_ty, .option_ty => self.unify(as[a], as[b]),
                .array, .cow_ty => bs[a] == bs[b] and self.unify(as[a], as[b]),
                .result_ty => self.unify(as[a], as[b]) and self.unify(bs[a], bs[b]),
                else => a == b,
            };
        }
        return false;
    }

    // --- Type Classification Helpers ---

    pub fn isSigned(self: *const TypeContext, ty: TypeId) bool {
        _ = self;
        return switch (ty) {
            TY_I8, TY_I16, TY_I32, TY_I64, TY_I128, TY_ISIZE, TY_ORDERING => true,
            else => false,
        };
    }

    pub fn isInt(self: *const TypeContext, ty: TypeId) bool {
        return (ty >= TY_U8 and ty <= TY_ISIZE) or self.isInt128(ty);
    }

    pub fn isInt128(self: *const TypeContext, ty: TypeId) bool {
        _ = self;
        return ty == TY_I128 or ty == TY_U128;
    }

    pub fn isFloat(self: *const TypeContext, ty: TypeId) bool {
        _ = self;
        return ty == TY_F32 or ty == TY_F64;
    }

    pub fn isFatDyn(self: *const TypeContext, ty: TypeId) bool {
        // Only direct owners and borrows of dyn are fat. &Arc<dyn T> points at the pair.
        if (ty >= self.types.len) return false;
        switch (self.types.items(.tag)[ty]) {
            .ref_imm, .ref_mut, .box_ty => {},
            else => return false,
        }
        const inner = self.types.items(.a)[ty];
        if (inner >= self.types.len) return false;
        return switch (self.types.items(.tag)[inner]) {
            .dyn_trait, .dyn_callable => true,
            else => false,
        };
    }

    pub fn dynIteratorItem(self: *const TypeContext, ws: *const workspace.Workspace, ty: TypeId) ?TypeId {
        const base = self.derefAll(ty);
        if (base >= self.types.len or self.types.items(.tag)[base] != .dyn_trait or
            self.dynTraitSym(base) != ws.interner.lookup("Iterator")) return null;
        const encoded = self.types.items(.b)[base];
        return if (encoded == 0) null else encoded - 1;
    }

    pub fn dynTraitSym(self: *const TypeContext, ty: TypeId) ?SymId {
        if (ty >= self.types.len) return null;
        var inner = switch (self.types.items(.tag)[ty]) {
            .ref_imm, .ref_mut => self.types.items(.a)[ty],
            else => ty,
        };
        if (inner < self.types.len and self.types.items(.tag)[inner] == .box_ty)
            inner = self.types.items(.a)[inner];
        if (inner >= self.types.len) return null;
        const sym = switch (self.types.items(.tag)[inner]) {
            .dyn_trait => self.types.items(.a)[inner],
            .dyn_callable => self.types.items(.b)[inner],
            else => return null,
        };
        return @as(SymId, @fromBackingInt(@intCast(sym)));
    }

    fn sliceTailIndex(self: *const TypeContext, ty: TypeId) ?u32 {
        if (ty >= self.types.len or self.types.items(.tag)[ty] != .struct_ty) return null;
        const sid = self.types.items(.a)[ty];
        if (self.structs.items(.is_union)[sid]) return null;
        const count = self.structs.items(.field_len)[sid];
        if (count == 0) return null;
        const last = self.structs.items(.field_start)[sid] + (count - 1);
        const tail = self.fields.items(.ty)[last];
        if (tail >= self.types.len or self.types.items(.tag)[tail] != .slice) return null;
        return count - 1;
    }

    pub fn sliceTail(self: *TypeContext, ty: TypeId) ?FieldLoc {
        const index = self.sliceTailIndex(ty) orelse return null;
        return self.lookupStructFieldByIndex(ty, index);
    }

    pub fn isDstRef(self: *const TypeContext, ty: TypeId) bool {
        const inner = self.derefType(ty);
        return inner != ty and self.sliceTailIndex(inner) != null;
    }

    pub fn isFatSlice(self: *const TypeContext, ty: TypeId) bool {
        if (ty == TY_SLICE_U8) return true;
        if (ty >= self.types.len) return false;
        const tag = self.types.items(.tag)[ty];
        if (tag == .ref_imm or tag == .ref_mut or tag == .ptr_const or tag == .ptr_mut or tag == .box_ty) {
            const inner = self.types.items(.a)[ty];
            if (inner == TY_STR) return true;
            if (inner < self.types.len and self.types.items(.tag)[inner] == .slice) return true;
        }
        return false;
    }

    pub fn sliceElemType(self: *const TypeContext, ty: TypeId) ?TypeId {
        if (ty == TY_SLICE_U8) return TY_U8;
        if (ty >= self.types.len) return null;
        const tag = self.types.items(.tag)[ty];
        if (self.isFatSlice(ty)) {
            const inner = self.types.items(.a)[ty];
            if (inner == TY_STR) return TY_U8;
            if (inner < self.types.len and self.types.items(.tag)[inner] == .slice) {
                return self.types.items(.a)[inner];
            }
        }
        if (tag == .slice) return self.types.items(.a)[ty];
        return null;
    }

    pub fn isAggregate(self: *const TypeContext, ty: TypeId) bool {
        if (ty >= self.types.len) return false;
        return switch (self.types.items(.tag)[ty]) {
            .struct_ty, .array, .option_ty, .result_ty, .tuple, .vec_ty, .string_ty, .range_ty, .closure_ty, .map_ty, .set_ty, .cow_ty, .read_dir_ty, .dir_entry_ty, .metadata_ty, .cell_ty, .atomic_ty, .mutex_ty, .once_lock_ty, .lazy_lock_ty => true,
            .dyn_callable => true,
            .enum_ty => self.enumHasPayload(ty),
            else => false,
        };
    }

    pub fn enumHasPayload(self: *const TypeContext, ty: TypeId) bool {
        if (ty >= self.types.len or self.types.items(.tag)[ty] != .enum_ty) return false;
        const eid = self.types.items(.a)[ty];
        return self.enums.items(.has_payload)[eid];
    }

    pub fn derefType(self: *const TypeContext, ty: TypeId) TypeId {
        if (ty >= self.types.len) return ty;
        return switch (self.types.items(.tag)[ty]) {
            .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .box_ty => self.types.items(.a)[ty],
            else => ty,
        };
    }

    pub fn derefAll(self: *const TypeContext, ty_in: TypeId) TypeId {
        var ty = ty_in;
        var steps: u32 = 0;
        while (steps < 8 and ty < self.types.len) : (steps += 1) {
            const next = self.derefType(ty);
            if (next == ty) break;
            ty = next;
        }
        return ty;
    }

    // --- Exact Size / Align / Field-Offset Layout Calculator ---

    pub fn layoutOf(self: *TypeContext, ty: TypeId) Layout {
        self.provisional_layout = false;
        return self.layoutOfDepth(ty, 0);
    }

    fn layoutOfDepth(self: *TypeContext, ty_in: TypeId, depth: u32) Layout {
        if (depth > 32) return .{ .size = 8, .@"align" = 8 };
        const ty = self.resolveType(ty_in);
        if (ty >= self.types.len) return .{ .size = 8, .@"align" = 8 };

        const tag = self.types.items(.tag)[ty];
        const a = self.types.items(.a)[ty];
        const b = self.types.items(.b)[ty];

        switch (tag) {
            .prim => return switch (ty) {
                TY_VOID, TY_NEVER => .{ .size = 0, .@"align" = 1 },
                TY_BOOL, TY_U8, TY_I8, TY_ORDERING, TY_FP_CATEGORY, TY_ATOMIC_ORDERING => .{ .size = 1, .@"align" = 1 },
                TY_U16, TY_I16 => .{ .size = 2, .@"align" = 2 },
                TY_CHAR, TY_U32, TY_I32, TY_F32 => .{ .size = 4, .@"align" = 4 },
                TY_U64, TY_I64, TY_USIZE, TY_ISIZE, TY_F64, TY_INSTANT, TY_DURATION => .{ .size = 8, .@"align" = 8 },
                TY_U128, TY_I128 => .{ .size = 16, .@"align" = 16 },
                TY_SLICE_U8 => .{ .size = 16, .@"align" = 8 },
                else => .{ .size = 8, .@"align" = 8 },
            },
            .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .box_ty => {
                // Until fields are published, the pointee may still have a slice tail.
                if (a < self.types.len and self.types.items(.tag)[a] == .struct_ty) {
                    const sid = self.types.items(.a)[a];
                    if (self.structs.items(.layout_state)[sid] == .unpublished) self.provisional_layout = true;
                }
                if (self.isFatSlice(ty) or self.isFatDyn(ty) or self.isDstRef(ty)) return .{ .size = 16, .@"align" = 8 };
                return .{ .size = 8, .@"align" = 8 };
            },
            .fn_ptr, .type_var, .generic_param, .weak_ty => return .{ .size = 8, .@"align" = 8 },
            .cell_ty, .atomic_ty => return self.layoutOfDepth(a, depth + 1),
            .metadata_ty => return .{ .size = if (a == 0) @backingInt(MetadataField.blocks) + 8 else 8, .@"align" = 8 },
            .range_ty => {
                // Preserve the two word slots used by integer iterators.
                const elem = self.layoutOfDepth(a, depth + 1);
                const alignment = @max(elem.@"align", 8);
                return .{ .size = 2 *| alignUp(@max(elem.size, 8), alignment), .@"align" = alignment };
            },
            .dyn_trait, .dyn_callable => return .{ .size = 16, .@"align" = 8 },
            .vec_ty => return .{ .size = if (b == 0) 24 else 32, .@"align" = 8 },
            .string_ty, .map_ty, .set_ty => return .{ .size = 24, .@"align" = 8 },
            .cow_ty, .read_dir_ty => return .{ .size = 32, .@"align" = 8 },
            .dir_entry_ty => return .{ .size = dir_entry_size, .@"align" = 8 },
            .closure_ty => {
                const env_ty = b;
                const env_l = self.layoutOfDepth(env_ty, depth + 1);
                return .{ .size = @max(env_l.size, 8), .@"align" = @max(env_l.@"align", 8) };
            },
            .enum_ty => {
                const eid: EnumId = a;
                const state = self.enums.items(.layout_state)[eid];
                if (state == .done) {
                    return .{
                        .size = self.enums.items(.size)[eid],
                        .@"align" = self.enums.items(.@"align")[eid],
                    };
                }
                if (state == .computing) return .{ .size = 8, .@"align" = 8 };
                const v_start = self.enums.items(.variant_start)[eid];
                const v_count = self.enums.items(.variant_count)[eid];
                var has_payload = false;
                var max_payload_sz: u32 = 0;
                var max_al: u32 = 8;
                const p_starts = self.enum_variants.items(.payload_start);
                const p_lens = self.enum_variants.items(.payload_len);
                // A generic layout can visit an enum before its variants are published.
                // Leave it pending so the full payload can be computed later.
                if (v_count == 0 or v_start > p_lens.len or v_count > p_lens.len - v_start) {
                    // Enclosing generic types must not cache offsets derived from this estimate.
                    if (state == .unpublished or v_count != 0) self.provisional_layout = true;
                    return self.layoutOfDepth(self.enums.items(.unit_ty)[eid], depth + 1);
                }
                self.enums.items(.layout_state)[eid] = .computing;
                for (v_start..v_start + v_count) |vi| {
                    const pl = p_lens[vi];
                    if (pl > 0) {
                        has_payload = true;
                        var off: u32 = 0;
                        for (self.enum_payload_tys.items[p_starts[vi] .. p_starts[vi] + pl]) |pt| {
                            const fl = self.layoutOfDepth(pt, depth + 1);
                            const al = @max(fl.@"align", 1);
                            off = alignUp(off, al);
                            off +|= fl.size;
                            if (al > max_al) max_al = al;
                        }
                        if (off > max_payload_sz) max_payload_sz = off;
                    }
                }
                const payload_off = alignUp(8, max_al);
                const total = if (has_payload)
                    alignUp(payload_off +| max_payload_sz, max_al)
                else
                    self.layoutOfDepth(self.enums.items(.unit_ty)[eid], depth + 1).size;
                const final_al = if (has_payload) max_al else total;
                if (self.provisional_layout) {
                    self.enums.items(.layout_state)[eid] = .pending;
                    return .{ .size = total, .@"align" = final_al };
                }
                self.enums.items(.has_payload)[eid] = has_payload;
                self.enums.items(.size)[eid] = total;
                self.enums.items(.@"align")[eid] = final_al;
                self.enums.items(.layout_state)[eid] = .done;
                return .{ .size = total, .@"align" = final_al };
            },
            .slice => return .{ .size = 16, .@"align" = 8 },
            .array => {
                const elem = self.layoutOfDepth(a, depth + 1);
                const stride = alignUp(elem.size, @max(elem.@"align", 1));
                return .{ .size = stride *| b, .@"align" = @max(elem.@"align", 1) };
            },
            .option_ty, .once_lock_ty, .mutex_ty, .lazy_lock_ty => {
                const inner = self.layoutOfDepth(a, depth + 1);
                const payload_off = alignUp(8, @max(inner.@"align", 8));
                const total = alignUp(payload_off +| inner.size, @max(inner.@"align", 8));
                return .{ .size = total, .@"align" = @max(inner.@"align", 8) };
            },
            .result_ty => {
                const ok_l = self.layoutOfDepth(a, depth + 1);
                const err_l = self.layoutOfDepth(b, depth + 1);
                const max_sz = @max(ok_l.size, err_l.size);
                const max_al = @max(@as(u32, 8), @max(ok_l.@"align", err_l.@"align"));
                const payload_off = alignUp(8, max_al);
                return .{ .size = alignUp(payload_off +| max_sz, max_al), .@"align" = max_al };
            },
            .tuple => {
                var off: u32 = 0;
                var max_al: u32 = 1;
                for (self.extra_types.items[a .. a + b]) |et| {
                    const el = self.layoutOfDepth(et, depth + 1);
                    const al = @max(el.@"align", 1);
                    off = alignUp(off, al);
                    off +|= el.size;
                    if (al > max_al) max_al = al;
                }
                return .{ .size = alignUp(off, max_al), .@"align" = max_al };
            },
            .struct_ty => {
                const sid: StructId = a;
                const state = self.structs.items(.layout_state)[sid];
                if (state == .done) {
                    return .{
                        .size = self.structs.items(.size)[sid],
                        .@"align" = self.structs.items(.@"align")[sid],
                    };
                }
                if (state == .unpublished) {
                    self.provisional_layout = true;
                    return .{ .size = 8, .@"align" = @max(self.structs.items(.@"align")[sid], 1) };
                }
                if (state == .computing) {
                    // Recursive cycle guard (e.g. indirect/cyclic generic struct in real-world crate).
                    return .{ .size = 8, .@"align" = 8 };
                }
                self.structs.items(.layout_state)[sid] = .computing;
                const f_start = self.structs.items(.field_start)[sid];
                const f_len = self.structs.items(.field_len)[sid];
                var off: u32 = 0;
                var max_al = self.structs.items(.@"align")[sid];
                const is_union = self.structs.items(.is_union)[sid];
                const tail = self.sliceTailIndex(ty);
                for (f_start..f_start + f_len) |fi| {
                    const ft = self.fields.items(.ty)[fi];
                    // A slice tail stores inline elements. Only the pointer
                    // carries the length. Compute the zero-element layout here.
                    const fl: Layout = if (tail != null and fi == f_start + tail.?)
                        .{ .size = 0, .@"align" = self.layoutOfDepth(self.types.items(.a)[ft], depth + 1).@"align" }
                    else
                        self.layoutOfDepth(ft, depth + 1);
                    const al = @max(fl.@"align", 1);
                    const offset = if (is_union) 0 else alignUp(off, al);
                    self.fields.items(.offset)[fi] = offset;
                    self.fields.items(.size)[fi] = fl.size;
                    self.fields.items(.@"align")[fi] = al;
                    off = @max(off, offset +| fl.size);
                    if (al > max_al) max_al = al;
                }
                const total = alignUp(off, max_al);
                if (self.provisional_layout) {
                    self.structs.items(.layout_state)[sid] = .pending;
                    return .{ .size = total, .@"align" = max_al };
                }
                self.structs.items(.size)[sid] = total;
                self.structs.items(.@"align")[sid] = max_al;
                self.structs.items(.layout_state)[sid] = .done;
                return .{ .size = total, .@"align" = max_al };
            },
        }
    }

    pub fn lookupStructField(self: *TypeContext, ty_in: TypeId, field_name: SymId) ?FieldLoc {
        const ty = self.derefType(self.resolveType(ty_in));
        if (ty >= self.types.len or self.types.items(.tag)[ty] != .struct_ty) return null;
        _ = self.layoutOf(ty);
        const sid = self.types.items(.a)[ty];
        const f_start = self.structs.items(.field_start)[sid];
        const f_len = self.structs.items(.field_len)[sid];
        const names = self.fields.items(.name);
        const offsets = self.fields.items(.offset);
        const tys = self.fields.items(.ty);
        for (0..f_len) |idx| {
            const fi = f_start + idx;
            if (names[fi] == field_name) {
                return .{ .index = @intCast(idx), .offset = offsets[fi], .ty = tys[fi] };
            }
        }
        return null;
    }

    pub fn lookupStructFieldByIndex(self: *TypeContext, ty_in: TypeId, field_idx: u32) ?FieldLoc {
        const ty = self.derefType(self.resolveType(ty_in));
        if (ty >= self.types.len or self.types.items(.tag)[ty] != .struct_ty) return null;
        _ = self.layoutOf(ty);
        const sid = self.types.items(.a)[ty];
        const f_start = self.structs.items(.field_start)[sid];
        const f_len = self.structs.items(.field_len)[sid];
        if (field_idx >= f_len) return null;
        const fi = f_start + field_idx;
        return .{
            .index = field_idx,
            .offset = self.fields.items(.offset)[fi],
            .ty = self.fields.items(.ty)[fi],
        };
    }

    pub fn builtinOwner(self: *const TypeContext, deref_ty: TypeId) ?[]const u8 {
        if (deref_ty >= self.types.len) return null;
        if (self.isIoError(deref_ty)) return resolve.io_error_owner;
        return switch (deref_ty) {
            TY_BOOL => "bool",
            TY_CHAR => "char",
            TY_STR => "str",
            TY_U8 => "u8",
            TY_U16 => "u16",
            TY_U32 => "u32",
            TY_U64 => "u64",
            TY_U128 => "u128",
            TY_USIZE => "usize",
            TY_I8 => "i8",
            TY_I16 => "i16",
            TY_I32 => "i32",
            TY_I64 => "i64",
            TY_I128 => "i128",
            TY_ISIZE => "isize",
            TY_F32 => "f32",
            TY_F64 => "f64",
            else => switch (self.types.items(.tag)[deref_ty]) {
                .ptr_const => "*const",
                .ptr_mut => "*mut",
                .array => blk: {
                    for (self.neon_types, std.enums.values(resolve.NeonType)) |ty, kind| {
                        if (ty == deref_ty) break :blk @tagName(kind);
                    }
                    break :blk null;
                },
                .option_ty => "Option",
                .result_ty => "Result",
                .vec_ty => switch (self.types.items(.b)[deref_ty]) {
                    0 => "Vec",
                    2 => "VecDeque",
                    else => null,
                },
                else => null,
            },
        };
    }

    pub fn structNameSym(self: *const TypeContext, ty_in: TypeId) ?SymId {
        const ty = self.derefAll(ty_in);
        if (ty >= self.types.len) return null;
        return switch (self.types.items(.tag)[ty]) {
            .struct_ty => self.structs.items(.name)[self.types.items(.a)[ty]],
            .enum_ty => self.enums.items(.name)[self.types.items(.a)[ty]],
            else => null,
        };
    }

    pub fn lookupEnumVariant(self: *const TypeContext, ty_in: TypeId, variant_name: SymId) ?EnumVariantLoc {
        const ty = self.derefAll(ty_in);
        if (ty >= self.types.len or self.types.items(.tag)[ty] != .enum_ty) return null;
        const eid = self.types.items(.a)[ty];
        const v_start = self.enums.items(.variant_start)[eid];
        const v_count = self.enums.items(.variant_count)[eid];
        const names = self.enum_variants.items(.name);
        const discrs = self.enum_variants.items(.discr);
        const p_starts = self.enum_variants.items(.payload_start);
        const p_lens = self.enum_variants.items(.payload_len);
        const is_structs = self.enum_variants.items(.is_struct);
        for (0..v_count) |idx| {
            const vi = v_start + idx;
            if (names[vi] == variant_name) {
                return .{
                    .index = @intCast(idx),
                    .discr = discrs[vi],
                    .payload_tys = self.enum_payload_tys.items[p_starts[vi] .. p_starts[vi] + p_lens[vi]],
                    .field_names = self.enum_payload_field_names.items[p_starts[vi] .. p_starts[vi] + p_lens[vi]],
                    .is_struct = is_structs[vi],
                };
            }
        }
        return null;
    }

    pub fn nominalSubst(self: *const TypeContext, ty: TypeId) ?*const TypeSubst {
        if (ty >= self.types.len) return null;
        const index = self.types.items(.a)[ty];
        return switch (self.types.items(.tag)[ty]) {
            .struct_ty => &self.structs.items(.subst)[index],
            .enum_ty => &self.enums.items(.subst)[index],
            else => null,
        };
    }

    pub fn substituteType(self: *TypeContext, gpa: Allocator, ty: TypeId, subst: *const TypeSubst) Allocator.Error!TypeId {
        if (ty >= self.types.len) return ty;
        if (self.boundElem(ty)) |inner| return self.boundType(gpa, try self.substituteType(gpa, inner, subst));
        if (self.channelElem(ty)) |inner|
            return self.internChannelEndpoint(gpa, self.structs.items(.name)[self.types.items(.a)[ty]], try self.substituteType(gpa, inner, subst));
        if (self.wrappingInner(ty)) |inner|
            return self.internWrappingType(gpa, self.structs.items(.name)[self.types.items(.a)[ty]], try self.substituteType(gpa, inner, subst));
        const tag = self.types.items(.tag)[ty];
        const a = self.types.items(.a)[ty];
        const b = self.types.items(.b)[ty];
        return switch (tag) {
            .generic_param => subst.lookup(@fromBackingInt(@intCast(a))) orelse ty,
            .dyn_callable => self.internRaw(gpa, .dyn_callable, try self.substituteType(gpa, a, subst), b),
            .fn_ptr => blk: {
                const ret = try self.substituteType(gpa, self.extra_types.items[a], subst);
                const params = try gpa.alloc(TypeId, b);
                defer gpa.free(params);
                for (params, 0..) |*param, i|
                    param.* = try self.substituteType(gpa, self.extra_types.items[a + 1 + i], subst);
                break :blk self.internFnPtr(gpa, ret, params);
            },
            .ref_imm, .ref_mut => if (self.isPathRef(ty)) ty else self.internRef(gpa, try self.substituteType(gpa, a, subst), tag == .ref_mut),
            .ptr_const => self.internPtr(gpa, try self.substituteType(gpa, a, subst), false),
            .ptr_mut => self.internPtr(gpa, try self.substituteType(gpa, a, subst), true),
            .slice => self.internSlice(gpa, try self.substituteType(gpa, a, subst)),
            .array => self.internArray(gpa, try self.substituteType(gpa, a, subst), b),
            .option_ty => self.internOption(gpa, try self.substituteType(gpa, a, subst)),
            .result_ty => self.internResult(gpa, try self.substituteType(gpa, a, subst), try self.substituteType(gpa, b, subst)),
            .range_ty => self.internRangeKind(gpa, try self.substituteType(gpa, a, subst), @fromBackingInt(@intCast(b))),
            .vec_ty => self.internRaw(gpa, .vec_ty, try self.substituteType(gpa, a, subst), b),
            .once_lock_ty => self.internOnce(gpa, try self.substituteType(gpa, a, subst)),
            .lazy_lock_ty => self.internRaw(gpa, .lazy_lock_ty, try self.substituteType(gpa, a, subst), 0),
            .mutex_ty => self.internRaw(gpa, .mutex_ty, try self.substituteType(gpa, a, subst), b),
            .weak_ty => self.internWeak(gpa, try self.substituteType(gpa, a, subst)),
            .atomic_ty => self.internAtomic(gpa, try self.substituteType(gpa, a, subst)),
            .cell_ty => self.internRaw(gpa, .cell_ty, try self.substituteType(gpa, a, subst), b),
            .box_ty => self.internRaw(gpa, .box_ty, try self.substituteType(gpa, a, subst), b),
            .map_ty => self.internMap(gpa, try self.substituteType(gpa, a, subst), try self.substituteType(gpa, b, subst)),
            .set_ty => self.internSet(gpa, try self.substituteType(gpa, a, subst)),
            .cow_ty => self.internRaw(gpa, .cow_ty, try self.substituteType(gpa, a, subst), b),
            .tuple => blk: {
                var elems: [8]TypeId = undefined;
                const n = @min(b, 8);
                for (0..n) |i| {
                    elems[i] = try self.substituteType(gpa, self.extra_types.items[a + i], subst);
                }
                break :blk self.internTuple(gpa, elems[0..n]);
            },
            else => ty,
        };
    }

    pub fn fnSigParams(self: *const TypeContext, sig: FnSig) []const FnParamSig {
        return self.fn_params.items[sig.param_start .. sig.param_start + sig.param_len];
    }
};

inline fn alignUp(val: u32, alignment: u32) u32 {
    if (alignment <= 1) return val;
    const mask = alignment - 1;
    return (val +| mask) & ~mask;
}

/// Runs full workspace type registration, layout calculation, and signature checking
/// in Kahn topological order.
pub fn checkWorkspace(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
) !TypeContext {
    var ctx = try TypeContext.init(gpa);
    errdefer ctx.deinit(gpa);

    const kinds = res.items.items(.kind);
    const names = res.items.items(.name);
    const file_ids = res.items.items(.file_id);
    const ast_nodes = res.items.items(.ast_node);

    // Count compact kind tags before touching the per-file ASTs.
    var functions: u32 = 0;
    var structs: u32 = 0;
    var enums: u32 = 0;
    var aliases: u32 = 0;
    for (kinds) |kind| switch (kind) {
        .fn_def, .method_def => functions += 1,
        .struct_def, .union_def => structs += 1,
        .enum_def => enums += 1,
        .type_alias => aliases += 1,
        else => {},
    };
    ctx.fn_sigs.rows = try gpa.alloc(?FnSig, kinds.len);
    @memset(ctx.fn_sigs.rows, null);
    try ctx.fn_params.ensureTotalCapacity(gpa, @as(usize, functions) * 2);
    try ctx.structs.ensureTotalCapacity(gpa, structs);
    try ctx.enums.ensureTotalCapacity(gpa, enums);
    try ctx.item_to_type.ensureTotalCapacity(gpa, structs + enums + aliases);
    const type_count = ctx.types.len + structs + enums + functions / 4;
    try ctx.types.ensureTotalCapacity(gpa, type_count);
    if (type_count * 10 >= ctx.slots.len * 7) try ctx.rehash(gpa, type_count * 2);

    var field_count: usize = 0;
    var variant_count: usize = 0;
    // Pass 1: Pre-declare all struct and enum TypeIds so mutually recursive types resolve cleanly.
    for (res.topo_order.items) |item_id| {
        switch (kinds[item_id]) {
            .struct_def, .union_def => {
                const sid: StructId = @intCast(ctx.structs.len);
                const fi = file_ids[item_id];
                const node = ast_nodes[item_id];
                const ast = &ws.files.items(.ast)[fi];
                field_count += ast.nodes.items(.rhs)[node] - ast.nodes.items(.lhs)[node];
                const repr = ast.reprs.get(node) orelse parser.Repr{};
                ctx.structs.appendAssumeCapacity(.{
                    .item_id = item_id,
                    .name = names[item_id],
                    .is_union = kinds[item_id] == .union_def,
                    .is_tuple = false,
                    .is_repr_c = repr.is_c,
                    .field_start = 0,
                    .field_len = 0,
                    .size = 0,
                    .@"align" = repr.min_align,
                    .layout_state = .unpublished,
                });
                const tid = try ctx.internRaw(gpa, .struct_ty, sid, 0);
                ctx.item_to_type.putAssumeCapacityNoClobber(item_id, tid);
            },
            .enum_def => {
                const eid: EnumId = @intCast(ctx.enums.len);
                const fi = file_ids[item_id];
                const node = ast_nodes[item_id];
                const ast = &ws.files.items(.ast)[fi];
                variant_count += ast.nodes.items(.rhs)[node] - ast.nodes.items(.lhs)[node];
                ctx.enums.appendAssumeCapacity(.{
                    .item_id = item_id,
                    .name = names[item_id],
                    .variant_start = 0,
                    .variant_count = 0,
                    .has_payload = false,
                    .unit_ty = unitEnumType(ast.reprs.get(node) orelse parser.Repr{}),
                    .default_variant_idx = 0,
                    .size = 8,
                    .@"align" = 8,
                    .layout_state = .unpublished,
                });
                const tid = try ctx.internRaw(gpa, .enum_ty, eid, 0);
                ctx.item_to_type.putAssumeCapacityNoClobber(item_id, tid);
            },
            else => {},
        }
    }

    // Generic instantiations append and populate their own rows during resolution.
    const declared_structs = ctx.structs.len;
    const declared_enums = ctx.enums.len;
    try ctx.fields.ensureTotalCapacity(gpa, field_count);
    try ctx.enum_variants.ensureTotalCapacity(gpa, variant_count);

    // Pass 2: Resolve type aliases.
    for (res.topo_order.items) |item_id| {
        if (kinds[item_id] == .type_alias) {
            const fi = file_ids[item_id];
            const node = ast_nodes[item_id];
            const ast = &ws.files.items(.ast)[fi];
            const target_node = ast.nodes.items(.rhs)[node];
            if (target_node != parser.null_node) {
                var alias_subst = TypeSubst{};
                alias_subst.setItemScope(res, item_id);
                const target_ty = try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, target_node, &alias_subst);
                ctx.item_to_type.putAssumeCapacityNoClobber(item_id, target_ty);
            }
        }
    }

    // Pass 3: Resolve struct fields & compute exact layouts.
    for (0..declared_structs) |sid_usize| {
        const sid: StructId = @intCast(sid_usize);
        const item_id = ctx.structs.items(.item_id)[sid];
        const fi = file_ids[item_id];
        const node = ast_nodes[item_id];
        const ast = &ws.files.items(.ast)[fi];
        const lexed = &ws.files.items(.lexed)[fi];
        const src = ws.files.items(.src)[fi];
        var owner = TypeSubst{ .self_ty = ctx.item_to_type.get(item_id) orelse TY_ERROR, .self_owner_sym = names[item_id] };
        owner.setItemScope(res, item_id);

        const span_s = ast.nodes.items(.lhs)[node];
        const span_e = ast.nodes.items(.rhs)[node];
        const field_nodes = ast.extra_data.items[span_s..span_e];

        var enabled_fields: usize = 0;
        for (field_nodes) |fn_node| {
            if (!ast.cfg_disabled_nodes.contains(fn_node)) enabled_fields += 1;
        }
        const f_start: u32 = @intCast(ctx.fields.len);
        try ctx.fields.resize(gpa, ctx.fields.len + enabled_fields);
        var is_tuple = false;
        var field_idx: usize = f_start;
        for (field_nodes) |fn_node| {
            if (ast.cfg_disabled_nodes.contains(fn_node)) continue;
            const f_lhs = ast.nodes.items(.lhs)[fn_node];
            const f_rhs = ast.nodes.items(.rhs)[fn_node];
            const f_name: SymId = if (f_lhs == parser.null_node) blk: {
                is_tuple = true;
                break :blk .empty;
            } else try ws.interner.intern(gpa, resolve.tokText(src, lexed, f_lhs));
            const f_ty = try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, f_rhs, &owner);
            ctx.fields.set(field_idx, .{
                .name = f_name,
                .ty = f_ty,
                .offset = 0,
                .size = 0,
                .@"align" = 1,
            });
            field_idx += 1;
        }
        ctx.structs.items(.is_tuple)[sid] = is_tuple;
        ctx.structs.items(.field_start)[sid] = f_start;
        ctx.structs.items(.field_len)[sid] = @intCast(enabled_fields);
        ctx.structs.items(.layout_state)[sid] = .pending;
    }

    // Pass 3b: Resolve enum variant names, discriminants, payload types, and layouts.
    for (0..declared_enums) |eid_usize| {
        const eid: EnumId = @intCast(eid_usize);
        const item_id = ctx.enums.items(.item_id)[eid];
        const fi = file_ids[item_id];
        const node = ast_nodes[item_id];
        const ast = &ws.files.items(.ast)[fi];
        const lexed = &ws.files.items(.lexed)[fi];
        const src = ws.files.items(.src)[fi];
        var owner = TypeSubst{ .self_ty = ctx.item_to_type.get(item_id) orelse TY_ERROR, .self_owner_sym = names[item_id] };
        owner.setItemScope(res, item_id);

        const span_s = ast.nodes.items(.lhs)[node];
        const span_e = ast.nodes.items(.rhs)[node];
        const var_nodes = ast.extra_data.items[span_s..span_e];

        var enabled_vars: usize = 0;
        for (var_nodes) |vnode| {
            if (!ast.cfg_disabled_nodes.contains(vnode)) enabled_vars += 1;
        }
        // Reserve contiguous rows before resolving payloads can instantiate nested enums.
        const v_start: u32 = @intCast(ctx.enum_variants.len);
        try ctx.enum_variants.resize(gpa, ctx.enum_variants.len + enabled_vars);
        var next_discr: u64 = 0;
        var v_rel_idx: usize = 0;
        for (var_nodes) |vnode| {
            if (ast.cfg_disabled_nodes.contains(vnode)) continue;
            const vtok = ast.nodes.items(.main_tok)[vnode];
            const discr_node = ast.nodes.items(.rhs)[vnode];
            const vname = try ws.interner.intern(gpa, resolve.tokText(src, lexed, vtok));
            if (ast.default_nodes.contains(vnode)) {
                ctx.enums.items(.default_variant_idx)[eid] = @intCast(v_rel_idx);
            }
            if (discr_node != parser.null_node) {
                if (evalConstU64(ws, res, &ctx, fi, discr_node, null, 0)) |dv| {
                    next_discr = dv;
                } else {
                    try ctx.recordError(gpa, ws, fi, vtok, "enum_discriminant", "cannot evaluate enum discriminant");
                }
            }
            const p_start: u32 = @intCast(ctx.enum_payload_tys.items.len);
            const p_nodes = ast.enumVariantPayloads(vnode);
            const f_names_opt = ast.enumVariantFieldNames(vnode);
            var enabled_payloads: usize = 0;
            for (p_nodes) |ptn| {
                if (!ast.cfg_disabled_nodes.contains(ptn)) enabled_payloads += 1;
            }
            try ctx.enum_payload_tys.resize(gpa, p_start + enabled_payloads);
            try ctx.enum_payload_field_names.resize(gpa, p_start + enabled_payloads);
            var out_pidx: usize = 0;
            for (p_nodes, 0..) |ptn, pidx| {
                if (ast.cfg_disabled_nodes.contains(ptn)) continue;
                const pty = try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, ptn, &owner);
                ctx.enum_payload_tys.items[p_start + out_pidx] = pty;
                const fn_sym: SymId = if (f_names_opt) |fns|
                    if (pidx < fns.len) try ws.interner.intern(gpa, resolve.tokText(src, lexed, fns[pidx])) else .empty
                else
                    .empty;
                ctx.enum_payload_field_names.items[p_start + out_pidx] = fn_sym;
                out_pidx += 1;
            }
            ctx.enum_variants.set(v_start + v_rel_idx, .{
                .name = vname,
                .discr = next_discr,
                .payload_start = p_start,
                .payload_len = @intCast(enabled_payloads),
                .is_struct = f_names_opt != null,
            });
            next_discr +%= 1;
            v_rel_idx += 1;
        }
        ctx.enums.items(.variant_start)[eid] = v_start;
        ctx.enums.items(.variant_count)[eid] = @intCast(enabled_vars);
        ctx.enums.items(.layout_state)[eid] = .pending;
    }

    for (0..declared_enums) |eid_usize| {
        if (ctx.enums.items(.layout_state)[eid_usize] == .done) continue;
        const item_id = ctx.enums.items(.item_id)[eid_usize];
        if (ctx.item_to_type.get(item_id)) |tid| {
            _ = ctx.layoutOf(tid);
        }
    }

    for (0..declared_structs) |sid_usize| {
        if (ctx.structs.items(.layout_state)[sid_usize] == .done) continue;
        const item_id = ctx.structs.items(.item_id)[sid_usize];
        if (ctx.item_to_type.get(item_id)) |tid| {
            _ = ctx.layoutOf(tid);
        }
    }

    // Pass 4: Resolve function & method signatures in Kahn topological order.
    var signature_names: [256]TypeContext.SignatureName = undefined;
    if (functions >= 256) {
        @memset(&signature_names, .{});
        ctx.signature_names = &signature_names;
    }
    var self_sym: SymId = .empty;
    var last_impl: NodeIndex = parser.null_node;
    var last_file: ?FileId = null;
    var impl_bindings = ImplBindings{};
    for (res.topo_order.items) |item_id| {
        if (kinds[item_id] != .fn_def and kinds[item_id] != .method_def) continue;
        const fi = file_ids[item_id];
        const node = ast_nodes[item_id];
        const ast = &ws.files.items(.ast)[fi];
        const lexed = &ws.files.items(.lexed)[fi];
        const tok_tags = lexed.tokens.items(.tag);

        ctx.signature_name = names[item_id];
        defer ctx.signature_name = .empty;

        // Two impls of the same declaration can have different Self types.
        const impl_node = res.items.items(.impl_node)[item_id];
        if (impl_node == parser.null_node or last_impl != impl_node or last_file != fi) {
            impl_bindings = try implSubst(gpa, ws, res, &ctx, item_id);
            last_impl = impl_node;
            last_file = fi;
        }
        // A method's type parameters shadow visible items even inside Option<N>.
        // Keep them out of the impl bindings shared with sibling methods.
        var subst = impl_bindings.subst;
        const declared = try extractFnGenericParams(gpa, ws, fi, node);
        for (declared.syms[0..declared.len], 0..) |sym, i| {
            if (declared.is_const[i]) continue;
            if (subst.len == subst.params.len) return error.TooManyParams;
            subst.add(sym, try ctx.internGenericParam(gpa, sym));
        }
        const self_ty = subst.self_ty;

        const finfo = ast.fnInfo(node);
        const p_start: u32 = @intCast(ctx.fn_params.items.len);

        ctx.collecting_inputs = .{};
        try ctx.fn_params.ensureUnusedCapacity(gpa, finfo.params.len);
        for (finfo.params) |pnode| {
            const p_tok = ast.nodes.items(.main_tok)[pnode];
            const p_lhs = ast.nodes.items(.lhs)[pnode];
            const p_rhs = ast.nodes.items(.rhs)[pnode];

            if (p_lhs == parser.null_node) {
                // `self`, `&self`, `&mut self`, `mut self`, or `...`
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
                if (self_sym == .empty) self_sym = try ws.interner.intern(gpa, "self");
                const p_ty: TypeId = if (p_rhs != parser.null_node)
                    try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, p_rhs, &subst)
                else if (is_ref)
                    try ctx.internRef(gpa, self_ty, is_mut)
                else
                    self_ty;
                ctx.fn_params.appendAssumeCapacity(.{
                    .name = self_sym,
                    .ty = p_ty,
                    .is_self = true,
                    .self_is_ref = is_ref,
                    .self_is_mut = is_mut,
                });
            } else {
                const pname = try extractPatNameSym(gpa, ws, fi, p_lhs);
                const bound_hint = if (p_rhs != parser.null_node and ast.nodes.items(.tag)[p_rhs] == .ty_impl_trait) blk: {
                    const bound = ast.nodes.items(.lhs)[p_rhs];
                    if (bound == parser.null_node or ast.nodes.items(.tag)[bound] != .ty_path) break :blk TY_ERROR;
                    break :blk try resolveTypePathTokens(gpa, ws, res, &ctx, fi, ast.nodes.items(.lhs)[bound], ast.nodes.items(.rhs)[bound], &subst);
                } else TY_ERROR;
                const p_ty = if (p_rhs != parser.null_node)
                    try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, p_rhs, &subst)
                else
                    try ctx.freshVar(gpa);
                ctx.fn_params.appendAssumeCapacity(.{
                    .name = pname,
                    .bound_hint = bound_hint,
                    .ty = p_ty,
                    .is_self = false,
                    .self_is_ref = false,
                    .self_is_mut = false,
                });
            }
        }

        const inputs = ctx.collecting_inputs.?;
        ctx.collecting_inputs = null;
        const ret_ty: TypeId = if (finfo.ret_ty != parser.null_node)
            try resolveTypeNodeWithSubst(gpa, ws, res, &ctx, fi, finfo.ret_ty, &subst)
        else
            TY_VOID;

        ctx.fn_sigs.rows[item_id] = .{
            .item_id = item_id,
            .inputs = inputs,
            .param_start = p_start,
            .param_len = @intCast(ctx.fn_params.items.len - p_start),
            .ret_ty = ret_ty,
            .owner_type_id = self_ty,
            .fixed_alias = impl_bindings.fixed_alias,
        };
    }

    ctx.signature_names = &.{};
    return ctx;
}

const ImplBindings = struct { subst: TypeSubst = .{}, fixed_alias: bool = false };

fn implSubst(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, item: ItemId) Allocator.Error!ImplBindings {
    const owner = res.items.items(.owner_type)[item];
    var subst = TypeSubst{ .self_owner_sym = owner };
    subst.setItemScope(res, item);
    const impl_node = res.items.items(.impl_node)[item];
    if (impl_node == parser.null_node) {
        if (owner != .empty) {
            if (res.scopedType(res.items.items(.scope)[item], owner) orelse res.lookupType(owner)) |decl|
                subst.self_ty = ctx.item_to_type.get(decl) orelse TY_ERROR;
        }
        return .{ .subst = subst };
    }

    const fi = res.items.items(.file_id)[item];
    const params = try extractImplGenericParams(gpa, ws, fi, impl_node);
    for (0..params.len) |i| {
        if (!params.is_const[i]) subst.add(params.syms[i], try ctx.internGenericParam(gpa, params.syms[i]));
    }
    const target = ws.files.items(.ast)[fi].implInfo(impl_node).self_ty;
    subst.self_ty = try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, target, &subst);
    return .{
        .subst = subst,
        .fixed_alias = params.len == 0 and res.alias_methods.contains(item) and subst.self_ty != TY_ERROR,
    };
}

pub fn resolveTypeNode(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    file_id: FileId,
    ty_node: NodeIndex,
    self_ty: TypeId,
) Allocator.Error!TypeId {
    const subst = TypeSubst{
        .self_ty = self_ty,
        .self_owner_sym = ctx.structNameSym(self_ty) orelse .empty,
    };
    return resolveTypeNodeWithSubst(gpa, ws, res, ctx, file_id, ty_node, &subst);
}

pub fn resolveTypeNodeWithSubst(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    file_id: FileId,
    ty_node: NodeIndex,
    subst: *const TypeSubst,
) Allocator.Error!TypeId {
    return resolveTypeInAst(&ws.files.items(.ast)[file_id], gpa, ws, res, ctx, file_id, ty_node, subst);
}

pub fn resolveTypeInAst(
    ast: *const parser.Ast,
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    file_id: FileId,
    ty_node: NodeIndex,
    subst: *const TypeSubst,
) Allocator.Error!TypeId {
    if (ty_node == parser.null_node) return TY_VOID;
    const lexed = &ws.files.items(.lexed)[file_id];
    const tags = ast.nodes.items(.tag);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);
    const tok_tags = lexed.tokens.items(.tag);

    switch (tags[ty_node]) {
        .ty_never => return TY_NEVER,
        .ty_infer => return ctx.freshVar(gpa),
        .ty_paren => return resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst),
        .ty_ref => {
            const inner = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst);
            const is_mut = rhss[ty_node] == 1;
            const child = lhss[ty_node];
            if (inner == TY_STR and tags[child] == .ty_path and rhss[child] > lhss[child] and
                std.mem.eql(u8, resolve.tokText(ws.files.items(.src)[file_id], lexed, rhss[child] - 1), "Path"))
                return ctx.internPathRef(gpa, is_mut);
            return ctx.internRef(gpa, inner, is_mut);
        },
        .ty_ptr => {
            const inner = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst);
            const main_tok = ast.nodes.items(.main_tok)[ty_node];
            const is_mut = (main_tok + 1 < tok_tags.len and tok_tags[main_tok + 1] == .kw_mut);
            return ctx.internPtr(gpa, inner, is_mut);
        },
        .ty_slice => {
            const elem = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst);
            return ctx.internSlice(gpa, elem);
        },
        .ty_array => {
            const elem = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, lhss[ty_node], subst);
            const len_node = rhss[ty_node];
            const arr_len = try evalConstArrayLen(gpa, ast, ws, res, ctx, file_id, len_node, subst);
            return ctx.internArray(gpa, elem, arr_len);
        },
        .ty_tuple => {
            const s = lhss[ty_node];
            const e = rhss[ty_node];
            if (s == e) return TY_VOID;
            var elems: std.ArrayListUnmanaged(TypeId) = .empty;
            defer elems.deinit(gpa);
            for (ast.extra_data.items[s..e]) |en| {
                try elems.append(gpa, try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, en, subst));
            }
            return ctx.internTuple(gpa, elems.items);
        },
        .ty_fn_ptr => {
            const ret_ty = if (rhss[ty_node] != parser.null_node)
                try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, rhss[ty_node], subst)
            else
                TY_VOID;
            const params = lhss[ty_node];
            const inputs = ast.extra_data.items[lhss[params]..rhss[params]];
            const types = try gpa.alloc(TypeId, inputs.len);
            defer gpa.free(types);
            for (inputs, types) |input, *ty| {
                if (input == parser.null_node) return TY_ERROR;
                ty.* = try resolveTypeInAst(ast, gpa, ws, res, ctx, file_id, input, subst);
            }
            return ctx.internFnPtr(gpa, ret_ty, types);
        },
        .ty_impl_trait, .ty_dyn_trait => {
            const bound = lhss[ty_node];
            if (bound == parser.null_node or tags[bound] != .ty_path) return TY_ERROR;
            return resolveTypePathTokens(gpa, ws, res, ctx, file_id, ast.nodes.items(.main_tok)[ty_node], rhss[bound], subst);
        },
        .ty_path => {
            const start_tok = lhss[ty_node];
            const end_tok = rhss[ty_node];
            return resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok, end_tok, subst);
        },
        else => return TY_ERROR,
    }
}

pub fn resolveTypePathTokens(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    file_id: FileId,
    start_tok: u32,
    end_tok: u32,
    subst: *const TypeSubst,
) Allocator.Error!TypeId {
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tok_tags = lexed.tokens.items(.tag);

    if (start_tok >= end_tok or start_tok >= tok_tags.len) return TY_ERROR;

    if (tok_tags[start_tok] == .kw_impl) {
        var buf: [32]u8 = undefined;
        const name = std.fmt.bufPrint(&buf, "$impl{d}_{d}", .{ file_id, start_tok }) catch unreachable;
        if (ctx.collecting_inputs) |*inputs| {
            const sym = try ws.interner.intern(gpa, name);
            inputs.record(sym);
            return ctx.internGenericParam(gpa, sym);
        }
        if (ws.interner.lookup(name)) |sym| {
            if (subst.lookup(sym)) |ty| return ty;
        }
    }

    // Only .ident (never .kw_Self) can reuse its type without considering Self,
    // generic arguments, or const expressions. Never cache an inference miss.
    if (ctx.signature_names.len != 0 and end_tok == start_tok + 1 and tok_tags[start_tok] == .ident and subst.len == 0 and subst.aliases == null and subst.block == parser.null_node) {
        const name = resolve.tokText(src, lexed, start_tok);
        const scope = subst.scope orelse res.file_scopes.items[file_id];
        const entry = &ctx.signature_names[std.hash.Wyhash.hash(0, name) % ctx.signature_names.len];
        if (entry.scope == scope and std.mem.eql(u8, entry.name, name)) return entry.ty;
        const ty = try resolveTypeTokensUncached(gpa, ws, res, ctx, file_id, start_tok, end_tok, subst);
        if (ty != TY_ERROR) entry.* = .{ .name = name, .scope = scope, .ty = ty };
        return ty;
    }
    return resolveTypeTokensUncached(gpa, ws, res, ctx, file_id, start_tok, end_tok, subst);
}

fn resolveTypeTokensUncached(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    file_id: FileId,
    start_tok: u32,
    end_tok: u32,
    subst: *const TypeSubst,
) Allocator.Error!TypeId {
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tok_tags = lexed.tokens.items(.tag);

    // Handle composite type syntax nested inside generic arguments (e.g. `Option<&[u8]>`, `Option<[u64; 4]>`, `Option<()>`).
    switch (tok_tags[start_tok]) {
        .amp => {
            var k = start_tok + 1;
            if (k < end_tok and tok_tags[k] == .lifetime) k += 1;
            var is_mut = false;
            if (k < end_tok and tok_tags[k] == .kw_mut) {
                is_mut = true;
                k += 1;
            }
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, k, end_tok, subst);
            if (inner == TY_STR and k < end_tok and std.mem.eql(u8, resolve.tokText(src, lexed, end_tok - 1), "Path"))
                return ctx.internPathRef(gpa, is_mut);
            return ctx.internRef(gpa, inner, is_mut);
        },
        .star => {
            var k = start_tok + 1;
            var is_mut = false;
            if (k < end_tok and tok_tags[k] == .kw_mut) {
                is_mut = true;
                k += 1;
            } else if (k < end_tok and tok_tags[k] == .kw_const) {
                k += 1;
            }
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, k, end_tok, subst);
            return ctx.internPtr(gpa, inner, is_mut);
        },
        .l_bracket => {
            const inner_end = if (end_tok > start_tok + 1 and tok_tags[end_tok - 1] == .r_bracket) end_tok - 1 else end_tok;
            var semi_pos: ?u32 = null;
            var depth: u32 = 0;
            var k = start_tok + 1;
            while (k < inner_end) : (k += 1) {
                if (tok_tags[k] == .l_bracket or tok_tags[k] == .l_paren or tok_tags[k] == .lt) depth += 1 else if ((tok_tags[k] == .r_bracket or tok_tags[k] == .r_paren or tok_tags[k] == .gt) and depth > 0) depth -= 1 else if (tok_tags[k] == .semi and depth == 0) {
                    semi_pos = k;
                    break;
                }
            }
            if (semi_pos) |sp| {
                const elem = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok + 1, sp, subst);
                // Turbofish arguments retain token spans. Evaluate the entire length
                // with the same const evaluator used for parsed array types.
                if (sp + 2 == inner_end) {
                    if (parseRustInt(resolve.tokText(src, lexed, sp + 1))) |v| {
                        if (std.math.cast(u32, v)) |n| return ctx.internArray(gpa, elem, n);
                        try ctx.recordError(gpa, ws, file_id, sp + 1, "array_length_overflow", "array length exceeds u32");
                        return TY_ERROR;
                    }
                }
                var parsed = try parser.parseExprsFromTokens(gpa, src, &lexed.tokens, sp + 1, inner_end, &ws.files.items(.ast)[file_id].cfg_env);
                defer parsed.deinit(gpa);
                if (parsed.ast.summary.error_count != 0 or parsed.args.items.len != 1) {
                    try ctx.recordError(gpa, ws, file_id, sp + 1, "invalid_array_length", "expected one array length expression");
                    return TY_ERROR;
                }
                const len = try evalConstArrayLen(gpa, &parsed.ast, ws, res, ctx, file_id, parsed.args.items[0], subst);
                return ctx.internArray(gpa, elem, len);
            }
            const elem = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok + 1, inner_end, subst);
            return ctx.internSlice(gpa, elem);
        },
        .l_paren => {
            if (start_tok + 1 < end_tok and tok_tags[start_tok + 1] == .r_paren) return TY_VOID;
            const inner_end = if (end_tok > start_tok + 1 and tok_tags[end_tok - 1] == .r_paren) end_tok - 1 else end_tok;
            var elems: std.ArrayListUnmanaged(TypeId) = .empty;
            defer elems.deinit(gpa);
            var seg_s = start_tok + 1;
            var k = seg_s;
            var depth: u32 = 0;
            while (k < inner_end and k < tok_tags.len) : (k += 1) {
                switch (tok_tags[k]) {
                    .l_paren, .l_bracket, .lt => depth += 1,
                    .r_paren, .r_bracket, .gt => depth -|= 1,
                    .shr => depth -|= 2,
                    .comma => {
                        if (depth == 0) {
                            if (k > seg_s) {
                                try elems.append(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, seg_s, k, subst));
                            }
                            seg_s = k + 1;
                        }
                    },
                    else => {},
                }
            }
            if (inner_end > seg_s) {
                try elems.append(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, seg_s, inner_end, subst));
            }
            if (elems.items.len == 1) return elems.items[0];
            if (elems.items.len > 1) return ctx.internTuple(gpa, elems.items);
        },
        else => {},
    }

    // Project substituted parameters before interpreting the leaf as a named type.
    // A qualified path retains the angle brackets in its token span.
    if (start_tok + 2 < end_tok) {
        var base: ?TypeId = null;
        var trait: SymId = .empty;
        var sep = start_tok + 1;
        if (tok_tags[start_tok] == .lt and start_tok + 6 < end_tok and tok_tags[start_tok + 2] == .kw_as) {
            var close = start_tok + 3;
            while (close < end_tok and tok_tags[close] != .gt) : (close += 1) {}
            if (close + 2 < end_tok and tok_tags[close + 1] == .colon_colon) {
                base = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok + 1, start_tok + 2, subst);
                trait = try ws.interner.intern(gpa, resolve.tokText(src, lexed, close - 1));
                sep = close + 1;
            }
        } else if (tok_tags[sep] == .colon_colon and tok_tags[start_tok] == .ident) {
            const spelling = resolve.tokText(src, lexed, start_tok);
            if (ws.interner.lookup(spelling)) |root| base = subst.lookup(root);
            if (base == null and std.meta.stringToEnum(resolve.NeonType, spelling) != null)
                base = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok, sep, subst);
        }
        if (base) |initial| {
            var ty = initial;
            while (sep < end_tok) : (sep += 2) {
                if (sep + 1 >= end_tok or tok_tags[sep] != .colon_colon) return TY_ERROR;
                ty = try projectAssociatedType(gpa, ws, res, ctx, ty, trait, resolve.tokText(src, lexed, sep + 1));
                if (ty == TY_ERROR) return TY_ERROR;
                trait = .empty;
            }
            return ty;
        }
    }

    // The owner name alone cannot distinguish impls for different trait or
    // reference receivers. Expand the active impl's alias with its own bindings.
    if (tok_tags[start_tok] == .kw_Self and start_tok + 2 < end_tok and tok_tags[start_tok + 1] == .colon_colon) {
        const assoc_name = resolve.tokText(src, lexed, start_tok + 2);
        if (ctx.alias_depth >= 64) return TY_ERROR;
        ctx.alias_depth += 1;
        defer ctx.alias_depth -= 1;
        if (subst.impl_item) |item| {
            const fi = res.items.items(.file_id)[item];
            const impl_node = res.items.items(.impl_node)[item];
            if (associatedTypeRhs(ws, fi, impl_node, assoc_name)) |rhs| {
                if (rhs == parser.null_node) return TY_ERROR;
                var bindings = subst.*;
                bindings.setItemScope(res, item);
                return try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, rhs, &bindings);
            }
        }
        const assoc_sym = try ws.interner.intern(gpa, assoc_name);
        if (subst.self_owner_sym != .empty) {
            if (res.lookupAssocType(subst.self_owner_sym, assoc_sym)) |alias_item| {
                const afi = res.items.items(.file_id)[alias_item];
                const anode = res.items.items(.ast_node)[alias_item];
                const target_node = ws.files.items(.ast)[afi].nodes.items(.rhs)[anode];
                if (target_node != parser.null_node) {
                    return resolveTypeNodeWithSubst(gpa, ws, res, ctx, afi, target_node, subst);
                }
            }
        }
        if (subst.self_ty != TY_ERROR)
            return projectAssociatedType(gpa, ws, res, ctx, subst.self_ty, .empty, assoc_name);
        return TY_VOID;
    }

    // Token-only type defaults and dyn callables share signature parsing.
    const bare_fn = tok_tags[start_tok] == .kw_fn;
    if (bare_fn or tok_tags[start_tok] == .kw_dyn) {
        var open = start_tok + 1;
        while (!bare_fn and open < end_tok and (tok_tags[open].isIdentLike() or tok_tags[open] == .colon_colon)) : (open += 1) {}
        if (open < end_tok and tok_tags[open] == .l_paren) {
            const principal = resolve.tokText(src, lexed, open - 1);
            if (bare_fn or std.mem.eql(u8, principal, "Fn") or std.mem.eql(u8, principal, "FnMut") or std.mem.eql(u8, principal, "FnOnce")) {
                var inputs: std.ArrayListUnmanaged(TypeId) = .empty;
                defer inputs.deinit(gpa);
                var begin = open + 1;
                var cursor = begin;
                var nesting: u32 = 0;
                while (cursor < end_tok) : (cursor += 1) {
                    const token = tok_tags[cursor];
                    if (nesting == 0 and (token == .comma or token == .r_paren)) {
                        if (begin < cursor) {
                            const input = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, cursor, subst);
                            if (input == TY_ERROR) return TY_ERROR;
                            try inputs.append(gpa, input);
                        }
                        if (token == .r_paren) break;
                        begin = cursor + 1;
                    }
                    switch (token) {
                        .l_paren, .l_bracket, .lt => nesting += 1,
                        .r_paren, .r_bracket, .gt => nesting -|= 1,
                        .shr => nesting -|= 2,
                        else => {},
                    }
                }
                if (cursor == end_tok) return TY_ERROR;
                var output: TypeId = TY_VOID;
                if (cursor + 1 < end_tok and tok_tags[cursor + 1] == .arrow) {
                    begin = cursor + 2;
                    cursor = begin;
                    while (cursor < end_tok) : (cursor += 1) {
                        switch (tok_tags[cursor]) {
                            .plus => if (nesting == 0) break,
                            .l_paren, .l_bracket, .lt => nesting += 1,
                            .r_paren, .r_bracket, .gt => nesting -|= 1,
                            .shr => nesting -|= 2,
                            else => {},
                        }
                    }
                    output = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, cursor, subst);
                    if (output == TY_ERROR) return TY_ERROR;
                }
                const signature = try ctx.internFnPtr(gpa, output, inputs.items);
                if (bare_fn) return signature;
                return ctx.internRaw(gpa, .dyn_callable, signature, (try ws.interner.intern(gpa, principal)).index());
            }
        }
    }
    var head_tok: ?u32 = null;
    var gen_open: ?u32 = null;
    var angle: u32 = 0;
    var t = start_tok;
    while (t < end_tok and t < tok_tags.len) : (t += 1) {
        switch (tok_tags[t]) {
            .lt => {
                if (angle == 0) gen_open = t;
                angle += 1;
            },
            .gt => {
                if (angle > 0) angle -= 1;
            },
            .shr => {
                angle = if (angle >= 2) angle - 2 else 0;
            },
            // Auto traits and lifetime bounds do not replace the principal trait.
            .plus => if (angle == 0 and tok_tags[start_tok] == .kw_dyn) break,
            else => {
                if (angle == 0 and (tok_tags[t].isIdentLike() or tok_tags[t] == .kw_Self)) {
                    head_tok = t;
                    gen_open = null;
                }
            },
        }
    }

    // In e.g. Arc<BTreeMap<K, Vec<V>>> the caller may already have
    // consumed both closing angles in one >> token. Keep the last argument
    // intact when this span ends inside the generic list.
    const args_end = if (angle == 0) end_tok - 1 else end_tok;
    const htok = head_tok orelse return TY_ERROR;
    const spelling = resolve.tokText(src, lexed, htok);
    // Keep the enclosing constructor while leaving the placeholder inferred.
    if (std.mem.eql(u8, spelling, "_")) return TY_ERROR;
    const name_sym = try ws.interner.intern(gpa, spelling);
    const type_scope = subst.scope orelse res.file_scopes.items[file_id];
    const local: ?ItemId = if (htok != start_tok) null else blk: {
        if (subst.lookupBlockUse(name_sym)) |item| {
            const kind = res.items.items(.kind)[item];
            if (kind == .struct_def or kind == .union_def or kind == .enum_def or kind == .type_alias) break :blk item;
        }
        break :blk if (subst.block != parser.null_node) res.blockType(file_id, subst.block, name_sym) else null;
    };
    const imported = if (htok == start_tok and local == null)
        subst.lookupBlockBuiltin(name_sym) orelse res.lookupBuiltinAlias(type_scope, name_sym)
    else
        null;
    const sym = if (imported) |alias| alias.name else name_sym;
    const name = ws.interner.get(sym);

    // The signature supplies an input hint. Lowering specializes the implicit
    // type parameter using the actual argument, including any reference.
    if (tok_tags[start_tok] == .kw_impl) {
        // Opaque iterator results cross the function boundary as owned cursors.
        // Input impl Trait parameters are specialized to the caller's type.
        if (std.mem.eql(u8, name, "Iterator")) {
            const go = gen_open orelse return TY_ERROR;
            if (go + 3 >= args_end or tok_tags[go + 2] != .eq or
                !std.mem.eql(u8, resolve.tokText(src, lexed, go + 1), "Item")) return TY_ERROR;
            const item = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 3, args_end, subst);
            if (item == TY_ERROR) return TY_ERROR;
            return ctx.internVecIter(gpa, item);
        }
        if (!std.mem.eql(u8, name, "Borrow")) return TY_ERROR;
        const go = gen_open orelse return TY_ERROR;
        return resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
    }
    if (tok_tags[start_tok] == .kw_dyn) {
        const is_io_read = std.mem.eql(u8, name, "Read") and
            ((htok >= start_tok + 3 and tok_tags[htok - 1] == .colon_colon and std.mem.eql(u8, resolve.tokText(src, lexed, htok - 2), "io")) or
                (htok == start_tok + 1 and res.lookupInScope(type_scope, sym) == null));
        const trait_sym = try ws.interner.intern(gpa, if (is_io_read) "std::io::Read" else name);
        // Keep the associated item across erasure, excluding trailing lifetime bounds.
        if (std.mem.eql(u8, name, "Iterator")) {
            if (gen_open) |go| {
                const item_end = if (angle == 0) t - 1 else t;
                if (go + 3 < item_end and std.mem.eql(u8, resolve.tokText(src, lexed, go + 1), "Item") and tok_tags[go + 2] == .eq) {
                    const item = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 3, item_end, subst);
                    if (item == TY_ERROR) return TY_ERROR;
                    ctx.iterator_sym = trait_sym;
                    return ctx.internRaw(gpa, .dyn_trait, trait_sym.index(), item + 1);
                }
            }
        }
        if (!is_io_read and !std.mem.eql(u8, name, "Iterator")) {
            const first = start_tok + 1;
            const root = if (first == htok) subst.lookupBlockUse(sym) else null;
            if (root orelse res.pathItem(ws, file_id, type_scope, first, htok, sym, null)) |decl| {
                if (res.items.items(.kind)[decl] == .trait_def)
                    return ctx.internDynTrait(gpa, res.items.items(.name)[decl], decl);
            }
        }
        return ctx.internDynTrait(gpa, trait_sym, null);
    }
    if (htok == start_tok) {
        if (subst.lookup(name_sym)) |sub_ty| return sub_ty;
        if (std.mem.eql(u8, name, "Error")) {
            if (ws.interner.lookup("anyhow")) |crate_sym| {
                if (local == null and imported == null and res.crate_scopes.get(crate_sym) == type_scope)
                    return ctx.internAnyhowError(gpa, ws);
            }
        }
    }
    const qualifier = if (imported) |alias| ws.interner.get(alias.namespace) else blk: {
        if (htok < start_tok + 2 or tok_tags[htok - 1] != .colon_colon) break :blk "";
        const prefix = resolve.tokText(src, lexed, htok - 2);
        if (htok == start_tok + 2 and std.mem.eql(u8, name, "Take")) {
            const module = ws.interner.lookup(prefix) orelse break :blk prefix;
            if (subst.lookupBlockBuiltin(module) orelse res.lookupBuiltinAlias(type_scope, module)) |alias|
                break :blk ws.interner.get(alias.name);
        }
        break :blk prefix;
    };
    if (std.mem.eql(u8, qualifier, "anyhow") and std.mem.eql(u8, name, "Error"))
        return ctx.internAnyhowError(gpa, ws);
    const first = start_tok + @as(u32, @intFromBool(tok_tags[start_tok] == .colon_colon));
    const root = resolve.tokText(src, lexed, first);
    const block_root: ?ItemId = blk: {
        if (first != start_tok or first >= htok or !tok_tags[first].isIdentLike()) break :blk null;
        const root_sym = ws.interner.lookup(root) orelse break :blk null;
        break :blk subst.lookupBlockUse(root_sym);
    };
    const standard = imported != null or (block_root == null and htok > first and
        (std.mem.eql(u8, root, "std") or std.mem.eql(u8, root, "core") or
            std.mem.eql(u8, root, "fs") or std.mem.eql(u8, root, "io")));
    // Resolve the declaration before interpreting its spelling as a builtin.
    const scoped: ?ItemId = local orelse if (standard) null else res.pathType(ws, file_id, type_scope, first, htok, sym, block_root);
    if (scoped) |decl| {
        // Bare type paths can omit all parameters when each has a default.
        const begin = if (gen_open) |go| go + 1 else args_end;
        if (try instantiateGenericTypeFromTokens(gpa, ws, res, ctx, decl, file_id, begin, args_end, subst)) |inst| return inst;
        return ctx.item_to_type.get(decl) orelse TY_ERROR;
    }
    if (htok == start_tok or std.mem.eql(u8, qualifier, "aarch64") or std.mem.eql(u8, qualifier, "arch")) {
        if (try ctx.neonType(gpa, ws, name)) |ty| return ty;
    }
    // C void pointers advance in bytes, but their pointee is distinct from u8.
    const is_c_ffi_ns = std.mem.eql(u8, qualifier, "libc") or
        (standard and (std.mem.eql(u8, qualifier, "ffi") or std.mem.eql(u8, qualifier, "raw")));
    if (is_c_ffi_ns) {
        if (std.mem.eql(u8, name, "c_void")) {
            if (ctx.ffi_void) |ty| return ty;
            const ty = try ctx.createAnonStruct(gpa, try ws.interner.intern(gpa, "$core::ffi::c_void"), &.{.empty}, &.{TY_U8});
            ctx.ffi_void = ty;
            return ty;
        }
        const c_prims = std.StaticStringMap(TypeId).initComptime(.{
            .{ "c_char", TY_I8 },
            .{ "c_schar", TY_I8 },
            .{ "c_uchar", TY_U8 },
            .{ "c_short", TY_I16 },
            .{ "c_ushort", TY_U16 },
            .{ "c_int", TY_I32 },
            .{ "c_uint", TY_U32 },
            .{ "c_long", TY_I64 },
            .{ "c_ulong", TY_U64 },
            .{ "c_longlong", TY_I64 },
            .{ "c_ulonglong", TY_U64 },
            .{ "c_float", TY_F32 },
            .{ "c_double", TY_F64 },
        });
        if (c_prims.get(name)) |ty| return ty;
    }
    // PhantomData carries no runtime payload, even for unsized parameters.
    if (std.mem.eql(u8, name, "PhantomData") and
        (qualifier.len == 0 or std.mem.eql(u8, qualifier, "marker"))) return TY_VOID;
    if (std.mem.eql(u8, name, "u128")) return TY_U128;
    if (std.mem.eql(u8, name, "i128")) return TY_I128;
    if (std.mem.eql(u8, name, "Error")) {
        if (std.mem.eql(u8, qualifier, "io")) return ctx.internIoError(gpa);
    }
    if (std.mem.eql(u8, name, "Bound") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "ops"))) {
        const go = gen_open orelse return TY_ERROR;
        return ctx.internBound(gpa, ws, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst));
    }
    if (std.mem.eql(u8, name, "ErrorKind") and std.mem.eql(u8, qualifier, "io")) return TY_I64;
    // format_args! materializes its output in the same buffer as format!.
    if (std.mem.eql(u8, name, "Arguments") and std.mem.eql(u8, qualifier, "fmt")) return ctx.internString(gpa);
    // Formatter borrows the destination String header directly.
    if (std.mem.eql(u8, name, "String") or std.mem.eql(u8, name, "Formatter")) return ctx.internString(gpa);
    if (gen_open == null and htok >= start_tok + 2 and std.mem.eql(u8, name, "Result") and
        std.mem.eql(u8, resolve.tokText(src, lexed, htok - 2), "fmt"))
        return ctx.internResult(gpa, TY_VOID, TY_I64);
    if (RangeKind.named(name)) |kind| {
        if (kind == .full) return ctx.internRangeKind(gpa, TY_VOID, kind);
        const go = gen_open orelse return TY_ERROR;
        const elem = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        return ctx.internRangeKind(gpa, elem, kind);
    }
    if (htok == start_tok and std.mem.eql(u8, name, "Self")) return subst.self_ty;
    if (std.mem.eql(u8, name, "RawFd") and
        (qualifier.len == 0 or std.mem.eql(u8, qualifier, "io") or std.mem.eql(u8, qualifier, "fd"))) return TY_I32;
    if (std.mem.eql(u8, name, "bool")) return TY_BOOL;
    if (std.mem.eql(u8, name, "u8")) return TY_U8;
    if (std.mem.eql(u8, name, "u16")) return TY_U16;
    if (std.mem.eql(u8, name, "u32")) return TY_U32;
    if (std.mem.eql(u8, name, "u64")) return TY_U64;
    if (std.mem.eql(u8, name, "usize")) return TY_USIZE;
    if (std.mem.eql(u8, name, "NonZeroUsize") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "num")))
        return ctx.internNonZeroUsize(gpa, ws);
    if ((std.mem.eql(u8, name, "ParseIntError") or std.mem.eql(u8, name, "ParseFloatError")) and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "num")))
        return ctx.internGenericParam(gpa, try ws.interner.intern(gpa, name));
    if (std.mem.eql(u8, name, "i8")) return TY_I8;
    if (std.mem.eql(u8, name, "i16")) return TY_I16;
    if (std.mem.eql(u8, name, "i32")) return TY_I32;
    if (std.mem.eql(u8, name, "i64")) return TY_I64;
    if (std.mem.eql(u8, name, "isize")) return TY_ISIZE;
    if (std.mem.eql(u8, name, "f32")) return TY_F32;
    if (std.mem.eql(u8, name, "f64")) return TY_F64;
    if (std.mem.eql(u8, name, "char")) return TY_CHAR;
    if (std.mem.eql(u8, name, "Instant")) return TY_INSTANT;
    if (std.mem.eql(u8, name, "Ordering")) return if (std.mem.eql(u8, qualifier, "atomic")) TY_ATOMIC_ORDERING else TY_ORDERING;
    if (std.mem.eql(u8, name, "FpCategory")) return TY_FP_CATEGORY;
    if (std.mem.eql(u8, name, "Duration")) return TY_DURATION;
    if (std.mem.eql(u8, name, "str") or std.mem.eql(u8, name, "Path") or std.mem.eql(u8, name, "OsStr")) return TY_STR;
    if (std.mem.eql(u8, name, "VarError")) return ctx.internVarError(gpa, ws);
    if (std.mem.eql(u8, name, "Ipv6Addr") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "net")))
        return ctx.internIpv6Addr(gpa, ws);
    if (std.mem.eql(u8, name, "PathBuf") or std.mem.eql(u8, name, "OsString")) return ctx.internOwnedBuffer(gpa, try ws.interner.intern(gpa, name));
    if (std.mem.eql(u8, qualifier, "io")) {
        if (std.meta.stringToEnum(TypeContext.IoAdapter, name)) |kind| return ctx.internIoAdapter(gpa, ws, kind);
    }
    if (std.meta.stringToEnum(resolve.HostType, name)) |kind| {
        if (qualifier.len == 0 or resolve.HostType.matches(qualifier, name)) return ctx.internHost(gpa, ws, kind);
    }
    if (std.mem.eql(u8, name, "ReadDir")) return ctx.internReadDir(gpa);
    if (std.mem.eql(u8, name, "DirEntry")) return ctx.internDirEntry(gpa);
    if (std.mem.eql(u8, name, "Metadata")) return ctx.internMetadata(gpa);
    if (std.mem.eql(u8, name, "FileType")) return ctx.internFileType(gpa);
    if (std.mem.eql(u8, name, "SystemTime")) return ctx.internSystemTime(gpa);

    if (std.mem.eql(u8, name, "Borrow") or std.mem.eql(u8, name, "AsRef") or std.mem.eql(u8, name, "AsMut")) {
        if (gen_open) |go| {
            return resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        }
        return TY_ERROR;
    }

    if (std.mem.eql(u8, qualifier, "mpsc") and (std.mem.eql(u8, name, "Sender") or std.mem.eql(u8, name, "Receiver"))) {
        const go = gen_open orelse return TY_ERROR;
        const elem = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        return ctx.channelEndpoint(gpa, ws, name, elem);
    }
    if (std.mem.eql(u8, name, "MaybeUninit")) {
        const go = gen_open orelse return TY_ERROR;
        return ctx.internMaybeUninit(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst));
    }
    if (std.mem.eql(u8, name, "ManuallyDrop")) {
        const go = gen_open orelse return TY_ERROR;
        return ctx.internManuallyDrop(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst));
    }
    if (atomicScalarType(name)) |inner| return ctx.internAtomic(gpa, inner);
    if (std.mem.eql(u8, name, "AtomicPtr") or std.mem.eql(u8, name, "Cell") or std.mem.eql(u8, name, "UnsafeCell") or std.mem.eql(u8, name, "RefCell") or isOnceType(name) or std.mem.eql(u8, name, "RwLock") or std.mem.eql(u8, name, "Weak") or std.mem.eql(u8, name, "LazyLock") or std.mem.eql(u8, name, "Mutex")) {
        const go = gen_open orelse return TY_ERROR;
        const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        if (std.mem.eql(u8, name, "AtomicPtr")) return ctx.internAtomic(gpa, try ctx.internPtr(gpa, inner, true));
        if (isOnceType(name)) return ctx.internOnce(gpa, inner);
        if (std.mem.eql(u8, name, "LazyLock")) return ctx.internRaw(gpa, .lazy_lock_ty, inner, 0);
        if (std.mem.eql(u8, name, "Mutex")) return ctx.internLock(gpa, inner, false);
        if (std.mem.eql(u8, name, "RwLock")) return ctx.internLock(gpa, inner, true);
        if (std.mem.eql(u8, name, "RefCell")) return ctx.internRefCell(gpa, inner);
        if (std.mem.eql(u8, name, "Weak")) return ctx.internWeak(gpa, inner);
        return ctx.internCell(gpa, inner, std.mem.eql(u8, name, "UnsafeCell"));
    }

    if (std.mem.eql(u8, name, "ExitCode")) return TY_U8;
    if (std.mem.eql(u8, name, "IntoIter") and htok >= start_tok + 2 and
        std.mem.eql(u8, resolve.tokText(src, lexed, htok - 2), "vec"))
    {
        const go = gen_open orelse return TY_ERROR;
        return ctx.internVecIter(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst));
    }
    if ((std.mem.eql(u8, name, "Iter") or std.mem.eql(u8, name, "IterMut")) and
        (std.mem.eql(u8, qualifier, "slice") or std.mem.eql(u8, qualifier, "vec")))
    {
        const go = gen_open orelse return TY_ERROR;
        var begin = go + 1;
        if (begin + 1 < args_end and tok_tags[begin] == .lifetime and tok_tags[begin + 1] == .comma) begin += 2;
        if (begin >= args_end) return TY_ERROR;
        const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, args_end, subst);
        return ctx.internVecIter(gpa, try ctx.internRef(gpa, inner, std.mem.eql(u8, name, "IterMut")));
    }
    if (std.mem.eql(u8, name, "Drain") and std.mem.eql(u8, qualifier, "vec")) {
        const go = gen_open orelse return TY_ERROR;
        var begin = go + 1;
        if (begin + 1 < args_end and tok_tags[begin] == .lifetime and tok_tags[begin + 1] == .comma) begin += 2;
        if (begin >= args_end) return TY_ERROR;
        return ctx.internVecIter(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, args_end, subst));
    }
    if (std.mem.eql(u8, qualifier, "iter") or qualifier.len == 0) {
        const is_enum = std.mem.eql(u8, name, "Enumerate");
        const is_deref = std.mem.eql(u8, name, "Copied") or std.mem.eql(u8, name, "Cloned");
        const is_pass = std.mem.eql(u8, name, "Rev") or
            (std.mem.eql(u8, qualifier, "iter") and std.mem.eql(u8, name, "Take")) or
            std.mem.eql(u8, name, "Skip") or std.mem.eql(u8, name, "Fuse");
        const is_direct = std.mem.eql(u8, name, "Once") or std.mem.eql(u8, name, "Empty") or std.mem.eql(u8, name, "Repeat");
        if ((is_enum or is_deref or is_pass or is_direct) and gen_open != null) {
            const go = gen_open.?;
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
            if (is_direct) return ctx.internVecIter(gpa, inner);
            const inner_elem: TypeId = if (inner < ctx.types.len and (ctx.types.items(.tag)[inner] == .vec_ty or ctx.types.items(.tag)[inner] == .range_ty))
                ctx.types.items(.a)[inner]
            else
                inner;
            const elem: TypeId = if (is_enum)
                try ctx.internTuple(gpa, &.{ TY_USIZE, inner_elem })
            else if (is_deref)
                ctx.derefType(inner_elem)
            else
                inner_elem;
            return ctx.internVecIter(gpa, elem);
        }
    }
    const is_deque = std.mem.eql(u8, name, "VecDeque");
    if (is_deque or std.mem.eql(u8, name, "Vec")) {
        const elem = if (gen_open) |go|
            try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst)
        else
            TY_U8;
        return if (is_deque) ctx.internDeque(gpa, elem) else ctx.internVec(gpa, elem);
    }

    if ((qualifier.len == 0 or std.mem.eql(u8, qualifier, "thread")) and
        (std.mem.eql(u8, name, "JoinHandle") or std.mem.eql(u8, name, "ScopedJoinHandle")))
    {
        const go = gen_open orelse return TY_ERROR;
        var begin = go + 1;
        if (begin + 1 < args_end and tok_tags[begin] == .lifetime and tok_tags[begin + 1] == .comma) begin += 2;
        if (begin >= args_end) return TY_ERROR;
        return ctx.internJoinHandle(gpa, ws, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, args_end, subst));
    }

    if ((qualifier.len == 0 or std.mem.eql(u8, qualifier, "alloc")) and std.mem.eql(u8, name, "Layout"))
        return ctx.internAllocLayout(gpa, ws);

    if (std.mem.eql(u8, name, "Box") or std.mem.eql(u8, name, "Arc") or std.mem.eql(u8, name, "Rc")) {
        const inner = if (gen_open) |go|
            try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst)
        else
            TY_U64;
        return if (!std.mem.eql(u8, name, "Box")) ctx.internArc(gpa, inner) else ctx.internBox(gpa, inner);
    }

    const is_map = std.mem.eql(u8, name, "BTreeMap") or std.mem.eql(u8, name, "HashMap");
    const is_set = std.mem.eql(u8, name, "BTreeSet") or std.mem.eql(u8, name, "HashSet");
    if (is_map or is_set or std.mem.eql(u8, name, "Result")) {
        if (gen_open) |go| {
            // The collection layout stores only K and V. Keep the optional
            // hasher out of the type path passed to substitution.
            var second_end = args_end;
            var split: ?u32 = null;
            var depth: u32 = 0;
            var k = go + 1;
            while (k < args_end and k < tok_tags.len) : (k += 1) {
                switch (tok_tags[k]) {
                    .lt, .l_paren, .l_bracket => depth += 1,
                    .gt, .r_paren, .r_bracket => depth -|= 1,
                    .shr => depth -|= 2,
                    .comma => if (depth == 0) {
                        if (split == null) {
                            split = k;
                            if (!is_map) break;
                            continue;
                        }
                        second_end = k;
                        break;
                    },
                    else => {},
                }
            }
            const first_ty = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, split orelse args_end, subst);
            if (is_set) return ctx.internSet(gpa, first_ty);
            const second_ty = if (split) |sp|
                try resolveTypePathTokens(gpa, ws, res, ctx, file_id, sp + 1, second_end, subst)
            else if (!is_map and std.mem.eql(u8, qualifier, "anyhow"))
                try ctx.internAnyhowError(gpa, ws)
            else if (!is_map and std.mem.eql(u8, qualifier, "io"))
                try ctx.internIoError(gpa)
            else
                TY_U64;
            return if (is_map) ctx.internMap(gpa, first_ty, second_ty) else ctx.internResult(gpa, first_ty, second_ty);
        }
        if (is_set) return ctx.internSet(gpa, TY_U64);
        return if (is_map) ctx.internMap(gpa, TY_U64, TY_U64) else ctx.internResult(gpa, TY_U64, TY_U64);
    }

    if (std.mem.eql(u8, name, "Chars") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "str")))
        return ctx.internChars(gpa, ws);
    if (std.mem.eql(u8, name, "CharIndices") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "str")))
        return ctx.internCharIndices(gpa, ws);
    if (std.mem.eql(u8, name, "Once") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "sync")))
        return ctx.internSyncOnce(gpa, ws);
    if (std.mem.eql(u8, name, "Wrapping") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "num")) and gen_open != null) {
        const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, gen_open.? + 1, args_end, subst);
        return ctx.internWrapping(gpa, ws, inner);
    }
    if (std.mem.eql(u8, name, "Peekable") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "iter"))) {
        const go = gen_open orelse return TY_ERROR;
        const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        if (inner == TY_ERROR) return TY_ERROR;
        const item = try iteratorItem(gpa, ws, res, ctx, inner);
        if (item == TY_ERROR) return TY_ERROR;
        return ctx.internPeekable(gpa, ws, inner, item);
    }

    if ((std.mem.eql(u8, name, "BufReader") or std.mem.eql(u8, name, "BufWriter") or std.mem.eql(u8, name, "Take")) and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "io"))) {
        if (gen_open) |go| {
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
            if (std.mem.eql(u8, name, "Take")) return ctx.internTake(gpa, ws, inner);
            if (std.mem.eql(u8, name, "BufWriter")) return ctx.internBufWriter(gpa, ws, inner);
            return ctx.internBufReader(gpa, ws, inner);
        }
    }

    if (std.mem.eql(u8, name, "Cow")) {
        if (gen_open) |go| {
            var k = go + 1;
            const limit = args_end;
            while (k < limit and k < tok_tags.len and (tok_tags[k] == .lifetime or tok_tags[k] == .comma)) : (k += 1) {}
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, k, limit, subst);
            if (inner == TY_STR) return ctx.internCow(gpa, TY_STR);
            if (ctx.sliceElemType(inner)) |elem| return ctx.internCow(gpa, elem);
            return ctx.internCowScalar(gpa, inner);
        }
        return ctx.internCow(gpa, TY_U8);
    }

    if (std.mem.eql(u8, name, "Option")) {
        const inner = if (gen_open) |go|
            try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst)
        else
            TY_U64;
        return ctx.internOption(gpa, inner);
    }

    // A missing qualified declaration cannot be a global alias or a type parameter.
    if (htok != start_tok) return TY_ERROR;
    if (!standard) {
        if (res.lookupType(sym)) |item_id| {
            const begin = if (gen_open) |go| go + 1 else args_end;
            if (try instantiateGenericTypeFromTokens(gpa, ws, res, ctx, item_id, file_id, begin, args_end, subst)) |inst| return inst;
            if (ctx.item_to_type.get(item_id)) |tid| return tid;
        }
    }
    // Single-uppercase-letter or unknown type param (e.g. `F`, `E`, `A`, `N`, `T`) -> generic_param.
    if (name.len > 0 and name[0] >= 'A' and name[0] <= 'Z') {
        return ctx.internGenericParam(gpa, sym);
    }
    return TY_ERROR;
}

/// Return a half-open argument span. A final >> also closes the nested type.
pub fn nextGenericArg(tags: []const lexer.TokenTag, cursor: *u32, close: u32) ?[2]u32 {
    const start = cursor.*;
    if (start >= close or close >= tags.len) return null;
    var depth: u32 = 0;
    var i = start;
    while (i < close) : (i += 1) {
        switch (tags[i]) {
            .lt, .l_paren, .l_bracket, .l_brace => depth += 1,
            .gt, .r_paren, .r_bracket, .r_brace => depth -|= 1,
            .shr => depth -|= 2,
            .comma => if (depth == 0) break,
            else => {},
        }
    }
    cursor.* = i + 1;
    return .{ start, if (i == close and tags[i] == .shr) i + 1 else i };
}

pub const GenericParamList = struct {
    defaults: [8]?struct { start: u32, end: u32 } = @splat(null),
    syms: [8]SymId = @splat(.empty),
    is_const: [8]bool = @splat(false),
    len: u8 = 0,
};

/// Extracts generic type & const parameter names `<A, N>` / `<const N: usize>` from an `item_fn` AST node.
pub fn extractFnGenericParams(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, fn_node: NodeIndex) Allocator.Error!GenericParamList {
    const ast = &ws.files.items(.ast)[file_id];
    const finfo = ast.fnInfo(fn_node);
    return extractGenericParamsAfterTok(gpa, ws, file_id, finfo.name_tok);
}

pub fn extractItemGenericParams(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, item_node: NodeIndex) Allocator.Error!GenericParamList {
    const ast = &ws.files.items(.ast)[file_id];
    const kw_tok = ast.nodes.items(.main_tok)[item_node];
    return extractGenericParamsAfterTok(gpa, ws, file_id, kw_tok + 1);
}

pub fn extractImplGenericParams(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, impl_node: NodeIndex) Allocator.Error!GenericParamList {
    const ast = &ws.files.items(.ast)[file_id];
    return extractGenericParamsAfterTok(gpa, ws, file_id, ast.nodes.items(.main_tok)[impl_node]);
}

fn extractGenericParamsAfterTok(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, name_tok: u32) Allocator.Error!GenericParamList {
    var out: GenericParamList = .{};
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tok_tags = lexed.tokens.items(.tag);
    var t = name_tok + 1;
    if (t >= tok_tags.len or tok_tags[t] != .lt) return out;
    t += 1;
    var depth: u32 = 1;
    var expect_param = true;
    var next_is_const = false;
    var default_start: ?u32 = null;
    var groups: u32 = 0;
    while (t < tok_tags.len and depth > 0) : (t += 1) {
        const tag = tok_tags[t];
        switch (tag) {
            .l_paren, .l_bracket, .l_brace => groups += 1,
            .r_paren, .r_bracket, .r_brace => groups -|= 1,
            else => {},
        }
        if (groups != 0) continue;
        if (default_start) |begin| {
            // A final >> can close both the default and the parameter list.
            if ((depth == 1 and (tag == .comma or tag == .gt)) or (depth <= 2 and tag == .shr)) {
                out.defaults[out.len - 1] = .{ .start = begin, .end = t };
                default_start = null;
            }
        }
        switch (tok_tags[t]) {
            .lt => depth += 1,
            .gt => depth -= 1,
            .shr => depth = if (depth >= 2) depth - 2 else 0,
            .comma => {
                if (depth == 1) {
                    expect_param = true;
                    next_is_const = false;
                }
            },
            .colon, .eq => {
                if (depth == 1) {
                    if (tag == .eq and out.len != 0 and !expect_param and !out.is_const[out.len - 1]) default_start = t + 1;
                    expect_param = false;
                    next_is_const = false;
                }
            },
            .kw_const => {
                if (depth == 1 and expect_param) next_is_const = true;
            },
            .ident => {
                if (depth == 1 and expect_param and out.len < 8) {
                    out.syms[out.len] = try ws.interner.intern(gpa, resolve.tokText(src, lexed, t));
                    out.is_const[out.len] = next_is_const;
                    out.len += 1;
                    expect_param = false;
                    next_is_const = false;
                }
            },
            else => {},
        }
    }
    return out;
}

/// Instantiates a generic struct or enum `Foo<T, U, const N: usize>` with concrete type/const
/// arguments parsed from `[args_start..args_end)`. Returns `null` if the item has no generic params.
pub fn instantiateGenericTypeFromTokens(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    item_id: ItemId,
    call_file_id: FileId,
    args_start: u32,
    args_end: u32,
    outer_subst: *const TypeSubst,
) Allocator.Error!?TypeId {
    const kind = res.items.items(.kind)[item_id];
    if (kind != .struct_def and kind != .union_def and kind != .enum_def and kind != .type_alias) return null;
    const def_fi = res.items.items(.file_id)[item_id];
    const def_node = res.items.items(.ast_node)[item_id];
    const gparams = try extractItemGenericParams(gpa, ws, def_fi, def_node);
    // A forward alias may not have a cached item_to_type entry yet. Expand its
    // RHS in the declaring scope using the same depth bound as generic aliases.
    const pending_alias = kind == .type_alias and !ctx.item_to_type.contains(item_id);
    if (gparams.len == 0 and !pending_alias) return null;

    const call_lexed = &ws.files.items(.lexed)[call_file_id];
    const call_src = ws.files.items(.src)[call_file_id];
    const tok_tags = call_lexed.tokens.items(.tag);

    // Split top-level comma-separated generic args (skipping lifetimes `'a`).
    var arg_starts: [8]u32 = undefined;
    var arg_ends: [8]u32 = undefined;
    var arg_len: usize = 0;
    var seg_s = args_start;
    var d: u32 = 0;
    var k = args_start;
    while (k < args_end and k < tok_tags.len) : (k += 1) {
        switch (tok_tags[k]) {
            .lt, .l_paren, .l_bracket => d += 1,
            .gt, .r_paren, .r_bracket => d -|= 1,
            .shr => d -|= 2,
            .comma => {
                if (d == 0) {
                    if (k > seg_s and tok_tags[seg_s] != .lifetime and arg_len < 8) {
                        arg_starts[arg_len] = seg_s;
                        arg_ends[arg_len] = k;
                        arg_len += 1;
                    }
                    seg_s = k + 1;
                }
            },
            else => {},
        }
    }
    if (args_end > seg_s and seg_s < tok_tags.len and tok_tags[seg_s] != .lifetime and arg_len < 8) {
        arg_starts[arg_len] = seg_s;
        arg_ends[arg_len] = args_end;
        arg_len += 1;
    }
    if (arg_len == 0 and gparams.defaults[0] == null and !pending_alias) return null;

    var key = GenericTypeKey{ .item_id = item_id };
    var item_subst = TypeSubst{
        .self_owner_sym = res.items.items(.name)[item_id],
    };
    var t_idx: usize = 0;
    var c_idx: usize = 0;
    for (0..@min(gparams.len, arg_len)) |gi| {
        const as = arg_starts[gi];
        const ae = arg_ends[gi];
        if (gparams.is_const[gi]) {
            var cval: u64 = 0;
            const txt = resolve.tokText(call_src, call_lexed, as);
            if (parseRustInt(txt)) |v| {
                cval = v;
            } else if (ws.interner.lookup(txt)) |csym| {
                if (outer_subst.lookupConst(csym)) |cv| {
                    cval = cv;
                } else if (res.lookupConst(csym)) |citem| {
                    const cfi = res.items.items(.file_id)[citem];
                    const cnode = res.items.items(.ast_node)[citem];
                    const init_e = ws.files.items(.ast)[cfi].nodes.items(.rhs)[cnode];
                    cval = evalConstU64(ws, res, ctx, cfi, init_e, outer_subst, 0) orelse 0;
                }
            }
            if (c_idx < 4) key.const_args[c_idx] = cval;
            c_idx += 1;
            item_subst.addConst(gparams.syms[gi], cval);
        } else {
            const ty_arg = try resolveTypePathTokens(gpa, ws, res, ctx, call_file_id, as, ae, outer_subst);
            key.setTypeArg(t_idx, ty_arg);
            t_idx += 1;
            item_subst.add(gparams.syms[gi], ty_arg);
        }
    }

    if (kind == .type_alias or arg_len < gparams.len) {
        if (ctx.alias_depth >= 64) return TY_ERROR;
        ctx.alias_depth += 1;
        defer ctx.alias_depth -= 1;
        item_subst.setItemScope(res, item_id);
        var gi = arg_len;
        while (gi < gparams.len) : (gi += 1) {
            const span = gparams.defaults[gi] orelse continue;
            const default_ty = try resolveTypePathTokens(gpa, ws, res, ctx, def_fi, span.start, span.end, &item_subst);
            if (default_ty == TY_ERROR) return TY_ERROR;
            item_subst.add(gparams.syms[gi], default_ty);
            key.setTypeArg(t_idx, default_ty);
            t_idx += 1;
        }
        if (kind == .type_alias) {
            const target = ws.files.items(.ast)[def_fi].nodes.items(.rhs)[def_node];
            if (target == parser.null_node) return TY_ERROR;
            return try resolveTypeNodeWithSubst(gpa, ws, res, ctx, def_fi, target, &item_subst);
        }
    }

    return try instantiateGenericType(gpa, ws, res, ctx, key, item_subst);
}

/// Share one nominal type and layout for explicit and inferred generic arguments.
pub fn instantiateGenericType(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    key: GenericTypeKey,
    subst: TypeSubst,
) Allocator.Error!TypeId {
    if (ctx.generic_type_cache.get(key)) |cached| return cached;
    const item_id = key.item_id;
    const kind = res.items.items(.kind)[item_id];
    if (kind != .struct_def and kind != .union_def and kind != .enum_def) return TY_ERROR;
    const def_fi = res.items.items(.file_id)[item_id];
    const def_node = res.items.items(.ast_node)[item_id];
    var item_subst = subst;
    item_subst.setItemScope(res, item_id);

    const def_ast = &ws.files.items(.ast)[def_fi];
    const def_lexed = &ws.files.items(.lexed)[def_fi];
    const def_src = ws.files.items(.src)[def_fi];

    if (kind == .struct_def or kind == .union_def) {
        const repr = def_ast.reprs.get(def_node) orelse parser.Repr{};
        const sid: StructId = @intCast(ctx.structs.len);
        try ctx.structs.append(gpa, .{
            .item_id = item_id,
            .name = res.items.items(.name)[item_id],
            .is_tuple = false,
            .is_union = kind == .union_def,
            .is_repr_c = repr.is_c,
            .field_start = 0,
            .field_len = 0,
            .size = 0,
            .@"align" = repr.min_align,
            .layout_state = .unpublished,
            .subst = item_subst,
        });
        const tid = try ctx.internRaw(gpa, .struct_ty, sid, 0);
        try ctx.generic_type_cache.put(gpa, key, tid);
        item_subst.self_ty = tid;
        ctx.structs.items(.subst)[sid] = item_subst;

        const span_s = def_ast.nodes.items(.lhs)[def_node];
        const span_e = def_ast.nodes.items(.rhs)[def_node];
        const field_nodes = def_ast.extra_data.items[span_s..span_e];
        var enabled_fields: usize = 0;
        for (field_nodes) |fn_node| {
            if (!def_ast.cfg_disabled_nodes.contains(fn_node)) enabled_fields += 1;
        }
        const f_start: u32 = @intCast(ctx.fields.len);
        try ctx.fields.resize(gpa, ctx.fields.len + enabled_fields);
        var is_tuple = false;
        var field_idx: usize = f_start;
        for (field_nodes) |fn_node| {
            if (def_ast.cfg_disabled_nodes.contains(fn_node)) continue;
            const f_lhs = def_ast.nodes.items(.lhs)[fn_node];
            const f_rhs = def_ast.nodes.items(.rhs)[fn_node];
            const f_name: SymId = if (f_lhs == parser.null_node) blk: {
                is_tuple = true;
                break :blk .empty;
            } else try ws.interner.intern(gpa, resolve.tokText(def_src, def_lexed, f_lhs));
            const f_ty = try resolveTypeNodeWithSubst(gpa, ws, res, ctx, def_fi, f_rhs, &item_subst);
            ctx.fields.set(field_idx, .{
                .name = f_name,
                .ty = f_ty,
                .offset = 0,
                .size = 0,
                .@"align" = 1,
            });
            field_idx += 1;
        }
        ctx.structs.items(.is_tuple)[sid] = is_tuple;
        ctx.structs.items(.field_start)[sid] = f_start;
        ctx.structs.items(.field_len)[sid] = @intCast(enabled_fields);
        ctx.structs.items(.layout_state)[sid] = .pending;
        _ = ctx.layoutOf(tid);
        return tid;
    } else {
        const eid: EnumId = @intCast(ctx.enums.len);
        const span_s = def_ast.nodes.items(.lhs)[def_node];
        const span_e = def_ast.nodes.items(.rhs)[def_node];
        const var_nodes = def_ast.extra_data.items[span_s..span_e];
        try ctx.enums.append(gpa, .{
            .item_id = item_id,
            .name = res.items.items(.name)[item_id],
            .variant_start = 0,
            .variant_count = 0,
            .has_payload = false,
            .unit_ty = unitEnumType(def_ast.reprs.get(def_node) orelse parser.Repr{}),
            .default_variant_idx = 0,
            .size = 8,
            .@"align" = 8,
            .layout_state = .unpublished,
            .subst = item_subst,
        });
        const tid = try ctx.internRaw(gpa, .enum_ty, eid, 0);
        try ctx.generic_type_cache.put(gpa, key, tid);
        item_subst.self_ty = tid;
        ctx.enums.items(.subst)[eid] = item_subst;

        var enabled_vars: usize = 0;
        for (var_nodes) |vnode| {
            if (!def_ast.cfg_disabled_nodes.contains(vnode)) enabled_vars += 1;
        }
        // Reserve contiguous rows before resolving payloads can instantiate nested enums.
        const v_start: u32 = @intCast(ctx.enum_variants.len);
        try ctx.enum_variants.resize(gpa, ctx.enum_variants.len + enabled_vars);
        var next_discr: u64 = 0;
        var v_rel_idx: usize = 0;
        for (var_nodes) |vnode| {
            if (def_ast.cfg_disabled_nodes.contains(vnode)) continue;
            const vtok = def_ast.nodes.items(.main_tok)[vnode];
            const discr_node = def_ast.nodes.items(.rhs)[vnode];
            const vname = try ws.interner.intern(gpa, resolve.tokText(def_src, def_lexed, vtok));
            if (def_ast.default_nodes.contains(vnode)) {
                ctx.enums.items(.default_variant_idx)[eid] = @intCast(v_rel_idx);
            }
            if (discr_node != parser.null_node) {
                if (evalConstU64(ws, res, ctx, def_fi, discr_node, &item_subst, 0)) |dv| next_discr = dv;
            }
            const p_start: u32 = @intCast(ctx.enum_payload_tys.items.len);
            const p_nodes = def_ast.enumVariantPayloads(vnode);
            const f_names_opt = def_ast.enumVariantFieldNames(vnode);
            var enabled_payloads: usize = 0;
            for (p_nodes) |ptn| {
                if (!def_ast.cfg_disabled_nodes.contains(ptn)) enabled_payloads += 1;
            }
            try ctx.enum_payload_tys.resize(gpa, p_start + enabled_payloads);
            try ctx.enum_payload_field_names.resize(gpa, p_start + enabled_payloads);
            var out_pidx: usize = 0;
            for (p_nodes, 0..) |ptn, pidx| {
                if (def_ast.cfg_disabled_nodes.contains(ptn)) continue;
                const pty = try resolveTypeNodeWithSubst(gpa, ws, res, ctx, def_fi, ptn, &item_subst);
                ctx.enum_payload_tys.items[p_start + out_pidx] = pty;
                const fn_sym: SymId = if (f_names_opt) |fns|
                    if (pidx < fns.len) try ws.interner.intern(gpa, resolve.tokText(def_src, def_lexed, fns[pidx])) else .empty
                else
                    .empty;
                ctx.enum_payload_field_names.items[p_start + out_pidx] = fn_sym;
                out_pidx += 1;
            }
            ctx.enum_variants.set(v_start + v_rel_idx, .{
                .name = vname,
                .discr = next_discr,
                .payload_start = p_start,
                .payload_len = @intCast(enabled_payloads),
                .is_struct = f_names_opt != null,
            });
            next_discr +%= 1;
            v_rel_idx += 1;
        }
        ctx.enums.items(.variant_start)[eid] = v_start;
        ctx.enums.items(.variant_count)[eid] = @intCast(enabled_vars);
        ctx.enums.items(.layout_state)[eid] = .pending;
        _ = ctx.layoutOf(tid);
        return tid;
    }
}

pub fn primitiveFromName(name: []const u8) ?TypeId {
    if (std.mem.eql(u8, name, "f32")) return TY_F32;
    if (std.mem.eql(u8, name, "f64")) return TY_F64;
    if (std.mem.eql(u8, name, "u128")) return TY_U128;
    if (std.mem.eql(u8, name, "i128")) return TY_I128;

    if (std.mem.eql(u8, name, "u8")) return TY_U8;
    if (std.mem.eql(u8, name, "u16")) return TY_U16;
    if (std.mem.eql(u8, name, "u32")) return TY_U32;
    if (std.mem.eql(u8, name, "u64")) return TY_U64;
    if (std.mem.eql(u8, name, "usize")) return TY_USIZE;
    if (std.mem.eql(u8, name, "i8")) return TY_I8;
    if (std.mem.eql(u8, name, "i16")) return TY_I16;
    if (std.mem.eql(u8, name, "i32")) return TY_I32;
    if (std.mem.eql(u8, name, "i64")) return TY_I64;
    if (std.mem.eql(u8, name, "isize")) return TY_ISIZE;
    return null;
}

pub fn associatedConstSubst(res: *const resolve.ResolveResult, ctx: *const TypeContext, item: ItemId, ty: TypeId) TypeSubst {
    if (res.items.items(.is_blanket)[item]) return blanketSubst(res, ctx, item, ty);
    var bindings = if (ctx.nominalSubst(ty)) |args| args.* else TypeSubst{};
    bindings.self_ty = ty;
    bindings.self_owner_sym = res.items.items(.owner_type)[item];
    bindings.setItemScope(res, item);
    return bindings;
}

fn constType(ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *const TypeContext, subst: ?*const TypeSubst, name: []const u8) TypeId {
    if (primitiveFromName(name)) |ty| return ty;
    const sym = ws.interner.lookup(name) orelse return TY_ERROR;
    if (subst) |s| {
        if (std.mem.eql(u8, name, "Self")) return s.self_ty;
        if (s.lookup(sym)) |ty| return ty;
    }
    return ctx.item_to_type.get(res.lookupType(sym) orelse return TY_ERROR) orelse TY_ERROR;
}

fn evalConstArrayLen(gpa: Allocator, ast: *const parser.Ast, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst) Allocator.Error!u32 {
    const raw = evalConstInAst(ast, ws, res, ctx, file_id, node, subst, 0) orelse return 0;
    if (std.math.cast(u32, raw)) |n| return n;
    try ctx.recordError(gpa, ws, file_id, ast.nodes.items(.main_tok)[node], "array_length_overflow", "array length exceeds u32");
    return 0;
}

pub fn evalConstU64(ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst, depth: u32) ?u64 {
    return evalConstInAst(&ws.files.items(.ast)[file_id], ws, res, ctx, file_id, node, subst, depth);
}

pub fn evalConstInAst(ast: *const parser.Ast, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst, depth: u32) ?u64 {
    return evalInt(u64, ast, ws, res, ctx, file_id, node, subst, depth);
}

pub const IntegerLog = struct {
    checked: bool,
    base: ?u8,

    pub fn parse(name: []const u8, argc: usize) ?IntegerLog {
        const prefix = "checked_";
        const checked = std.mem.startsWith(u8, name, prefix);
        const op = if (checked) name[prefix.len..] else name;
        if (argc == 1 and std.mem.eql(u8, op, "ilog")) return .{ .checked = checked, .base = null };
        if (argc != 0) return null;
        if (std.mem.eql(u8, op, "ilog2")) return .{ .checked = checked, .base = 2 };
        if (std.mem.eql(u8, op, "ilog10")) return .{ .checked = checked, .base = 10 };
        return null;
    }

    // Outer null means evaluation failed. A missing value represents Option::None.
    const Result = struct { value: ?u32 };

    fn eval(self: IntegerLog, ast: *const parser.Ast, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst, depth: u32) ?Result {
        // Keep unsigned 128-bit maxima and negative signed operands distinct.
        const operand = evalInt(i256, ast, ws, res, ctx, file_id, ast.nodes.items(.lhs)[node], subst, depth + 1) orelse return null;
        const radix: i256 = self.base orelse (evalInt(i256, ast, ws, res, ctx, file_id, ast.methodCallArgs(node)[0], subst, depth + 1) orelse return null);
        if (operand <= 0 or radix < 2) return .{ .value = null };
        var x = std.math.cast(u128, operand) orelse return null;
        const base = std.math.cast(u128, radix) orelse return null;
        var exponent: u32 = 0;
        while (x >= base) : (exponent += 1) x /= base;
        return .{ .value = exponent };
    }
};

// Integer const contexts consume at most 128 bits. Ordinary aggregate constants
// and statics use lowerExprWithHint and the same typed stores as runtime values.
fn constBits(ast: *const parser.Ast, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst, depth: u32, size: u32) ?i256 {
    if (depth > 32 or node == parser.null_node or size == 0 or size > 16) return null;
    const lhs = ast.nodes.items(.lhs)[node];
    const rhs = ast.nodes.items(.rhs)[node];
    const src = ws.files.items(.src)[file_id];
    const lexed = &ws.files.items(.lexed)[file_id];
    const tag = ast.nodes.items(.tag)[node];
    switch (tag) {
        .expr_paren, .expr_unsafe_block, .expr_const_block => return constBits(ast, ws, res, ctx, file_id, lhs, subst, depth + 1, size),
        .expr_block => {
            if (rhs != lhs + 1) return null;
            const stmt = ast.extra_data.items[lhs];
            if (ast.nodes.items(.tag)[stmt] != .stmt_expr) return null;
            return constBits(ast, ws, res, ctx, file_id, ast.nodes.items(.lhs)[stmt], subst, depth + 1, size);
        },
        .expr_array, .expr_array_repeat => {
            const repeat = tag == .expr_array_repeat;
            const count = if (repeat) std.math.cast(u32, evalInt(u64, ast, ws, res, ctx, file_id, rhs, subst, depth + 1) orelse return null) orelse return null else rhs - lhs;
            if (count == 0 or size % count != 0) return null;
            const stride = size / count;
            var bits: i256 = 0;
            for (0..count) |i| {
                const elem = if (repeat) lhs else ast.extra_data.items[lhs + i];
                const value = constBits(ast, ws, res, ctx, file_id, elem, subst, depth + 1, stride) orelse return null;
                bits |= value << @intCast(i * stride * 8);
            }
            return bits;
        },
        .expr_struct_lit => {
            const ty = constType(ws, res, ctx, subst, resolve.tokText(src, lexed, ast.nodes.items(.main_tok)[node]));
            if (ty == TY_ERROR or ctx.layoutOf(ty).size != size) return null;
            var bits: i256 = 0;
            var filled: u32 = 0;
            for (ast.extra_data.items[lhs..rhs]) |field| {
                if (ast.nodes.items(.tag)[field] != .expr_struct_field) return null;
                const name = resolve.tokText(src, lexed, ast.nodes.items(.main_tok)[field]);
                const loc = ctx.lookupStructField(ty, ws.interner.lookup(name) orelse return null) orelse return null;
                const width = ctx.layoutOf(loc.ty).size;
                if (loc.offset > size or width > size - loc.offset) return null;
                const value = constBits(ast, ws, res, ctx, file_id, ast.nodes.items(.rhs)[field], subst, depth + 1, width) orelse return null;
                bits |= value << @intCast(loc.offset * 8);
                filled += width;
            }
            // Padding cannot be read as initialized integer bits.
            return if (filled == size) bits else null;
        },
        .expr_path => if (rhs == lhs + 1) {
            if (ws.interner.lookup(resolve.tokText(src, lexed, lhs))) |sym| {
                if (res.lookupConst(sym)) |item| {
                    const fi = res.items.items(.file_id)[item];
                    const tree = &ws.files.items(.ast)[fi];
                    return constBits(tree, ws, res, ctx, fi, tree.nodes.items(.rhs)[res.items.items(.ast_node)[item]], subst, depth + 1, size);
                }
            }
        },
        else => {},
    }
    const value = evalInt(i256, ast, ws, res, ctx, file_id, node, subst, depth + 1) orelse return null;
    return value & ((@as(i256, 1) << @intCast(size * 8)) - 1);
}

fn evalInt(comptime T: type, ast: *const parser.Ast, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst, depth: u32) ?T {
    if (node == parser.null_node or depth > 32) return null;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tag = ast.nodes.items(.tag)[node];
    const main_tok = ast.nodes.items(.main_tok)[node];
    const lhs = ast.nodes.items(.lhs)[node];
    const rhs = ast.nodes.items(.rhs)[node];
    switch (tag) {
        .expr_const_block, .expr_unsafe_block => return evalInt(T, ast, ws, res, ctx, file_id, lhs, subst, depth + 1),
        .expr_block => {
            if (rhs != lhs + 1) return null;
            const stmt = ast.extra_data.items[lhs];
            if (ast.nodes.items(.tag)[stmt] != .stmt_expr) return null;
            return evalInt(T, ast, ws, res, ctx, file_id, ast.nodes.items(.lhs)[stmt], subst, depth + 1);
        },
        .expr_call => {
            if (ast.nodes.items(.tag)[lhs] != .expr_path) return null;
            const start = ast.nodes.items(.lhs)[lhs];
            const end = ast.nodes.items(.rhs)[lhs];
            const tags = lexed.tokens.items(.tag);
            const args = ast.callArgs(node);
            if (args.len == 1) {
                var mem = start;
                if (end >= start + 2 and (std.mem.eql(u8, resolve.tokText(src, lexed, start), "core") or std.mem.eql(u8, resolve.tokText(src, lexed, start), "std"))) mem += 2;
                if (end < mem + 7 or !std.mem.eql(u8, resolve.tokText(src, lexed, mem), "mem") or
                    !std.mem.eql(u8, resolve.tokText(src, lexed, mem + 2), "transmute") or
                    tags[mem + 4] != .lt or tags[end - 1] != .gt) return null;
                var cursor = mem + 5;
                const first = nextGenericArg(tags, &cursor, end - 1) orelse return null;
                const second = nextGenericArg(tags, &cursor, end - 1);
                const dest = second orelse first;
                if (dest[0] + 1 != dest[1] or nextGenericArg(tags, &cursor, end - 1) != null) return null;
                const dst = constType(ws, res, ctx, subst, resolve.tokText(src, lexed, dest[0]));
                if (second != null and first[0] + 1 == first[1]) {
                    const from = constType(ws, res, ctx, subst, resolve.tokText(src, lexed, first[0]));
                    if (from != TY_ERROR and dst != TY_ERROR and ctx.layoutOf(from).size != ctx.layoutOf(dst).size) return null;
                }
                if (!ctx.isInt(dst)) return null;
                const size = ctx.layoutOf(dst).size;
                const bits = constBits(ast, ws, res, ctx, file_id, args[0], subst, depth + 1, size) orelse return null;
                const modulus = @as(i256, 1) << @intCast(size * 8);
                if (T == i256 and ctx.isSigned(dst) and bits >= modulus >> 1) return bits - modulus;
                return std.math.cast(T, bits);
            }
            if (args.len != 0) return null;
            if (end < start + 5 or tags[end - 1] != .gt or tags[end - 3] != .lt or tags[end - 4] != .colon_colon) return null;
            const name = resolve.tokText(src, lexed, end - 5);
            const query_size = std.mem.eql(u8, name, "size_of");
            if (!query_size and !std.mem.eql(u8, name, "align_of")) return null;
            const ty = constType(ws, res, ctx, subst, resolve.tokText(src, lexed, end - 2));
            if (ty == TY_ERROR) return null;
            const layout = ctx.layoutOf(ty);
            return if (query_size) layout.size else layout.@"align";
        },
        .expr_method_call => {
            const name = resolve.tokText(src, lexed, main_tok);
            const args = ast.methodCallArgs(node);
            if (IntegerLog.parse(name, args.len)) |log| {
                // An Option cannot be represented by a scalar array length.
                if (log.checked) return null;
                const result = log.eval(ast, ws, res, ctx, file_id, node, subst, depth) orelse return null;
                return result.value orelse return null;
            }
            if (ast.nodes.items(.tag)[lhs] != .expr_method_call) return null;
            const inner = resolve.tokText(src, lexed, ast.nodes.items(.main_tok)[lhs]);
            const log = IntegerLog.parse(inner, ast.methodCallArgs(lhs).len) orelse return null;
            if (!log.checked) return null;
            const result = log.eval(ast, ws, res, ctx, file_id, lhs, subst, depth + 1) orelse return null;
            if (args.len == 0) {
                if (std.mem.eql(u8, name, "unwrap")) return result.value orelse return null;
                if (std.mem.eql(u8, name, "is_some")) return @intFromBool(result.value != null);
                if (std.mem.eql(u8, name, "is_none")) return @intFromBool(result.value == null);
            }
            if (args.len == 1 and std.mem.eql(u8, name, "unwrap_or")) {
                const fallback = evalInt(T, ast, ws, res, ctx, file_id, args[0], subst, depth + 1) orelse return null;
                return result.value orelse fallback;
            }
            return null;
        },
        .expr_literal => return parseIntLiteral(T, resolve.tokText(src, lexed, main_tok)),
        .expr_paren => return evalInt(T, ast, ws, res, ctx, file_id, lhs, subst, depth + 1),
        .expr_cast => {
            const value = evalInt(T, ast, ws, res, ctx, file_id, lhs, subst, depth + 1) orelse return null;
            if (T == i256 and ast.nodes.items(.tag)[rhs] == .ty_path) {
                const ty = constType(ws, res, ctx, subst, resolve.tokText(src, lexed, ast.nodes.items(.lhs)[rhs]));
                if (ctx.isInt(ty)) {
                    const modulus = @as(i256, 1) << @intCast(ctx.layoutOf(ty).size * 8);
                    const raw = value & (modulus - 1);
                    return if (ctx.isSigned(ty) and raw >= (modulus >> 1)) raw - modulus else raw;
                }
            }
            return value;
        },
        .expr_unary => {
            const v = evalInt(T, ast, ws, res, ctx, file_id, lhs, subst, depth + 1) orelse return null;
            return switch (lexed.tokens.items(.tag)[main_tok]) {
                .minus => 0 -% v,
                .bang => ~v,
                else => null,
            };
        },
        .expr_path => {
            if (rhs > lhs) {
                const last_name = resolve.tokText(src, lexed, rhs - 1);
                if (rhs >= lhs + 3) {
                    const owner_name = resolve.tokText(src, lexed, lhs);
                    const ty = constType(ws, res, ctx, subst, owner_name);
                    if (ctx.isInt(ty)) {
                        const bits = ctx.layoutOf(ty).size * 8;
                        const magnitude = bits - @as(u32, @intFromBool(ctx.isSigned(ty)));
                        const limit = @as(i256, 1) << @intCast(magnitude);
                        if (std.mem.eql(u8, last_name, "MAX")) return std.math.cast(T, limit - 1);
                        if (std.mem.eql(u8, last_name, "MIN")) return std.math.cast(T, if (ctx.isSigned(ty)) -limit else 0);
                        if (std.mem.eql(u8, last_name, "BITS")) return std.math.cast(T, bits);
                    }
                    if (ctx.isFloat(ty)) {
                        const is_f64 = ty == TY_F64;
                        if (std.mem.eql(u8, last_name, "MANTISSA_DIGITS")) return std.math.cast(T, @as(u32, if (is_f64) 53 else 24));
                        if (std.mem.eql(u8, last_name, "DIGITS")) return std.math.cast(T, @as(u32, if (is_f64) 15 else 6));
                        if (std.mem.eql(u8, last_name, "RADIX")) return std.math.cast(T, @as(u32, 2));
                        if (std.mem.eql(u8, last_name, "MIN_EXP")) return std.math.cast(T, @as(i32, if (is_f64) -1021 else -125));
                        if (std.mem.eql(u8, last_name, "MAX_EXP")) return std.math.cast(T, @as(i32, if (is_f64) 1024 else 128));
                        if (std.mem.eql(u8, last_name, "MIN_10_EXP")) return std.math.cast(T, @as(i32, if (is_f64) -307 else -37));
                        if (std.mem.eql(u8, last_name, "MAX_10_EXP")) return std.math.cast(T, @as(i32, if (is_f64) 308 else 38));
                    }
                    const osym = ctx.structNameSym(ty) orelse ws.interner.lookup(ctx.builtinOwner(ty) orelse owner_name) orelse .empty;
                    const oitem: ?ItemId = if (ty < ctx.types.len and ctx.types.items(.tag)[ty] == .struct_ty)
                        ctx.structs.items(.item_id)[ctx.types.items(.a)[ty]]
                    else if (ty < ctx.types.len and ctx.types.items(.tag)[ty] == .enum_ty)
                        ctx.enums.items(.item_id)[ctx.types.items(.a)[ty]]
                    else
                        null;
                    if (ws.interner.lookup(last_name)) |csym| {
                        if (res.lookupAssocConstWithTraits(ws, oitem, osym, csym) orelse
                            (if (ty != TY_ERROR) res.lookupBlanket(csym, null) else null)) |item|
                        {
                            if (res.items.items(.kind)[item] != .const_def) return null;
                            const cfi = res.items.items(.file_id)[item];
                            const cnode = res.items.items(.ast_node)[item];
                            const init_expr = ws.files.items(.ast)[cfi].nodes.items(.rhs)[cnode];
                            const bindings = associatedConstSubst(res, ctx, item, ty);
                            return evalInt(T, &ws.files.items(.ast)[cfi], ws, res, ctx, cfi, init_expr, &bindings, depth + 1);
                        }
                    }
                }
                if (ws.interner.lookup(last_name)) |sym| {
                    if (subst) |s| {
                        if (s.lookupConst(sym)) |cv| return cv;
                    }
                    if (res.lookupConst(sym)) |c_item| {
                        const cfi = res.items.items(.file_id)[c_item];
                        const cnode = res.items.items(.ast_node)[c_item];
                        const init_expr = ws.files.items(.ast)[cfi].nodes.items(.rhs)[cnode];
                        return evalInt(T, &ws.files.items(.ast)[cfi], ws, res, ctx, cfi, init_expr, subst, depth + 1);
                    }
                }
            }
            return null;
        },
        .expr_binary => {
            const a = evalInt(T, ast, ws, res, ctx, file_id, lhs, subst, depth + 1) orelse return null;
            const b = evalInt(T, ast, ws, res, ctx, file_id, rhs, subst, depth + 1) orelse return null;
            return switch (lexed.tokens.items(.tag)[main_tok]) {
                .plus => a +% b,
                .minus => a -% b,
                .star => a *% b,
                .slash, .percent => blk: {
                    if (b == 0) return null;
                    const divide = lexed.tokens.items(.tag)[main_tok] == .slash;
                    if (T == u64) break :blk if (divide) a / b else a % b;
                    const left = std.math.cast(u128, @abs(a)) orelse return null;
                    const right = std.math.cast(u128, @abs(b)) orelse return null;
                    const magnitude: i256 = if (divide) left / right else left % right;
                    const negative = if (divide) (a < 0) != (b < 0) else a < 0;
                    break :blk if (negative) -magnitude else magnitude;
                },
                .shl => if (b >= 0 and b < @bitSizeOf(T)) a << @intCast(b) else 0,
                .shr => if (b >= 0 and b < @bitSizeOf(T)) a >> @intCast(b) else 0,
                .amp => a & b,
                .pipe => a | b,
                .caret => a ^ b,
                else => null,
            };
        },
        else => return null,
    }
}

pub fn parseRustInt(raw: []const u8) ?u64 {
    return parseIntLiteral(u64, raw);
}

fn parseIntLiteral(comptime T: type, raw: []const u8) ?T {
    if (raw.len == 0) return null;
    // Strip optional integer type suffix (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize).
    var s = raw;
    const suffixes = [_][]const u8{ "usize", "isize", "u128", "i128", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8" };
    for (suffixes) |suf| {
        if (s.len > suf.len and std.mem.endsWith(u8, s, suf)) {
            s = s[0 .. s.len - suf.len];
            break;
        }
    }
    var base: T = 10;
    if (s.len >= 2 and s[0] == '0') {
        if (s[1] == 'x' or s[1] == 'X') {
            base = 16;
            s = s[2..];
        } else if (s[1] == 'b' or s[1] == 'B') {
            base = 2;
            s = s[2..];
        } else if (s[1] == 'o' or s[1] == 'O') {
            base = 8;
            s = s[2..];
        }
    }
    var acc: T = 0;
    var any = false;
    for (s) |c| {
        if (c == '_') continue;
        const digit: T = switch (c) {
            '0'...'9' => c - '0',
            'a'...'f' => c - 'a' + 10,
            'A'...'F' => c - 'A' + 10,
            else => return null,
        };
        if (digit >= base) return null;
        acc = acc *% base +% digit;
        any = true;
    }
    return if (any) acc else null;
}

pub fn extractPatNameSym(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, pat_node: NodeIndex) Allocator.Error!SymId {
    return extractPatNameInAst(&ws.files.items(.ast)[file_id], gpa, ws, file_id, pat_node);
}

pub fn extractPatNameInAst(ast: *const parser.Ast, gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, pat_node: NodeIndex) Allocator.Error!SymId {
    if (pat_node == parser.null_node) return .empty;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tag = ast.nodes.items(.tag)[pat_node];
    switch (tag) {
        .pat_ident => {
            const tok = ast.nodes.items(.main_tok)[pat_node];
            return ws.interner.intern(gpa, resolve.tokText(src, lexed, tok));
        },
        .pat_path => {
            const start = ast.nodes.items(.lhs)[pat_node];
            const end = ast.nodes.items(.rhs)[pat_node];
            if (end > start) {
                return ws.interner.intern(gpa, resolve.tokText(src, lexed, end - 1));
            }
            return .empty;
        },
        .pat_ref => return extractPatNameInAst(ast, gpa, ws, file_id, ast.nodes.items(.lhs)[pat_node]),
        else => return .empty,
    }
}

test "generic field layout waits for a later struct's fields" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\struct Wrapper<T> { value: T }
        \\struct Container { inner: Wrapper<Payload> }
        \\struct Payload { bytes: [u8; 256] }
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);

    const payload = ctx.item_to_type.get(res.lookupType(ws.interner.lookup("Payload").?).?).?;
    const container = ctx.item_to_type.get(res.lookupType(ws.interner.lookup("Container").?).?).?;
    const wrapper = ctx.lookupStructFieldByIndex(container, 0).?.ty;
    try std.testing.expectEqual(payload, ctx.lookupStructFieldByIndex(wrapper, 0).?.ty);
    try std.testing.expectEqual(256, ctx.layoutOf(payload).size);
    try std.testing.expectEqual(256, ctx.layoutOf(wrapper).size);
}

test "generic field layout sees enum payload after publication" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\enum Payload { Empty, Value(u64) }
        \\struct Wrapper<T> { value: T }
        \\struct Container { inner: Wrapper<Payload> }
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);

    const payload = ctx.item_to_type.get(res.lookupType(ws.interner.lookup("Payload").?).?).?;
    const container = ctx.item_to_type.get(res.lookupType(ws.interner.lookup("Container").?).?).?;
    const wrapper = ctx.lookupStructFieldByIndex(container, 0).?.ty;
    try std.testing.expectEqual(payload, ctx.lookupStructFieldByIndex(wrapper, 0).?.ty);
    for ([_]TypeId{ payload, wrapper, container }) |ty| {
        try std.testing.expectEqual(16, ctx.layoutOf(ty).size);
        try std.testing.expectEqual(8, ctx.layoutOf(ty).@"align");
    }
}

test "anyhow Result signatures agree with and without the crate" {
    const gpa = std.testing.allocator;
    const signatures =
        \\fn check(a: anyhow::Result<u8>, b: anyhow::Result<u8, u16>, c: Same<u8>) {}
        \\type Same<T, U = T, V = Option<U>> = core::result::Result<T, V>;
    ;
    const declarations =
        \\pub struct Error;
        \\pub type Result<T, E = Error> = core::result::Result<T, E>;
    ;
    inline for (.{ false, true }) |loaded| {
        var ws = try workspace.Workspace.loadFromSource(gpa, if (loaded) "anyhow" else "example", if (loaded) declarations ++ "\n" ++ signatures else signatures);
        defer ws.deinit(gpa);
        try std.testing.expectEqual(0, ws.totalParseErrors());
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        var ctx = try checkWorkspace(gpa, &ws, &res);
        defer ctx.deinit(gpa);
        try std.testing.expectEqual(3, ctx.fn_params.items.len);
        const default_err = try ctx.internAnyhowError(gpa, &ws);
        const dependent = try ctx.internOption(gpa, TY_U8);
        for (ctx.fn_params.items, [_]TypeId{ default_err, TY_U16, dependent }) |param, err_ty| {
            try std.testing.expectEqual(try ctx.internResult(gpa, TY_U8, err_ty), param.ty);
        }
    }
}

test "error signatures preserve default error identity and principal trait" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\fn report(e: Box<dyn std::error::Error + Send + Sync + 'static>, io: std::io::Error) -> anyhow::Result<u8> { Ok(0) }
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    try std.testing.expectEqual(2, ctx.fn_params.items.len);
    const boxed = ctx.fn_params.items[0].ty;
    try std.testing.expectEqual(TypeTag.box_ty, ctx.types.items(.tag)[boxed]);
    try std.testing.expectEqual(ws.interner.lookup("Error"), ctx.dynTraitSym(boxed));
    try std.testing.expectEqual(@as(u32, 16), ctx.layoutOf(boxed).size);
    const borrowed = try ctx.internRef(gpa, boxed, true);
    try std.testing.expectEqual(ws.interner.lookup("Error"), ctx.dynTraitSym(borrowed));
    try std.testing.expectEqual(@as(u32, 8), ctx.layoutOf(borrowed).size);
    const io_error = try ctx.internIoError(gpa);
    try std.testing.expectEqual(io_error, ctx.fn_params.items[1].ty);
    const anyhow_error = try ctx.internAnyhowError(gpa, &ws);
    const result = try ctx.internResult(gpa, TY_U8, anyhow_error);
    for (ctx.fn_sigs.rows) |row| {
        if (row) |sig| return std.testing.expectEqual(result, sig.ret_ty);
    }
    return error.MissingSignature;
}

test "scoped filesystem types stay distinct from standard paths and imports" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\use std::fs::DirEntry as FsEntry;
        \\use std::io::Error as IoError;
        \\struct DirEntry { local: bool }
        \\struct Error { code: u32 }
        \\mod walkdir { pub struct DirEntry { depth: usize } }
        \\fn check(a: DirEntry, b: walkdir::DirEntry, c: fs::DirEntry, d: std::fs::DirEntry,
        \\         e: FsEntry, f: Error, g: io::Error, h: IoError) {}
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    const params = ctx.fn_params.items;
    try std.testing.expectEqual(8, params.len);
    try std.testing.expectEqual(TypeTag.struct_ty, ctx.types.items(.tag)[params[0].ty]);
    try std.testing.expectEqual(TypeTag.struct_ty, ctx.types.items(.tag)[params[1].ty]);
    try std.testing.expect(params[0].ty != params[1].ty);
    const entry = try ctx.internDirEntry(gpa);
    for (params[2..5]) |param| try std.testing.expectEqual(entry, param.ty);
    try std.testing.expectEqual(TypeTag.struct_ty, ctx.types.items(.tag)[params[5].ty]);
    const io_error = try ctx.internIoError(gpa);
    for (params[6..]) |param| try std.testing.expectEqual(io_error, param.ty);
}

/// AtomicPtr needs its generic pointee and is resolved separately.
pub fn atomicScalarType(name: []const u8) ?TypeId {
    if (!std.mem.startsWith(u8, name, "Atomic")) return null;
    const suffix = name["Atomic".len..];
    if (std.mem.eql(u8, suffix, "Bool")) return TY_BOOL;
    if (std.mem.eql(u8, suffix, "I8")) return TY_I8;
    if (std.mem.eql(u8, suffix, "I16")) return TY_I16;
    if (std.mem.eql(u8, suffix, "I32")) return TY_I32;
    if (std.mem.eql(u8, suffix, "I64")) return TY_I64;
    if (std.mem.eql(u8, suffix, "Isize")) return TY_ISIZE;
    if (std.mem.eql(u8, suffix, "U8")) return TY_U8;
    if (std.mem.eql(u8, suffix, "U16")) return TY_U16;
    if (std.mem.eql(u8, suffix, "U32")) return TY_U32;
    if (std.mem.eql(u8, suffix, "U64")) return TY_U64;
    if (std.mem.eql(u8, suffix, "Usize")) return TY_USIZE;
    return null;
}

pub fn isOnceType(name: []const u8) bool {
    return std.mem.eql(u8, name, "OnceLock") or std.mem.eql(u8, name, "OnceCell");
}

pub fn iteratorItem(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, receiver: TypeId) Allocator.Error!TypeId {
    const base = ctx.derefAll(receiver);
    return try projectAssociatedType(gpa, ws, res, ctx, base, try ws.interner.intern(gpa, "Iterator"), "Item");
}

fn associatedTypeRhs(ws: *const workspace.Workspace, fi: FileId, impl_node: NodeIndex, name: []const u8) ?NodeIndex {
    const ast = &ws.files.items(.ast)[fi];
    for (ast.implInfo(impl_node).members) |member| {
        if (ast.nodes.items(.tag)[member] != .item_type_alias) continue;
        const tok = ast.nodes.items(.lhs)[member];
        if (std.mem.eql(u8, name, resolve.tokText(ws.files.items(.src)[fi], &ws.files.items(.lexed)[fi], tok)))
            return ast.nodes.items(.rhs)[member];
    }
    return null;
}

/// The blanket parameter denotes the whole receiver, including any type arguments.
pub fn blanketSubst(res: *const resolve.ResolveResult, ctx: *const TypeContext, item: ItemId, ty: TypeId) TypeSubst {
    var bindings = TypeSubst{ .self_ty = ty, .self_owner_sym = ctx.structNameSym(ty) orelse .empty };
    bindings.setItemScope(res, item);
    bindings.add(res.items.items(.owner_type)[item], ty);
    return bindings;
}

fn projectAssociatedType(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, ty: TypeId, trait: SymId, name: []const u8) Allocator.Error!TypeId {
    if (ty == TY_ERROR or ctx.alias_depth >= 64) return TY_ERROR;
    // Synthetic iterators have no impl alias to resolve for I::Item.
    if (std.mem.eql(u8, name, "Item") and (trait == .empty or
        std.mem.eql(u8, ws.interner.get(trait), "Iterator") or
        std.mem.eql(u8, ws.interner.get(trait), "IntoIterator")))
    {
        const base = ctx.derefAll(ty);
        const tag = ctx.types.items(.tag)[base];
        if (ctx.dynIteratorItem(ws, base)) |item| return item;
        if (tag == .range_ty or (tag == .vec_ty and ctx.types.items(.b)[base] == 1)) return ctx.types.items(.a)[base];
        if (ctx.structNameSym(base)) |owner| {
            const repr = ws.interner.get(owner);
            if (std.mem.eql(u8, repr, "$std::str::Chars")) return TY_CHAR;
            if (std.mem.eql(u8, repr, "$std::str::CharIndices")) return ctx.internTuple(gpa, &.{ TY_USIZE, TY_CHAR });
            if (std.mem.eql(u8, repr, "$std::iter::Peekable")) {
                const cached = ctx.lookupStructFieldByIndex(base, 2) orelse return TY_ERROR;
                return ctx.types.items(.a)[cached.ty];
            }
        }
    }
    ctx.alias_depth += 1;
    defer ctx.alias_depth -= 1;
    if (try projectConcreteType(gpa, ws, res, ctx, ty, trait, name)) |result| return result;
    const sym = ws.interner.lookup(name) orelse return TY_ERROR;
    const alias = res.lookupBlanket(sym, if (trait == .empty) null else trait) orelse return TY_ERROR;
    if (res.items.items(.kind)[alias] != .type_alias) return TY_ERROR;
    const fi = res.items.items(.file_id)[alias];
    const rhs = ws.files.items(.ast)[fi].nodes.items(.rhs)[res.items.items(.ast_node)[alias]];
    if (rhs == parser.null_node) return TY_ERROR;
    const bindings = blanketSubst(res, ctx, alias, ty);
    return try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, rhs, &bindings);
}

// Check every reference layer against its own impl. The bound on the
// referent may differ from the trait being projected.
fn satisfiesImplBound(ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *const TypeContext, ty: TypeId, bound: SymId, depth: usize) bool {
    if (bound == .empty) return true;
    if (depth >= 64 or ty == TY_ERROR) return false;
    const tag = ctx.types.items(.tag)[ty];
    const id = ctx.types.items(.a)[ty];
    switch (tag) {
        .struct_ty => return res.hasItemTraitImpl(ctx.structs.items(.item_id)[id], bound),
        .enum_ty => return res.hasItemTraitImpl(ctx.enums.items(.item_id)[id], bound),
        .ref_imm, .ref_mut => {
            var next = res.first_ref_impl[@intFromBool(tag == .ref_mut)];
            while (next) |index| {
                const row = res.trait_impls.items[index];
                next = row.next_for_owner;
                if (row.trait_name != bound) continue;
                if (satisfiesImplBound(ws, res, ctx, id, row.blanket_bound orelse continue, depth + 1)) return true;
            }
            return false;
        },
        else => return res.hasTraitImpl(ws.interner.lookup(ctx.builtinOwner(ty) orelse return false) orelse return false, bound),
    }
}

fn projectConcreteType(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, concrete: TypeId, trait: SymId, name: []const u8) Allocator.Error!?TypeId {
    // A reference impl binds its parameter to the referent, while Self
    // remains the reference. Resolve the actual RHS under both bindings.
    const tag = ctx.types.items(.tag)[concrete];
    if (tag == .ref_imm or tag == .ref_mut) {
        const inner = ctx.types.items(.a)[concrete];
        var next = res.first_ref_impl[@intFromBool(tag == .ref_mut)];
        var result: ?TypeId = null;
        while (next) |index| {
            const row = res.trait_impls.items[index];
            next = row.next_for_owner;
            if (trait != .empty and trait != row.trait_name) continue;
            const rhs = associatedTypeRhs(ws, row.file_id, row.impl_node, name) orelse continue;
            const bound = row.blanket_bound orelse continue;
            if (!satisfiesImplBound(ws, res, ctx, inner, bound, ctx.alias_depth)) continue;
            if (rhs == parser.null_node or result != null) return TY_ERROR;
            var bindings = TypeSubst{ .scope = row.scope, .self_ty = concrete };
            bindings.add(row.self_type, inner);
            result = try resolveTypeNodeWithSubst(gpa, ws, res, ctx, row.file_id, rhs, &bindings);
        }
        return result;
    }
    const nominal = if (ctx.builtinOwner(concrete) == null) ctx.nominalSubst(concrete) else null;
    const owner = if (nominal != null)
        ctx.structNameSym(concrete) orelse return null
    else
        ws.interner.lookup(ctx.builtinOwner(concrete) orelse return null) orelse return null;
    var cursor = if (nominal != null) blk: {
        const index = ctx.types.items(.a)[concrete];
        const item = if (ctx.types.items(.tag)[concrete] == .struct_ty)
            ctx.structs.items(.item_id)[index]
        else
            ctx.enums.items(.item_id)[index];
        break :blk res.first_impl.get(item);
    } else res.first_builtin_impl.get(owner);
    var projected: ?TypeId = null;
    while (cursor) |i| {
        const row = res.trait_impls.items[i];
        cursor = row.next_for_owner;
        if (trait != .empty and row.trait_name != trait) continue;
        const fi = row.file_id;
        if (associatedTypeRhs(ws, fi, row.impl_node, name)) |rhs| {
            if (rhs == parser.null_node or projected != null) return TY_ERROR;
            var bindings = if (nominal) |args| args.* else TypeSubst{};
            bindings.scope = row.scope;
            bindings.self_ty = concrete;
            bindings.self_owner_sym = owner;
            projected = try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, rhs, &bindings);
        }
    }
    return projected;
}

test "array length diagnostic survives source teardown and emits JSONL" {
    const gpa = std.testing.allocator;
    var ctx = blk: {
        var ws = try workspace.Workspace.loadFromSource(gpa, "example", "\nfn bad(x: [u8; 4294967296]) {}");
        defer ws.deinit(gpa);
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        break :blk try checkWorkspace(gpa, &ws, &res);
    };
    defer ctx.deinit(gpa);
    try std.testing.expectEqual(1, ctx.error_count);
    const diag = ctx.diagnostics.items[0];
    try std.testing.expectEqualStrings("bad", diag.fn_name);
    try std.testing.expectEqualStrings("4294967296", diag.symbol);
    try std.testing.expectEqual(2, diag.line);
    try std.testing.expectEqual(16, diag.col);
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try writeJsonDiagnostic(&out.writer, diag);
    try std.testing.expect(std.mem.endsWith(u8, out.written(), "}\n"));
    const parsed = try std.json.parseFromSlice(Diagnostic, gpa, out.written(), .{});
    defer parsed.deinit();
    try std.testing.expectEqualDeep(diag, parsed.value);
}
