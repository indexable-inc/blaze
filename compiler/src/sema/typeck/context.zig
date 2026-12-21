const std = @import("std");
const Allocator = std.mem.Allocator;
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const types_mod = @import("types.zig");
const SymId = types_mod.SymId;
const ItemId = types_mod.ItemId;
const TypeId = types_mod.TypeId;
const TY_VOID = types_mod.TY_VOID;
const TY_U8 = types_mod.TY_U8;
const TY_U64 = types_mod.TY_U64;
const TY_I32 = types_mod.TY_I32;
const TY_I64 = types_mod.TY_I64;
const TY_STR = types_mod.TY_STR;
const TY_ERROR = types_mod.TY_ERROR;
const TY_ATOMIC_ORDERING = types_mod.TY_ATOMIC_ORDERING;
const RangeKind = types_mod.RangeKind;
const TypeRow = types_mod.TypeRow;
const Layout = types_mod.Layout;
const FieldRow = types_mod.FieldRow;
const StructRow = types_mod.StructRow;
const EnumVariantRow = types_mod.EnumVariantRow;
const EnumRow = types_mod.EnumRow;
const GenericTypeKey = types_mod.GenericTypeKey;
const EnumVariantLoc = types_mod.EnumVariantLoc;
const TypeSubst = types_mod.TypeSubst;
const InputGenerics = types_mod.InputGenerics;
const FnParamSig = types_mod.FnParamSig;
const FnSig = types_mod.FnSig;
const Signatures = types_mod.Signatures;
const FieldLoc = types_mod.FieldLoc;
const Diagnostic = types_mod.Diagnostic;
const builtins_mod = @import("builtins.zig");
const intern_mod = @import("intern.zig");
const internRaw = intern_mod.internRaw;
const rehash = intern_mod.rehash;
const inference_mod = @import("inference.zig");
const layout_mod = @import("layout.zig");
const generics_mod = @import("generics.zig");

pub const SignatureName = struct { edition: @import("../../front/edition.zig").Edition = .rust2024, sym: SymId = .empty, name: []const u8 = "", scope: resolve.ScopeId = 0, ty: TypeId = TY_ERROR };

// Indexed by the same dense ItemId as Signatures. TY_ERROR is a valid
// resolved alias, so keep the unpublished state distinct.
const ItemTypes = struct {
    rows: []TypeId = &.{},
    const missing = std.math.maxInt(TypeId);

    pub fn get(self: ItemTypes, item: ItemId) ?TypeId {
        if (item >= self.rows.len or self.rows[item] == missing) return null;
        return self.rows[item];
    }

    pub fn init(self: *ItemTypes, gpa: Allocator, count: usize) !void {
        self.rows = try gpa.alloc(TypeId, count);
        @memset(self.rows, missing);
    }
};

pub const TypeContext = struct {
    bodies: struct { total: u32 = 0, checked: u32 = 0, errors: u32 = 0, reasons: std.array_hash_map.String(u32) = .empty } = .{},
    checked_literals: std.AutoHashMapUnmanaged(struct { file: u32, node: u32 }, u32) = .empty,
    is_lower_snapshot: bool = false,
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
    lower_structs: ?*LowerStructs = null,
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
    x86_vectors: [2]?TypeId = @splat(null),
    neon_types: [std.enums.values(resolve.NeonType).len]?TypeId = @splat(null),
    alloc_layout: ?TypeId = null,
    ffi_void: ?TypeId = null,
    fn_params: std.ArrayListUnmanaged(FnParamSig) = .empty,
    fn_sigs: Signatures = .{},
    item_to_type: ItemTypes = .{},
    alias_depth: u8 = 0,
    wrapping_name: ?SymId = null,
    channel_names: [2]?SymId = @splat(null),
    frozen: ?*const TypeContext = null,
    generic_type_cache: std.AutoHashMapUnmanaged(GenericTypeKey, TypeId) = .empty,

    diagnostics: std.ArrayListUnmanaged(Diagnostic) = .empty,
    diag_strings: std.heap.ArenaAllocator.State = .{},
    signature_name: SymId = .empty,

    error_count: u32 = 0,
    provisional_layout: bool = false,
    owned_input_generics: std.ArrayListUnmanaged([]SymId) = .empty,

    // Borrowed only during pass 4, after all aliases and nominal IDs are fixed.
    collecting_inputs: ?InputGenerics = null,
    via_sites: std.AutoHashMapUnmanaged(struct { file: u32, token: u32 }, bool) = .empty,
    witness_types: []TypeId = &.{},
    signature_names: []SignatureName = &.{},

    const HostType = resolve.HostType;

    // Keep intrinsic vector owners distinct from ordinary arrays of equal size.
    pub fn x86Vector(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, name: []const u8) !?TypeId {
        const index: usize = if (std.mem.eql(u8, name, "__m128i")) 0 else if (std.mem.eql(u8, name, "__m256i")) 1 else return null;
        const slot = &self.x86_vectors[index];
        if (slot.*) |ty| return ty;
        const bytes: u32 = if (index == 0) 16 else 32;
        const storage = try self.internArray(gpa, TY_U64, bytes / 8);
        const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, name), &.{.empty}, &.{storage});
        self.structs.items(.@"align")[self.types.items(.a)[ty]] = bytes;
        slot.* = ty;
        return ty;
    }

    pub fn neonType(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, name: []const u8) !?TypeId {
        return builtins_mod.neonType(self, gpa, ws, name);
    }

    pub fn internAllocLayout(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        return builtins_mod.internAllocLayout(self, gpa, ws);
    }

    pub const IoAdapter = enum { Empty, Sink, Repeat };

    pub fn internIoAdapter(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, kind: IoAdapter) !TypeId {
        return builtins_mod.internIoAdapter(self, gpa, ws, kind);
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
        return builtins_mod.internChars(self, gpa, ws);
    }

    pub fn internCharIndices(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        return builtins_mod.internCharIndices(self, gpa, ws);
    }

    pub fn internSyncOnce(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        return builtins_mod.internSyncOnce(self, gpa, ws);
    }

    pub fn wrappingInner(self: *const TypeContext, ty: TypeId) ?TypeId {
        return builtins_mod.wrappingInner(self, ty);
    }

    pub fn internWrapping(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
        return builtins_mod.internWrapping(self, gpa, ws, inner);
    }

    pub fn internPeekable(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId, item: TypeId) !TypeId {
        return builtins_mod.internPeekable(self, gpa, ws, inner, item);
    }

    pub fn internTake(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
        return builtins_mod.internTake(self, gpa, ws, inner);
    }

    pub fn internBufWriter(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
        return builtins_mod.internBufWriter(self, gpa, ws, inner);
    }

    pub fn internBufReader(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
        return builtins_mod.internBufReader(self, gpa, ws, inner);
    }

    pub fn init(gpa: Allocator) !TypeContext {
        var self = TypeContext{};
        errdefer self.deinit(gpa);
        try self.types.ensureTotalCapacity(gpa, 128);
        try rehash(&self, gpa, 128);

        // Intern canonical primitive TypeIds in exact enum order.
        for (0..TY_ATOMIC_ORDERING + 1) |i| {
            const id = try internRaw(&self, gpa, .prim, @intCast(i), 0);
            std.debug.assert(id == i);
        }
        return self;
    }

    pub fn lookupGeneric(self: *const TypeContext, key: GenericTypeKey) ?TypeId {
        if (self.frozen) |base| if (base.generic_type_cache.get(key)) |ty| return ty;
        return self.generic_type_cache.get(key);
    }

    /// Only IDs in the frozen prefix may escape as runtime type tags.
    pub fn runtimeType(self: *const TypeContext, ty: TypeId) !TypeId {
        if (self.frozen) |base| if (ty >= base.types.len) return error.RequiresOwner;
        return ty;
    }

    /// Re-intern structural types referenced by a callee. Nominal definitions
    /// and inference variables require the owner's full registration path.
    pub fn importLowerType(self: *TypeContext, gpa: Allocator, source: *const TypeContext, prefix: usize, ty: TypeId) Allocator.Error!?TypeId {
        if (ty < prefix) return ty;
        const row = source.types.get(ty);
        var a = row.a;
        var b = row.b;
        switch (row.tag) {
            .via, .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .slice, .array, .option_ty, .vec_ty, .range_ty, .box_ty, .set_ty, .cow_ty, .cell_ty, .mutex_ty, .weak_ty, .once_lock_ty, .lazy_lock_ty, .atomic_ty => a = try self.importLowerType(gpa, source, prefix, a) orelse return null,
            .result_ty, .map_ty => {
                a = try self.importLowerType(gpa, source, prefix, a) orelse return null;
                b = try self.importLowerType(gpa, source, prefix, b) orelse return null;
            },
            .tuple, .fn_ptr => {
                var ids: [65]TypeId = undefined;
                const n = b + @as(u32, @intFromBool(row.tag == .fn_ptr));
                if (n > ids.len) return null;
                for (source.extra_types.items[a..][0..n], 0..) |child, i| ids[i] = try self.importLowerType(gpa, source, prefix, child) orelse return null;
                return if (row.tag == .tuple) try self.internTuple(gpa, ids[0..n]) else try self.internFnPtr(gpa, ids[0], ids[1..n]);
            },
            .prim, .read_dir_ty, .dir_entry_ty, .metadata_ty => {},
            .string_ty, .generic_param, .dyn_trait, .dyn_callable, .struct_ty, .enum_ty, .type_var, .closure_ty => return null,
        }
        return try internRaw(self, gpa, row.tag, a, b);
    }

    // The owner only appends nominal rows during lowering. Retain the large
    // immutable substitutions across waves, but refresh mutable layout data.
    // One snapshot per worker can borrow this buffer until FIFO publication.
    pub const LowerStructs = struct {
        allocator: Allocator,
        rows: std.MultiArrayList(StructRow) = .{},
        prefix: usize = 0,

        fn refresh(self: *LowerStructs, source: std.MultiArrayList(StructRow)) !void {
            self.rows.len = self.prefix;
            try self.rows.resize(self.allocator, source.len);
            inline for (std.enums.values(std.MultiArrayList(StructRow).Field)) |tag| {
                const start = if (tag == .subst) self.prefix else 0;
                @memcpy(self.rows.items(tag)[start..], source.items(tag)[start..]);
            }
            self.prefix = source.len;
        }
    };

    pub fn appendStruct(self: *TypeContext, gpa: Allocator, row: StructRow) !void {
        if (self.lower_structs) |cache| {
            try cache.rows.append(cache.allocator, row);
            self.structs = cache.rows;
        } else try self.structs.append(gpa, row);
    }

    /// One worker's view of a frozen wave. Signatures, parameters, their
    /// generic names and the item index are immutable after type checking.
    /// Allocate in the worker arena and reset it instead of calling deinit,
    /// which would free those borrowed tables. New IDs are local to this view.
    pub fn lowerSnapshot(self: *const TypeContext, gpa: Allocator, cache: ?*LowerStructs) Allocator.Error!TypeContext {
        std.debug.assert(self.collecting_inputs == null and self.signature_names.len == 0);
        var local = self.*;
        local.frozen = self;
        local.lower_structs = cache;
        if (cache) |rows| {
            try rows.refresh(self.structs);
            local.structs = rows.rows;
        } else local.structs = try self.structs.clone(gpa);
        local.generic_type_cache = .empty;
        local.slots = try gpa.dupe(u32, self.slots);
        inline for (.{
            "types",                    "extra_types", "uf_parent",     "uf_bound",
            "fields",                   "enums",       "enum_variants", "enum_payload_tys",
            "enum_payload_field_names", "bounds",
        }) |field| {
            @field(local, field) = try @field(self, field).clone(gpa);
        }
        local.diagnostics = .empty;
        local.bodies = .{};
        local.is_lower_snapshot = true;
        local.diag_strings = .{};
        local.owned_input_generics = .empty;
        return local;
    }

    pub fn saveInputGenerics(self: *TypeContext, gpa: Allocator, syms: []const SymId) Allocator.Error![]const SymId {
        if (syms.len == 0) return &.{};
        const copy = try gpa.dupe(SymId, syms);
        errdefer gpa.free(copy);
        try self.owned_input_generics.append(gpa, copy);
        return copy;
    }

    pub fn deinit(self: *TypeContext, gpa: Allocator) void {
        if (!self.is_lower_snapshot) {
            self.via_sites.deinit(gpa);
            gpa.free(self.witness_types);
        }
        self.diagnostics.deinit(gpa);
        self.bodies.reasons.deinit(gpa);
        if (!self.is_lower_snapshot) self.checked_literals.deinit(gpa);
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
        for (self.owned_input_generics.items) |syms| gpa.free(syms);
        self.owned_input_generics.deinit(gpa);
        gpa.free(self.item_to_type.rows);
        self.generic_type_cache.deinit(gpa);
        self.* = .{};
    }

    // &Path shares the byte view ABI of &str but compares whole components.
    pub fn internPathRef(self: *TypeContext, gpa: Allocator, is_mut: bool) !TypeId {
        return internRaw(self, gpa, if (is_mut) .ref_mut else .ref_imm, TY_STR, 1);
    }

    pub fn isPathRef(self: *const TypeContext, ty: TypeId) bool {
        return self.isFatSlice(ty) and self.types.items(.tag)[ty] != .box_ty and self.types.items(.a)[ty] == TY_STR and self.types.items(.b)[ty] == 1;
    }

    pub fn internRef(self: *TypeContext, gpa: Allocator, inner: TypeId, is_mut: bool) !TypeId {
        return intern_mod.internRef(self, gpa, inner, is_mut);
    }

    pub fn internPtr(self: *TypeContext, gpa: Allocator, inner: TypeId, is_mut: bool) !TypeId {
        return internRaw(self, gpa, if (is_mut) .ptr_mut else .ptr_const, inner, 0);
    }

    pub fn internSlice(self: *TypeContext, gpa: Allocator, elem: TypeId) !TypeId {
        return internRaw(self, gpa, .slice, elem, 0);
    }

    pub fn internArray(self: *TypeContext, gpa: Allocator, elem: TypeId, len: u32) !TypeId {
        return internRaw(self, gpa, .array, elem, len);
    }

    pub fn internOption(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return internRaw(self, gpa, .option_ty, inner, 0);
    }

    pub fn internResult(self: *TypeContext, gpa: Allocator, ok_ty: TypeId, err_ty: TypeId) !TypeId {
        return internRaw(self, gpa, .result_ty, ok_ty, err_ty);
    }

    pub fn internPathComponent(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        return intern_mod.internPathComponent(self, gpa, ws);
    }

    pub fn internNonZeroUsize(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        return intern_mod.internNonZeroUsize(self, gpa, ws);
    }

    pub fn internVarError(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        return intern_mod.internVarError(self, gpa, ws);
    }

    pub fn internBound(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, elem: TypeId) !TypeId {
        return intern_mod.internBound(self, gpa, ws, elem);
    }

    pub fn boundElem(self: *const TypeContext, ty: TypeId) ?TypeId {
        return intern_mod.boundElem(self, ty);
    }

    pub fn internString(self: *TypeContext, gpa: Allocator) !TypeId {
        return internRaw(self, gpa, .string_ty, 0, 0);
    }

    // Preserve nominal method dispatch for owned buffers sharing the String layout.
    pub fn internOwnedBuffer(self: *TypeContext, gpa: Allocator, owner: SymId) !TypeId {
        return internRaw(self, gpa, .string_ty, owner.index(), 0);
    }

    pub fn internAnyhowError(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        return self.internOwnedBuffer(gpa, try ws.interner.intern(gpa, "anyhow::Error"));
    }

    pub fn internIoError(self: *TypeContext, gpa: Allocator) !TypeId {
        // Same layout as the signed OS error code, distinct nominal identity.
        return internRaw(self, gpa, .prim, TY_I64, 1);
    }

    pub fn isIoError(self: *const TypeContext, ty: TypeId) bool {
        return ty < self.types.len and self.types.items(.tag)[ty] == .prim and
            self.types.items(.a)[ty] == TY_I64 and self.types.items(.b)[ty] == 1;
    }

    pub fn internDynTrait(self: *TypeContext, gpa: Allocator, trait_sym: SymId, decl: ?ItemId) !TypeId {
        return internRaw(self, gpa, .dyn_trait, trait_sym.index(), if (decl) |id| id + 1 else 0);
    }

    pub fn internRange(self: *TypeContext, gpa: Allocator, elem: TypeId) !TypeId {
        return self.internRangeKind(gpa, elem, .exclusive);
    }

    pub fn internRangeKind(self: *TypeContext, gpa: Allocator, elem: TypeId, kind: RangeKind) !TypeId {
        return internRaw(self, gpa, .range_ty, if (kind == .full) TY_VOID else elem, @backingInt(kind));
    }

    pub fn rangeKind(self: *const TypeContext, ty: TypeId) RangeKind {
        return @fromBackingInt(@intCast(self.types.items(.b)[ty]));
    }

    pub fn rangeStride(self: *TypeContext, ty: TypeId) u32 {
        return self.layoutOf(ty).size / 2;
    }

    pub fn internVecIter(self: *TypeContext, gpa: Allocator, elem: TypeId) !TypeId {
        return internRaw(self, gpa, .vec_ty, elem, 1);
    }

    pub fn internVec(self: *TypeContext, gpa: Allocator, elem: TypeId) !TypeId {
        return internRaw(self, gpa, .vec_ty, elem, 0);
    }

    pub fn internDeque(self: *TypeContext, gpa: Allocator, elem: TypeId) !TypeId {
        return internRaw(self, gpa, .vec_ty, elem, 2);
    }

    pub fn internOnce(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return internRaw(self, gpa, .once_lock_ty, inner, 0);
    }

    pub fn internLock(self: *TypeContext, gpa: Allocator, inner: TypeId, rw: bool) !TypeId {
        return internRaw(self, gpa, .mutex_ty, inner, @intFromBool(rw));
    }

    pub fn internRefCell(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return internRaw(self, gpa, .mutex_ty, inner, 2);
    }

    pub fn internWeak(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return internRaw(self, gpa, .weak_ty, inner, 0);
    }

    pub fn internAtomic(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return internRaw(self, gpa, .atomic_ty, inner, 0);
    }

    // All storage wrappers have T's layout. Keep their method sets distinct.
    pub fn internManuallyDrop(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return internRaw(self, gpa, .cell_ty, inner, 3);
    }

    pub fn isManuallyDrop(self: *const TypeContext, ty: TypeId) bool {
        return ty < self.types.len and self.types.items(.tag)[ty] == .cell_ty and self.types.items(.b)[ty] == 3;
    }

    pub fn internMaybeUninit(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return internRaw(self, gpa, .cell_ty, inner, 1);
    }

    pub fn isMaybeUninit(self: *const TypeContext, ty: TypeId) bool {
        return ty < self.types.len and self.types.items(.tag)[ty] == .cell_ty and self.types.items(.b)[ty] == 1;
    }

    pub fn internCell(self: *TypeContext, gpa: Allocator, inner: TypeId, unsafe_cell: bool) !TypeId {
        return internRaw(self, gpa, .cell_ty, inner, if (unsafe_cell) 2 else 0);
    }

    pub const join_handle_name = "std::thread::JoinHandle";

    pub fn internJoinHandle(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, ret_ty: TypeId) !TypeId {
        return intern_mod.internJoinHandle(self, gpa, ws, ret_ty);
    }

    pub fn internBox(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return internRaw(self, gpa, .box_ty, inner, 0);
    }

    pub fn internArc(self: *TypeContext, gpa: Allocator, inner: TypeId) !TypeId {
        return internRaw(self, gpa, .box_ty, inner, 1);
    }

    pub fn internMap(self: *TypeContext, gpa: Allocator, key_ty: TypeId, val_ty: TypeId) !TypeId {
        return internRaw(self, gpa, .map_ty, key_ty, val_ty);
    }

    pub fn internSet(self: *TypeContext, gpa: Allocator, key_ty: TypeId) !TypeId {
        return internRaw(self, gpa, .set_ty, key_ty, 0);
    }

    pub fn internCow(self: *TypeContext, gpa: Allocator, elem_ty: TypeId) !TypeId {
        return internRaw(self, gpa, .cow_ty, elem_ty, 0);
    }

    pub fn internCowScalar(self: *TypeContext, gpa: Allocator, ty: TypeId) !TypeId {
        return internRaw(self, gpa, .cow_ty, ty, 1);
    }

    pub fn internReadDir(self: *TypeContext, gpa: Allocator) !TypeId {
        return internRaw(self, gpa, .read_dir_ty, 0, 0);
    }

    pub fn internDirEntry(self: *TypeContext, gpa: Allocator) !TypeId {
        return internRaw(self, gpa, .dir_entry_ty, 0, 0);
    }

    pub fn internMetadata(self: *TypeContext, gpa: Allocator) !TypeId {
        return internRaw(self, gpa, .metadata_ty, 0, 0);
    }

    pub fn internFileType(self: *TypeContext, gpa: Allocator) !TypeId {
        return internRaw(self, gpa, .metadata_ty, 1, 0);
    }

    pub fn internSystemTime(self: *TypeContext, gpa: Allocator) !TypeId {
        // Lexicographic order, including instants before the Unix epoch.
        return self.internTuple(gpa, &.{ TY_I64, TY_U64 });
    }

    pub fn internClosure(self: *TypeContext, gpa: Allocator, closure_id: u32, env_struct_ty: TypeId) !TypeId {
        return internRaw(self, gpa, .closure_ty, closure_id, env_struct_ty);
    }

    pub fn internGenericParam(self: *TypeContext, gpa: Allocator, sym: SymId) !TypeId {
        return internRaw(self, gpa, .generic_param, sym.index(), 0);
    }

    /// Creates an anonymous struct type (used for zero-cost monomorphized closure environments).
    pub fn createAnonStruct(self: *TypeContext, gpa: Allocator, name: SymId, field_names: []const SymId, field_tys: []const TypeId) !TypeId {
        return intern_mod.createAnonStruct(self, gpa, name, field_names, field_tys);
    }

    pub fn internIpv6Addr(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
        return intern_mod.internIpv6Addr(self, gpa, ws);
    }

    pub fn channelEndpoint(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, name: []const u8, elem: TypeId) !TypeId {
        return intern_mod.channelEndpoint(self, gpa, ws, name, elem);
    }

    pub fn channelElem(self: *const TypeContext, ty: TypeId) ?TypeId {
        return intern_mod.channelElem(self, ty);
    }

    pub fn internTuple(self: *TypeContext, gpa: Allocator, elems: []const TypeId) !TypeId {
        return intern_mod.internTuple(self, gpa, elems);
    }

    pub fn internFnPtr(self: *TypeContext, gpa: Allocator, ret_ty: TypeId, params: []const TypeId) !TypeId {
        return intern_mod.internFnPtr(self, gpa, ret_ty, params);
    }

    // --- Flat u32 Union-Find Inference ---

    pub fn freshVar(self: *TypeContext, gpa: Allocator) !TypeId {
        return inference_mod.freshVar(self, gpa);
    }

    pub fn ufFind(self: *TypeContext, v_in: u32) u32 {
        return inference_mod.ufFind(self, v_in);
    }

    pub fn resolveType(self: *TypeContext, ty_in: TypeId) TypeId {
        return inference_mod.resolveType(self, ty_in);
    }

    pub fn unify(self: *TypeContext, a_in: TypeId, b_in: TypeId) bool {
        return inference_mod.unify(self, a_in, b_in);
    }

    // --- Type Classification Helpers ---

    pub fn isSigned(self: *const TypeContext, ty: TypeId) bool {
        return inference_mod.isSigned(self, ty);
    }

    pub fn isInt(self: *const TypeContext, ty: TypeId) bool {
        return inference_mod.isInt(self, ty);
    }

    pub fn isInt128(self: *const TypeContext, ty: TypeId) bool {
        return inference_mod.isInt128(self, ty);
    }

    pub fn isFloat(self: *const TypeContext, ty: TypeId) bool {
        return inference_mod.isFloat(self, ty);
    }

    pub fn isFatDyn(self: *const TypeContext, ty: TypeId) bool {
        return inference_mod.isFatDyn(self, ty);
    }

    pub fn dynIteratorItem(self: *const TypeContext, ws: *const workspace.Workspace, ty: TypeId) ?TypeId {
        return inference_mod.dynIteratorItem(self, ws, ty);
    }

    pub fn dynTraitSym(self: *const TypeContext, ty: TypeId) ?SymId {
        return inference_mod.dynTraitSym(self, ty);
    }

    pub fn sliceTail(self: *TypeContext, ty: TypeId) ?FieldLoc {
        return inference_mod.sliceTail(self, ty);
    }

    pub fn isDstRef(self: *const TypeContext, ty: TypeId) bool {
        return inference_mod.isDstRef(self, ty);
    }

    pub fn isFatSlice(self: *const TypeContext, ty: TypeId) bool {
        return inference_mod.isFatSlice(self, ty);
    }

    pub fn sliceElemType(self: *const TypeContext, ty: TypeId) ?TypeId {
        return inference_mod.sliceElemType(self, ty);
    }

    pub fn isAggregate(self: *const TypeContext, ty: TypeId) bool {
        return inference_mod.isAggregate(self, ty);
    }

    pub fn enumHasPayload(self: *const TypeContext, ty: TypeId) bool {
        return inference_mod.enumHasPayload(self, ty);
    }

    pub fn derefType(self: *const TypeContext, ty: TypeId) TypeId {
        return inference_mod.derefType(self, ty);
    }

    pub fn derefAll(self: *const TypeContext, ty_in: TypeId) TypeId {
        return inference_mod.derefAll(self, ty_in);
    }

    // --- Exact Size / Align / Field-Offset Layout Calculator ---

    pub fn layoutOf(self: *TypeContext, ty: TypeId) Layout {
        return layout_mod.layoutOf(self, ty);
    }

    pub fn lookupStructField(self: *TypeContext, ty_in: TypeId, field_name: SymId) ?FieldLoc {
        return layout_mod.lookupStructField(self, ty_in, field_name);
    }

    pub fn lookupStructFieldByIndex(self: *TypeContext, ty_in: TypeId, field_idx: u32) ?FieldLoc {
        return layout_mod.lookupStructFieldByIndex(self, ty_in, field_idx);
    }

    pub fn builtinOwner(self: *const TypeContext, deref_ty: TypeId) ?[]const u8 {
        return inference_mod.builtinOwner(self, deref_ty);
    }

    pub fn structNameSym(self: *const TypeContext, ty_in: TypeId) ?SymId {
        return inference_mod.structNameSym(self, ty_in);
    }

    pub fn lookupEnumVariant(self: *const TypeContext, ty_in: TypeId, variant_name: SymId) ?EnumVariantLoc {
        return inference_mod.lookupEnumVariant(self, ty_in, variant_name);
    }

    pub fn nominalSubst(self: *const TypeContext, ty: TypeId) ?*const TypeSubst {
        return generics_mod.nominalSubst(self, ty);
    }

    pub fn substituteType(self: *TypeContext, gpa: Allocator, ty: TypeId, subst: *const TypeSubst) Allocator.Error!TypeId {
        return generics_mod.substituteType(self, gpa, ty, subst);
    }

    pub fn fnSigParams(self: *const TypeContext, sig: FnSig) []const FnParamSig {
        return generics_mod.fnSigParams(self, sig);
    }
};

test "lower snapshots discard local nominal rows and refresh layout at publication" {
    const gpa = std.testing.allocator;
    var owner = try TypeContext.init(gpa);
    defer owner.deinit(gpa);
    var cache = TypeContext.LowerStructs{ .allocator = gpa };
    defer cache.rows.deinit(gpa);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();

    _ = try owner.createAnonStruct(gpa, .empty, &.{.empty}, &.{TY_U64});
    owner.structs.items(.subst)[0].self_ty = TY_U64;
    var first = try owner.lowerSnapshot(a, &cache);
    first.structs.items(.size)[0] = 0;
    _ = try first.createAnonStruct(a, .empty, &.{.empty}, &.{TY_U8});
    try std.testing.expectEqual(1, owner.structs.len);
    _ = try owner.createAnonStruct(gpa, .empty, &.{.empty}, &.{types_mod.TY_U32});
    owner.structs.items(.subst)[1].self_ty = types_mod.TY_U32;
    _ = arena.reset(.retain_capacity);
    const next = try owner.lowerSnapshot(a, &cache);
    try std.testing.expectEqualSlices(u32, &.{ 8, 4 }, next.structs.items(.size));
    try std.testing.expectEqual(TY_U64, next.structs.items(.subst)[0].self_ty);
    try std.testing.expectEqual(types_mod.TY_U32, next.structs.items(.subst)[1].self_ty);
}
