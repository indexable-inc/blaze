const std = @import("std");
const Allocator = std.mem.Allocator;
const cas = @import("../../cas.zig");
const parser = @import("../../front/parser/mod.zig");
const ti = @import("../trait_index.zig");
const workspace = @import("../workspace/mod.zig");
const tokText = @import("paths.zig").tokText;

pub const SymId = cas.SymId;
pub const FileId = workspace.FileId;
pub const NodeIndex = parser.NodeIndex;
pub const ItemId = u32;
pub const ScopeId = u32;

pub const HostType = enum {
    Scope,
    Stdin,
    StdinLock,
    Stdout,
    StdoutLock,
    Stderr,
    StderrLock,
    BorrowedFd,
    OwnedFd,
    File,
    OpenOptions,
    ChildStdin,
    ChildStdout,
    ChildStderr,
    Stdio,
    Command,
    Child,
    ExitStatus,
    Output,

    pub fn matches(namespace: []const u8, name: []const u8) bool {
        const kind = std.meta.stringToEnum(HostType, name) orelse return false;
        return std.mem.eql(u8, namespace, switch (kind) {
            .Stdin, .StdinLock, .Stdout, .StdoutLock, .Stderr, .StderrLock => "io",
            .BorrowedFd, .OwnedFd => return std.mem.eql(u8, namespace, "fd") or std.mem.eql(u8, namespace, "io"),
            .File, .OpenOptions => "fs",
            .Scope => "thread",
            .ChildStdin, .ChildStdout, .ChildStderr, .Stdio, .Command, .Child, .ExitStatus, .Output => "process",
        });
    }
};
pub const NONE: u32 = std.math.maxInt(u32);

pub const ItemKind = enum(u8) {
    module = 0,
    struct_def = 1,
    union_def = 2,
    enum_def = 3,
    trait_def = 4,
    fn_def = 5,
    method_def = 6,
    type_alias = 7,
    const_def = 8,
    static_def = 9,
    extern_crate = 10,
    use_import = 11,
};

pub const ItemFlags = packed struct(u8) {
    is_foreign: bool = false,
    is_blanket: bool = false,
    is_ref_blanket: bool = false,
    resolved: bool,
    _reserved: u4 = 0,
};

pub const ItemRow = struct {
    kind: ItemKind,
    name: SymId,
    scope: ScopeId,
    owner_type: SymId,
    trait_name: SymId,
    file_id: FileId,
    ast_node: NodeIndex,
    impl_node: NodeIndex = parser.null_node,
    flags: ItemFlags,
};

comptime {
    // MultiArrayList stores columns without inter-field padding.
    var bytes = 0;
    for (@typeInfo(ItemRow).@"struct".field_types) |T| bytes += @sizeOf(T);
    if (@sizeOf(ItemFlags) != 1 or bytes != 30) @compileError("expected 30 bytes per resolver item");
    if (@sizeOf(usize) == 8 and bytes - 1 + 4 * @sizeOf(bool) + @sizeOf(?[]const u8) != 49)
        @compileError("expected 49 -> 30 bytes per item on 64-bit targets");
}

pub const ScopeEntry = struct {
    scope: ScopeId,
    name: SymId,
    item: ItemId,
    previous: u32,
};

pub const MethodKey = struct {
    owner_type: SymId,
    method_name: SymId,
};

pub const BlanketDefault = struct { method: ItemId, bound: SymId };

pub const TraitImplRow = struct {
    scope: ScopeId,
    nominal_owner: ?ItemId = null,
    next_for_owner: ?usize = null,
    self_type: SymId,
    trait_name: SymId,
    trait_item: ?ItemId = null,
    is_ref_blanket: bool,
    blanket_bound: ?SymId = null,
    file_id: FileId,
    impl_node: NodeIndex,
};

pub const TestEntry = struct {
    item_id: ItemId,
    name: SymId,
    qualified_name: []u8,
    should_panic: bool,
    ignored: bool,
};

pub const BlockNode = struct { file: FileId, node: NodeIndex };
const BlockName = struct { block: BlockNode, name: SymId };

// Scope and name are independently dense. Mix both halves into the low
// bucket bits and the high fingerprint bits used by HashMap.
pub const ScopeHash = struct {
    pub fn hash(_: ScopeHash, key: u64) u64 {
        const combined = (key >> 32) *% 0x9e3779b97f4a7c15 +% @as(u32, @truncate(key));
        return (combined ^ (combined >> 32)) *% 0xbf58476d1ce4e5b9;
    }

    pub fn eql(_: ScopeHash, a: u64, b: u64) bool {
        return a == b;
    }
};
const ScopeMap = std.HashMapUnmanaged(u64, u32, ScopeHash, std.hash_map.default_max_load_percentage);

pub const Intrinsic = enum {
    bswap,
    bitreverse,
    unchecked_shl,
    unchecked_shr,
    unchecked_div,
    unchecked_rem,
    sqrt,
    ceil,
    floor,
    round,
    trunc,
    fabs,
    exp,
    minimum_number_nsz_f32,
    minimum_number_nsz_f64,
    maximum_number_nsz_f32,
    maximum_number_nsz_f64,
    copysignf32,
    copysignf64,
    saturating_add,
    saturating_sub,
    unsupported,
    transmute,
    rotate_left,
    rotate_right,
    ctpop,
    ctlz,
    cttz,
    cold_path,
    add_with_overflow,
    sub_with_overflow,
    mul_with_overflow,
    wrapping_add,
    wrapping_sub,
    wrapping_mul,
    unchecked_add,
    unchecked_sub,
    unchecked_mul,
};
pub const ResolveResult = struct {
    pub const BuiltinAlias = struct { name: SymId, namespace: SymId };

    intrinsics: std.AutoHashMapUnmanaged(ItemId, Intrinsic) = .empty,
    item_by_node: std.AutoHashMapUnmanaged(BlockNode, ItemId) = .empty,
    declaring_block: std.AutoHashMapUnmanaged(ItemId, NodeIndex) = .empty,
    block_parents: std.AutoHashMapUnmanaged(BlockNode, NodeIndex) = .empty,
    block_types: std.AutoHashMapUnmanaged(BlockName, ItemId) = .empty,
    test_items: std.ArrayListUnmanaged(TestEntry) = .empty,
    scope_parent: std.AutoHashMapUnmanaged(ScopeId, ScopeId) = .empty,
    /// Entry indices use NONE for the end of a scope's binding chain.
    scope_tail: std.ArrayListUnmanaged(u32) = .empty,
    builtin_names: std.AutoHashMapUnmanaged(ScopeId, std.ArrayListUnmanaged(SymId)) = .empty,
    builtin_aliases: std.AutoHashMapUnmanaged(u64, BuiltinAlias) = .empty,
    trait_method_order: std.AutoHashMapUnmanaged(SymId, std.ArrayListUnmanaged(SymId)) = .empty,
    /// Receiver declarations in slot order, isolated by the defining trait item.
    virtual_methods: std.AutoHashMapUnmanaged(ItemId, std.ArrayListUnmanaged(ItemId)) = .empty,
    trait_supertraits: std.AutoHashMapUnmanaged(ItemId, std.ArrayListUnmanaged(ItemId)) = .empty,
    virtual_method_trait: std.AutoHashMapUnmanaged(ItemId, ItemId) = .empty,
    first_blanket_impl: std.AutoHashMapUnmanaged(ItemId, usize) = .empty,

    items: std.MultiArrayList(ItemRow) = .{},
    link_names: std.AutoHashMapUnmanaged(ItemId, []const u8) = .empty,
    scope_entries: std.MultiArrayList(ScopeEntry) = .{},
    /// Packed `(scope_id << 32) | sym_id` -> `ItemId`
    scope_map: ScopeMap = .empty,
    dependency_roots: ScopeMap = .empty,
    /// `(owner_type, method_name)` -> `ItemId` for builtin receivers
    method_map: std.AutoHashMapUnmanaged(MethodKey, ItemId) = .empty,
    /// Sysroot additions never replace Rust candidates in the shared index.
    extensions: std.AutoHashMapUnmanaged(struct { receiver: @import("paths.zig").ImplOwner, name: SymId }, ItemId) = .empty,
    alias_owners: std.AutoHashMapUnmanaged(ItemId, ItemId) = .empty,
    /// Methods whose impl header names an alias of the indexed owner.
    alias_methods: std.AutoHashMapUnmanaged(ItemId, void) = .empty,
    /// Same-name candidates within the inherent or trait table, respectively.
    next_method: std.AutoHashMapUnmanaged(ItemId, ItemId) = .empty,
    inherent_methods: std.AutoHashMapUnmanaged(struct { owner: ItemId, name: SymId }, ItemId) = .empty,
    item_trait_methods: std.AutoHashMapUnmanaged(struct { owner: ItemId, name: SymId }, ItemId) = .empty,
    /// Trait-qualified dispatch must ignore inherent methods and unrelated traits.
    impl_methods: ti.BuiltinMethods = .{},
    /// All `impl From<T> for U { fn from(...) }` method items (since a type can implement `From` for multiple `T`s).
    from_methods: std.ArrayListUnmanaged(struct { item: ItemId, target: NodeIndex }) = .empty,
    /// `(trait_name, method_name)` -> `ItemId` (trait declarations & default method bodies)
    trait_methods: std.AutoHashMapUnmanaged(MethodKey, ItemId) = .empty,
    /// `(owner_type, assoc_type_name)` -> `ItemId` (`type Captures = ...; type Error = ...;`)
    assoc_types: std.AutoHashMapUnmanaged(MethodKey, ItemId) = .empty,
    /// `(owner_type, assoc_const_name)` -> `ItemId` (`impl T { const FOO: u64 = ...; }`)
    assoc_consts: std.AutoHashMapUnmanaged(MethodKey, ItemId) = .empty,
    item_consts: std.AutoHashMapUnmanaged(struct { owner: ItemId, name: SymId }, ItemId) = .empty,
    /// `scope` -> list of enum `ItemId`s imported via `use EnumName::*;`
    scope_enum_globs: std.AutoHashMapUnmanaged(ScopeId, std.ArrayListUnmanaged(ItemId)) = .empty,
    /// All `impl Trait for Type` blocks (including blanket `impl<'a, M: Trait> Trait for &'a M`).
    trait_index: ti.TraitIndex = .{},
    indexed_impls: usize = 0,
    trait_impls: std.ArrayListUnmanaged(TraitImplRow) = .empty,
    blanket_members: std.AutoHashMapUnmanaged(MethodKey, ?ItemId) = .empty,
    blanket_defaults: std.AutoHashMapUnmanaged(SymId, std.ArrayListUnmanaged(BlanketDefault)) = .empty,
    first_ref_impl: [2]?usize = .{ null, null },
    first_builtin_impl: std.AutoHashMapUnmanaged(SymId, usize) = .empty,
    first_impl: std.AutoHashMapUnmanaged(ItemId, usize) = .empty,
    /// Derived traits (`#[derive(Clone, Copy, PartialEq, ...)]`) per struct/enum `ItemId`.
    item_derives: std.AutoHashMapUnmanaged(ItemId, parser.DeriveFlags) = .empty,
    /// FileId -> ScopeId for module & `crate::` resolution.
    file_scopes: std.ArrayListUnmanaged(ScopeId) = .empty,
    /// Module `ItemId` -> child `ScopeId` (for both inline `mod foo {}` and out-of-line `mod foo;`).
    module_items: std.AutoHashMapUnmanaged(ScopeId, ItemId) = .empty,
    mod_scopes: std.AutoHashMapUnmanaged(ItemId, ScopeId) = .empty,
    /// Crate name `SymId` -> root file `ScopeId`.
    crate_scopes: std.AutoHashMapUnmanaged(SymId, ScopeId) = .empty,
    /// `type_name` -> `ItemId` (struct, enum, union, or type alias)
    type_map: std.AutoHashMapUnmanaged(SymId, ItemId) = .empty,
    /// Free function `fn_name` -> `ItemId`
    fn_map: std.AutoHashMapUnmanaged(SymId, ItemId) = .empty,
    /// Top-level const/static `name` -> `ItemId`
    const_map: std.AutoHashMapUnmanaged(SymId, ItemId) = .empty,
    /// Kahn topological order over all items (zero wave barriers)
    topo_order: std.ArrayListUnmanaged(ItemId) = .empty,

    scope_count: u32 = 0,
    fixpoint_iters: u32 = 0,
    lang_items_registered: u32 = 0,
    witnesses: std.ArrayList(Witness) = .empty,
    witness_names: std.AutoHashMapUnmanaged(u64, WitnessId) = .empty,
    witness_methods: std.AutoHashMapUnmanaged(struct { witness: WitnessId, name: SymId }, ItemId) = .empty,

    error_count: u32 = 0,

    pub fn traitMethods(self: *const ResolveResult, trait_name: SymId) []const SymId {
        const methods = self.trait_method_order.get(trait_name) orelse return &.{};
        return methods.items;
    }

    pub fn traitMethodIndex(self: *const ResolveResult, trait_name: SymId, method_name: SymId) ?u32 {
        for (self.traitMethods(trait_name), 0..) |name, i| {
            if (name == method_name) return @intCast(i);
        }
        return null;
    }

    pub fn deinit(self: *ResolveResult, gpa: Allocator) void {
        self.intrinsics.deinit(gpa);
        var names = self.link_names.valueIterator();
        while (names.next()) |name| gpa.free(name.*);
        self.link_names.deinit(gpa);
        self.items.deinit(gpa);
        self.scope_entries.deinit(gpa);
        self.item_by_node.deinit(gpa);
        self.declaring_block.deinit(gpa);
        self.block_parents.deinit(gpa);
        self.block_types.deinit(gpa);
        self.scope_map.deinit(gpa);
        self.dependency_roots.deinit(gpa);
        self.witness_names.deinit(gpa);
        self.witness_methods.deinit(gpa);
        self.witnesses.deinit(gpa);
        self.extensions.deinit(gpa);
        self.method_map.deinit(gpa);
        self.alias_owners.deinit(gpa);
        self.alias_methods.deinit(gpa);
        self.next_method.deinit(gpa);
        self.inherent_methods.deinit(gpa);
        self.item_trait_methods.deinit(gpa);
        self.from_methods.deinit(gpa);
        for (self.test_items.items) |entry| gpa.free(entry.qualified_name);
        self.test_items.deinit(gpa);
        self.scope_parent.deinit(gpa);
        self.scope_tail.deinit(gpa);
        var builtin_lists = self.builtin_names.valueIterator();
        while (builtin_lists.next()) |list| list.deinit(gpa);
        self.builtin_names.deinit(gpa);
        self.builtin_aliases.deinit(gpa);
        var lists = self.trait_method_order.valueIterator();
        while (lists.next()) |list| list.deinit(gpa);
        self.trait_method_order.deinit(gpa);
        var virtual = self.virtual_methods.valueIterator();
        while (virtual.next()) |methods| methods.deinit(gpa);
        self.virtual_methods.deinit(gpa);
        self.virtual_method_trait.deinit(gpa);
        self.first_blanket_impl.deinit(gpa);
        var parents = self.trait_supertraits.valueIterator();
        while (parents.next()) |list| list.deinit(gpa);
        self.trait_supertraits.deinit(gpa);
        self.blanket_members.deinit(gpa);
        var defaults = self.blanket_defaults.valueIterator();
        while (defaults.next()) |list| list.deinit(gpa);
        self.blanket_defaults.deinit(gpa);
        self.trait_methods.deinit(gpa);
        self.assoc_types.deinit(gpa);
        self.assoc_consts.deinit(gpa);
        self.item_consts.deinit(gpa);
        var eglobs = self.scope_enum_globs.valueIterator();
        while (eglobs.next()) |list| list.deinit(gpa);
        self.scope_enum_globs.deinit(gpa);
        self.trait_index.deinit(gpa);
        self.trait_impls.deinit(gpa);
        self.first_builtin_impl.deinit(gpa);
        self.first_impl.deinit(gpa);
        self.item_derives.deinit(gpa);
        self.file_scopes.deinit(gpa);
        self.module_items.deinit(gpa);
        self.mod_scopes.deinit(gpa);
        self.crate_scopes.deinit(gpa);
        self.type_map.deinit(gpa);
        self.fn_map.deinit(gpa);
        self.const_map.deinit(gpa);
        self.topo_order.deinit(gpa);
    }

    pub inline fn lookupBuiltinAlias(self: *const ResolveResult, scope: ScopeId, name: SymId) ?BuiltinAlias {
        return self.builtin_aliases.get(packScopeKey(scope, name));
    }

    pub fn blockType(self: *const ResolveResult, file: FileId, block: NodeIndex, name: SymId) ?ItemId {
        var current = BlockNode{ .file = file, .node = block };
        while (current.node != parser.null_node) {
            if (self.block_types.get(.{ .block = current, .name = name })) |item| return item;
            current.node = self.block_parents.get(current) orelse break;
        }
        return null;
    }

    pub inline fn lookupInScope(self: *const ResolveResult, scope: ScopeId, name: SymId) ?ItemId {
        return self.scope_map.get(packScopeKey(scope, name));
    }

    pub fn nominalOwner(self: *const ResolveResult, item: ItemId) ItemId {
        return self.alias_owners.get(item) orelse item;
    }

    pub fn hasItemTraitImpl(self: *const ResolveResult, owner: ItemId, trait_name: SymId) bool {
        return self.nominalLookup(owner, trait_name, .empty, null) != null;
    }

    // Lowering may append block-local impls to a private clone after resolution.
    // Only that mutable suffix lacks a static index.
    fn nominalLookup(self: *const ResolveResult, item: ItemId, trait: SymId, name: SymId, constants: ?*const workspace.Workspace) ?ItemId {
        const owner = self.nominalOwner(item);
        if (self.trait_impls.items.len != self.indexed_impls) {
            var cursor = self.first_impl.get(owner);
            while (cursor) |i| {
                if (i < self.indexed_impls) break;
                const row = self.trait_impls.items[i];
                if (constants) |ws| {
                    if (self.lookupTraitConstRecursive(ws, row.trait_name, name, 0)) |id| return id;
                } else if (trait != .empty) {
                    if (row.trait_name == trait) return @intCast(i);
                } else if (self.trait_methods.get(.{ .owner_type = row.trait_name, .method_name = name })) |id| return id;
                cursor = row.next_for_owner;
            }
        }
        return self.trait_index.get(if (constants != null) .nominal_const else .nominal, trait, owner, name);
    }

    pub const WitnessId = enum(u32) { _ };
    pub const Witness = struct { name: SymId, trait: SymId, file: FileId, node: NodeIndex, scope: ScopeId };
    pub fn witness(self: *const ResolveResult, scope: ScopeId, name: SymId) ?WitnessId {
        return self.witness_names.get(packScopeKey(scope, name));
    }

    pub const SourceName = struct { sym: SymId, edition: workspace.Edition };

    pub fn methodAt(self: *const ResolveResult, receiver: @import("paths.zig").ImplOwner, name: SourceName) ?ItemId {
        const owner: @import("paths.zig").ImplOwner = switch (receiver) {
            .item => |id| .{ .item = self.nominalOwner(id) },
            .builtin => receiver,
        };
        if (name.edition == .blaze) {
            if (self.extensions.get(.{ .receiver = owner, .name = name.sym })) |id| return id;
        }
        return switch (owner) {
            .item => |id| self.lookupItemMethod(id, name.sym),
            .builtin => |sym| self.lookupMethodOrTraitDefault(sym, name.sym),
        };
    }

    pub fn lookupItemMethod(self: *const ResolveResult, item: ItemId, name: SymId) ?ItemId {
        const owner = self.nominalOwner(item);
        if (self.inherent_methods.get(.{ .owner = owner, .name = name })) |id| return id;
        if (self.item_trait_methods.get(.{ .owner = owner, .name = name })) |id| return id;
        return self.lookupItemDefault(owner, name);
    }

    pub fn lookupItemDefault(self: *const ResolveResult, owner: ItemId, name: SymId) ?ItemId {
        return self.nominalLookup(owner, .empty, name, null);
    }

    pub inline fn lookupMethod(self: *const ResolveResult, owner_type: SymId, method_name: SymId) ?ItemId {
        return self.method_map.get(.{ .owner_type = owner_type, .method_name = method_name });
    }

    /// Looks up a method on `owner_type`: first concrete inherent/trait impl, then
    /// inherited default method from any `impl Trait for owner_type`.
    pub fn lookupMethodOrTraitDefault(self: *const ResolveResult, owner_type: SymId, method_name: SymId) ?ItemId {
        if (self.lookupMethod(owner_type, method_name)) |id| return id;
        return self.trait_index.get(.builtin, .empty, @backingInt(owner_type), method_name);
    }

    /// Only consider unconditional impls after concrete lookup has failed.
    pub fn lookupBlanket(self: *const ResolveResult, name: SymId, trait_name: ?SymId) ?ItemId {
        return self.blanket_members.get(.{ .owner_type = trait_name orelse .empty, .method_name = name }) orelse null;
    }

    pub inline fn lookupAssocType(self: *const ResolveResult, owner_type: SymId, assoc_name: SymId) ?ItemId {
        return self.assoc_types.get(.{ .owner_type = owner_type, .method_name = assoc_name });
    }

    pub inline fn lookupAssocConst(self: *const ResolveResult, owner_type: SymId, const_name: SymId) ?ItemId {
        return self.assoc_consts.get(.{ .owner_type = owner_type, .method_name = const_name });
    }

    pub fn lookupAssocConstWithTraits(self: *const ResolveResult, ws: *const workspace.Workspace, owner_item: ?ItemId, owner_type: SymId, const_name: SymId) ?ItemId {
        // A resolved receiver must never pick another module's same-named impl.
        const direct = if (owner_item) |oi|
            self.item_consts.get(.{ .owner = self.nominalOwner(oi), .name = const_name })
        else
            self.lookupAssocConst(owner_type, const_name);
        if (direct) |item| {
            const fi = self.items.items(.file_id)[item];
            const node = self.items.items(.ast_node)[item];
            if (ws.files.items(.ast)[fi].nodes.items(.rhs)[node] != parser.null_node) return item;
        }
        return if (owner_item) |owner| self.nominalLookup(owner, .empty, const_name, ws) else self.trait_index.get(.builtin_const, .empty, @backingInt(owner_type), const_name);
    }

    fn lookupTraitConstRecursive(self: *const ResolveResult, ws: *const workspace.Workspace, trait_name: SymId, const_name: SymId, depth: u32) ?ItemId {
        if (depth > 8 or trait_name == .empty) return null;
        if (self.assoc_consts.get(.{ .owner_type = trait_name, .method_name = const_name })) |item| {
            const fi = self.items.items(.file_id)[item];
            const node = self.items.items(.ast_node)[item];
            if (ws.files.items(.ast)[fi].nodes.items(.rhs)[node] != parser.null_node) return item;
        }
        if (self.lookupType(trait_name)) |trait_item| {
            if (self.trait_supertraits.get(trait_item)) |supers| {
                for (supers.items) |sup| {
                    if (self.lookupTraitConstRecursive(ws, self.items.items(.name)[sup], const_name, depth + 1)) |item| return item;
                }
            }
        }
        return null;
    }

    pub fn enumGlobsInScope(self: *const ResolveResult, scope: ScopeId) []const ItemId {
        const list = self.scope_enum_globs.get(scope) orelse return &.{};
        return list.items;
    }

    pub fn hasTraitImpl(self: *const ResolveResult, owner_type: SymId, trait_name: SymId) bool {
        return self.trait_index.get(.builtin, trait_name, @backingInt(owner_type), .empty) != null;
    }

    pub fn hasRefBlanketImpl(self: *const ResolveResult, trait_name: SymId) bool {
        return self.trait_index.get(.ref, trait_name, 0, .empty) != null;
    }

    pub inline fn lookupType(self: *const ResolveResult, name: SymId) ?ItemId {
        return self.type_map.get(name);
    }

    pub fn externalScope(self: *const ResolveResult, ws: *const workspace.Workspace, file: FileId, name: SymId) ?ScopeId {
        const cid = ws.files.items(.crate_id)[file];
        if (self.dependency_roots.get(packScopeKey(cid, name))) |root|
            return if (root < self.file_scopes.items.len) self.file_scopes.items[root] else null;
        return self.crate_scopes.get(name);
    }

    // Builtin imports retain their namespace even when the facade crate
    // is absent. Recover the nominal item before looking up impls.
    pub fn libraryType(self: *const ResolveResult, ws: *const workspace.Workspace, file: FileId, namespace: SymId, owner: SymId) ?ItemId {
        for ([_][]const u8{ "std", "alloc", "core" }) |crate| {
            const symbol = ws.interner.lookup(crate) orelse continue;
            const root = self.externalScope(ws, file, symbol) orelse continue;
            const scope = self.moduleSegment(ws, file, root, namespace, false, null) orelse continue;
            if (self.scopedType(scope, owner)) |item| return item;
        }
        return null;
    }

    pub fn moduleSegment(self: *const ResolveResult, ws: *const workspace.Workspace, file: FileId, scope: ScopeId, name: SymId, first: bool, block_root: ?ItemId) ?ScopeId {
        if (first) {
            if (block_root) |item| return self.mod_scopes.get(item);
        }
        if (self.lookupInScope(scope, name)) |item| return self.mod_scopes.get(item);
        if (!first) return null;
        if (self.externalScope(ws, file, name)) |actual| return actual;
        // Indexed modules cover only part of core. Exposing them as a
        // complete crate would hide imports from the rest of the sysroot.
        const library = ws.library_file orelse return null;
        if (!std.mem.eql(u8, ws.interner.get(name), "core")) return null;
        return self.file_scopes.items[library];
    }

    pub fn pathType(res: *const ResolveResult, ws: *const workspace.Workspace, file_id: FileId, type_scope: ScopeId, first: u32, htok: u32, sym: SymId, block_root: ?ItemId) ?ItemId {
        const item = res.pathItem(ws, file_id, type_scope, first, htok, sym, block_root) orelse return null;
        return res.typeItem(item);
    }

    pub fn pathItem(res: *const ResolveResult, ws: *const workspace.Workspace, file_id: FileId, type_scope: ScopeId, first: u32, htok: u32, sym: SymId, block_root: ?ItemId) ?ItemId {
        const lexed = &ws.files.items(.lexed)[file_id];
        const tok_tags = lexed.tokens.items(.tag);
        const src = ws.files.items(.src)[file_id];
        var scope = type_scope;
        var part = first;
        while (part < htok) : (part += 2) {
            if (part + 1 >= htok or tok_tags[part + 1] != .colon_colon) return null;
            switch (tok_tags[part]) {
                .kw_crate => {
                    const root_file = ws.crates.items(.root_file)[ws.files.items(.crate_id)[file_id]];
                    if (root_file >= res.file_scopes.items.len) return null;
                    scope = res.file_scopes.items[root_file];
                },
                .kw_self => {},
                .kw_super => scope = res.scope_parent.get(scope) orelse return null,
                else => {
                    const module = ws.interner.lookup(tokText(src, lexed, part)) orelse return null;
                    scope = res.moduleSegment(ws, file_id, scope, module, part == first, block_root) orelse return null;
                },
            }
        }
        return res.lookupInScope(scope, sym);
    }

    pub fn scopedType(self: *const ResolveResult, scope: ScopeId, name: SymId) ?ItemId {
        return self.typeItem(self.lookupInScope(scope, name) orelse return null);
    }

    fn typeItem(self: *const ResolveResult, item: ItemId) ?ItemId {
        const kind = self.items.items(.kind)[item];
        return if (kind == .struct_def or kind == .enum_def or kind == .union_def or kind == .type_alias) item else null;
    }

    pub inline fn lookupFn(self: *const ResolveResult, name: SymId) ?ItemId {
        return self.fn_map.get(name);
    }

    pub inline fn lookupConst(self: *const ResolveResult, name: SymId) ?ItemId {
        return self.const_map.get(name);
    }
};

pub inline fn packScopeKey(scope: ScopeId, name: SymId) u64 {
    return (@as(u64, scope) << 32) | @as(u64, name.index());
}

pub fn addItem(gpa: Allocator, out: *ResolveResult, row: ItemRow) Allocator.Error!ItemId {
    const id: ItemId = @intCast(out.items.len);
    try out.items.append(gpa, row);
    return id;
}

pub fn bindScope(gpa: Allocator, out: *ResolveResult, scope: ScopeId, name: SymId, item: ItemId) Allocator.Error!bool {
    if (name == .empty) return false;
    const key = packScopeKey(scope, name);
    const binding = try out.scope_map.getOrPut(gpa, key);
    if (!binding.found_existing) {
        binding.value_ptr.* = item;
        const previous = out.scope_tail.items[scope];
        out.scope_tail.items[scope] = @intCast(out.scope_entries.len);
        try out.scope_entries.append(gpa, .{ .scope = scope, .name = name, .item = item, .previous = previous });
        return true;
    }
    return false;
}

// Only methods have dependencies, and type_map never contains methods.
// FIFO Kahn visits all roots in item order. A method becomes ready at its
// last (largest ID) prerequisite, in reverse insertion order within that
// root. Store only that edge, sharing root heads and method links.
pub fn kahnTopoSort(gpa: Allocator, out: *ResolveResult) Allocator.Error!void {
    const n = out.items.len;
    try out.topo_order.ensureTotalCapacityPrecise(gpa, n);
    const links = try gpa.alloc(ItemId, n);
    defer gpa.free(links);
    @memset(links, NONE);

    const owners = out.items.items(.owner_type);
    const traits = out.items.items(.trait_name);
    // Consecutive methods of one impl share both prerequisites.
    var previous: ?usize = null;
    var last: ?ItemId = null;
    for (out.items.items(.kind), 0..) |kind, i| {
        const id: ItemId = @intCast(i);
        if (kind == .method_def) {
            if (previous == null or owners[previous.?] != owners[i] or traits[previous.?] != traits[i]) {
                previous = i;
                last = if (owners[i] == .empty) null else out.type_map.get(owners[i]);
                if (traits[i] != .empty and traits[i] != owners[i]) {
                    if (out.type_map.get(traits[i])) |parent| last = @max(last orelse parent, parent);
                }
            }
            if (last) |parent| {
                links[id] = links[parent];
                links[parent] = id;
                continue;
            }
        }
        out.topo_order.appendAssumeCapacity(id);
    }
    if (out.topo_order.items.len == n) return;
    for (out.topo_order.items) |root| {
        var method = links[root];
        while (method != NONE) : (method = links[method]) {
            out.topo_order.appendAssumeCapacity(method);
        }
    }
}
