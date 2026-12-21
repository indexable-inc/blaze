//! Flat-SoA Symbol & Item Resolver with Dirty-Set Fixpoint and Kahn Topological Sort.
//!
//! Silicon-floor invariants:
//! - Every item lives in `std.MultiArrayList(ItemRow)` with dense 32-bit `ItemId`.
//! - Every scope binding lives in `std.MultiArrayList(ScopeEntry)` + flat O(1) hash map.
//! - Method dispatch table maps `(owner_type: SymId, method_name: SymId) -> ItemId`
//!   for both inherent `impl Type` and trait `impl Trait for Type`.
//! - Dirty-set fixpoint resolves `use` imports & `extern crate`s without full re-scans.
//! - Kahn topological sort produces `topo_order` with ZERO wave barriers!

const std = @import("std");
const Allocator = std.mem.Allocator;
const frontier = @import("../l1_frontier.zig");
const cas = @import("../cas.zig");
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser.zig");
const ti = @import("trait_index.zig");
const registry = @import("../store/registry_store.zig");
const workspace = @import("workspace.zig");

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
const ScopeHash = struct {
    pub fn hash(_: ScopeHash, key: u64) u64 {
        const combined = (key >> 32) *% 0x9e3779b97f4a7c15 +% @as(u32, @truncate(key));
        return (combined ^ (combined >> 32)) *% 0xbf58476d1ce4e5b9;
    }

    pub fn eql(_: ScopeHash, a: u64, b: u64) bool {
        return a == b;
    }
};
const ScopeMap = std.HashMapUnmanaged(u64, u32, ScopeHash, std.hash_map.default_max_load_percentage);

pub const ResolveResult = struct {
    pub const BuiltinAlias = struct { name: SymId, namespace: SymId };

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

    pub fn moduleSegment(self: *const ResolveResult, ws: *const workspace.Workspace, file: FileId, scope: ScopeId, name: SymId, first: bool, block_root: ?ItemId) ?ScopeId {
        if (first) {
            if (block_root) |item| return self.mod_scopes.get(item);
        }
        if (self.lookupInScope(scope, name)) |item| return self.mod_scopes.get(item);
        return if (first) self.externalScope(ws, file, name) else null;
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

inline fn packScopeKey(scope: ScopeId, name: SymId) u64 {
    return (@as(u64, scope) << 32) | @as(u64, name.index());
}

pub fn resolveWorkspace(gpa: Allocator, ws: *workspace.Workspace) !ResolveResult {
    return resolveWithMode(gpa, ws, .automatic);
}

pub fn resolveWorkspaceSerial(gpa: Allocator, ws: *workspace.Workspace) !ResolveResult {
    return resolveWithMode(gpa, ws, .serial);
}

const Mode = enum { automatic, serial };

fn resolveWithMode(gpa: Allocator, ws: *workspace.Workspace, mode: Mode) !ResolveResult {
    var out: ResolveResult = .{};
    errdefer out.deinit(gpa);

    var functions: u32 = 0;
    var types: u32 = 0;
    var impls: u32 = 0;
    for (ws.files.items(.ast)) |*ast| {
        const s = ast.summary;
        functions += s.fn_count;
        types += s.struct_count + s.enum_count + s.trait_count;
        impls += s.impl_count;
    }

    try out.trait_impls.ensureTotalCapacity(gpa, impls);
    try out.type_map.ensureTotalCapacity(gpa, types);
    try out.fn_map.ensureTotalCapacity(gpa, if (impls == 0) functions else functions / 2);
    if (impls != 0) {
        try out.inherent_methods.ensureTotalCapacity(gpa, functions / 2);
        try out.item_trait_methods.ensureTotalCapacity(gpa, impls);
        try out.first_impl.ensureTotalCapacity(gpa, types);
    }
    try out.scope_tail.resize(gpa, ws.files.len + 1);
    @memset(out.scope_tail.items, NONE);

    try out.crate_scopes.ensureTotalCapacity(gpa, @intCast(ws.crates.len));
    try out.items.ensureTotalCapacity(gpa, ws.crates.len);

    var dirty_imports: std.ArrayListUnmanaged(Import) = .empty;
    defer dirty_imports.deinit(gpa);

    // Register minimal deduplicated lang-item set once per sysroot tier (zero LangTwice).
    if (ws.sysroot_present[0]) out.lang_items_registered += 1; // core lang items
    if (ws.sysroot_present[1]) out.lang_items_registered += 1; // alloc lang items
    if (ws.sysroot_present[2]) out.lang_items_registered += 1; // std lang items

    // Reserve scope 0 as the workspace root scope, and pre-assign one ScopeId per file.
    const file_count = ws.files.len;
    try out.file_scopes.ensureTotalCapacity(gpa, file_count);
    out.scope_count = 1;
    for (0..file_count) |_| {
        out.file_scopes.appendAssumeCapacity(out.scope_count);
        out.scope_count += 1;
    }

    // A dependency alias shadows the workspace name even for an unloaded
    // root. Retain the first edge in manifest order.
    try out.dependency_roots.ensureTotalCapacity(gpa, @intCast(ws.crate_dep_edges.items.len));
    for (ws.crates.items(.dep_start), ws.crates.items(.dep_len), 0..) |start, len, cid| {
        for (ws.crate_dep_edges.items[start..][0..len]) |edge| {
            _ = try out.dependency_roots.getOrPutValue(gpa, packScopeKey(@intCast(cid), edge.alias), ws.crates.items(.root_file)[edge.to]);
        }
    }

    // Map each crate name -> its root file scope.
    for (0..ws.crates.len) |ci| {
        const root_fi = ws.crates.items(.root_file)[ci];
        if (root_fi != workspace.NONE and root_fi < out.file_scopes.items.len) {
            var sym = ws.crates.items(.name)[ci];
            const name = ws.interner.get(sym);
            if (std.mem.indexOfScalar(u8, name, '-') != null) {
                const normalized = try workspace.normalizeCrateName(gpa, name);
                defer gpa.free(normalized);
                sym = try ws.interner.intern(gpa, normalized);
            }
            const scope = out.file_scopes.items[root_fi];
            try out.crate_scopes.put(gpa, sym, scope);
            // A crate root can itself be a use leaf, including in a group.
            const item = try addItem(gpa, &out, .{
                .kind = .module,
                .name = sym,
                .scope = 0,
                .owner_type = .empty,
                .trait_name = .empty,
                .file_id = root_fi,
                .ast_node = 0,
                .flags = .{ .resolved = true },
            });
            try out.mod_scopes.put(gpa, item, scope);
            try out.module_items.put(gpa, scope, item);
        }
    }

    // Phase 1: Collect all items across all parsed files into flat SoA tables.
    try collectWorkspace(gpa, ws, &out, &dirty_imports, mode);

    // Out-of-line modules may have been visited before their parents.
    if (ws.include_tests) {
        var modules: std.AutoHashMapUnmanaged(ScopeId, SymId) = .empty;
        defer modules.deinit(gpa);
        for (out.items.items(.kind), 0..) |kind, id| {
            if (kind == .module) {
                const child = out.mod_scopes.get(@intCast(id)).?;
                try modules.put(gpa, child, out.items.items(.name)[id]);
            }
        }
        var parts: std.ArrayListUnmanaged([]const u8) = .empty;
        defer parts.deinit(gpa);
        for (out.items.items(.kind), 0..) |kind, id| {
            if (kind != .fn_def and kind != .method_def) continue;
            const row = out.items.get(id);
            const ast = &ws.files.items(.ast)[row.file_id];
            if (!ast.test_nodes.contains(row.ast_node)) continue;
            parts.clearRetainingCapacity();
            try parts.append(gpa, ws.interner.get(row.name));
            var scope = row.scope;
            while (out.scope_parent.get(scope)) |parent| {
                if (parts.items.len > modules.count()) return error.ModuleCycle;
                try parts.append(gpa, ws.interner.get(modules.get(scope).?));
                scope = parent;
            }
            std.mem.reverse([]const u8, parts.items);
            try out.test_items.ensureUnusedCapacity(gpa, 1);
            out.test_items.appendAssumeCapacity(.{
                .item_id = @intCast(id),
                .name = row.name,
                .qualified_name = try std.mem.join(gpa, "::", parts.items),
                .should_panic = ast.should_panic_nodes.contains(row.ast_node),
                .ignored = ast.ignore_nodes.contains(row.ast_node),
            });
        }
    }

    // Phase 2: Dirty-set fixpoint for `use` imports & `extern crate`s.
    const kinds = out.items.items(.kind);
    const names = out.items.items(.name);
    const scopes = out.items.items(.scope);
    const file_ids = out.items.items(.file_id);
    const ast_nodes = out.items.items(.ast_node);
    const flags = out.items.items(.flags);
    var token_count: usize = 0;
    for (dirty_imports.items) |*imp| {
        imp.offset = token_count;
        token_count += imp.end -| imp.start;
    }
    const tokens = try gpa.alloc(SymId, token_count);
    defer gpa.free(tokens);
    @memset(tokens, .empty);
    var import_names: ImportNames = .{ .tokens = tokens };
    defer import_names.glob_heads.deinit(gpa);
    try import_names.glob_heads.ensureTotalCapacity(gpa, @intCast(dirty_imports.items.len / 4));
    var iter: u32 = 0;
    const max_iters: u32 = 8;
    while (dirty_imports.items.len > 0 and iter < max_iters) : (iter += 1) {
        var progress = false;
        var pending: usize = 0;

        for (dirty_imports.items, 0..) |imp, i| {
            if (dirty_imports.items.len - i > 8) {
                const future = dirty_imports.items[i + 8].item;
                frontier.prefetchRead(&ws.files.items(.lexed)[file_ids[future]]);
                frontier.prefetchRead(&out.scope_tail.items[scopes[future]]);
            }
            const item_id = imp.item;
            const kind = kinds[item_id];
            const scope = scopes[item_id];
            const fi = file_ids[item_id];

            if (kind == .extern_crate) {
                // A re-export such as `pub extern crate dep as printer` is
                // a module edge. Resolve the source before binding its alias.
                const source = names[item_id];
                if (out.externalScope(ws, fi, source)) |root|
                    try out.mod_scopes.put(gpa, item_id, root);
                const lexed = &ws.files.items(.lexed)[fi];
                const tok = imp.start;
                if (tok + 2 < imp.end and lexed.tokens.items(.tag)[tok + 1] == .kw_as)
                    names[item_id] = try ws.interner.intern(gpa, tokText(ws.files.items(.src)[fi], lexed, tok + 2));
                flags[item_id].resolved = true;
                _ = try bindScope(gpa, &out, scope, names[item_id], item_id);
                progress = true;
            } else {
                std.debug.assert(kind == .use_import);
                const res_u = try resolveUseNode(gpa, ws, &out, fi, scope, imp, &import_names);
                if (res_u.added_any) progress = true;
                if (res_u.all_resolved) flags[item_id].resolved = true;
                if (!res_u.all_resolved or res_u.has_glob) {
                    // Keep glob/unresolved imports active until fixpoint settles so transitive
                    // `pub use` -> `use crate::*` -> `use super::*` chains propagate completely.
                    // Each input yields at most one pending item. Compact in place.
                    dirty_imports.items[pending] = imp;
                    pending += 1;
                }
            }
        }

        if (!progress) break;
        dirty_imports.items.len = pending;
    }
    out.fixpoint_iters = iter;

    // Follow each alias in its declaration scope. A temporary self edge
    // stops cycles. Only paths ending in a nominal type share method tables.
    var chain: std.ArrayList(ItemId) = .empty;
    defer chain.deinit(gpa);
    for (kinds, 0..) |kind, id| {
        if (kind != .type_alias or out.items.items(.owner_type)[id] != .empty) continue;
        chain.clearRetainingCapacity();
        var item: ItemId = @intCast(id);
        while (kinds[item] == .type_alias) {
            const slot = try out.alias_owners.getOrPut(gpa, item);
            if (slot.found_existing) {
                item = slot.value_ptr.*;
                break;
            }
            slot.value_ptr.* = item;
            try chain.append(gpa, item);
            const file = file_ids[item];
            const ast = &ws.files.items(.ast)[file];
            var ty = ast.nodes.items(.rhs)[ast_nodes[item]];
            while (ty != parser.null_node and ast.nodes.items(.tag)[ty] == .ty_paren)
                ty = ast.nodes.items(.lhs)[ty];
            if (ty == parser.null_node or ast.nodes.items(.tag)[ty] != .ty_path) break;
            const path = implPath(ws, file, ty);
            const name = ws.interner.lookup(tokText(ws.files.items(.src)[file], &ws.files.items(.lexed)[file], path.head)) orelse break;
            item = out.pathType(ws, file, scopes[item], path.first, path.head, name, null) orelse break;
        }
        if (kinds[item] != .type_alias) {
            for (chain.items) |alias| out.alias_owners.getPtr(alias).?.* = item;
        }
    }

    // An impl can name an imported type. Wait for imports before indexing
    // methods by declaration rather than by the last path segment.
    // Prepend in reverse to retain declaration order for default methods.
    var impl_index = out.trait_impls.items.len;
    while (impl_index != 0) {
        impl_index -= 1;
        const imp = &out.trait_impls.items[impl_index];
        if (imp.is_ref_blanket) {
            const ast = &ws.files.items(.ast)[imp.file_id];
            const mut = ast.nodes.items(.rhs)[ast.implInfo(imp.impl_node).self_ty];
            imp.next_for_owner = out.first_ref_impl[mut];
            out.first_ref_impl[mut] = impl_index;
            continue;
        }
        const tree = &ws.files.items(.ast)[imp.file_id];
        const trait_ty = tree.implInfo(imp.impl_node).trait_ty;
        if (trait_ty != parser.null_node and tree.nodes.items(.tag)[trait_ty] == .ty_path) {
            const path = implPath(ws, imp.file_id, trait_ty);
            imp.trait_item = out.pathItem(ws, imp.file_id, imp.scope, path.first, path.head, imp.trait_name, null);
        }
        if (imp.blanket_bound) |bound| {
            if (imp.trait_item) |trait| {
                const head = try out.first_blanket_impl.getOrPut(gpa, trait);
                if (head.found_existing) imp.next_for_owner = head.value_ptr.*;
                head.value_ptr.* = impl_index;
            }
            for (out.traitMethods(imp.trait_name)) |name| {
                if (bound == .empty and out.lookupBlanket(name, imp.trait_name) != null) continue;
                const method = out.trait_methods.get(.{ .owner_type = imp.trait_name, .method_name = name }) orelse continue;
                const ast = &ws.files.items(.ast)[out.items.items(.file_id)[method]];
                if (ast.fnInfo(out.items.items(.ast_node)[method]).body == parser.null_node) continue;
                const entry = try out.blanket_defaults.getOrPut(gpa, name);
                if (!entry.found_existing) entry.value_ptr.* = .empty;
                try entry.value_ptr.append(gpa, .{ .method = method, .bound = bound });
            }
            continue;
        }
        const owner = switch (try implOwner(gpa, ws, &out, imp.file_id, imp.scope, imp.impl_node, imp.self_type)) {
            .item => |item| item,
            .builtin => |symbol| {
                imp.self_type = symbol;
                const head = try out.first_builtin_impl.getOrPut(gpa, symbol);
                if (head.found_existing) imp.next_for_owner = head.value_ptr.*;
                head.value_ptr.* = impl_index;
                continue;
            },
        };
        imp.nominal_owner = out.nominalOwner(owner);
        const head = try out.first_impl.getOrPut(gpa, imp.nominal_owner.?);
        if (head.found_existing) imp.next_for_owner = head.value_ptr.*;
        head.value_ptr.* = impl_index;
    }
    // Members of an impl share one receiver path. Import resolution and
    // alias ownership have both settled before this pass.
    var last_impl: NodeIndex = parser.null_node;
    var last_file: FileId = workspace.NONE;
    var receiver: ImplOwner = undefined;
    for (kinds, 0..) |kind, id| {
        if (kinds.len - id > 8 and (kinds[id + 8] == .method_def or kinds[id + 8] == .const_def))
            frontier.prefetchRead(&ws.files.items(.ast)[file_ids[id + 8]]);
        if ((kind != .method_def and kind != .const_def) or out.items.items(.flags)[id].is_blanket) continue;
        const node = out.items.items(.impl_node)[id];
        if (node == parser.null_node) continue;
        const trait_name = out.items.items(.trait_name)[id];
        if (node != last_impl or file_ids[id] != last_file) {
            receiver = try implOwner(gpa, ws, &out, file_ids[id], scopes[id], node, out.items.items(.owner_type)[id]);
            last_impl = node;
            last_file = file_ids[id];
        }
        if (trait_name != .empty and kind == .method_def) {
            const head = switch (receiver) {
                .builtin => |sym| sym,
                .item => out.items.items(.owner_type)[id],
            };
            try out.trait_index.add(gpa, .symbol, trait_name, @backingInt(head), names[id], @intCast(id));
            if (receiver == .item) try out.trait_index.add(gpa, .nominal, trait_name, out.nominalOwner(receiver.item), names[id], @intCast(id));
        }
        const declared_owner = switch (receiver) {
            .item => |item| item,
            .builtin => |symbol| {
                if (kind == .const_def) {
                    try out.assoc_consts.put(gpa, .{ .owner_type = symbol, .method_name = names[id] }, @intCast(id));
                    continue;
                }
                if (trait_name != .empty)
                    try out.trait_index.add(gpa, .builtin, trait_name, symbol.index(), names[id], @intCast(id));
                const method = try out.method_map.getOrPut(gpa, .{ .owner_type = symbol, .method_name = names[id] });
                if (trait_name == .empty or !method.found_existing) method.value_ptr.* = @intCast(id);
                continue;
            },
        };
        const owner = out.nominalOwner(declared_owner);
        if (kind == .const_def) {
            const slot = try out.item_consts.getOrPut(gpa, .{ .owner = owner, .name = names[id] });
            if (trait_name == .empty or !slot.found_existing) slot.value_ptr.* = @intCast(id);
            continue;
        }
        const method: ItemId = @intCast(id);
        if (owner != declared_owner) try out.alias_methods.put(gpa, method, {});
        if (trait_name == .empty) {
            const slot = try out.inherent_methods.getOrPut(gpa, .{ .owner = owner, .name = names[id] });
            if (slot.found_existing) try out.next_method.put(gpa, method, slot.value_ptr.*);
            slot.value_ptr.* = method;
        } else {
            const slot = try out.item_trait_methods.getOrPut(gpa, .{ .owner = owner, .name = names[id] });
            if (slot.found_existing) {
                // Keep the first trait as the unqualified lookup preference.
                const first = slot.value_ptr.*;
                if (out.next_method.get(first)) |next| try out.next_method.put(gpa, method, next);
                try out.next_method.put(gpa, first, method);
            } else slot.value_ptr.* = method;
        }
    }

    for (kinds, 0..) |kind, id| {
        if (kind == .trait_def) try inheritMethods(gpa, ws, &out, @intCast(id));
    }
    try buildTraitIndex(gpa, ws, &out);
    try kahnTopoSort(gpa, &out);
    return out;
}

const pool_api = @import("../fast/work_pool.zig");
const LocalName = enum(u32) { empty = 0, _ };
const Decl = struct {
    kind: ItemKind,
    node: NodeIndex,
    scope: ScopeId,
    name: LocalName = .empty,
    owner: LocalName = .empty,
    trait: LocalName = .empty,
    in_trait: bool = false,
    virtual: bool = false,
    child: FileId = workspace.NONE,
    block: NodeIndex = parser.null_node,
    parent_block: NodeIndex = parser.null_node,
    is_foreign: bool = false,
    is_blanket: bool = false,
    is_ref_blanket: bool = false,
    bounded_member: bool = false,
    derives: ?parser.DeriveFlags = null,
    impl_node: NodeIndex = parser.null_node,
};

// Keep recent source slices across files. Exact comparisons make collisions
// harmless, and source bytes stay valid through interner reallocations.
const MergeSymbols = struct {
    ids: std.ArrayList(SymId) = .empty,
    recent: [256]struct { bytes: []const u8 = "", id: SymId = .empty } = @splat(.{}),

    fn intern(self: *MergeSymbols, gpa: Allocator, ws: *workspace.Workspace, name: []const u8) !SymId {
        // record() represents empty names with local ID zero.
        const slot = name[0] *% 31 +% name[name.len - 1] +% @as(u8, @truncate(name.len *% 17));
        const entry = &self.recent[slot];
        if (std.mem.eql(u8, entry.bytes, name)) return entry.id;
        const id = try ws.interner.intern(gpa, name);
        entry.* = .{ .bytes = name, .id = id };
        return id;
    }
};

// Item indices are file-relative until ordered merge. Only use tokens
// consume cache slots, so sparsely distributed imports stay compact.
const Import = struct {
    item: ItemId,
    start: u32,
    end: u32,
    offset: usize = 0,
};

const Extraction = struct {
    cached: ?*const registry.TraitSummary = null,
    imports: std.ArrayList(Import) = .empty,
    names: std.ArrayList([]const u8) = .empty,
    decls: std.ArrayList(Decl) = .empty,
    impls: std.ArrayList(struct { owner: LocalName, trait: LocalName, blanket: bool, bound: ?LocalName, node: NodeIndex, scope: ScopeId }) = .empty,
    scopes: u32 = 0,
    has_glob: bool = false,
    method_nodes: u32 = 0,
    trait_methods: u32 = 0,
    failure: ?Allocator.Error = null,

    fn record(self: *Extraction, a: Allocator, bytes: []const u8) !LocalName {
        if (bytes.len == 0) return .empty;
        try self.names.append(a, bytes);
        return @fromBackingInt(@intCast(self.names.items.len));
    }

    fn extract(self: *Extraction, a: Allocator, ws: *const workspace.Workspace, fi: FileId) !void {
        if (ws.files.items(.ast)[fi].cfg_disabled_nodes.contains(0)) return;
        const ast = &ws.files.items(.ast)[fi];
        try self.decls.ensureTotalCapacity(a, ast.summary.item_count);
        try self.names.ensureTotalCapacity(a, ast.summary.item_count);
        try collectItems(a, ws, self, fi, 0, .empty, .empty, false, null, ast.rootItems());
        try collectBlockItems(a, ws, self, fi);
    }

    fn merge(self: *const Extraction, gpa: Allocator, ws: *workspace.Workspace, out: *ResolveResult, dirty: *std.ArrayList(Import), fi: FileId, symbols: *MergeSymbols) !void {
        if (self.failure) |err| return err;
        try symbols.ids.resize(gpa, self.names.items.len + 1);
        const ids = symbols.ids.items;
        ids[0] = .empty;
        for (self.names.items, ids[1..]) |name, *id| id.* = try symbols.intern(gpa, ws, name);
        const base = out.scope_count;
        try out.items.ensureUnusedCapacity(gpa, self.decls.items.len);
        const first: ItemId = @intCast(out.items.len);
        for (self.imports.items) |imp| {
            const decl = self.decls.items[imp.item];
            if (decl.is_blanket or decl.block != parser.null_node) continue;
            try dirty.append(gpa, .{ .item = first + imp.item, .start = imp.start, .end = imp.end });
        }
        for (self.impls.items) |imp| try out.trait_impls.append(gpa, .{
            .scope = if (imp.scope == 0) out.file_scopes.items[fi] else base + (imp.scope - 1),
            .self_type = ids[@backingInt(imp.owner)],
            .trait_name = ids[@backingInt(imp.trait)],
            .is_ref_blanket = imp.blanket,
            .blanket_bound = if (imp.bound) |b| ids[@backingInt(b)] else null,
            .file_id = fi,
            .impl_node = imp.node,
        });
        try out.scope_tail.appendNTimes(gpa, NONE, self.scopes);
        // collectItems emits each trait immediately followed by its members.
        var current_trait: ItemId = NONE;
        for (self.decls.items) |d| {
            const scope = if (d.scope == 0) out.file_scopes.items[fi] else base + (d.scope - 1);
            const name_sym = ids[@backingInt(d.name)];
            const owner_type = ids[@backingInt(d.owner)];
            const trait_name = ids[@backingInt(d.trait)];
            const item_id: ItemId = @intCast(out.items.len);
            out.items.appendAssumeCapacity(.{
                .kind = d.kind,
                .name = name_sym,
                .scope = scope,
                .owner_type = owner_type,
                .trait_name = trait_name,
                .file_id = fi,
                .ast_node = d.node,
                .impl_node = d.impl_node,
                .flags = .{
                    .is_foreign = d.is_foreign,
                    .is_blanket = d.is_blanket,
                    .is_ref_blanket = d.is_ref_blanket,
                    .resolved = d.kind != .extern_crate and d.kind != .use_import,
                },
            });
            if (d.is_foreign and d.kind == .fn_def) {
                if (ws.files.items(.ast)[fi].link_names.get(d.node)) |tok| {
                    const lexed = &ws.files.items(.lexed)[fi];
                    if (tok >= lexed.tokens.len) return error.InvalidLiteral;
                    const raw = tokText(ws.files.items(.src)[fi], lexed, tok);
                    const bytes = try lexer.unescapeStringLit(gpa, raw, lexed.tokens.items(.tag)[tok]);
                    errdefer gpa.free(bytes);
                    if (bytes.len == 0 or std.mem.indexOfScalar(u8, bytes, 0) != null) return error.InvalidLiteral;
                    try out.link_names.putNoClobber(gpa, item_id, bytes);
                }
            }
            if (d.is_blanket) {
                try out.item_by_node.put(gpa, .{ .file = fi, .node = d.node }, item_id);
                if (d.is_ref_blanket or d.bounded_member) continue;
                // An ambiguous method stays ambiguous for all later insertions.
                for ([_]SymId{ trait_name, .empty }) |key| {
                    const entry = try out.blanket_members.getOrPut(gpa, .{ .owner_type = key, .method_name = name_sym });
                    entry.value_ptr.* = if (entry.found_existing) null else item_id;
                }
                continue;
            }
            if (d.derives) |df| try out.item_derives.put(gpa, item_id, df);
            if (d.block != parser.null_node) {
                try out.item_by_node.put(gpa, .{ .file = fi, .node = d.node }, item_id);
                try out.declaring_block.put(gpa, item_id, d.block);
                const block = BlockNode{ .file = fi, .node = d.block };
                if (d.parent_block != parser.null_node) try out.block_parents.put(gpa, block, d.parent_block);
                if (d.kind == .struct_def or d.kind == .enum_def)
                    try out.block_types.put(gpa, .{ .block = block, .name = name_sym }, item_id);
                continue;
            }
            switch (d.kind) {
                .module => {
                    const child = if (d.child != workspace.NONE) out.file_scopes.items[d.child] else blk: {
                        out.scope_count += 1;
                        break :blk out.scope_count - 1;
                    };
                    try out.module_items.put(gpa, child, item_id);
                    try out.scope_parent.put(gpa, child, scope);
                    try out.mod_scopes.put(gpa, item_id, child);
                    _ = try bindScope(gpa, out, scope, name_sym, item_id);
                },
                .extern_crate, .use_import => {},
                .fn_def, .method_def => {
                    if (d.in_trait) {
                        if (d.virtual) {
                            try out.virtual_method_trait.put(gpa, item_id, current_trait);
                            const slots = try out.virtual_methods.getOrPut(gpa, current_trait);
                            if (!slots.found_existing) slots.value_ptr.* = .empty;
                            try slots.value_ptr.append(gpa, item_id);
                        }
                        const order = try out.trait_method_order.getOrPut(gpa, trait_name);
                        if (!order.found_existing) order.value_ptr.* = .empty;
                        try order.value_ptr.append(gpa, name_sym);
                        try out.trait_methods.put(gpa, .{ .owner_type = trait_name, .method_name = name_sym }, item_id);
                    } else if (d.kind == .method_def) {
                        if (trait_name != .empty) try out.item_by_node.put(gpa, .{ .file = fi, .node = d.node }, item_id);
                        if (trait_name != .empty and std.mem.eql(u8, ws.interner.get(name_sym), "from") and std.mem.eql(u8, ws.interner.get(trait_name), "From")) {
                            const target = ws.files.items(.ast)[fi].implInfo(d.impl_node).self_ty;
                            try out.from_methods.append(gpa, .{ .item = item_id, .target = target });
                        }
                    } else {
                        _ = try bindScope(gpa, out, scope, name_sym, item_id);
                        _ = try bindScope(gpa, out, 0, name_sym, item_id);
                        _ = try out.fn_map.getOrPutValue(gpa, name_sym, item_id);
                    }
                },
                .struct_def, .union_def, .enum_def, .trait_def => {
                    if (d.kind == .trait_def) current_trait = item_id;
                    _ = try bindScope(gpa, out, scope, name_sym, item_id);
                    _ = try bindScope(gpa, out, 0, name_sym, item_id);
                    _ = try out.type_map.getOrPutValue(gpa, name_sym, item_id);
                },
                .type_alias => {
                    if (owner_type != .empty and !d.in_trait) {
                        try out.assoc_types.put(gpa, .{ .owner_type = owner_type, .method_name = name_sym }, item_id);
                    } else if (!d.in_trait) {
                        _ = try bindScope(gpa, out, scope, name_sym, item_id);
                        _ = try out.type_map.getOrPutValue(gpa, name_sym, item_id);
                    }
                },
                .const_def, .static_def => {
                    if (name_sym != .empty) {
                        if (owner_type != .empty) {
                            if (d.impl_node == parser.null_node)
                                try out.assoc_consts.put(gpa, .{ .owner_type = owner_type, .method_name = name_sym }, item_id);
                        } else {
                            _ = try bindScope(gpa, out, scope, name_sym, item_id);
                            _ = try out.const_map.getOrPutValue(gpa, name_sym, item_id);
                        }
                    }
                },
            }
        }
    }
};

const ExtractBatch = struct {
    ws: *const workspace.Workspace,
    order: []FileId,
    files: []Extraction,
    arenas: []Scratch,
    const Scratch = struct { arena: std.heap.ArenaAllocator align(128) };

    fn larger(ws: *const workspace.Workspace, l: FileId, r: FileId) bool {
        const asts = ws.files.items(.ast);
        return asts[l].nodes.len > asts[r].nodes.len;
    }

    fn work(self: *const ExtractBatch, i: usize, w: *pool_api.WorkerCtx) void {
        const fi = self.order[i];
        const file = &self.files[fi];
        file.extract(self.arenas[w.worker_id].arena.allocator(), self.ws, fi) catch |err| {
            file.failure = err;
        };
    }
};

fn collectWorkspace(gpa: Allocator, ws: *workspace.Workspace, out: *ResolveResult, dirty: *std.ArrayList(Import), mode: Mode) !void {
    var symbols: MergeSymbols = .{};
    defer symbols.ids.deinit(gpa);
    const n = ws.files.len;
    const summaries = try registry.traitSummaries(gpa, ws);
    defer gpa.free(summaries);
    if (mode == .serial or n < 8) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        for (0..n) |i| {
            var file: Extraction = .{ .cached = summaries[i] };
            try file.extract(arena.allocator(), ws, @intCast(i));
            try file.merge(gpa, ws, out, dirty, @intCast(i), &symbols);
            _ = arena.reset(.retain_capacity);
        }
        return;
    }
    const files = try gpa.alloc(Extraction, n);
    defer gpa.free(files);
    for (files, summaries) |*file, summary| file.* = .{ .cached = summary };
    const order = try gpa.alloc(FileId, n);
    defer gpa.free(order);
    for (order, 0..) |*fi, i| fi.* = @intCast(i);
    std.mem.sortUnstable(FileId, order, @as(*const workspace.Workspace, ws), ExtractBatch.larger);
    const arenas = blk: {
        const lease = try pool_api.acquireSharedPool();
        defer lease.release();
        const scratch = try gpa.alloc(ExtractBatch.Scratch, lease.pool.threadCount());
        for (scratch) |*s| s.arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        const batch = ExtractBatch{ .ws = ws, .order = order, .files = files, .arenas = scratch };
        lease.pool.parallelForLpt(n, &batch, ExtractBatch.work);
        break :blk scratch;
    };
    defer gpa.free(arenas);
    defer for (arenas) |*s| s.arena.deinit();
    var max_names: usize = 0;
    var declarations: usize = out.items.len;
    var imports: usize = 0;
    var scopes: usize = out.scope_count;
    var has_glob = false;
    var method_nodes: u32 = 0;
    var trait_methods: u32 = 0;
    for (files) |*file| {
        if (file.failure) |err| return err;
        max_names = @max(max_names, file.names.items.len);
        declarations += file.decls.items.len;
        imports += file.imports.items.len;
        scopes += file.scopes;
        has_glob = has_glob or file.has_glob;
        method_nodes += file.method_nodes;
        trait_methods += file.trait_methods;
    }
    try symbols.ids.ensureTotalCapacityPrecise(gpa, max_names + 1);
    try dirty.ensureTotalCapacityPrecise(gpa, imports);
    try out.scope_tail.ensureTotalCapacityPrecise(gpa, scopes);
    try out.module_items.ensureTotalCapacity(gpa, @intCast(scopes));
    try out.scope_parent.ensureTotalCapacity(gpa, @intCast(scopes));
    try out.mod_scopes.ensureTotalCapacity(gpa, @intCast(scopes));
    if (declarations > out.items.capacity) try out.items.setCapacity(gpa, declarations);
    // Reserve space for local and workspace bindings, plus re-exports
    // when glob imports can fan out. Further growth remains unrestricted.
    const bindings = declarations + (if (has_glob) declarations + declarations / 2 else 0);
    try out.scope_entries.setCapacity(gpa, bindings);
    try out.scope_map.ensureTotalCapacity(gpa, @intCast(bindings));
    // Builtin receivers and repeated trait implementations are indexed
    // after imports settle. Reserve from the parallel extraction counts.
    try out.method_map.ensureTotalCapacity(gpa, method_nodes / 2);
    try out.next_method.ensureTotalCapacity(gpa, method_nodes / 2);
    try out.item_by_node.ensureTotalCapacity(gpa, method_nodes);
    try out.trait_methods.ensureTotalCapacity(gpa, trait_methods);
    for (files, 0..) |*file, i| try file.merge(gpa, ws, out, dirty, @intCast(i), &symbols);
}

// The parser appends each block after its children. Visit blocks in reverse
// so a function's module scope is known before any nested item is registered.
// Only the block owns these names, never the module or workspace maps.
fn collectBlockItems(gpa: Allocator, ws: *const workspace.Workspace, out: *Extraction, fi: FileId) Allocator.Error!void {
    const ast = &ws.files.items(.ast)[fi];
    const tags = ast.nodes.items(.tag);
    if (std.mem.indexOfScalar(u8, std.mem.sliceAsBytes(tags), @backingInt(parser.NodeTag.stmt_item)) == null) return;
    const toks = ast.nodes.items(.main_tok);
    const lhs = ast.nodes.items(.lhs);
    const rhs = ast.nodes.items(.rhs);
    var bodies: std.AutoHashMapUnmanaged(NodeIndex, ScopeId) = .empty;
    defer bodies.deinit(gpa);
    try bodies.ensureTotalCapacity(gpa, @intCast(out.decls.items.len));
    var work: std.ArrayList(NodeIndex) = .empty;
    defer work.deinit(gpa);
    for (out.decls.items) |d| {
        if (d.kind == .fn_def or d.kind == .method_def) {
            const body = ast.fnInfo(d.node).body;
            if (body != parser.null_node) try bodies.put(gpa, body, d.scope);
        } else if (d.kind == .const_def or d.kind == .static_def) {
            const init_node = rhs[d.node];
            if (init_node == parser.null_node) continue;
            work.clearRetainingCapacity();
            try work.append(gpa, init_node);
            while (work.pop()) |n| {
                if (n == parser.null_node or n >= tags.len) continue;
                switch (tags[n]) {
                    .expr_block => try bodies.put(gpa, n, d.scope),
                    .expr_closure, .expr_struct_field, .expr_let_cond => try work.append(gpa, rhs[n]),
                    .expr_match_arm => {
                        if (ast.match_arm_guards.get(n)) |guard| try work.append(gpa, guard);
                        try work.append(gpa, rhs[n]);
                    },
                    .expr_call, .expr_method_call => {
                        try work.append(gpa, lhs[n]);
                        for (ast.callArgs(n)) |arg| try work.append(gpa, arg);
                    },
                    .expr_tuple, .expr_array, .expr_struct_lit, .expr_if, .expr_match => {
                        if (lhs[n] <= rhs[n] and rhs[n] <= ast.extra_data.items.len) {
                            for (ast.extra_data.items[lhs[n]..rhs[n]]) |ch| try work.append(gpa, ch);
                        }
                    },
                    .expr_for => {
                        const parts = ast.extra_data.items[lhs[n]..rhs[n]];
                        try work.appendSlice(gpa, parts[1..]); // Skip the pattern.
                    },
                    .expr_unary, .expr_paren, .expr_cast, .expr_field, .expr_unsafe_block, .expr_const_block, .expr_try_block, .expr_try, .expr_async_block, .expr_await, .expr_loop, .expr_return, .expr_break => try work.append(gpa, lhs[n]),
                    .expr_binary, .expr_array_repeat, .expr_index, .expr_range, .expr_assign, .expr_while => {
                        try work.append(gpa, lhs[n]);
                        try work.append(gpa, rhs[n]);
                    },
                    else => {},
                }
            }
        }
    }
    var active: ?struct { node: NodeIndex, scope: ScopeId } = null;
    var ancestors: std.ArrayList(NodeIndex) = .empty;
    defer ancestors.deinit(gpa);
    var cursor = tags.len;
    // Skip runs of non-block AST nodes without branching per node.
    const TagVec = @Vector(16, u8);
    while (cursor > 0) {
        if (cursor >= 16) {
            const chunk: TagVec = std.mem.sliceAsBytes(tags)[cursor - 16 ..][0..16].*;
            const matches: u16 = @bitCast(chunk == @as(TagVec, @splat(@backingInt(parser.NodeTag.expr_block))));
            if (matches == 0) {
                cursor -= 16;
                continue;
            }
            cursor -= if (@import("builtin").cpu.arch.endian() == .little) @clz(matches) else @ctz(matches);
        }
        cursor -= 1;
        if (tags[cursor] != .expr_block) continue;
        const block: NodeIndex = @intCast(cursor);
        if (bodies.get(block)) |scope| {
            active = .{ .node = block, .scope = scope };
            ancestors.clearRetainingCapacity();
        }
        const body = active orelse continue;
        if (toks[block] < toks[body.node]) {
            active = null;
            continue;
        }
        // Reverse postorder visits later siblings first. Crossing an opening
        // brace leaves that sibling and returns to its enclosing block.
        while (ancestors.getLastOrNull()) |last| {
            if (toks[last] < toks[block]) break;
            _ = ancestors.pop();
        }
        const before = out.decls.items.len;
        for (ast.extra_data.items[lhs[block]..rhs[block]]) |stmt| {
            if (tags[stmt] != .stmt_item) continue;
            const node = lhs[stmt];
            if (node == parser.null_node or ast.cfg_disabled_nodes.contains(node) or (!ws.include_tests and ast.cfg_test_nodes.contains(node))) continue;
            if (tags[node] == .item_foreign_mod) {
                const first = out.decls.items.len;
                try collectItems(gpa, ws, out, fi, body.scope, .empty, .empty, false, null, &.{node});
                for (out.decls.items[first..]) |*decl| {
                    decl.block = block;
                    decl.parent_block = ancestors.getLastOrNull() orelse parser.null_node;
                }
                continue;
            }
            const kind: ItemKind = switch (tags[node]) {
                .item_fn => .fn_def,
                .item_const => .const_def,
                .item_static => .static_def,
                .item_struct => .struct_def,
                .item_enum => .enum_def,
                else => continue,
            };
            var name_tok = if (kind == .fn_def) ast.fnInfo(node).name_tok else toks[node] + 1;
            const tok_tags = ws.files.items(.lexed)[fi].tokens.items(.tag);
            if (kind == .static_def and name_tok < tok_tags.len and tok_tags[name_tok] == .kw_mut) name_tok += 1;
            const name = tokText(ws.files.items(.src)[fi], &ws.files.items(.lexed)[fi], name_tok);
            try out.decls.append(gpa, .{
                .kind = kind,
                .derives = if (kind == .struct_def or kind == .enum_def) ast.derive_flags.get(node) else null,
                .name = try out.record(gpa, name),
                .scope = body.scope,
                .node = node,
                .block = block,
                .parent_block = ancestors.getLastOrNull() orelse parser.null_node,
            });
        }
        if (out.decls.items.len != before) try ancestors.append(gpa, block);
    }
}

fn collectItems(
    gpa: Allocator,
    ws: *const workspace.Workspace,
    out: *Extraction,
    file_id: FileId,
    scope: ScopeId,
    owner_type: LocalName,
    trait_name: LocalName,
    in_trait_def: bool,
    impl_node: ?NodeIndex,
    item_nodes: []const NodeIndex,
) Allocator.Error!void {
    const ast = &ws.files.items(.ast)[file_id];
    const disabled = ast.cfg_disabled_nodes.count() != 0;
    const skip_tests = !ws.include_tests and ast.cfg_test_nodes.count() != 0;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tags = ast.nodes.items(.tag);
    const toks = ast.nodes.items(.main_tok);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);
    const tok_tags = lexed.tokens.items(.tag);
    for (item_nodes) |node| {
        if ((disabled and ast.cfg_disabled_nodes.contains(node)) or (skip_tests and ast.cfg_test_nodes.contains(node))) continue;

        switch (tags[node]) {
            .item_impl => {
                const cached = if (out.cached) |idx| idx.implInfo(node) else null;
                const info = if (cached) |c| c.info else ast.implInfo(node);
                const owner = try out.record(gpa, if (cached) |c| c.owner else extractTypeHead(ws, file_id, info.self_ty));
                const trait = try out.record(gpa, if (cached) |c| c.trait else extractTypeHead(ws, file_id, info.trait_ty));
                const param = if (owner == .empty) null else selfParamToken(ws, file_id, node, info.self_ty, out.names.items[@backingInt(owner) - 1]);
                const blanket = param != null and tags[info.self_ty] == .ty_ref;
                // Reference impls dispatch on the leading bound of the
                // referent, inline or in a where predicate.
                var bound: ?LocalName = null;
                if (param) |p| {
                    const parameter = if (blanket) lhss[info.self_ty] else info.self_ty;
                    if (trait != .empty and tags[parameter] == .ty_path and
                        rhss[parameter] == lhss[parameter] + 1 and (blanket or tok_tags[rhss[parameter]] == .l_brace))
                    {
                        var t = p + 1;
                        const end = rhss[parameter];
                        if (blanket and tok_tags[t] != .colon and tok_tags[end] == .kw_where) {
                            var pred = end + 1;
                            while (pred + 1 < tok_tags.len and tok_tags[pred] != .l_brace) : (pred += 1) {
                                if ((tok_tags[pred - 1] == .kw_where or tok_tags[pred - 1] == .comma) and
                                    tok_tags[pred] == .ident and tok_tags[pred + 1] == .colon and
                                    std.mem.eql(u8, tokText(src, lexed, pred), tokText(src, lexed, p)))
                                {
                                    t = pred + 1;
                                    break;
                                }
                            }
                        }
                        var path: LocalName = .empty;
                        if (tok_tags[t] == .colon) {
                            t += 1;
                            while (t < tok_tags.len) {
                                if (tok_tags[t] == .question and t + 1 < tok_tags.len and tok_tags[t + 1] == .ident) {
                                    t += 2;
                                } else if (tok_tags[t] == .lifetime) {
                                    t += 1;
                                } else break;
                                if (t < tok_tags.len and tok_tags[t] == .plus) t += 1 else break;
                            }
                            if (t < tok_tags.len and tok_tags[t] == .ident) {
                                while (t + 2 < tok_tags.len and tok_tags[t + 1] == .colon_colon and tok_tags[t + 2] == .ident) t += 2;
                                path = try out.record(gpa, tokText(src, lexed, t));
                                t += 1;
                            }
                        }
                        while (!blanket and tok_tags[t] == .plus and tok_tags[t + 1] == .ident) {
                            const marker = tokText(src, lexed, t + 1);
                            if (!std.mem.eql(u8, marker, "Send") and !std.mem.eql(u8, marker, "Sync") and
                                !std.mem.eql(u8, marker, "Debug") and !std.mem.eql(u8, marker, "UnwindSafe") and
                                !std.mem.eql(u8, marker, "RefUnwindSafe")) break;
                            t += 2;
                        }
                        if (blanket or (tok_tags[t] == .gt and tok_tags[t + 1] != .bang)) bound = path;
                    }
                }
                if (trait != .empty) try out.impls.append(gpa, .{ .owner = owner, .trait = trait, .blanket = blanket, .bound = bound, .node = node, .scope = scope });
                if (owner != .empty and (!blanket or trait != .empty)) {
                    const start = out.decls.items.len;
                    try collectItems(gpa, ws, out, file_id, scope, owner, trait, false, node, info.members);
                    if (blanket or bound != null) {
                        for (out.decls.items[start..]) |*decl| {
                            decl.is_blanket = true;
                            decl.is_ref_blanket = blanket;
                            decl.bounded_member = (bound orelse .empty) != .empty;
                        }
                    }
                }
            },
            .item_fn => {
                const info = ast.fnInfo(node);
                const cached_name = if (out.cached) |idx| idx.methodName(node) else null;
                const bytes = cached_name orelse tokText(src, lexed, info.name_tok);
                if (in_trait_def) out.trait_methods += 1 else if (trait_name != .empty) out.method_nodes += 1;
                try out.decls.append(gpa, .{
                    .node = node,
                    .scope = scope,
                    .kind = if (owner_type != .empty) .method_def else .fn_def,
                    .owner = owner_type,
                    .trait = trait_name,
                    .in_trait = in_trait_def,
                    .virtual = in_trait_def and info.params.len != 0 and lhss[info.params[0]] == parser.null_node and virtualSignature(ws, file_id, info.name_tok),
                    .impl_node = impl_node orelse parser.null_node,
                    .name = try out.record(gpa, bytes),
                });
            },
            .item_struct, .item_union, .item_enum, .item_trait, .item_mod => {
                const kw = toks[node];
                const name = try out.record(gpa, tokText(src, lexed, if (kw + 1 < tok_tags.len) kw + 1 else kw));
                const kind: ItemKind = switch (tags[node]) {
                    .item_struct => .struct_def,
                    .item_union => .union_def,
                    .item_enum => .enum_def,
                    .item_trait => .trait_def,
                    .item_mod => .module,
                    else => unreachable,
                };
                const child = if (kind == .module and rhss[node] == parser.null_node) ws.lookupModFile(file_id, node) else null;
                try out.decls.append(gpa, .{
                    .kind = kind,
                    .node = node,
                    .scope = scope,
                    .name = name,
                    .child = child orelse workspace.NONE,
                    .derives = if (kind == .module or kind == .trait_def) null else ast.derive_flags.get(node),
                });
                if (kind == .module and child == null) {
                    out.scopes += 1;
                    if (rhss[node] != parser.null_node) try collectItems(gpa, ws, out, file_id, out.scopes, .empty, .empty, false, null, ast.extra_data.items[lhss[node]..rhss[node]]);
                } else if (kind == .trait_def) try collectItems(gpa, ws, out, file_id, scope, name, name, true, null, ast.extra_data.items[lhss[node]..rhss[node]]);
            },
            .item_type_alias, .item_const, .item_static => {
                var tok = lhss[node];
                if (tags[node] != .item_type_alias) {
                    tok = toks[node] + 1;
                    if (tok < tok_tags.len and tok_tags[tok] == .kw_mut) tok += 1;
                }
                try out.decls.append(gpa, .{
                    .node = node,
                    .scope = scope,
                    .kind = if (tags[node] == .item_type_alias) .type_alias else if (tags[node] == .item_const) .const_def else .static_def,
                    .owner = owner_type,
                    .trait = trait_name,
                    .in_trait = in_trait_def,
                    .impl_node = impl_node orelse parser.null_node,
                    .name = try out.record(gpa, tokText(src, lexed, tok)),
                });
            },
            .item_extern_crate, .item_use => {
                if (!out.has_glob and tags[node] == .item_use and lhss[node] < rhss[node] and rhss[node] <= tok_tags.len)
                    out.has_glob = std.mem.indexOfScalar(lexer.TokenTag, tok_tags[lhss[node]..rhss[node]], .star) != null;
                try out.imports.append(gpa, .{
                    .item = @intCast(out.decls.items.len),
                    .start = lhss[node],
                    .end = rhss[node],
                });
                try out.decls.append(gpa, .{
                    .node = node,
                    .scope = scope,
                    .kind = if (tags[node] == .item_use) .use_import else .extern_crate,
                    .name = if (tags[node] == .item_use) .empty else try out.record(gpa, tokText(src, lexed, lhss[node])),
                });
            },
            .item_foreign_mod => {
                const first = out.decls.items.len;
                try collectItems(gpa, ws, out, file_id, scope, .empty, .empty, false, null, ast.extra_data.items[lhss[node]..rhss[node]]);
                for (out.decls.items[first..]) |*decl| decl.is_foreign = true;
            },
            else => {},
        }
    }
}

fn selfParamToken(
    ws: *const workspace.Workspace,
    file_id: FileId,
    impl_node: NodeIndex,
    self_ty_node: NodeIndex,
    self_name: []const u8,
) ?u32 {
    if (self_ty_node == parser.null_node) return null;
    const ast = &ws.files.items(.ast)[file_id];
    if (ast.nodes.items(.tag)[self_ty_node] != .ty_ref and ast.nodes.items(.tag)[self_ty_node] != .ty_path) return null;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tok_tags = lexed.tokens.items(.tag);
    const impl_tok = ast.nodes.items(.main_tok)[impl_node];
    if (impl_tok + 1 >= tok_tags.len or tok_tags[impl_tok + 1] != .lt) return null;

    var t = impl_tok + 2;
    var depth: u32 = 1;
    while (t < tok_tags.len and depth > 0) : (t += 1) {
        switch (tok_tags[t]) {
            .lt => depth += 1,
            .gt => depth -= 1,
            .shr => depth = if (depth >= 2) depth - 2 else 0,
            else => {
                if (depth == 1 and tok_tags[t] == .ident and std.mem.eql(u8, tokText(src, lexed, t), self_name)) {
                    // Check if preceded by `<` or `,` (generic type parameter name, not a bound after `:`).
                    if (t > 0 and (tok_tags[t - 1] == .lt or tok_tags[t - 1] == .comma)) return t;
                }
            },
        }
    }
    return null;
}

const UseResolveStatus = struct {
    all_resolved: bool = true,
    added_any: bool = false,
    has_glob: bool = false,
};

fn addEnumGlob(gpa: Allocator, out: *ResolveResult, scope: ScopeId, enum_item: ItemId) Allocator.Error!bool {
    const gop = try out.scope_enum_globs.getOrPut(gpa, scope);
    if (!gop.found_existing) gop.value_ptr.* = .empty;
    for (gop.value_ptr.items) |existing| {
        if (existing == enum_item) return false;
    }
    try gop.value_ptr.append(gpa, enum_item);
    return true;
}

pub const UseTarget = union(enum) { item: ItemId, builtin: ResolveResult.BuiltinAlias };
pub const UseAliases = std.ArrayListUnmanaged(struct { name: SymId, target: UseTarget });

// File tokens are immutable throughout the fixpoint. Cache only names
// actually visited so unresolved paths keep their original interning order.
const ImportNames = struct {
    tokens: []SymId,
    current: Import = undefined,
    glob_heads: std.HashMapUnmanaged(u64, GlobCursor, ScopeHash, std.hash_map.default_max_load_percentage) = .empty,

    const GlobCursor = struct {
        head: u32 = NONE,
        builtins: usize = 0,
        enums: usize = 0,
    };
};

const UseDestination = union(enum) {
    module: struct { out: *ResolveResult, item: ItemId, names: *ImportNames },
    block: struct { aliases: *UseAliases, enum_globs: *std.ArrayListUnmanaged(ItemId) },

    fn bindBuiltin(dest: UseDestination, gpa: Allocator, scope: ScopeId, name: SymId, alias: ResolveResult.BuiltinAlias, kind: enum { explicit, glob }) Allocator.Error!bool {
        switch (dest) {
            .module => |m| {
                const binding = try m.out.builtin_aliases.getOrPut(gpa, packScopeKey(scope, name));
                if (binding.found_existing and kind == .glob) return false;
                binding.value_ptr.* = alias;
                if (binding.found_existing) return false;
                const names = try m.out.builtin_names.getOrPut(gpa, scope);
                if (!names.found_existing) names.value_ptr.* = .empty;
                try names.value_ptr.append(gpa, name);
                return true;
            },
            .block => |block| {
                try block.aliases.append(gpa, .{ .name = name, .target = .{ .builtin = alias } });
                return false;
            },
        }
    }

    fn intern(dest: UseDestination, gpa: Allocator, ws: *workspace.Workspace, file: FileId, tok: u32) Allocator.Error!SymId {
        const src = ws.files.items(.src)[file];
        const lexed = &ws.files.items(.lexed)[file];
        const names = switch (dest) {
            .module => |m| m.names,
            .block => return ws.interner.intern(gpa, tokText(src, lexed, tok)),
        };
        const imp = names.current;
        const entry = &names.tokens[imp.offset + (tok - imp.start)];
        if (entry.* == .empty) entry.* = try ws.interner.intern(gpa, tokText(src, lexed, tok));
        return entry.*;
    }
};

pub fn collectBlockUse(
    gpa: Allocator,
    ws: *workspace.Workspace,
    out: *const ResolveResult,
    file_id: FileId,
    scope: ScopeId,
    start: u32,
    end: u32,
    aliases: *UseAliases,
    enum_globs: *std.ArrayListUnmanaged(ItemId),
) Allocator.Error!void {
    _ = try resolveUseTree(gpa, ws, out, file_id, scope, null, null, null, true, start, end, .{
        .block = .{ .aliases = aliases, .enum_globs = enum_globs },
    });
}

// Keep canonical symbols across files and the local spelling for renamed::{self, ...}.
const BuiltinPrefix = struct { parent: ?SymId = null, current: SymId, binding: ?SymId = null };

pub const neon_lanes = [_][]const u8{ "u8", "s8", "u16", "s16", "u32", "s32", "u64", "s64" };

pub const NeonType = enum {
    uint8x8_t,
    uint8x16_t,
    int8x8_t,
    int8x16_t,
    uint16x4_t,
    uint16x8_t,
    int16x4_t,
    int16x8_t,
    uint32x2_t,
    uint32x4_t,
    int32x2_t,
    int32x4_t,
    uint64x1_t,
    uint64x2_t,
    int64x1_t,
    int64x2_t,
};

pub const NeonIntrinsic = enum {
    vcreate_u64,
    vget_low_u8,
    vsetq_lane_u64,
    vaddq_u16,
    vcgtzq_s8,
    vrev64q_u8,
    vshr_n_u32,
    vshll_n_u16,
    vmla_n_s32,
    vmlaq_n_s32,
    vmlaq_n_s16,
    vqdmulh_n_s32,
    vqdmulhq_n_s32,
    vqdmulhq_n_s16,
    vld1q_u8,
    vst1q_u8,
    vceqq_u8,
    vandq_u8,
    vorrq_u8,
    veorq_u8,
    vpmaxq_u8,
    vmaxvq_u8,
    vshrn_n_u16,
    vshrq_n_u8,
    vextq_u8,
    vqtbl1q_u8,
    vget_lane_u64,
    vgetq_lane_u64,
};

fn resolveUseTree(
    gpa: Allocator,
    ws: *workspace.Workspace,
    out: *const ResolveResult,
    file_id: FileId,
    dest_scope: ScopeId,
    base_scope: ?ScopeId,
    base_binding: ?SymId,
    base_builtin: ?BuiltinPrefix,
    is_root: bool,
    start_tok: u32,
    end_tok: u32,
    dest: UseDestination,
) Allocator.Error!UseResolveStatus {
    const lexed = &ws.files.items(.lexed)[file_id];
    const tok_tags = lexed.tokens.items(.tag);
    var status: UseResolveStatus = .{};

    var t = start_tok;
    while (t < end_tok and t < tok_tags.len and (tok_tags[t] == .comma or tok_tags[t] == .semi)) t += 1;
    if (t >= end_tok or t >= tok_tags.len) return status;

    var builtin_prefix = base_builtin;
    var cur_scope: ?ScopeId = base_scope;
    var module_binding = base_binding;
    var cur_enum_item: ?ItemId = null;
    if (t < end_tok and tok_tags[t] == .colon_colon) t += 1;

    const first = t;
    while (t + 1 < end_tok and t + 1 < tok_tags.len and
        tok_tags[t].isAnyKeywordOrIdent() and tok_tags[t + 1] == .colon_colon) : (t += 2)
    {
        if (builtin_prefix) |prefix| {
            builtin_prefix = .{ .parent = prefix.current, .current = try dest.intern(gpa, ws, file_id, t) };
        } else if (tok_tags[t] == .kw_super) {
            cur_scope = out.scope_parent.get(cur_scope orelse dest_scope) orelse {
                status.all_resolved = false;
                return status;
            };
            cur_enum_item = null;
        } else if (is_root and t == first and tok_tags[t] == .kw_crate) {
            const cid = ws.files.items(.crate_id)[file_id];
            const root_fi = ws.crates.items(.root_file)[cid];
            if (root_fi >= out.file_scopes.items.len) {
                status.all_resolved = false;
                return status;
            }
            cur_scope = out.file_scopes.items[root_fi];
            cur_enum_item = null;
        } else if (is_root and t == first and tok_tags[t] == .kw_self) {
            cur_scope = dest_scope;
            cur_enum_item = null;
        } else {
            const sym = try dest.intern(gpa, ws, file_id, t);
            module_binding = sym;
            const lookup_scope = cur_scope orelse dest_scope;
            const resolved_item = out.lookupInScope(lookup_scope, sym);
            if (resolved_item == null) {
                if (out.lookupBuiltinAlias(lookup_scope, sym)) |alias| {
                    builtin_prefix = .{ .parent = alias.namespace, .current = alias.name, .binding = sym };
                    continue;
                }
            }
            if (is_root and t == first) {
                if (resolved_item) |local_item| {
                    if (out.mod_scopes.get(local_item)) |ms| {
                        cur_scope = ms;
                        continue;
                    }
                    if (out.items.items(.kind)[local_item] == .enum_def) {
                        cur_enum_item = local_item;
                        continue;
                    }
                }
                if (out.externalScope(ws, file_id, sym)) |cs| {
                    cur_scope = cs;
                    continue;
                }
                // Only enter the sysroot-free tree after real modules and crates.
                const root = ws.interner.get(sym);
                if (std.mem.eql(u8, root, "std") or std.mem.eql(u8, root, "core") or std.mem.eql(u8, root, "alloc")) {
                    builtin_prefix = .{ .current = sym };
                    continue;
                }
                status.all_resolved = false;
                return status;
            }
            const target_item = resolved_item orelse {
                status.all_resolved = false;
                return status;
            };
            if (out.mod_scopes.get(target_item)) |ms| {
                cur_scope = ms;
                cur_enum_item = null;
            } else if (out.items.items(.kind)[target_item] == .enum_def) {
                cur_enum_item = target_item;
            } else {
                status.all_resolved = false;
                return status;
            }
        }
    }

    if (t >= end_tok or t >= tok_tags.len) {
        status.all_resolved = false;
        return status;
    }

    if (tok_tags[t] == .star) {
        status.has_glob = true;
        if (builtin_prefix) |prefix| {
            if (prefix.parent == null or !std.mem.eql(u8, ws.interner.get(prefix.parent.?), "arch") or
                !std.mem.eql(u8, ws.interner.get(prefix.current), "aarch64"))
                return .{ .has_glob = true, .all_resolved = false };
            // This builtin namespace is fixed. A glob never overwrites
            // existing names, so expanding it once per destination suffices.
            if (dest == .module) {
                const seen = try dest.module.names.glob_heads.getOrPutValue(gpa, (@as(u64, NONE) << 32) | dest_scope, .{});
                if (seen.value_ptr.builtins != 0) return status;
                seen.value_ptr.builtins = 1;
            }
            inline for (.{ NeonType, NeonIntrinsic }) |T| {
                for (std.enums.values(T)) |member| {
                    const name = try ws.interner.intern(gpa, @tagName(member));
                    if (try dest.bindBuiltin(gpa, dest_scope, name, .{ .namespace = prefix.current, .name = name }, .glob))
                        status.added_any = true;
                }
            }
            var buf: [32]u8 = undefined;
            for (neon_lanes) |dst| {
                for ([_][]const u8{ "vdup_n_", "vdupq_n_", "vcombine_" }) |stem| {
                    const name = try ws.interner.intern(gpa, std.fmt.bufPrint(&buf, "{s}{s}", .{ stem, dst }) catch unreachable);
                    if (try dest.bindBuiltin(gpa, dest_scope, name, .{ .namespace = prefix.current, .name = name }, .glob))
                        status.added_any = true;
                }
                for ([_][]const u8{ "vreinterpret_", "vreinterpretq_" }) |stem| {
                    for (neon_lanes) |src| {
                        const name = try ws.interner.intern(gpa, std.fmt.bufPrint(&buf, "{s}{s}_{s}", .{ stem, dst, src }) catch unreachable);
                        if (try dest.bindBuiltin(gpa, dest_scope, name, .{ .namespace = prefix.current, .name = name }, .glob))
                            status.added_any = true;
                    }
                }
            }
            return status;
        }
        if (cur_enum_item) |eitem| {
            switch (dest) {
                .module => |m| status.added_any = try addEnumGlob(gpa, m.out, dest_scope, eitem),
                .block => |block| try block.enum_globs.append(gpa, eitem),
            }
            return status;
        }
        const source = cur_scope orelse {
            if (dest == .module) status.all_resolved = false;
            return status;
        };
        // Bindings are append-only and globs never overwrite a name.
        // Replay only additions since this edge's last visit. Block uses
        // are resolved once and always see the entire source.
        var local: ImportNames.GlobCursor = .{};
        const cursor = switch (dest) {
            .module => |m| (try m.names.glob_heads.getOrPutValue(gpa, (@as(u64, source) << 32) | dest_scope, .{})).value_ptr,
            .block => &local,
        };
        if (out.builtin_names.get(source)) |names| {
            for (names.items[cursor.builtins..]) |name| {
                const alias = out.lookupBuiltinAlias(source, name).?;
                if (try dest.bindBuiltin(gpa, dest_scope, name, alias, .glob)) status.added_any = true;
            }
            cursor.builtins = names.items.len;
        }
        const module = switch (dest) {
            .module => |m| m,
            .block => |block| {
                try block.enum_globs.appendSlice(gpa, out.enumGlobsInScope(source));
                return status;
            },
        };
        const stop = cursor.head;
        var idx = out.scope_tail.items[source];
        cursor.head = idx;
        // Follow the sparse chain once. bindScope may relocate all columns.
        var pending: frontier.Batch8Prefetch(u32) = .{};
        var drain: usize = if (idx == stop) 0 else 8;
        while (drain != 0) {
            const incoming: ?u32 = if (idx != stop) blk: {
                frontier.prefetchRead(&out.scope_entries.items(.name)[idx]);
                frontier.prefetchRead(&out.scope_entries.items(.item)[idx]);
                const current = idx;
                idx = out.scope_entries.items(.previous)[idx];
                break :blk current;
            } else blk: {
                drain -= 1;
                break :blk null;
            };
            const ready = pending.push(incoming) orelse continue;
            const name = out.scope_entries.items(.name)[ready];
            const item = out.scope_entries.items(.item)[ready];
            if (try bindScope(gpa, module.out, dest_scope, name, item)) status.added_any = true;
        }
        // Also propagate enum globs from `source` into `dest_scope` (e.g. `use super::*;` in nested tests).
        const src_eglobs_len = out.enumGlobsInScope(source).len;
        for (cursor.enums..src_eglobs_len) |ei| {
            const eitem = out.enumGlobsInScope(source)[ei];
            if (try addEnumGlob(gpa, module.out, dest_scope, eitem)) status.added_any = true;
        }
        cursor.enums = src_eglobs_len;
        return status;
    }

    if (tok_tags[t] == .l_brace) {
        var k = t + 1;
        var elem_start = k;
        var depth: u32 = 1;
        while (k < end_tok and k < tok_tags.len and depth > 0) : (k += 1) {
            switch (tok_tags[k]) {
                .l_brace => depth += 1,
                .r_brace => {
                    depth -= 1;
                    if (depth == 0) {
                        if (k > elem_start) {
                            const sub = try resolveUseTree(gpa, ws, out, file_id, dest_scope, cur_scope, module_binding, builtin_prefix, is_root and cur_scope == null and builtin_prefix == null, elem_start, k, dest);
                            if (!sub.all_resolved) status.all_resolved = false;
                            if (sub.added_any) status.added_any = true;
                            if (sub.has_glob) status.has_glob = true;
                        }
                        break;
                    }
                },
                .comma => {
                    if (depth == 1) {
                        if (k > elem_start) {
                            const sub = try resolveUseTree(gpa, ws, out, file_id, dest_scope, cur_scope, module_binding, builtin_prefix, is_root and cur_scope == null and builtin_prefix == null, elem_start, k, dest);
                            if (!sub.all_resolved) status.all_resolved = false;
                            if (sub.added_any) status.added_any = true;
                            if (sub.has_glob) status.has_glob = true;
                        }
                        elem_start = k + 1;
                    }
                },
                else => {},
            }
        }
        return status;
    }

    // Single leaf: `Foo [as Bar]` or `self [as Bar]`
    var orig_ident: ?u32 = null;
    var alias_ident: ?u32 = null;
    var saw_as = false;
    var k = t;
    while (k < end_tok and k < tok_tags.len) : (k += 1) {
        const tag = tok_tags[k];
        if (tag == .kw_as) {
            saw_as = true;
        } else if (tag.isIdentLike() or tag == .kw_self) {
            if (saw_as) alias_ident = k else orig_ident = k;
        } else if (tag == .semi or tag == .comma or tag == .r_brace) {
            break;
        }
    }
    if (orig_ident) |oid| {
        // In m::{self, T}, self denotes m, not a child named "self".
        const import_self = tok_tags[oid] == .kw_self;
        if (builtin_prefix) |prefix| {
            const namespace = if (import_self) prefix.parent orelse return .{ .all_resolved = false } else prefix.current;
            const alias = ResolveResult.BuiltinAlias{
                .name = if (import_self) prefix.current else try dest.intern(gpa, ws, file_id, oid),
                .namespace = namespace,
            };
            const default_name = if (import_self) prefix.binding orelse alias.name else alias.name;
            const binding = if (alias_ident) |aid| try dest.intern(gpa, ws, file_id, aid) else default_name;
            status.added_any = try dest.bindBuiltin(gpa, dest_scope, binding, alias, .explicit);
            if (dest == .module and base_builtin == null) dest.module.out.items.items(.name)[dest.module.item] = binding;
            return status;
        }
        const orig_sym = try dest.intern(gpa, ws, file_id, oid);
        const source = cur_scope orelse dest_scope;
        const local = if (import_self) null else out.lookupInScope(source, orig_sym);
        if (!import_self and local == null) {
            if (out.lookupBuiltinAlias(source, orig_sym)) |alias| {
                const binding = if (alias_ident) |aid| try dest.intern(gpa, ws, file_id, aid) else orig_sym;
                status.added_any = try dest.bindBuiltin(gpa, dest_scope, binding, alias, .explicit);
                if (dest == .module) dest.module.out.items.items(.name)[dest.module.item] = binding;
                return status;
            }
        }
        const leaf_item: ?ItemId = blk: {
            if (import_self) break :blk out.module_items.get(cur_scope orelse dest_scope);
            if (local) |item| break :blk item;
            if (cur_scope != null) break :blk null;
            const root = out.externalScope(ws, file_id, orig_sym) orelse break :blk null;
            break :blk out.module_items.get(root);
        };
        const target = leaf_item orelse {
            status.all_resolved = false;
            return status;
        };
        const bind_sym = if (alias_ident) |aid|
            try dest.intern(gpa, ws, file_id, aid)
        else if (import_self)
            module_binding orelse out.items.items(.name)[target]
        else
            orig_sym;
        switch (dest) {
            .module => |module| {
                status.added_any = try bindScope(gpa, module.out, dest_scope, bind_sym, target);
                module.out.items.items(.name)[module.item] = bind_sym;
            },
            .block => |block| try block.aliases.append(gpa, .{ .name = bind_sym, .target = .{ .item = target } }),
        }
    }
    return status;
}

fn resolveUseNode(
    gpa: Allocator,
    ws: *workspace.Workspace,
    out: *ResolveResult,
    file_id: FileId,
    scope: ScopeId,
    imp: Import,
    names: *ImportNames,
) Allocator.Error!UseResolveStatus {
    names.current = imp;
    return resolveUseTree(gpa, ws, out, file_id, scope, null, null, null, true, imp.start, imp.end, .{ .module = .{ .out = out, .item = imp.item, .names = names } });
}

pub const io_error_owner = "std::io::Error";

const ImplOwner = union(enum) { item: ItemId, builtin: SymId };

fn implPath(ws: *const workspace.Workspace, file: FileId, ty: NodeIndex) struct { first: u32, head: u32 } {
    const ast = &ws.files.items(.ast)[file];
    const tags = ws.files.items(.lexed)[file].tokens.items(.tag);
    const start = ast.nodes.items(.lhs)[ty];
    const end = ast.nodes.items(.rhs)[ty];
    const first = start + @as(u32, @intFromBool(tags[start] == .colon_colon));
    var head = first;
    while (head + 2 < end and tags[head + 1] == .colon_colon and tags[head + 2] != .lt) head += 2;
    return .{ .first = first, .head = head };
}

// Resolve after imports settle. A qualified head must never bind to a
// same-named declaration in the impl's enclosing module.
fn implOwner(gpa: Allocator, ws: *workspace.Workspace, res: *const ResolveResult, file: FileId, scope: ScopeId, node: NodeIndex, name: SymId) !ImplOwner {
    const ast = &ws.files.items(.ast)[file];
    const lexed = &ws.files.items(.lexed)[file];
    const src = ws.files.items(.src)[file];
    var ty = ast.implInfo(node).self_ty;
    while (ty != parser.null_node) {
        switch (ast.nodes.items(.tag)[ty]) {
            .ty_ref, .ty_paren => ty = ast.nodes.items(.lhs)[ty],
            .ty_ptr => return .{ .builtin = name },
            else => break,
        }
    }
    if (ty != parser.null_node and ast.nodes.items(.tag)[ty] == .ty_path) {
        const path = implPath(ws, file, ty);
        const first = path.first;
        const head = path.head;
        if (head == first) {
            if (res.lookupBuiltinAlias(scope, name)) |alias| {
                if (std.mem.eql(u8, ws.interner.get(alias.namespace), "io") and std.mem.eql(u8, ws.interner.get(alias.name), "Error"))
                    return .{ .builtin = try ws.interner.intern(gpa, io_error_owner) };
                return .{ .builtin = alias.name };
            }
        } else if (std.mem.eql(u8, ws.interner.get(name), "Error") and std.mem.eql(u8, tokText(src, lexed, head - 2), "io") and
            (head == first + 2 or (head == first + 4 and std.mem.eql(u8, tokText(src, lexed, first), "std"))))
            return .{ .builtin = try ws.interner.intern(gpa, io_error_owner) };
        if (res.pathType(ws, file, scope, first, head, name, null)) |item| return .{ .item = item };
    }
    return .{ .builtin = name };
}

pub fn extractTypeHead(ws: *const workspace.Workspace, file_id: FileId, ty_node: NodeIndex) []const u8 {
    if (ty_node == parser.null_node) return "";
    const ast = &ws.files.items(.ast)[file_id];
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tags = ast.nodes.items(.tag);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);
    const tok_tags = lexed.tokens.items(.tag);

    switch (tags[ty_node]) {
        .ty_path => {
            // Find the last path segment identifier before any `<...>` generic args.
            const s = lhss[ty_node];
            const e = rhss[ty_node];
            var last_id: ?u32 = null;
            var angle: u32 = 0;
            var t = s;
            while (t < e and t < tok_tags.len) : (t += 1) {
                switch (tok_tags[t]) {
                    .lt => angle += 1,
                    .gt => {
                        if (angle > 0) angle -= 1;
                    },
                    .shr => {
                        angle = if (angle >= 2) angle - 2 else 0;
                    },
                    else => {
                        if (angle == 0 and (tok_tags[t].isIdentLike() or tok_tags[t] == .kw_Self)) {
                            last_id = t;
                        }
                    },
                }
            }
            if (last_id) |id_tok| {
                return tokText(src, lexed, id_tok);
            }
            return "";
        },
        .ty_slice => {
            const elem = lhss[ty_node];
            if (elem != parser.null_node and tags[elem] == .ty_path and rhss[elem] == lhss[elem] + 1 and
                std.mem.eql(u8, tokText(src, lexed, lhss[elem]), "u8"))
                return "[u8]";
            return "slice";
        },
        .ty_ptr => {
            const qualifier = ast.nodes.items(.main_tok)[ty_node] + 1;
            return if (qualifier < tok_tags.len and tok_tags[qualifier] == .kw_mut) "*mut" else "*const";
        },
        .ty_ref, .ty_paren => return extractTypeHead(ws, file_id, lhss[ty_node]),
        else => return "",
    }
}

fn addItem(gpa: Allocator, out: *ResolveResult, row: ItemRow) Allocator.Error!ItemId {
    const id: ItemId = @intCast(out.items.len);
    try out.items.append(gpa, row);
    return id;
}

fn bindScope(gpa: Allocator, out: *ResolveResult, scope: ScopeId, name: SymId, item: ItemId) Allocator.Error!bool {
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
fn kahnTopoSort(gpa: Allocator, out: *ResolveResult) Allocator.Error!void {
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

pub inline fn tokText(src: []const u8, lexed: *const lexer.LexResult, tok_idx: u32) []const u8 {
    if (tok_idx >= lexed.tokens.len) return "";
    return lexed.slice(src, tok_idx);
}

fn virtualSignature(ws: *const workspace.Workspace, file: FileId, name: u32) bool {
    const lexed = &ws.files.items(.lexed)[file];
    const tags = lexed.tokens.items(.tag);
    const src = ws.files.items(.src)[file];
    var t = name + 1;
    if (t < tags.len and tags[t] == .lt) {
        t += 1;
        while (t < tags.len and tags[t] != .gt) : (t += 1) {
            switch (tags[t]) {
                .lifetime, .colon, .plus, .comma => {},
                else => return false,
            }
        }
    }
    var depth: usize = 0;
    var predicates = false;
    var self_bound = false;
    while (t < tags.len) : (t += 1) {
        const tag = tags[t];
        if (depth == 0) switch (tag) {
            .l_brace, .semi, .eof => break,
            .kw_where => predicates = true,
            .comma => self_bound = false,
            .kw_Self => {
                if (predicates and t + 1 < tags.len and tags[t + 1] == .colon) self_bound = true;
            },
            .ident => {
                if (self_bound and tags[t - 1] != .question and std.mem.eql(u8, tokText(src, lexed, t), "Sized")) return false;
            },
            else => {},
        };
        switch (tag) {
            .lt, .l_paren, .l_bracket, .l_brace => depth += 1,
            .gt, .r_paren, .r_bracket, .r_brace => depth -|= 1,
            .shr => depth -|= 2,
            else => {},
        }
    }
    return true;
}

fn inheritMethods(gpa: Allocator, ws: *const workspace.Workspace, out: *ResolveResult, trait: ItemId) Allocator.Error!void {
    // Publish the direct edges before descending to break cycles.
    const entry = try out.trait_supertraits.getOrPut(gpa, trait);
    if (entry.found_existing) return;
    entry.value_ptr.* = .empty;
    const row = out.items.get(trait);
    const file = row.file_id;
    const lexed = &ws.files.items(.lexed)[file];
    const tags = lexed.tokens.items(.tag);
    var t = ws.files.items(.ast)[file].nodes.items(.main_tok)[row.ast_node] + 2;
    var depth: usize = 0;
    var bounds = false;
    while (t < tags.len) : (t += 1) {
        switch (tags[t]) {
            .lt, .l_paren, .l_bracket, .l_brace => {
                if (depth == 0 and tags[t] == .l_brace) break;
                depth += 1;
            },
            .gt, .r_paren, .r_bracket, .r_brace => depth -|= 1,
            .shr => depth -|= 2,
            .kw_where, .semi, .eof => if (depth == 0) break,
            .colon, .plus => {
                if (depth != 0 or (!bounds and tags[t] != .colon)) continue;
                bounds = true;
                var first = t + 1;
                if (first < tags.len and tags[first] == .colon_colon) first += 1;
                if (first >= tags.len or tags[first] == .lifetime) continue;
                var head = first;
                while (head + 2 < tags.len and tags[head + 1] == .colon_colon) head += 2;
                const sym = ws.interner.lookup(tokText(ws.files.items(.src)[file], lexed, head)) orelse continue;
                const parent = out.pathItem(ws, file, row.scope, first, head, sym, null) orelse continue;
                if (out.items.items(.kind)[parent] == .trait_def) try entry.value_ptr.append(gpa, parent);
            },
            else => {},
        }
    }
    // Own slots precede inherited slots in source order. A diamond shares
    // its common ancestor's declaration even when method names collide.
    const parents = entry.value_ptr.items;
    for (parents) |parent| {
        try inheritMethods(gpa, ws, out, parent);
        if (parent == trait) continue;
        const inherited = out.virtual_methods.get(parent) orelse continue;
        const slots = try out.virtual_methods.getOrPut(gpa, trait);
        if (!slots.found_existing) slots.value_ptr.* = .empty;
        for (inherited.items) |method| {
            if (std.mem.indexOfScalar(ItemId, slots.value_ptr.items, method) == null)
                try slots.value_ptr.append(gpa, method);
        }
    }
}

fn blanketHead(ws: *const workspace.Workspace, row: TraitImplRow) ?ti.Head {
    const tree = &ws.files.items(.ast)[row.file_id];
    const ty = tree.implInfo(row.impl_node).self_ty;
    if (ty == parser.null_node) return null;
    const first = tree.nodes.items(.main_tok)[row.impl_node] + 1;
    const tags = ws.files.items(.lexed)[row.file_id].tokens.items(.tag);
    if (first >= tags.len or tags[first] != .lt) return null;
    return switch (tree.nodes.items(.tag)[ty]) {
        .ty_ref => if (tree.nodes.items(.rhs)[ty] == 0) .ref else .mut_ref,
        .ty_slice => .slice,
        .ty_array => .array,
        .ty_tuple => .tuple,
        .ty_fn_ptr => .fn_ptr,
        .ty_ptr => .ptr,
        .ty_path => blk: {
            const name = ws.interner.get(row.self_type);
            if (row.blanket_bound != null or selfParamToken(ws, row.file_id, row.impl_node, ty, name) != null) break :blk .any;
            if (std.mem.eql(u8, name, "Vec")) break :blk .vec;
            if (std.mem.eql(u8, name, "Option")) break :blk .option;
            if (std.mem.eql(u8, name, "Result")) break :blk .result;
            break :blk .nominal;
        },
        else => .any,
    };
}

const ConstGroups = std.AutoHashMapUnmanaged(SymId, std.ArrayList(ItemId));

// Mirror lookupTraitConstRecursive's depth and declaration precedence.
// Preserve the smallest visited depth so shorter paths remain admissible.
fn indexConstants(gpa: Allocator, out: *ResolveResult, groups: *const ConstGroups, seen: *std.AutoHashMapUnmanaged(SymId, u8), domain: ti.Domain, owner: u32, trait: SymId, depth: u8) Allocator.Error!void {
    if (depth > 8 or trait == .empty) return;
    const visit = try seen.getOrPut(gpa, trait);
    if (visit.found_existing and visit.value_ptr.* <= depth) return;
    visit.value_ptr.* = depth;
    if (groups.get(trait)) |ids| {
        for (ids.items) |id| try out.trait_index.add(gpa, domain, .empty, owner, out.items.items(.name)[id], id);
    }
    const trait_item = out.lookupType(trait) orelse return;
    const parents = out.trait_supertraits.get(trait_item) orelse return;
    for (parents.items) |parent| try indexConstants(gpa, out, groups, seen, domain, owner, out.items.items(.name)[parent], depth + 1);
}

fn buildTraitIndex(gpa: Allocator, ws: *const workspace.Workspace, out: *ResolveResult) !void {
    const index = &out.trait_index;
    out.indexed_impls = out.trait_impls.items.len;
    for (out.items.items(.kind), 0..) |kind, id| {
        if (kind == .trait_def) _ = index.supers.include(@intCast(id));
    }
    var edges = out.trait_supertraits.iterator();
    while (edges.next()) |entry| {
        for (entry.value_ptr.items) |parent| index.supers.edge(entry.key_ptr.*, parent);
    }

    var groups: ConstGroups = .empty;
    defer {
        var values = groups.valueIterator();
        while (values.next()) |list| list.deinit(gpa);
        groups.deinit(gpa);
    }
    var constants = out.assoc_consts.iterator();
    while (constants.next()) |entry| {
        const id = entry.value_ptr.*;
        const ast = &ws.files.items(.ast)[out.items.items(.file_id)[id]];
        if (ast.nodes.items(.rhs)[out.items.items(.ast_node)[id]] == parser.null_node) continue;
        const group = try groups.getOrPut(gpa, entry.key_ptr.owner_type);
        if (!group.found_existing) group.value_ptr.* = .empty;
        try group.value_ptr.append(gpa, id);
    }
    var seen: std.AutoHashMapUnmanaged(SymId, u8) = .empty;
    defer seen.deinit(gpa);
    for (out.trait_impls.items, 0..) |row, i| {
        const id: u32 = @intCast(i);
        const trait = row.trait_name;
        if (blanketHead(ws, row)) |head| try index.addBlanket(gpa, id, ti.signature(trait, head, if (head == .nominal) row.self_type else .empty));
        if (row.is_ref_blanket) {
            try index.add(gpa, .ref, trait, 0, .empty, id);
            continue;
        }
        if (row.blanket_bound != null) continue;
        const owner = row.nominal_owner orelse @backingInt(row.self_type);
        const domain: ti.Domain = if (row.nominal_owner != null) .nominal else .builtin;
        try index.add(gpa, .symbol, trait, @backingInt(row.self_type), .empty, id);
        try index.add(gpa, domain, trait, owner, .empty, id);
        for (out.traitMethods(trait)) |name| {
            const method = out.trait_methods.get(.{ .owner_type = trait, .method_name = name }) orelse continue;
            try index.add(gpa, domain, .empty, owner, name, method);
        }
        if (groups.count() != 0) {
            seen.clearRetainingCapacity();
            try indexConstants(gpa, out, &groups, &seen, if (domain == .nominal) .nominal_const else .builtin_const, owner, trait, 0);
        }
    }
    try index.finish(gpa);
    out.impl_methods = index.builtinMethods();
}

fn checkTraitParity(ws: *workspace.Workspace, synthetic: bool) !void {
    const t = std.testing;
    var res = try resolveWorkspace(t.allocator, ws);
    defer res.deinit(t.allocator);
    var concrete: usize = 0;
    var methods: usize = 0;
    for (res.trait_impls.items) |row| {
        if (row.is_ref_blanket) {
            try t.expect(res.hasRefBlanketImpl(row.trait_name));
            continue;
        }
        if (row.blanket_bound != null) continue;
        const nominal = row.nominal_owner;
        const first = if (nominal) |owner| res.first_impl.get(owner) else res.first_builtin_impl.get(row.self_type);
        const domain: ti.Domain = if (nominal != null) .nominal else .builtin;
        const key = nominal orelse @backingInt(row.self_type);
        var cursor = first;
        while (cursor) |i| {
            const other = res.trait_impls.items[i];
            if (other.trait_name == row.trait_name) break;
            cursor = other.next_for_owner;
        }
        try t.expectEqual(@as(?u32, @intCast(cursor.?)), res.trait_index.get(domain, row.trait_name, key, .empty));
        try t.expectEqual(null, res.trait_index.get(domain, .empty, key, .empty));
        concrete += 1;
        for (res.traitMethods(row.trait_name)) |name| {
            cursor = first;
            var expected: ?ItemId = null;
            while (cursor) |i| {
                const other = res.trait_impls.items[i];
                expected = res.trait_methods.get(.{ .owner_type = other.trait_name, .method_name = name });
                if (expected != null) break;
                cursor = other.next_for_owner;
            }
            try t.expectEqual(expected, res.trait_index.get(domain, .empty, key, name));
        }
        const ast = &ws.files.items(.ast)[row.file_id];
        for (ast.implInfo(row.impl_node).members) |member| {
            const id = res.item_by_node.get(.{ .file = row.file_id, .node = member }) orelse continue;
            if (res.items.items(.kind)[id] != .method_def) continue;
            const name = res.items.items(.name)[id];
            var expected: ?ItemId = null;
            cursor = first;
            while (cursor) |i| {
                const other = res.trait_impls.items[i];
                cursor = other.next_for_owner;
                if (other.trait_name != row.trait_name) continue;
                const tree = &ws.files.items(.ast)[other.file_id];
                for (tree.implInfo(other.impl_node).members) |node| {
                    const candidate = res.item_by_node.get(.{ .file = other.file_id, .node = node }) orelse continue;
                    if (res.items.items(.kind)[candidate] == .method_def and res.items.items(.name)[candidate] == name) {
                        expected = candidate;
                        break;
                    }
                }
                if (expected != null) break;
            }
            const actual = if (nominal != null) res.trait_index.get(.nominal, row.trait_name, key, name) else res.trait_index.lookup(row.trait_name, row.self_type, name);
            try t.expectEqual(expected, actual);
            methods += 1;
        }
    }
    try t.expect(concrete > 0 and methods > 0);
    if (synthetic) {
        try t.expectEqual(1000, concrete);
        try t.expectEqual(1000, methods);
        try t.expectEqual(256, res.trait_index.masks.items.len);
    }
    std.debug.print("\nTrait index parity {d} files, {d} concrete impls, {d} methods\n", .{ ws.files.len, concrete, methods });
}

test "trait_index ripgrep workspace parity" {
    const a = std.testing.allocator;
    const root = "/Volumes/Projects/tmp/big-repos/ripgrep";
    var dir = std.Io.Dir.openDirAbsolute(std.testing.io, root, .{}) catch |err| switch (err) {
        error.FileNotFound => return error.SkipZigTest,
        else => return err,
    };
    defer dir.close(std.testing.io);
    var ws = try workspace.Workspace.loadFromPath(a, std.testing.io, root);
    defer ws.deinit(a);
    try checkTraitParity(&ws, false);
}

test "trait_index 1000 concrete impls and 256 blanket impls parity" {
    const a = std.testing.allocator;
    var src: std.ArrayList(u8) = .empty;
    defer src.deinit(a);
    try src.appendSlice(a, "struct Owner;\n");
    for (0..1000) |i| {
        try src.print(a, "trait T{d} {{ fn m(&self); }} impl T{d} for Owner {{ fn m(&self) {{}} }}\n", .{ i, i });
    }
    for (0..256) |i| try src.print(a, "trait B{d} {{}} impl<T> B{d} for T {{}}\n", .{ i, i });
    var ws = try workspace.Workspace.loadFromSource(a, "trait_stress", src.items);
    defer ws.deinit(a);
    try checkTraitParity(&ws, true);
}
