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
const cas = @import("../cas.zig");
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser.zig");
const workspace = @import("workspace.zig");

pub const SymId = cas.SymId;
pub const FileId = workspace.FileId;
pub const NodeIndex = parser.NodeIndex;
pub const ItemId = u32;
pub const ScopeId = u32;

pub const HostType = enum {
    Scope,
    Stdin, StdinLock, Stdout, StdoutLock, Stderr, StderrLock,
    File, OpenOptions, ChildStdin, ChildStdout, ChildStderr, Stdio, Command, Child, ExitStatus, Output,

    pub fn matches(namespace: []const u8, name: []const u8) bool {
        const kind = std.meta.stringToEnum(HostType, name) orelse return false;
        return std.mem.eql(u8, namespace, switch (kind) {
            .Stdin, .StdinLock, .Stdout, .StdoutLock, .Stderr, .StderrLock => "io",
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

pub const ItemRow = struct {
    kind: ItemKind,
    name: SymId,
    scope: ScopeId,
    owner_type: SymId,
    trait_name: SymId,
    file_id: FileId,
    ast_node: NodeIndex,
    impl_node: NodeIndex = parser.null_node,
    resolved: bool,
};

pub const ScopeEntry = struct {
    scope: ScopeId,
    name: SymId,
    item: ItemId,
    previous: ?u32,
};

pub const MethodKey = struct {
    owner_type: SymId,
    method_name: SymId,
};

pub const BlanketDefault = struct { method: ItemId, bound: SymId };

pub const TraitImplRow = struct {
    scope: ScopeId,
    next_for_owner: ?usize = null,
    self_type: SymId,
    trait_name: SymId,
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

pub const ResolveResult = struct {
    pub const BuiltinAlias = struct { name: SymId, namespace: SymId };

    item_by_node: std.AutoHashMapUnmanaged(BlockNode, ItemId) = .empty,
    declaring_block: std.AutoHashMapUnmanaged(ItemId, NodeIndex) = .empty,
    block_parents: std.AutoHashMapUnmanaged(BlockNode, NodeIndex) = .empty,
    block_types: std.AutoHashMapUnmanaged(BlockName, ItemId) = .empty,
    test_items: std.ArrayListUnmanaged(TestEntry) = .empty,
    scope_parent: std.AutoHashMapUnmanaged(ScopeId, ScopeId) = .empty,
    scope_tail: std.ArrayListUnmanaged(?u32) = .empty,
    builtin_aliases: std.AutoHashMapUnmanaged(u64, BuiltinAlias) = .empty,
    trait_method_order: std.AutoHashMapUnmanaged(SymId, std.ArrayListUnmanaged(SymId)) = .empty,

    items: std.MultiArrayList(ItemRow) = .{},
    scope_entries: std.MultiArrayList(ScopeEntry) = .{},
    /// Packed `(scope_id << 32) | sym_id` -> `ItemId`
    scope_map: std.AutoHashMapUnmanaged(u64, ItemId) = .empty,
    /// `(owner_type, method_name)` -> `ItemId` (covers inherent & concrete trait impl methods)
    method_map: std.AutoHashMapUnmanaged(MethodKey, ItemId) = .empty,
    inherent_methods: std.AutoHashMapUnmanaged(struct { owner: ItemId, name: SymId }, ItemId) = .empty,
    item_trait_methods: std.AutoHashMapUnmanaged(struct { owner: ItemId, name: SymId }, ItemId) = .empty,
    item_impl_methods: std.AutoHashMapUnmanaged(struct { owner: ItemId, trait_name: SymId, method: SymId }, ItemId) = .empty,
    /// Trait-qualified dispatch must ignore inherent methods and unrelated traits.
    impl_methods: std.AutoHashMapUnmanaged(struct { owner: SymId, trait_name: SymId, method: SymId }, ItemId) = .empty,
    /// All `impl From<T> for U { fn from(...) }` method items (since a type can implement `From` for multiple `T`s).
    from_methods: std.ArrayListUnmanaged(struct { item: ItemId, target: NodeIndex }) = .empty,
    /// `(trait_name, method_name)` -> `ItemId` (trait declarations & default method bodies)
    trait_methods: std.AutoHashMapUnmanaged(MethodKey, ItemId) = .empty,
    /// `(owner_type, assoc_type_name)` -> `ItemId` (`type Captures = ...; type Error = ...;`)
    assoc_types: std.AutoHashMapUnmanaged(MethodKey, ItemId) = .empty,
    /// `(owner_type, assoc_const_name)` -> `ItemId` (`impl T { const FOO: u64 = ...; }`)
    assoc_consts: std.AutoHashMapUnmanaged(MethodKey, ItemId) = .empty,
    /// `scope` -> list of enum `ItemId`s imported via `use EnumName::*;`
    scope_enum_globs: std.AutoHashMapUnmanaged(ScopeId, std.ArrayListUnmanaged(ItemId)) = .empty,
    /// All `impl Trait for Type` blocks (including blanket `impl<'a, M: Trait> Trait for &'a M`).
    trait_impls: std.ArrayListUnmanaged(TraitImplRow) = .empty,
    blanket_defaults: std.AutoHashMapUnmanaged(SymId, std.ArrayListUnmanaged(BlanketDefault)) = .empty,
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
        self.items.deinit(gpa);
        self.scope_entries.deinit(gpa);
        self.item_by_node.deinit(gpa);
        self.declaring_block.deinit(gpa);
        self.block_parents.deinit(gpa);
        self.block_types.deinit(gpa);
        self.scope_map.deinit(gpa);
        self.method_map.deinit(gpa);
        self.inherent_methods.deinit(gpa);
        self.item_trait_methods.deinit(gpa);
        self.item_impl_methods.deinit(gpa);
        self.from_methods.deinit(gpa);
        for (self.test_items.items) |entry| gpa.free(entry.qualified_name);
        self.test_items.deinit(gpa);
        self.scope_parent.deinit(gpa);
        self.scope_tail.deinit(gpa);
        self.builtin_aliases.deinit(gpa);
        var lists = self.trait_method_order.valueIterator();
        while (lists.next()) |list| list.deinit(gpa);
        self.trait_method_order.deinit(gpa);
        var defaults = self.blanket_defaults.valueIterator();
        while (defaults.next()) |list| list.deinit(gpa);
        self.blanket_defaults.deinit(gpa);
        self.trait_methods.deinit(gpa);
        self.impl_methods.deinit(gpa);
        self.assoc_types.deinit(gpa);
        self.assoc_consts.deinit(gpa);
        var eglobs = self.scope_enum_globs.valueIterator();
        while (eglobs.next()) |list| list.deinit(gpa);
        self.scope_enum_globs.deinit(gpa);
        self.trait_impls.deinit(gpa);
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

    pub fn hasItemTraitImpl(self: *const ResolveResult, owner: ItemId, trait_name: SymId) bool {
        var next = self.first_impl.get(owner);
        while (next) |index| {
            const ti = self.trait_impls.items[index];
            if (ti.trait_name == trait_name) return true;
            next = ti.next_for_owner;
        }
        return false;
    }

    pub fn lookupItemMethod(self: *const ResolveResult, owner: ItemId, name: SymId) ?ItemId {
        if (self.inherent_methods.get(.{ .owner = owner, .name = name })) |id| return id;
        if (self.item_trait_methods.get(.{ .owner = owner, .name = name })) |id| return id;
        var next = self.first_impl.get(owner);
        while (next) |index| {
            const ti = self.trait_impls.items[index];
            if (self.trait_methods.get(.{ .owner_type = ti.trait_name, .method_name = name })) |id| return id;
            next = ti.next_for_owner;
        }
        return null;
    }

    pub inline fn lookupMethod(self: *const ResolveResult, owner_type: SymId, method_name: SymId) ?ItemId {
        return self.method_map.get(.{ .owner_type = owner_type, .method_name = method_name });
    }

    /// Looks up a method on `owner_type`: first concrete inherent/trait impl, then
    /// inherited default method from any `impl Trait for owner_type`.
    pub fn lookupMethodOrTraitDefault(self: *const ResolveResult, owner_type: SymId, method_name: SymId) ?ItemId {
        if (self.lookupMethod(owner_type, method_name)) |id| return id;
        for (self.trait_impls.items) |ti| {
            if (!ti.is_ref_blanket and ti.blanket_bound == null and ti.self_type == owner_type) {
                if (self.trait_methods.get(.{ .owner_type = ti.trait_name, .method_name = method_name })) |tm| {
                    return tm;
                }
            }
        }
        return null;
    }

    pub inline fn lookupAssocType(self: *const ResolveResult, owner_type: SymId, assoc_name: SymId) ?ItemId {
        return self.assoc_types.get(.{ .owner_type = owner_type, .method_name = assoc_name });
    }

    pub inline fn lookupAssocConst(self: *const ResolveResult, owner_type: SymId, const_name: SymId) ?ItemId {
        return self.assoc_consts.get(.{ .owner_type = owner_type, .method_name = const_name });
    }

    pub fn enumGlobsInScope(self: *const ResolveResult, scope: ScopeId) []const ItemId {
        const list = self.scope_enum_globs.get(scope) orelse return &.{};
        return list.items;
    }

    pub fn hasTraitImpl(self: *const ResolveResult, owner_type: SymId, trait_name: SymId) bool {
        for (self.trait_impls.items) |ti| {
            if (!ti.is_ref_blanket and ti.blanket_bound == null and ti.self_type == owner_type and ti.trait_name == trait_name) return true;
        }
        return false;
    }

    pub fn hasRefBlanketImpl(self: *const ResolveResult, trait_name: SymId) bool {
        for (self.trait_impls.items) |ti| {
            if (ti.is_ref_blanket and ti.trait_name == trait_name) return true;
        }
        return false;
    }

    pub inline fn lookupType(self: *const ResolveResult, name: SymId) ?ItemId {
        return self.type_map.get(name);
    }

    pub fn externalScope(self: *const ResolveResult, ws: *const workspace.Workspace, file: FileId, name: SymId) ?ScopeId {
        const cid = ws.files.items(.crate_id)[file];
        const start = ws.crates.items(.dep_start)[cid];
        const len = ws.crates.items(.dep_len)[cid];
        for (ws.crate_dep_edges.items[start..][0..len]) |edge| {
            if (edge.alias != name) continue;
            const root = ws.crates.items(.root_file)[edge.to];
            return if (root < self.file_scopes.items.len) self.file_scopes.items[root] else null;
        }
        return self.crate_scopes.get(name);
    }

    pub fn moduleSegment(self: *const ResolveResult, ws: *const workspace.Workspace, file: FileId, scope: ScopeId, name: SymId, first: bool) ?ScopeId {
        if (self.lookupInScope(scope, name)) |item| return self.mod_scopes.get(item);
        return if (first) self.externalScope(ws, file, name) else null;
    }

    pub fn scopedType(self: *const ResolveResult, scope: ScopeId, name: SymId) ?ItemId {
        const item = self.lookupInScope(scope, name) orelse return null;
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
    var out: ResolveResult = .{};
    errdefer out.deinit(gpa);

    var functions: u32 = 0;
    var items: usize = 0;
    var types: u32 = 0;
    var impls: u32 = 0;
    for (ws.files.items(.ast)) |*ast| {
        const s = ast.summary;
        items += s.item_count;
        functions += s.fn_count;
        types += s.struct_count + s.enum_count + s.trait_count;
        impls += s.impl_count;
    }
    const est_items: usize = @max(64, items, functions + types);
    try out.trait_impls.ensureTotalCapacity(gpa, impls);
    try out.type_map.ensureTotalCapacity(gpa, types);
    try out.fn_map.ensureTotalCapacity(gpa, if (impls == 0) functions else functions / 2);
    if (impls != 0) try out.method_map.ensureTotalCapacity(gpa, functions / 2);
    try out.scope_tail.resize(gpa, ws.files.len + 1);
    @memset(out.scope_tail.items, null);
    try out.mod_scopes.ensureTotalCapacity(gpa, @intCast(ws.files.len));
    try out.scope_parent.ensureTotalCapacity(gpa, @intCast(ws.files.len));
    try out.crate_scopes.ensureTotalCapacity(gpa, @intCast(ws.crates.len));
    try out.items.ensureTotalCapacity(gpa, est_items);
    try out.scope_entries.ensureTotalCapacity(gpa, est_items);
    try out.scope_map.ensureTotalCapacity(gpa, @intCast(est_items));

    var dirty_imports: std.ArrayListUnmanaged(ItemId) = .empty;
    defer dirty_imports.deinit(gpa);
    try dirty_imports.ensureTotalCapacity(gpa, items / 8);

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
                .kind = .module, .name = sym, .scope = 0, .owner_type = .empty,
                .trait_name = .empty, .file_id = root_fi, .ast_node = 0, .resolved = true,
            });
            try out.mod_scopes.put(gpa, item, scope);
            try out.module_items.put(gpa, scope, item);
        }
    }

    // Phase 1: Collect all items across all parsed files into flat SoA tables.
    try collectWorkspace(gpa, ws, &out, &dirty_imports);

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
    const resolveds = out.items.items(.resolved);
    var import_names: ImportNames = @splat(.{});
    var iter: u32 = 0;
    const max_iters: u32 = 8;
    while (dirty_imports.items.len > 0 and iter < max_iters) : (iter += 1) {
        var progress = false;
        var pending: usize = 0;

        for (dirty_imports.items) |item_id| {
            const kind = kinds[item_id];
            const scope = scopes[item_id];
            const fi = file_ids[item_id];
            const node = ast_nodes[item_id];

            if (kind == .extern_crate) {
                // A re-export such as `pub extern crate dep as printer` is
                // a module edge. Resolve the source before binding its alias.
                const source = names[item_id];
                if (out.externalScope(ws, fi, source)) |root|
                    try out.mod_scopes.put(gpa, item_id, root);
                const ast = &ws.files.items(.ast)[fi];
                const lexed = &ws.files.items(.lexed)[fi];
                const tok = ast.nodes.items(.lhs)[node];
                if (tok + 2 < ast.nodes.items(.rhs)[node] and lexed.tokens.items(.tag)[tok + 1] == .kw_as)
                    names[item_id] = try ws.interner.intern(gpa, tokText(ws.files.items(.src)[fi], lexed, tok + 2));
                resolveds[item_id] = true;
                _ = try bindScope(gpa, &out, scope, names[item_id], item_id);
                progress = true;
            } else {
                std.debug.assert(kind == .use_import);
                const res_u = try resolveUseNode(gpa, ws, &out, fi, scope, node, item_id, &import_names);
                if (res_u.added_any) progress = true;
                if (res_u.all_resolved) resolveds[item_id] = true;
                if (!res_u.all_resolved or res_u.has_glob) {
                    // Keep glob/unresolved imports active until fixpoint settles so transitive
                    // `pub use` -> `use crate::*` -> `use super::*` chains propagate completely.
                    // Each input yields at most one pending item. Compact in place.
                    dirty_imports.items[pending] = item_id;
                    pending += 1;
                }
            }
        }

        if (!progress) break;
        dirty_imports.items.len = pending;
    }
    out.fixpoint_iters = iter;

    // An impl can name an imported type. Wait for imports before indexing
    // methods by declaration rather than by the last path segment.
    // Prepend in reverse to retain declaration order for default methods.
    var impl_index = out.trait_impls.items.len;
    while (impl_index != 0) {
        impl_index -= 1;
        const imp = &out.trait_impls.items[impl_index];
        if (imp.is_ref_blanket) continue;
        if (imp.blanket_bound) |bound| {
            for (out.traitMethods(imp.trait_name)) |name| {
                const method = out.trait_methods.get(.{ .owner_type = imp.trait_name, .method_name = name }) orelse continue;
                const ast = &ws.files.items(.ast)[out.items.items(.file_id)[method]];
                if (ast.fnInfo(out.items.items(.ast_node)[method]).body == parser.null_node) continue;
                const entry = try out.blanket_defaults.getOrPut(gpa, name);
                if (!entry.found_existing) entry.value_ptr.* = .empty;
                try entry.value_ptr.append(gpa, .{ .method = method, .bound = bound });
            }
            continue;
        }
        const owner = out.scopedType(imp.scope, imp.self_type) orelse continue;
        const head = try out.first_impl.getOrPut(gpa, owner);
        if (head.found_existing) imp.next_for_owner = head.value_ptr.*;
        head.value_ptr.* = impl_index;
    }
    for (kinds, 0..) |kind, id| {
        if (kind != .method_def) continue;
        const owner = out.scopedType(scopes[id], out.items.items(.owner_type)[id]) orelse continue;
        const trait_name = out.items.items(.trait_name)[id];
        // A trait declaration is not an override on a same-named concrete type.
        if (trait_name != .empty and trait_name == out.items.items(.owner_type)[id]) {
            if (out.trait_methods.get(.{ .owner_type = trait_name, .method_name = names[id] })) |decl|
                if (decl == id) continue;
        }
        if (trait_name == .empty) {
            try out.inherent_methods.put(gpa, .{ .owner = owner, .name = names[id] }, @intCast(id));
        } else {
            _ = try out.item_trait_methods.getOrPutValue(gpa, .{ .owner = owner, .name = names[id] }, @intCast(id));
            try out.item_impl_methods.put(gpa, .{ .owner = owner, .trait_name = trait_name, .method = names[id] }, @intCast(id));
        }
    }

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
    child: FileId = workspace.NONE,
    block: NodeIndex = parser.null_node,
    parent_block: NodeIndex = parser.null_node,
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

const Extraction = struct {
    names: std.ArrayList([]const u8) = .empty,
    decls: std.ArrayList(Decl) = .empty,
    impls: std.ArrayList(struct { owner: LocalName, trait: LocalName, blanket: bool, bound: ?LocalName, node: NodeIndex, scope: ScopeId }) = .empty,
    scopes: u32 = 0,
    failure: ?Allocator.Error = null,

    fn record(self: *Extraction, a: Allocator, bytes: []const u8) !LocalName {
        if (bytes.len == 0) return .empty;
        try self.names.append(a, bytes);
        return @fromBackingInt(@intCast(self.names.items.len));
    }

    fn extract(self: *Extraction, a: Allocator, ws: *const workspace.Workspace, fi: FileId) !void {
        const ast = &ws.files.items(.ast)[fi];
        try self.decls.ensureTotalCapacity(a, ast.summary.item_count);
        try self.names.ensureTotalCapacity(a, ast.summary.item_count);
        try collectItems(a, ws, self, fi, 0, .empty, .empty, false, null, ast.rootItems());
        try collectBlockItems(a, ws, self, fi);
    }

    fn merge(self: *const Extraction, gpa: Allocator, ws: *workspace.Workspace, out: *ResolveResult, dirty: *std.ArrayList(ItemId), fi: FileId, symbols: *MergeSymbols) !void {
        if (self.failure) |err| return err;
        try symbols.ids.resize(gpa, self.names.items.len + 1);
        const ids = symbols.ids.items;
        ids[0] = .empty;
        for (self.names.items, ids[1..]) |name, *id| id.* = try symbols.intern(gpa, ws, name);
        const base = out.scope_count;
        for (self.impls.items) |imp| try out.trait_impls.append(gpa, .{
            .scope = if (imp.scope == 0) out.file_scopes.items[fi] else base + (imp.scope - 1),
            .self_type = if (imp.blanket) .empty else ids[@backingInt(imp.owner)],
            .trait_name = ids[@backingInt(imp.trait)],
            .is_ref_blanket = imp.blanket,
            .blanket_bound = if (imp.bound) |b| ids[@backingInt(b)] else null,
            .file_id = fi,
            .impl_node = imp.node,
        });
        try out.scope_tail.appendNTimes(gpa, null, self.scopes);
        for (self.decls.items) |d| {
            const scope = if (d.scope == 0) out.file_scopes.items[fi] else base + (d.scope - 1);
            const name_sym = ids[@backingInt(d.name)];
            const owner_type = ids[@backingInt(d.owner)];
            const trait_name = ids[@backingInt(d.trait)];
            const item_id = try addItem(gpa, out, .{
                .kind = d.kind,
                .name = name_sym,
                .scope = scope,
                .owner_type = owner_type,
                .trait_name = trait_name,
                .file_id = fi,
                .ast_node = d.node,
                .impl_node = d.impl_node,
                .resolved = d.kind != .extern_crate and d.kind != .use_import,
            });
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
                .extern_crate, .use_import => try dirty.append(gpa, item_id),
                .fn_def, .method_def => {
                    if (d.in_trait) {
                        const order = try out.trait_method_order.getOrPut(gpa, trait_name);
                        if (!order.found_existing) order.value_ptr.* = .empty;
                        try order.value_ptr.append(gpa, name_sym);
                        try out.trait_methods.put(gpa, .{ .owner_type = trait_name, .method_name = name_sym }, item_id);
                    } else if (d.kind == .method_def) {
                        if (trait_name != .empty)
                            try out.impl_methods.put(gpa, .{ .owner = owner_type, .trait_name = trait_name, .method = name_sym }, item_id);
                        // Inherent impl methods take priority over trait impl methods on name collision.
                        const method = try out.method_map.getOrPut(gpa, .{ .owner_type = owner_type, .method_name = name_sym });
                        if (trait_name == .empty or !method.found_existing) method.value_ptr.* = item_id;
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

fn collectWorkspace(gpa: Allocator, ws: *workspace.Workspace, out: *ResolveResult, dirty: *std.ArrayList(ItemId)) !void {
    var symbols: MergeSymbols = .{};
    defer symbols.ids.deinit(gpa);
    const n = ws.files.len;
    if (n < 8) {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        for (0..n) |i| {
            var file: Extraction = .{};
            try file.extract(arena.allocator(), ws, @intCast(i));
            try file.merge(gpa, ws, out, dirty, @intCast(i), &symbols);
            _ = arena.reset(.retain_capacity);
        }
        return;
    }
    const files = try gpa.alloc(Extraction, n);
    defer gpa.free(files);
    @memset(files, .{});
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
    var declarations: usize = 0;
    for (files) |*file| {
        if (file.failure) |err| return err;
        max_names = @max(max_names, file.names.items.len);
        declarations += file.decls.items.len;
    }
    try symbols.ids.ensureTotalCapacityPrecise(gpa, max_names + 1);
    try out.items.ensureTotalCapacity(gpa, declarations);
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
    for (out.decls.items) |d| {
        if (d.kind != .fn_def and d.kind != .method_def) continue;
        const body = ast.fnInfo(d.node).body;
        if (body != parser.null_node) bodies.putAssumeCapacity(body, d.scope);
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
            const kind: ItemKind = switch (tags[node]) {
                .item_fn => .fn_def,
                .item_const => .const_def,
                .item_static => .static_def,
                .item_struct => .struct_def,
                .item_enum => .enum_def,
                else => continue,
            };
            const name_tok = if (kind == .fn_def) ast.fnInfo(node).name_tok else toks[node] + 1;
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
                const info = ast.implInfo(node);
                const owner = try out.record(gpa, extractTypeHead(ws, file_id, info.self_ty));
                const trait = try out.record(gpa, extractTypeHead(ws, file_id, info.trait_ty));
                const param = if (owner == .empty) null else selfParamToken(ws, file_id, node, info.self_ty, out.names.items[@backingInt(owner) - 1]);
                const blanket = param != null and tags[info.self_ty] == .ty_ref;
                // Only index empty positive impls with a bare parameter and a
                // fully understood bound. Never erase extra predicates.
                var bound: ?LocalName = null;
                if (param) |p| {
                    if (!blanket and trait != .empty and info.members.len == 0 and
                        rhss[info.self_ty] == lhss[info.self_ty] + 1 and tok_tags[rhss[info.self_ty]] == .l_brace)
                    {
                        var t = p + 1;
                        var path: LocalName = .empty;
                        if (tok_tags[t] == .colon and tok_tags[t + 1] == .ident) {
                            t += 1;
                            while (tok_tags[t + 1] == .colon_colon and tok_tags[t + 2] == .ident) t += 2;
                            path = try out.record(gpa, tokText(src, lexed, t));
                            t += 1;
                        }
                        if (tok_tags[t] == .gt and tok_tags[t + 1] != .bang) bound = path;
                    }
                }
                if (trait != .empty) try out.impls.append(gpa, .{ .owner = owner, .trait = trait, .blanket = blanket, .bound = bound, .node = node, .scope = scope });
                if (owner != .empty and !blanket) try collectItems(gpa, ws, out, file_id, scope, owner, trait, false, node, info.members);
            },
            .item_fn => {
                const bytes = tokText(src, lexed, ast.fnInfo(node).name_tok);
                try out.decls.append(gpa, .{
                    .node = node,
                    .scope = scope,
                    .kind = if (owner_type != .empty) .method_def else .fn_def,
                    .owner = owner_type,
                    .trait = trait_name,
                    .in_trait = in_trait_def,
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
            .item_extern_crate, .item_use => try out.decls.append(gpa, .{
                .node = node,
                .scope = scope,
                .kind = if (tags[node] == .item_use) .use_import else .extern_crate,
                .name = if (tags[node] == .item_use) .empty else try out.record(gpa, tokText(src, lexed, lhss[node])),
            }),
            .item_foreign_mod => try collectItems(gpa, ws, out, file_id, scope, .empty, .empty, false, null, ast.extra_data.items[lhss[node]..rhss[node]]),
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

pub const UseAliases = std.ArrayListUnmanaged(struct { name: SymId, item: ItemId });

// File tokens are immutable throughout the fixpoint. Cache only names
// actually visited so unresolved paths keep their original interning order.
const ImportNames = [512]struct { file: FileId = workspace.NONE, tok: u32 = 0, sym: SymId = .empty };

const UseDestination = union(enum) {
    module: struct { out: *ResolveResult, item: ItemId, names: *ImportNames },
    block: struct { aliases: *UseAliases, enum_globs: *std.ArrayListUnmanaged(ItemId) },

    fn intern(dest: UseDestination, gpa: Allocator, ws: *workspace.Workspace, file: FileId, tok: u32) Allocator.Error!SymId {
        const src = ws.files.items(.src)[file];
        const lexed = &ws.files.items(.lexed)[file];
        const names = switch (dest) {
            .module => |m| m.names,
            .block => return ws.interner.intern(gpa, tokText(src, lexed, tok)),
        };
        const entry = &names[(tok +% file *% 97) % names.len];
        if (entry.file == file and entry.tok == tok) return entry.sym;
        const sym = try ws.interner.intern(gpa, tokText(src, lexed, tok));
        entry.* = .{ .file = file, .tok = tok, .sym = sym };
        return sym;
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
    _ = try resolveUseTree(gpa, ws, out, file_id, scope, null, true, start, end, .{
        .block = .{ .aliases = aliases, .enum_globs = enum_globs },
    });
}

fn resolveUseTree(
    gpa: Allocator,
    ws: *workspace.Workspace,
    out: *const ResolveResult,
    file_id: FileId,
    dest_scope: ScopeId,
    base_scope: ?ScopeId,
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

    var cur_scope: ?ScopeId = base_scope;
    var cur_enum_item: ?ItemId = null;
    if (t < end_tok and tok_tags[t] == .colon_colon) t += 1;

    const first = t;
    while (t + 1 < end_tok and t + 1 < tok_tags.len and
        tok_tags[t].isAnyKeywordOrIdent() and tok_tags[t + 1] == .colon_colon) : (t += 2)
    {
        if (tok_tags[t] == .kw_super) {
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
            if (is_root and t == first) {
                if (out.lookupInScope(dest_scope, sym)) |local_item| {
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
                // Sysroot-free imports have no ItemId. Keep the namespace so
                // imported io::Error and io::Result retain their builtin ABI.
                if (dest == .module and t + 4 < end_tok and t + 4 < tok_tags.len and
                    tok_tags[t + 3] == .colon_colon and tok_tags[t + 4].isIdentLike())
                {
                    const root = ws.interner.get(sym);
                    const src = ws.files.items(.src)[file_id];
                    const namespace = tokText(src, lexed, t + 2);
                    const leaf = tokText(src, lexed, t + 4);
                    const renamed = t + 6 < end_tok and t + 6 < tok_tags.len and
                        tok_tags[t + 5] == .kw_as and tok_tags[t + 6].isIdentLike();
                    const last = if (renamed) t + 6 else t + 4;
                    if ((last + 1 == end_tok or (last + 1 < tok_tags.len and tok_tags[last + 1] == .semi)) and
                        (std.mem.eql(u8, root, "core") or std.mem.eql(u8, root, "std")) and
                        (HostType.matches(namespace, leaf) or
                            (std.mem.eql(u8, namespace, "option") and std.mem.eql(u8, leaf, "Option")) or
                            (std.mem.eql(u8, namespace, "result") and std.mem.eql(u8, leaf, "Result")) or
                            (std.mem.eql(u8, namespace, "fs") and
                                (std.mem.eql(u8, leaf, "DirEntry") or std.mem.eql(u8, leaf, "ReadDir") or
                                    std.mem.eql(u8, leaf, "Metadata") or std.mem.eql(u8, leaf, "FileType"))) or
                            (std.mem.eql(u8, namespace, "io") and
                                (std.mem.eql(u8, leaf, "Error") or std.mem.eql(u8, leaf, "ErrorKind") or
                                    std.mem.eql(u8, leaf, "IsTerminal") or std.mem.eql(u8, leaf, "Result")))))
                    {
                        const alias = try dest.intern(gpa, ws, file_id, last);
                        try dest.module.out.builtin_aliases.put(gpa, packScopeKey(dest_scope, alias), .{
                            .name = try dest.intern(gpa, ws, file_id, t + 4),
                            .namespace = try dest.intern(gpa, ws, file_id, t + 2),
                        });
                        dest.module.out.items.items(.name)[dest.module.item] = alias;
                        return status;
                    }
                }
                status.all_resolved = false;
                return status;
            }
            const lookup_scope = cur_scope orelse dest_scope;
            const target_item = out.lookupInScope(lookup_scope, sym) orelse {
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
        const module = switch (dest) {
            .module => |m| m,
            .block => |block| {
                if (cur_enum_item) |eitem| {
                    try block.enum_globs.append(gpa, eitem);
                } else if (cur_scope) |source| {
                    try block.enum_globs.appendSlice(gpa, out.enumGlobsInScope(source));
                }
                return status;
            },
        };
        if (cur_enum_item) |eitem| {
            if (try addEnumGlob(gpa, module.out, dest_scope, eitem)) status.added_any = true;
            return status;
        }
        const source = cur_scope orelse {
            status.all_resolved = false;
            return status;
        };
        var idx = out.scope_tail.items[source];
        while (idx) |i| {
            const entry = out.scope_entries.get(i);
            if (try bindScope(gpa, module.out, dest_scope, entry.name, entry.item)) status.added_any = true;
            idx = entry.previous;
        }
        // Also propagate enum globs from `source` into `dest_scope` (e.g. `use super::*;` in nested tests).
        const src_eglobs_len = out.enumGlobsInScope(source).len;
        for (0..src_eglobs_len) |ei| {
            const eitem = out.enumGlobsInScope(source)[ei];
            if (try addEnumGlob(gpa, module.out, dest_scope, eitem)) status.added_any = true;
        }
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
                            const sub = try resolveUseTree(gpa, ws, out, file_id, dest_scope, cur_scope, is_root and cur_scope == null, elem_start, k, dest);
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
                            const sub = try resolveUseTree(gpa, ws, out, file_id, dest_scope, cur_scope, is_root and cur_scope == null, elem_start, k, dest);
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
        const orig_sym = try dest.intern(gpa, ws, file_id, oid);
        const leaf_item: ?ItemId = blk: {
            if (import_self) break :blk out.module_items.get(cur_scope orelse dest_scope);
            if (out.lookupInScope(cur_scope orelse dest_scope, orig_sym)) |item| break :blk item;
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
            out.items.items(.name)[target]
        else
            orig_sym;
        switch (dest) {
            .module => |module| {
                status.added_any = try bindScope(gpa, module.out, dest_scope, bind_sym, target);
                module.out.items.items(.name)[module.item] = bind_sym;
            },
            .block => |block| try block.aliases.append(gpa, .{ .name = bind_sym, .item = target }),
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
    node: NodeIndex,
    item_id: ItemId,
    names: *ImportNames,
) Allocator.Error!UseResolveStatus {
    const ast = &ws.files.items(.ast)[file_id];
    const start_tok = ast.nodes.items(.lhs)[node];
    const end_tok = ast.nodes.items(.rhs)[node];
    return resolveUseTree(gpa, ws, out, file_id, scope, null, true, start_tok, end_tok, .{ .module = .{ .out = out, .item = item_id, .names = names } });
}

fn extractTypeHead(ws: *const workspace.Workspace, file_id: FileId, ty_node: NodeIndex) []const u8 {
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
            return "";
        },
        .ty_ref, .ty_ptr, .ty_paren => return extractTypeHead(ws, file_id, lhss[ty_node]),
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
