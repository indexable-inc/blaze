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

pub const TraitImplRow = struct {
    self_type: SymId,
    trait_name: SymId,
    is_ref_blanket: bool,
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

pub const ResolveResult = struct {
    item_by_node: std.AutoHashMapUnmanaged(BlockNode, ItemId) = .empty,
    declaring_block: std.AutoHashMapUnmanaged(ItemId, NodeIndex) = .empty,
    test_items: std.ArrayListUnmanaged(TestEntry) = .empty,
    scope_parent: std.AutoHashMapUnmanaged(ScopeId, ScopeId) = .empty,
    scope_tail: std.AutoHashMapUnmanaged(ScopeId, u32) = .empty,
    trait_method_order: std.AutoHashMapUnmanaged(SymId, std.ArrayListUnmanaged(SymId)) = .empty,

    items: std.MultiArrayList(ItemRow) = .{},
    scope_entries: std.MultiArrayList(ScopeEntry) = .{},
    /// Packed `(scope_id << 32) | sym_id` -> `ItemId`
    scope_map: std.AutoHashMapUnmanaged(u64, ItemId) = .empty,
    /// `(owner_type, method_name)` -> `ItemId` (covers inherent & concrete trait impl methods)
    method_map: std.AutoHashMapUnmanaged(MethodKey, ItemId) = .empty,
    /// Debug and Display both define fmt, so method name alone is ambiguous.
    format_methods: std.AutoHashMapUnmanaged(struct { owner: SymId, trait_name: SymId }, ItemId) = .empty,
    /// All `impl From<T> for U { fn from(...) }` method items (since a type can implement `From` for multiple `T`s).
    from_methods: std.ArrayListUnmanaged(ItemId) = .empty,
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
    /// Derived traits (`#[derive(Clone, Copy, PartialEq, ...)]`) per struct/enum `ItemId`.
    item_derives: std.AutoHashMapUnmanaged(ItemId, parser.DeriveFlags) = .empty,
    /// FileId -> ScopeId for module & `crate::` resolution.
    file_scopes: std.ArrayListUnmanaged(ScopeId) = .empty,
    /// Module `ItemId` -> child `ScopeId` (for both inline `mod foo {}` and out-of-line `mod foo;`).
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
        self.scope_map.deinit(gpa);
        self.method_map.deinit(gpa);
        self.from_methods.deinit(gpa);
        for (self.test_items.items) |entry| gpa.free(entry.qualified_name);
        self.test_items.deinit(gpa);
        self.scope_parent.deinit(gpa);
        self.scope_tail.deinit(gpa);
        var lists = self.trait_method_order.valueIterator();
        while (lists.next()) |list| list.deinit(gpa);
        self.trait_method_order.deinit(gpa);
        self.trait_methods.deinit(gpa);
        self.format_methods.deinit(gpa);
        self.assoc_types.deinit(gpa);
        self.assoc_consts.deinit(gpa);
        var eglobs = self.scope_enum_globs.valueIterator();
        while (eglobs.next()) |list| list.deinit(gpa);
        self.scope_enum_globs.deinit(gpa);
        self.trait_impls.deinit(gpa);
        self.item_derives.deinit(gpa);
        self.file_scopes.deinit(gpa);
        self.mod_scopes.deinit(gpa);
        self.crate_scopes.deinit(gpa);
        self.type_map.deinit(gpa);
        self.fn_map.deinit(gpa);
        self.const_map.deinit(gpa);
        self.topo_order.deinit(gpa);
    }

    pub inline fn lookupInScope(self: *const ResolveResult, scope: ScopeId, name: SymId) ?ItemId {
        return self.scope_map.get(packScopeKey(scope, name));
    }

    pub inline fn lookupMethod(self: *const ResolveResult, owner_type: SymId, method_name: SymId) ?ItemId {
        return self.method_map.get(.{ .owner_type = owner_type, .method_name = method_name });
    }

    /// Looks up a method on `owner_type`: first concrete inherent/trait impl, then
    /// inherited default method from any `impl Trait for owner_type`.
    pub fn lookupMethodOrTraitDefault(self: *const ResolveResult, owner_type: SymId, method_name: SymId) ?ItemId {
        if (self.lookupMethod(owner_type, method_name)) |id| return id;
        for (self.trait_impls.items) |ti| {
            if (!ti.is_ref_blanket and ti.self_type == owner_type) {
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
            if (!ti.is_ref_blanket and ti.self_type == owner_type and ti.trait_name == trait_name) return true;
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

const DepEdge = struct {
    from: ItemId,
    to: ItemId,
};

pub fn resolveWorkspace(gpa: Allocator, ws: *workspace.Workspace) !ResolveResult {
    var out: ResolveResult = .{};
    errdefer out.deinit(gpa);

    var types: u32 = 0;
    var impls: u32 = 0;
    for (ws.files.items(.ast)) |*ast| {
        const s = ast.summary;
        types += s.struct_count + s.enum_count + s.trait_count;
        impls += s.impl_count;
    }
    const functions = ws.totalFns();
    const est_items: usize = @max(64, ws.totalItems(), functions + types);
    try out.type_map.ensureTotalCapacity(gpa, types);
    try out.fn_map.ensureTotalCapacity(gpa, if (impls == 0) functions else functions / 2);
    if (impls != 0) try out.method_map.ensureTotalCapacity(gpa, functions / 2);
    try out.scope_tail.ensureTotalCapacity(gpa, @intCast(ws.files.len + 1));
    try out.crate_scopes.ensureTotalCapacity(gpa, @intCast(ws.crates.len));
    try out.items.ensureTotalCapacity(gpa, est_items);
    try out.scope_entries.ensureTotalCapacity(gpa, est_items);
    try out.scope_map.ensureTotalCapacity(gpa, @intCast(est_items));

    var edges: std.ArrayListUnmanaged(DepEdge) = .empty;
    defer edges.deinit(gpa);
    var dirty_imports: std.ArrayListUnmanaged(ItemId) = .empty;
    defer dirty_imports.deinit(gpa);
    var next_dirty: std.ArrayListUnmanaged(ItemId) = .empty;
    defer next_dirty.deinit(gpa);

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
            try out.crate_scopes.put(gpa, sym, out.file_scopes.items[root_fi]);
        }
    }

    // Phase 1: Collect all items across all parsed files into flat SoA tables.
    for (0..file_count) |fi_usize| {
        const fi: FileId = @intCast(fi_usize);
        const file_scope = out.file_scopes.items[fi];

        const first_item = out.items.len;
        const ast_root_items = ws.files.items(.ast)[fi].rootItems();
        try collectItems(
            gpa,
            ws,
            &out,
            &dirty_imports,
            fi,
            file_scope,
            .empty,
            .empty,
            false,
            ast_root_items,
        );
        try collectBlockItems(gpa, ws, &out, fi, first_item);
    }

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
    var iter: u32 = 0;
    const max_iters: u32 = 8;
    while (dirty_imports.items.len > 0 and iter < max_iters) : (iter += 1) {
        var progress = false;
        next_dirty.clearRetainingCapacity();

        const kinds = out.items.items(.kind);
        const names = out.items.items(.name);
        const scopes = out.items.items(.scope);
        const file_ids = out.items.items(.file_id);
        const ast_nodes = out.items.items(.ast_node);
        const resolveds = out.items.items(.resolved);

        for (dirty_imports.items) |item_id| {
            const kind = kinds[item_id];
            if (resolveds[item_id] and kind != .use_import) continue;
            const scope = scopes[item_id];
            const fi = file_ids[item_id];
            const node = ast_nodes[item_id];

            if (kind == .extern_crate) {
                resolveds[item_id] = true;
                _ = try bindScope(gpa, &out, scope, names[item_id], item_id);
                progress = true;
            } else if (kind == .use_import) {
                const res_u = try resolveUseNode(gpa, ws, &out, fi, scope, node, item_id);
                if (res_u.added_any) progress = true;
                if (res_u.all_resolved and !res_u.has_glob) {
                    resolveds[item_id] = true;
                } else {
                    if (res_u.all_resolved) resolveds[item_id] = true;
                    // Keep glob/unresolved imports active until fixpoint settles so transitive
                    // `pub use` -> `use crate::*` -> `use super::*` chains propagate completely.
                    try next_dirty.append(gpa, item_id);
                }
            }
        }

        if (!progress) break;
        std.mem.swap(std.ArrayListUnmanaged(ItemId), &dirty_imports, &next_dirty);
    }
    out.fixpoint_iters = iter;

    // Phase 3: Build item dependency edges & run Kahn's topological sort (zero wave barriers!).
    const n_items: usize = out.items.len;
    {
        const kinds = out.items.items(.kind);
        const owners = out.items.items(.owner_type);
        const traits = out.items.items(.trait_name);
        for (0..n_items) |idx_usize| {
            const id: ItemId = @intCast(idx_usize);
            switch (kinds[id]) {
                .method_def => {
                    if (owners[id] != .empty) {
                        if (out.type_map.get(owners[id])) |type_item| {
                            if (type_item != id) {
                                try edges.append(gpa, .{ .from = type_item, .to = id });
                            }
                        }
                    }
                    if (traits[id] != .empty) {
                        if (out.type_map.get(traits[id])) |trait_item| {
                            if (trait_item != id) {
                                try edges.append(gpa, .{ .from = trait_item, .to = id });
                            }
                        }
                    }
                },
                else => {},
            }
        }
    }

    try kahnTopoSort(gpa, n_items, edges.items, &out.topo_order);
    return out;
}

// The parser appends each block after its children. Visit blocks in reverse
// so a function's module scope is known before any nested item is registered.
// Only the block owns these names, never the module or workspace maps.
fn collectBlockItems(gpa: Allocator, ws: *workspace.Workspace, out: *ResolveResult, fi: FileId, first: usize) Allocator.Error!void {
    const ast = &ws.files.items(.ast)[fi];
    const tags = ast.nodes.items(.tag);
    if (std.mem.indexOfScalar(u8, std.mem.sliceAsBytes(tags), @backingInt(parser.NodeTag.stmt_item)) == null) return;
    const toks = ast.nodes.items(.main_tok);
    const lhs = ast.nodes.items(.lhs);
    const rhs = ast.nodes.items(.rhs);
    var bodies: std.AutoHashMapUnmanaged(NodeIndex, ScopeId) = .empty;
    defer bodies.deinit(gpa);
    try bodies.ensureTotalCapacity(gpa, ast.summary.fn_count);
    for (first..out.items.len) |i| {
        const row = out.items.get(i);
        if (row.kind != .fn_def and row.kind != .method_def) continue;
        const body = ast.fnInfo(row.ast_node).body;
        if (body != parser.null_node) try bodies.put(gpa, body, row.scope);
    }
    var active: ?NodeIndex = null;
    var cursor = tags.len;
    while (cursor > 0) {
        cursor -= 1;
        if (tags[cursor] != .expr_block) continue;
        const block: NodeIndex = @intCast(cursor);
        if (bodies.contains(block)) active = block;
        const body = active orelse continue;
        if (toks[block] < toks[body]) {
            active = null;
            continue;
        }
        for (ast.extra_data.items[lhs[block]..rhs[block]]) |stmt| {
            if (tags[stmt] != .stmt_item) continue;
            const node = lhs[stmt];
            if (node == parser.null_node or (!ws.include_tests and ast.cfg_test_nodes.contains(node))) continue;
            const name_tok = switch (tags[node]) {
                .item_fn => ast.fnInfo(node).name_tok,
                .item_const => toks[node] + 1,
                else => continue,
            };
            const name = tokText(ws.files.items(.src)[fi], &ws.files.items(.lexed)[fi], name_tok);
            const id = try addItem(gpa, out, .{
                .kind = if (tags[node] == .item_fn) .fn_def else .const_def,
                .name = try ws.interner.intern(gpa, name),
                .scope = bodies.get(body).?,
                .owner_type = .empty,
                .trait_name = .empty,
                .file_id = fi,
                .ast_node = node,
                .resolved = true,
            });
            try out.item_by_node.put(gpa, .{ .file = fi, .node = node }, id);
            try out.declaring_block.put(gpa, id, block);
        }
    }
}

fn collectItems(
    gpa: Allocator,
    ws: *workspace.Workspace,
    out: *ResolveResult,
    dirty_imports: *std.ArrayListUnmanaged(ItemId),
    file_id: FileId,
    scope: ScopeId,
    owner_type: SymId,
    trait_name: SymId,
    in_trait_def: bool,
    item_nodes: []const NodeIndex,
) Allocator.Error!void {
    for (item_nodes) |node| {
        const ast = &ws.files.items(.ast)[file_id];
        if (!ws.include_tests and ast.cfg_test_nodes.contains(node)) continue;
        const lexed = &ws.files.items(.lexed)[file_id];
        const src = ws.files.items(.src)[file_id];
        const tags = ast.nodes.items(.tag);
        const toks = ast.nodes.items(.main_tok);
        const lhss = ast.nodes.items(.lhs);
        const rhss = ast.nodes.items(.rhs);
        const tok_tags = lexed.tokens.items(.tag);

        switch (tags[node]) {
            .item_fn => {
                const finfo = ast.fnInfo(node);
                const name_str = tokText(src, lexed, finfo.name_tok);
                const name_sym = try ws.interner.intern(gpa, name_str);
                const is_method = owner_type != .empty;
                const item_id = try addItem(gpa, out, .{
                    .kind = if (is_method) .method_def else .fn_def,
                    .name = name_sym,
                    .scope = scope,
                    .owner_type = owner_type,
                    .trait_name = trait_name,
                    .file_id = file_id,
                    .ast_node = node,
                    .resolved = true,
                });
                if (in_trait_def) {
                    const order = try out.trait_method_order.getOrPut(gpa, trait_name);
                    if (!order.found_existing) order.value_ptr.* = .empty;
                    try order.value_ptr.append(gpa, name_sym);
                    try out.trait_methods.put(gpa, .{ .owner_type = trait_name, .method_name = name_sym }, item_id);
                } else if (is_method) {
                    if (trait_name != .empty and std.mem.eql(u8, name_str, "fmt"))
                        try out.format_methods.put(gpa, .{ .owner = owner_type, .trait_name = trait_name }, item_id);
                    // Inherent impl methods take priority over trait impl methods on name collision.
                    const method = try out.method_map.getOrPut(gpa, .{ .owner_type = owner_type, .method_name = name_sym });
                    if (trait_name == .empty or !method.found_existing) method.value_ptr.* = item_id;
                    if (trait_name != .empty and std.mem.eql(u8, ws.interner.get(trait_name), "From") and
                        std.mem.eql(u8, name_str, "from"))
                    {
                        try out.from_methods.append(gpa, item_id);
                    }
                } else {
                    _ = try bindScope(gpa, out, scope, name_sym, item_id);
                    _ = try bindScope(gpa, out, 0, name_sym, item_id);
                    _ = try out.fn_map.getOrPutValue(gpa, name_sym, item_id);
                }
            },
            .item_struct, .item_union => {
                const kw_tok = toks[node];
                const name_tok = if (kw_tok + 1 < tok_tags.len) kw_tok + 1 else kw_tok;
                const name_sym = try ws.interner.intern(gpa, tokText(src, lexed, name_tok));
                const item_id = try addItem(gpa, out, .{
                    .kind = if (tags[node] == .item_struct) .struct_def else .union_def,
                    .name = name_sym,
                    .scope = scope,
                    .owner_type = .empty,
                    .trait_name = .empty,
                    .file_id = file_id,
                    .ast_node = node,
                    .resolved = true,
                });
                if (ast.derive_flags.get(node)) |df| {
                    try out.item_derives.put(gpa, item_id, df);
                }
                _ = try bindScope(gpa, out, scope, name_sym, item_id);
                _ = try bindScope(gpa, out, 0, name_sym, item_id);
                _ = try out.type_map.getOrPutValue(gpa, name_sym, item_id);
            },
            .item_enum => {
                const kw_tok = toks[node];
                const name_tok = if (kw_tok + 1 < tok_tags.len) kw_tok + 1 else kw_tok;
                const name_sym = try ws.interner.intern(gpa, tokText(src, lexed, name_tok));
                const item_id = try addItem(gpa, out, .{
                    .kind = .enum_def,
                    .name = name_sym,
                    .scope = scope,
                    .owner_type = .empty,
                    .trait_name = .empty,
                    .file_id = file_id,
                    .ast_node = node,
                    .resolved = true,
                });
                if (ast.derive_flags.get(node)) |df| {
                    try out.item_derives.put(gpa, item_id, df);
                }
                _ = try bindScope(gpa, out, scope, name_sym, item_id);
                _ = try bindScope(gpa, out, 0, name_sym, item_id);
                _ = try out.type_map.getOrPutValue(gpa, name_sym, item_id);
            },
            .item_trait => {
                const kw_tok = toks[node];
                const name_tok = if (kw_tok + 1 < tok_tags.len) kw_tok + 1 else kw_tok;
                const name_sym = try ws.interner.intern(gpa, tokText(src, lexed, name_tok));
                const item_id = try addItem(gpa, out, .{
                    .kind = .trait_def,
                    .name = name_sym,
                    .scope = scope,
                    .owner_type = .empty,
                    .trait_name = .empty,
                    .file_id = file_id,
                    .ast_node = node,
                    .resolved = true,
                });
                _ = try bindScope(gpa, out, scope, name_sym, item_id);
                _ = try bindScope(gpa, out, 0, name_sym, item_id);
                _ = try out.type_map.getOrPutValue(gpa, name_sym, item_id);
                // Collect trait default & required method definitions!
                const members = ast.extra_data.items[lhss[node]..rhss[node]];
                if (members.len > 0) {
                    try collectItems(gpa, ws, out, dirty_imports, file_id, scope, name_sym, name_sym, true, members);
                }
            },
            .item_impl => {
                const info = ast.implInfo(node);
                const self_sym = try extractTypeHeadSym(gpa, ws, file_id, info.self_ty);
                const trait_sym = if (info.trait_ty != parser.null_node)
                    try extractTypeHeadSym(gpa, ws, file_id, info.trait_ty)
                else
                    SymId.empty;
                const is_ref_blanket = isRefBlanketImpl(ws, file_id, node, info.self_ty, self_sym);
                if (trait_sym != .empty) {
                    try out.trait_impls.append(gpa, .{
                        .self_type = if (is_ref_blanket) .empty else self_sym,
                        .trait_name = trait_sym,
                        .is_ref_blanket = is_ref_blanket,
                        .file_id = file_id,
                        .impl_node = node,
                    });
                }
                if (self_sym != .empty and !is_ref_blanket) {
                    const members = info.members;
                    try collectItems(gpa, ws, out, dirty_imports, file_id, scope, self_sym, trait_sym, false, members);
                }
            },
            .item_type_alias => {
                const name_tok = lhss[node];
                const name_sym = try ws.interner.intern(gpa, tokText(src, lexed, name_tok));
                const item_id = try addItem(gpa, out, .{
                    .kind = .type_alias,
                    .name = name_sym,
                    .scope = scope,
                    .owner_type = owner_type,
                    .trait_name = trait_name,
                    .file_id = file_id,
                    .ast_node = node,
                    .resolved = true,
                });
                if (owner_type != .empty and !in_trait_def) {
                    try out.assoc_types.put(gpa, .{ .owner_type = owner_type, .method_name = name_sym }, item_id);
                } else if (!in_trait_def) {
                    _ = try bindScope(gpa, out, scope, name_sym, item_id);
                    _ = try out.type_map.getOrPutValue(gpa, name_sym, item_id);
                }
            },
            .item_const, .item_static => {
                const kw_tok = toks[node];
                var name_tok = kw_tok + 1;
                if (name_tok < tok_tags.len and tok_tags[name_tok] == .kw_mut) name_tok += 1;
                const name_sym = if (name_tok < tok_tags.len)
                    try ws.interner.intern(gpa, tokText(src, lexed, name_tok))
                else
                    SymId.empty;
                const item_id = try addItem(gpa, out, .{
                    .kind = if (tags[node] == .item_const) .const_def else .static_def,
                    .name = name_sym,
                    .scope = scope,
                    .owner_type = owner_type,
                    .trait_name = trait_name,
                    .file_id = file_id,
                    .ast_node = node,
                    .resolved = true,
                });
                if (name_sym != .empty) {
                    if (owner_type != .empty) {
                        try out.assoc_consts.put(gpa, .{ .owner_type = owner_type, .method_name = name_sym }, item_id);
                    } else {
                        _ = try bindScope(gpa, out, scope, name_sym, item_id);
                        _ = try out.const_map.getOrPutValue(gpa, name_sym, item_id);
                    }
                }
            },
            .item_mod => {
                const kw_tok = toks[node];
                const name_tok = if (kw_tok + 1 < tok_tags.len) kw_tok + 1 else kw_tok;
                const name_sym = try ws.interner.intern(gpa, tokText(src, lexed, name_tok));
                const mod_scope: ScopeId = if (rhss[node] == parser.null_node) blk: {
                    if (ws.lookupModFile(file_id, node)) |child_fid| {
                        break :blk out.file_scopes.items[child_fid];
                    }
                    const s = out.scope_count;
                    out.scope_count += 1;
                    break :blk s;
                } else blk: {
                    const s = out.scope_count;
                    out.scope_count += 1;
                    break :blk s;
                };
                const item_id = try addItem(gpa, out, .{
                    .kind = .module,
                    .name = name_sym,
                    .scope = scope,
                    .owner_type = .empty,
                    .trait_name = .empty,
                    .file_id = file_id,
                    .ast_node = node,
                    .resolved = true,
                });
                try out.scope_parent.put(gpa, mod_scope, scope);
                try out.mod_scopes.put(gpa, item_id, mod_scope);
                _ = try bindScope(gpa, out, scope, name_sym, item_id);
                // Inline module `mod foo { ... }` has rhs != null_node.
                if (rhss[node] != parser.null_node) {
                    const sub_items = ast.extra_data.items[lhss[node]..rhss[node]];
                    try collectItems(gpa, ws, out, dirty_imports, file_id, mod_scope, .empty, .empty, false, sub_items);
                }
            },
            .item_extern_crate => {
                const name_tok = lhss[node];
                const name_sym = try ws.interner.intern(gpa, tokText(src, lexed, name_tok));
                const item_id = try addItem(gpa, out, .{
                    .kind = .extern_crate,
                    .name = name_sym,
                    .scope = scope,
                    .owner_type = .empty,
                    .trait_name = .empty,
                    .file_id = file_id,
                    .ast_node = node,
                    .resolved = false,
                });
                try dirty_imports.append(gpa, item_id);
            },
            .item_use => {
                const item_id = try addItem(gpa, out, .{
                    .kind = .use_import,
                    .name = .empty,
                    .scope = scope,
                    .owner_type = .empty,
                    .trait_name = .empty,
                    .file_id = file_id,
                    .ast_node = node,
                    .resolved = false,
                });
                try dirty_imports.append(gpa, item_id);
            },
            .item_foreign_mod => {
                const sub_items = ast.extra_data.items[lhss[node]..rhss[node]];
                try collectItems(gpa, ws, out, dirty_imports, file_id, scope, .empty, .empty, false, sub_items);
            },
            else => {},
        }
    }
}

/// Detects blanket reference trait impls like `impl<'a, M: Matcher> Matcher for &'a M`
/// where the self type is a reference to a generic type parameter declared on the `impl`.
fn isRefBlanketImpl(
    ws: *const workspace.Workspace,
    file_id: FileId,
    impl_node: NodeIndex,
    self_ty_node: NodeIndex,
    self_sym: SymId,
) bool {
    if (self_ty_node == parser.null_node or self_sym == .empty) return false;
    const ast = &ws.files.items(.ast)[file_id];
    if (ast.nodes.items(.tag)[self_ty_node] != .ty_ref) return false;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tok_tags = lexed.tokens.items(.tag);
    const impl_tok = ast.nodes.items(.main_tok)[impl_node];
    if (impl_tok + 1 >= tok_tags.len or tok_tags[impl_tok + 1] != .lt) return false;
    const self_name = ws.interner.get(self_sym);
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
                    if (t > 0 and (tok_tags[t - 1] == .lt or tok_tags[t - 1] == .comma)) return true;
                }
            },
        }
    }
    return false;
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

const UseDestination = union(enum) {
    module: struct { out: *ResolveResult, item: ItemId },
    block: struct { aliases: *UseAliases, enum_globs: *std.ArrayListUnmanaged(ItemId) },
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
    const src = ws.files.items(.src)[file_id];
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
            const sym = try ws.interner.intern(gpa, tokText(src, lexed, t));
            if (is_root and t == first) {
                const cid = ws.files.items(.crate_id)[file_id];
                const start = ws.crates.items(.dep_start)[cid];
                const len = ws.crates.items(.dep_len)[cid];
                // Cargo aliases are local to the importing crate.
                var found_dep = false;
                for (ws.crate_dep_edges.items[start..][0..len]) |edge| {
                    if (edge.alias != sym) continue;
                    const root = ws.crates.items(.root_file)[edge.to];
                    if (root >= out.file_scopes.items.len) {
                        status.all_resolved = false;
                        return status;
                    }
                    cur_scope = out.file_scopes.items[root];
                    found_dep = true;
                    break;
                }
                if (found_dep) continue;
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
                if (out.crate_scopes.get(sym)) |cs| {
                    cur_scope = cs;
                    continue;
                }
                if (out.lookupType(sym)) |ti| {
                    if (out.items.items(.kind)[ti] == .enum_def) {
                        cur_enum_item = ti;
                        continue;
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
        var idx = out.scope_tail.get(source);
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
        const orig_sym = try ws.interner.intern(gpa, tokText(src, lexed, oid));
        const bind_sym = if (alias_ident) |aid|
            try ws.interner.intern(gpa, tokText(src, lexed, aid))
        else
            orig_sym;
        const target = out.lookupInScope(cur_scope orelse dest_scope, orig_sym) orelse
            (if (cur_scope == null) out.lookupInScope(0, orig_sym) else null) orelse {
            status.all_resolved = false;
            return status;
        };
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
) Allocator.Error!UseResolveStatus {
    const ast = &ws.files.items(.ast)[file_id];
    const start_tok = ast.nodes.items(.lhs)[node];
    const end_tok = ast.nodes.items(.rhs)[node];
    return resolveUseTree(gpa, ws, out, file_id, scope, null, true, start_tok, end_tok, .{ .module = .{ .out = out, .item = item_id } });
}

fn extractTypeHeadSym(gpa: Allocator, ws: *workspace.Workspace, file_id: FileId, ty_node: NodeIndex) Allocator.Error!SymId {
    if (ty_node == parser.null_node) return .empty;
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
                return ws.interner.intern(gpa, tokText(src, lexed, id_tok));
            }
            return .empty;
        },
        .ty_ref, .ty_ptr, .ty_paren => return extractTypeHeadSym(gpa, ws, file_id, lhss[ty_node]),
        else => return .empty,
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
        const tail = try out.scope_tail.getOrPut(gpa, scope);
        const previous = if (tail.found_existing) tail.value_ptr.* else null;
        tail.value_ptr.* = @intCast(out.scope_entries.len);
        try out.scope_entries.append(gpa, .{ .scope = scope, .name = name, .item = item, .previous = previous });
        return true;
    }
    return false;
}

fn kahnTopoSort(
    gpa: Allocator,
    n_items: usize,
    edges: []const DepEdge,
    out_order: *std.ArrayListUnmanaged(ItemId),
) Allocator.Error!void {
    out_order.clearRetainingCapacity();
    if (n_items == 0) return;
    try out_order.ensureTotalCapacity(gpa, n_items);

    const in_degree = try gpa.alloc(u32, n_items);
    defer gpa.free(in_degree);
    @memset(in_degree, 0);

    // Compact CSR adjacency list (`head[u]` + `next[e]`).
    const head = try gpa.alloc(u32, n_items);
    defer gpa.free(head);
    @memset(head, NONE);

    const next = try gpa.alloc(u32, edges.len);
    defer gpa.free(next);

    for (edges, 0..) |e, idx| {
        const ei: u32 = @intCast(idx);
        next[ei] = head[e.from];
        head[e.from] = ei;
        in_degree[e.to] += 1;
    }

    // Kahn emits in FIFO order, so the output itself holds the pending queue.

    for (0..n_items) |i| {
        if (in_degree[i] == 0) {
            out_order.appendAssumeCapacity(@intCast(i));
        }
    }

    var q_head: usize = 0;
    while (q_head < out_order.items.len) : (q_head += 1) {
        const u = out_order.items[q_head];
        var e = head[u];
        while (e != NONE) : (e = next[e]) {
            const v = edges[e].to;
            in_degree[v] -= 1;
            if (in_degree[v] == 0) {
                out_order.appendAssumeCapacity(v);
            }
        }
    }

    // Break any residual cycles deterministically so every item is scheduled.
    if (out_order.items.len < n_items) {
        for (0..n_items) |i| {
            if (in_degree[i] > 0) {
                out_order.appendAssumeCapacity(@intCast(i));
            }
        }
    }
}

pub inline fn tokText(src: []const u8, lexed: *const lexer.LexResult, tok_idx: u32) []const u8 {
    if (tok_idx >= lexed.tokens.len) return "";
    return lexed.slice(src, tok_idx);
}
