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
};

pub const MethodKey = struct {
    owner_type: SymId,
    method_name: SymId,
};

pub const ResolveResult = struct {
    items: std.MultiArrayList(ItemRow) = .{},
    scope_entries: std.MultiArrayList(ScopeEntry) = .{},
    /// Packed `(scope_id << 32) | sym_id` -> `ItemId`
    scope_map: std.AutoHashMapUnmanaged(u64, ItemId) = .empty,
    /// `(owner_type, method_name)` -> `ItemId` (covers inherent & trait impl methods)
    method_map: std.AutoHashMapUnmanaged(MethodKey, ItemId) = .empty,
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

    pub fn deinit(self: *ResolveResult, gpa: Allocator) void {
        self.items.deinit(gpa);
        self.scope_entries.deinit(gpa);
        self.scope_map.deinit(gpa);
        self.method_map.deinit(gpa);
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

    const est_items: usize = @max(64, ws.totalItems());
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

    // Reserve scope 0 as the workspace root scope.
    out.scope_count = 1;

    // Phase 1: Collect all items across all parsed files into flat SoA tables.
    const file_count = ws.files.len;
    for (0..file_count) |fi_usize| {
        const fi: FileId = @intCast(fi_usize);
        const file_scope = out.scope_count;
        out.scope_count += 1;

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
            ast_root_items,
        );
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
            if (resolveds[item_id]) continue;
            const kind = kinds[item_id];
            const scope = scopes[item_id];
            const fi = file_ids[item_id];
            const node = ast_nodes[item_id];

            if (kind == .extern_crate) {
                resolveds[item_id] = true;
                try bindScope(gpa, &out, scope, names[item_id], item_id);
                progress = true;
            } else if (kind == .use_import) {
                const imported = try resolveUseNode(gpa, ws, &out, fi, scope, node, item_id);
                if (imported) {
                    resolveds[item_id] = true;
                    progress = true;
                } else {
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

fn collectItems(
    gpa: Allocator,
    ws: *workspace.Workspace,
    out: *ResolveResult,
    dirty_imports: *std.ArrayListUnmanaged(ItemId),
    file_id: FileId,
    scope: ScopeId,
    owner_type: SymId,
    trait_name: SymId,
    item_nodes: []const NodeIndex,
) Allocator.Error!void {
    for (item_nodes) |node| {
        const ast = &ws.files.items(.ast)[file_id];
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
                if (is_method) {
                    // Inherent impl methods take priority over trait impl methods on name collision.
                    if (trait_name == .empty or !out.method_map.contains(.{ .owner_type = owner_type, .method_name = name_sym })) {
                        try out.method_map.put(gpa, .{ .owner_type = owner_type, .method_name = name_sym }, item_id);
                    }
                } else {
                    try bindScope(gpa, out, scope, name_sym, item_id);
                    try bindScope(gpa, out, 0, name_sym, item_id);
                    if (!out.fn_map.contains(name_sym)) {
                        try out.fn_map.put(gpa, name_sym, item_id);
                    }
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
                try bindScope(gpa, out, scope, name_sym, item_id);
                try bindScope(gpa, out, 0, name_sym, item_id);
                if (!out.type_map.contains(name_sym)) {
                    try out.type_map.put(gpa, name_sym, item_id);
                }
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
                try bindScope(gpa, out, scope, name_sym, item_id);
                try bindScope(gpa, out, 0, name_sym, item_id);
                if (!out.type_map.contains(name_sym)) {
                    try out.type_map.put(gpa, name_sym, item_id);
                }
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
                try bindScope(gpa, out, scope, name_sym, item_id);
                try bindScope(gpa, out, 0, name_sym, item_id);
                if (!out.type_map.contains(name_sym)) {
                    try out.type_map.put(gpa, name_sym, item_id);
                }
            },
            .item_impl => {
                const info = ast.implInfo(node);
                const self_sym = try extractTypeHeadSym(gpa, ws, file_id, info.self_ty);
                const trait_sym = if (info.trait_ty != parser.null_node)
                    try extractTypeHeadSym(gpa, ws, file_id, info.trait_ty)
                else
                    SymId.empty;
                if (self_sym != .empty) {
                    // Copy members slice before recursing (in case interner or extra_data moves, though extra_data is immutable here).
                    const members = info.members;
                    try collectItems(gpa, ws, out, dirty_imports, file_id, scope, self_sym, trait_sym, members);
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
                try bindScope(gpa, out, scope, name_sym, item_id);
                if (owner_type == .empty and !out.type_map.contains(name_sym)) {
                    try out.type_map.put(gpa, name_sym, item_id);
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
                    try bindScope(gpa, out, scope, name_sym, item_id);
                    if (owner_type == .empty and !out.const_map.contains(name_sym)) {
                        try out.const_map.put(gpa, name_sym, item_id);
                    }
                }
            },
            .item_mod => {
                const kw_tok = toks[node];
                const name_tok = if (kw_tok + 1 < tok_tags.len) kw_tok + 1 else kw_tok;
                const name_sym = try ws.interner.intern(gpa, tokText(src, lexed, name_tok));
                const mod_scope = out.scope_count;
                out.scope_count += 1;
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
                try bindScope(gpa, out, scope, name_sym, item_id);
                // Inline module `mod foo { ... }` has rhs != null_node.
                if (rhss[node] != parser.null_node) {
                    const sub_items = ast.extra_data.items[lhss[node]..rhss[node]];
                    try collectItems(gpa, ws, out, dirty_imports, file_id, mod_scope, .empty, .empty, sub_items);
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
                try collectItems(gpa, ws, out, dirty_imports, file_id, scope, .empty, .empty, sub_items);
            },
            else => {},
        }
    }
}

fn resolveUseNode(
    gpa: Allocator,
    ws: *workspace.Workspace,
    out: *ResolveResult,
    file_id: FileId,
    scope: ScopeId,
    node: NodeIndex,
    item_id: ItemId,
) Allocator.Error!bool {
    const ast = &ws.files.items(.ast)[file_id];
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tok_tags = lexed.tokens.items(.tag);
    const start_tok = ast.nodes.items(.lhs)[node];
    const end_tok = ast.nodes.items(.rhs)[node];

    // Extract the final imported identifier (or alias after `as`) from `use a::b::Foo;` / `use a::b::{Foo, Bar};`.
    var last_ident: ?u32 = null;
    var bound_any = false;
    var t = start_tok;
    while (t < end_tok and t < tok_tags.len) : (t += 1) {
        const tag = tok_tags[t];
        if (tag.isIdentLike()) {
            last_ident = t;
        } else if (tag == .comma or tag == .r_brace or tag == .semi) {
            if (last_ident) |id_tok| {
                const sym = try ws.interner.intern(gpa, tokText(src, lexed, id_tok));
                const target = out.lookupInScope(0, sym) orelse item_id;
                try bindScope(gpa, out, scope, sym, target);
                out.items.items(.name)[item_id] = sym;
                bound_any = true;
                last_ident = null;
            }
        }
    }
    if (last_ident) |id_tok| {
        const sym = try ws.interner.intern(gpa, tokText(src, lexed, id_tok));
        const target = out.lookupInScope(0, sym) orelse item_id;
        try bindScope(gpa, out, scope, sym, target);
        out.items.items(.name)[item_id] = sym;
        bound_any = true;
    }
    return bound_any;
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

fn bindScope(gpa: Allocator, out: *ResolveResult, scope: ScopeId, name: SymId, item: ItemId) Allocator.Error!void {
    if (name == .empty) return;
    const key = packScopeKey(scope, name);
    if (!out.scope_map.contains(key)) {
        try out.scope_map.put(gpa, key, item);
        try out.scope_entries.append(gpa, .{ .scope = scope, .name = name, .item = item });
    }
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

    // Compact CSR adjacency list (`head[u]` + `next[e]` + `to[e]`).
    const head = try gpa.alloc(u32, n_items);
    defer gpa.free(head);
    @memset(head, NONE);

    const next = try gpa.alloc(u32, edges.len);
    defer gpa.free(next);
    const to = try gpa.alloc(ItemId, edges.len);
    defer gpa.free(to);

    for (edges, 0..) |e, idx| {
        const ei: u32 = @intCast(idx);
        to[ei] = e.to;
        next[ei] = head[e.from];
        head[e.from] = ei;
        in_degree[e.to] += 1;
    }

    var queue: std.ArrayListUnmanaged(ItemId) = .empty;
    defer queue.deinit(gpa);
    try queue.ensureTotalCapacity(gpa, n_items);

    for (0..n_items) |i| {
        if (in_degree[i] == 0) {
            queue.appendAssumeCapacity(@intCast(i));
        }
    }

    var q_head: usize = 0;
    while (q_head < queue.items.len) : (q_head += 1) {
        const u = queue.items[q_head];
        out_order.appendAssumeCapacity(u);
        var e = head[u];
        while (e != NONE) : (e = next[e]) {
            const v = to[e];
            in_degree[v] -= 1;
            if (in_degree[v] == 0) {
                queue.appendAssumeCapacity(v);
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
