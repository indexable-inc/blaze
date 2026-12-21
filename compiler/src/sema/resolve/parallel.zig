const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../../front/lexer.zig");
const parser = @import("../../front/parser/mod.zig");
const registry = @import("../../store/registry_store.zig");
const workspace = @import("../workspace/mod.zig");
const pool_api = @import("../../fast/work_pool.zig");
pub const Mode = enum { automatic, serial };
const SymId = @import("scopes.zig").SymId;
const FileId = @import("scopes.zig").FileId;
const NodeIndex = @import("scopes.zig").NodeIndex;
const ItemId = @import("scopes.zig").ItemId;
const ScopeId = @import("scopes.zig").ScopeId;
const NONE = @import("scopes.zig").NONE;
const ItemKind = @import("scopes.zig").ItemKind;
const BlockNode = @import("scopes.zig").BlockNode;
const ResolveResult = @import("scopes.zig").ResolveResult;
const bindScope = @import("scopes.zig").bindScope;
const collectBlockItems = @import("declarations.zig").collectBlockItems;
const collectItems = @import("declarations.zig").collectItems;
const Import = @import("imports.zig").Import;
const tokText = @import("paths.zig").tokText;

pub const LocalName = enum(u32) { empty = 0, _ };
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

pub const Extraction = struct {
    cached: ?*const registry.TraitSummary = null,
    imports: std.ArrayList(Import) = .empty,
    names: std.ArrayList([]const u8) = .empty,
    decls: std.ArrayList(Decl) = .empty,
    named: std.ArrayList(struct { name: LocalName, trait: LocalName, node: NodeIndex, scope: ScopeId }) = .empty,
    impls: std.ArrayList(struct { owner: LocalName, trait: LocalName, blanket: bool, bound: ?LocalName, node: NodeIndex, scope: ScopeId }) = .empty,
    scopes: u32 = 0,
    has_glob: bool = false,
    method_nodes: u32 = 0,
    trait_methods: u32 = 0,
    failure: ?Allocator.Error = null,

    pub fn record(self: *Extraction, a: Allocator, bytes: []const u8) !LocalName {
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
        for (self.named.items) |imp| {
            const scope = if (imp.scope == 0) out.file_scopes.items[fi] else base + (imp.scope - 1);
            const name = ids[@backingInt(imp.name)];
            const index: ResolveResult.WitnessId = @fromBackingInt(@intCast(out.witnesses.items.len));
            try out.witnesses.append(gpa, .{ .name = name, .trait = ids[@backingInt(imp.trait)], .scope = scope, .file = fi, .node = imp.node });
            _ = try out.witness_names.getOrPutValue(gpa, @import("scopes.zig").packScopeKey(scope, name), index);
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
            if (d.impl_node != parser.null_node and ws.files.items(.ast)[fi].named_impls.contains(d.impl_node)) {
                try out.item_by_node.put(gpa, .{ .file = fi, .node = d.node }, item_id);
                continue;
            }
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

pub fn collectWorkspace(gpa: Allocator, ws: *workspace.Workspace, out: *ResolveResult, dirty: *std.ArrayList(Import), mode: Mode) !void {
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
