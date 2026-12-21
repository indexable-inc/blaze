const std = @import("std");
const Allocator = std.mem.Allocator;
const cas = @import("../../cas.zig");
const pool_api = @import("../../fast/work_pool.zig");
const lexer = @import("../../front/lexer.zig");
const parser = @import("../../front/parser/mod.zig");
const macro = @import("../../front/macro/mod.zig");
const FileId = @import("mod.zig").FileId;
const NONE = @import("mod.zig").NONE;
const SourceFileRow = @import("mod.zig").SourceFileRow;
const Workspace = @import("mod.zig").Workspace;
const loadDiskChildren = @import("discovery.zig").loadDiskChildren;
const linkBatchChildren = @import("discovery.zig").linkBatchChildren;
const hasMacroAttr = @import("cache.zig").hasMacroAttr;

pub fn parseExpanded(alloc: Allocator, row: SourceFileRow, src: []u8, cfg: macro.CfgEnv, hash: bool) !SourceFileRow {
    const lexed = try lexer.lex(alloc, src);
    const ast = try parser.parseWithCfg(alloc, src, &lexed.tokens, &cfg);
    return .{
        .path = row.path,
        .crate_id = row.crate_id,
        .src = src,
        .lexed = lexed,
        .ast = ast,
        .content_id = if (hash) cas.hashDomain("blaze.src.v1", src) else cas.zero_id,
        .owns_src = true,
        .batch_owned = true,
    };
}

pub fn commitExpanded(ws: *Workspace, gpa: Allocator, tmp: Allocator, i: usize, next: SourceFileRow) !void {
    const row = ws.files.get(i);
    const ast = next.ast;
    const lexed = next.lexed;
    const src = next.src;
    // Node indices can shift. Resolve old links by module name before replacing them.
    var children: std.StringHashMapUnmanaged(FileId) = .empty;
    const prefix = @as(u64, i) << 32;
    for (row.ast.rootItems()) |node| {
        const child = ws.lookupModFile(@intCast(i), node) orelse continue;
        const name = row.lexed.slice(row.src, row.ast.nodes.items(.main_tok)[node] + 1);
        try children.put(tmp, name, child);
        _ = ws.mod_files.remove(prefix | node);
    }
    for (ast.rootItems()) |node| {
        if (ast.nodes.items(.tag)[node] != .item_mod or ast.nodes.items(.rhs)[node] != parser.null_node) continue;
        if (ast.cfg_disabled_nodes.contains(node) or (!ws.include_tests and ast.cfg_test_nodes.contains(node))) continue;
        const name = lexed.slice(src, ast.nodes.items(.main_tok)[node] + 1);
        if (children.get(name)) |child| try ws.mod_files.put(gpa, prefix | node, child);
    }
    if (!row.batch_owned) {
        ws.files.items(.origins)[i].deinit(gpa);
        ws.files.items(.ast)[i].deinit(gpa);
        ws.files.items(.lexed)[i].deinit(gpa);
        if (row.owns_src) gpa.free(row.src);
    }
    ws.files.set(i, next);
}

pub const ModuleSource = union(enum) {
    disk: std.Io,
    batch: struct { paths: []const FileId, io: std.Io, jobs: u32 },

    pub fn discover(self: ModuleSource, ws: *Workspace, gpa: Allocator, tmp: Allocator, id: FileId, root: bool, depth: u32, cfg: macro.CfgEnv) !void {
        switch (self) {
            .disk => |io| try loadDiskChildren(ws, gpa, io, id, root, depth, cfg),
            .batch => |paths| try linkBatchChildren(ws, gpa, tmp, id, paths.paths),
        }
    }
};

pub fn mayExpand(row: SourceFileRow, scope: *macro.MacroEngine) bool {
    const tags = row.lexed.tokens.items(.tag);
    var pos: usize = 1;
    while (std.mem.findScalarPos(u8, std.mem.sliceAsBytes(tags), pos, @backingInt(lexer.TokenTag.bang))) |i| {
        pos = i + 1;
        if (!tags[i - 1].isIdentLike()) continue;
        if (i + 1 >= tags.len or !macro.isOpenDelim(tags[i + 1])) continue;
        if (scope.findDefIndex(row.lexed.slice(row.src, i - 1)) != null) return true;
    }
    return false;
}

pub fn rootLimit(ws: *const Workspace, alloc: Allocator, root: FileId) !?u32 {
    if (root == NONE) return null;
    const row = ws.files.get(root);
    return try macro.recursionLimit(alloc, row.src, &row.lexed.tokens);
}

pub fn expandModuleTree(ws: *Workspace, gpa: Allocator, source: ModuleSource, root: FileId, cfg: macro.CfgEnv) !void {
    var tree = ExpansionTree{ .limit = try rootLimit(ws, gpa, root), .ws = ws, .gpa = gpa, .source = source, .cfg = cfg, .scope = macro.MacroEngine.init(gpa) };
    defer tree.scope.deinit();
    tree.scope.edition = ws.crateEdition(ws.files.items(.crate_id)[root]);
    tree.exports = macro.MacroEngine.init(gpa);
    defer tree.exports.deinit();
    tree.exports.edition = tree.scope.edition;
    defer if (tree.pool) |lease| lease.release();
    try tree.indexImports(root);
    try tree.visit(root, 0, null);
}

const ExpansionTree = struct {
    ws: *Workspace,
    gpa: Allocator,
    source: ModuleSource,
    cfg: macro.CfgEnv,
    limit: ?u32,
    scope: macro.MacroEngine,
    exports: macro.MacroEngine = undefined,
    imports: std.AutoHashMapUnmanaged(FileId, std.ArrayList(macro.MacroDef)) = .empty,
    ancestors: [129]FileId = undefined,
    pool: ?pool_api.SharedPoolLease = null,

    const Module = struct {
        parent: FileId,
        children: std.StringHashMapUnmanaged(FileId) = .empty,
        declarations: std.StringHashMapUnmanaged(parser.NodeIndex) = .empty,
    };
    const Modules = std.AutoHashMapUnmanaged(FileId, Module);

    // Textual scope is ordered. Path imports can refer to a later sibling, so
    // resolve them over the linked, cfg-filtered tree before scheduling workers.
    fn indexImports(self: *ExpansionTree, root: FileId) !void {
        const a = self.scope.arena.allocator();
        var modules: Modules = .empty;
        var files: std.ArrayList(FileId) = .empty;
        try files.append(a, root);
        try modules.put(a, root, .{ .parent = NONE });
        var i: usize = 0;
        while (i < files.items.len) : (i += 1) {
            const id = files.items[i];
            const row = self.ws.files.get(id);
            if (row.ast.cfg_disabled_nodes.contains(0)) continue;
            for (row.ast.rootItems()) |node| {
                if (row.ast.cfg_disabled_nodes.contains(node) or (!self.ws.include_tests and row.ast.cfg_test_nodes.contains(node))) continue;
                const kw = row.ast.nodes.items(.main_tok)[node];
                switch (row.ast.nodes.items(.tag)[node]) {
                    .item_mod => {
                        const child = self.ws.lookupModFile(id, node) orelse continue;
                        if (self.ws.files.items(.crate_id)[child] != row.crate_id) continue;
                        try modules.getPtr(id).?.children.put(a, row.lexed.slice(row.src, kw + 1), child);
                        if (!modules.contains(child)) {
                            try modules.put(a, child, .{ .parent = id });
                            try files.append(a, child);
                        }
                    },
                    .item_macro_rules => {
                        const name = kw + @as(u32, if (row.lexed.tokens.items(.tag)[kw] == .kw_macro_rules) 2 else 1);
                        if (name >= row.lexed.tokens.len) continue;
                        try modules.getPtr(id).?.declarations.put(a, row.lexed.slice(row.src, name), node);
                        self.exports.input_origins = row.origins;
                        if (hasMacroAttr(row, kw, "macro_export"))
                            try self.exports.registerDeclaration(row.src, &row.lexed.tokens, kw, row.ast.nodes.items(.rhs)[node]);
                    },
                    else => {},
                }
            }
        }
        for (files.items) |id| {
            const row = self.ws.files.get(id);
            if (row.ast.cfg_disabled_nodes.contains(0)) continue;
            for (row.ast.rootItems()) |node| {
                if (row.ast.nodes.items(.tag)[node] != .item_use) continue;
                if (row.ast.cfg_disabled_nodes.contains(node) or (!self.ws.include_tests and row.ast.cfg_test_nodes.contains(node))) continue;
                const start = row.ast.nodes.items(.lhs)[node];
                const end = row.ast.nodes.items(.rhs)[node];
                if (start + 1 >= end) continue;
                const tags = row.lexed.tokens.items(.tag);
                const base = if (tags[start] == .kw_super or tags[start] == .kw_self) id else root;
                try self.bindUse(&modules, id, base, start, end, 0);
            }
        }
    }

    fn bindUse(self: *ExpansionTree, modules: *const Modules, id: FileId, base: FileId, start: u32, end: u32, depth: u32) !void {
        if (depth >= self.ancestors.len) return error.ModuleDepthExceeded;
        const row = self.ws.files.get(id);
        const tags = row.lexed.tokens.items(.tag);
        var owner = base;
        var i = start;
        while (i < end) : (i += 1) {
            if (tags[i] == .l_brace) {
                var level: usize = 0;
                var first = i + 1;
                for (first..end) |j| {
                    if (level == 0 and (tags[j] == .comma or tags[j] == .r_brace)) {
                        try self.bindUse(modules, id, owner, first, @intCast(j), depth + 1);
                        if (tags[j] == .r_brace) break;
                        first = @intCast(j + 1);
                    } else if (tags[j] == .l_brace) level += 1 else if (tags[j] == .r_brace) level -= 1;
                }
                return;
            }
            const module = modules.getPtr(owner) orelse return;
            const name = row.lexed.slice(row.src, i);
            if (i + 1 < end and tags[i + 1] == .colon_colon) {
                owner = switch (tags[i]) {
                    .kw_crate, .kw_self => owner,
                    .kw_super => module.parent,
                    else => module.children.get(name) orelse return,
                };
                i += 1;
                continue;
            }
            const alias = if (i + 2 < end and tags[i + 1] == .kw_as) row.lexed.slice(row.src, i + 2) else name;
            var def = if (module.parent == NONE and self.exports.findDefIndex(name) != null)
                self.exports.defs.items[self.exports.findDefIndex(name).?]
            else blk: {
                const node = module.declarations.get(name) orelse return;
                if (owner == id and std.mem.eql(u8, alias, name)) return;
                const decl = self.ws.files.get(owner);
                const mark = self.scope.defs.items.len;
                self.scope.input_origins = decl.origins;
                try self.scope.registerDeclaration(decl.src, &decl.lexed.tokens, decl.ast.nodes.items(.main_tok)[node], decl.ast.nodes.items(.rhs)[node]);
                if (self.scope.defs.items.len == mark) return;
                break :blk self.scope.defs.pop().?;
            };
            def.name = alias;
            const a = self.scope.arena.allocator();
            const entry = try self.imports.getOrPut(a, id);
            if (!entry.found_existing) entry.value_ptr.* = .empty;
            try entry.value_ptr.append(a, def);
            return;
        }
    }

    fn needsExpansion(self: *ExpansionTree, id: FileId) bool {
        return self.imports.contains(id) or mayExpand(self.ws.files.get(id), &self.exports) or mayExpand(self.ws.files.get(id), &self.scope);
    }

    const Child = struct {
        id: FileId,
        input: []const u8,
        result: ParsedFileSlot = .{},
    };
    const Tasks = struct {
        tree: *ExpansionTree,
        children: []*Child,
        fn work(self: *Tasks, i: usize, w: *pool_api.WorkerCtx) void {
            const child = self.children[i];
            child.result.row = self.tree.expand(child.id, w.worker_id) catch |err| {
                child.result.failure = err;
                return;
            };
        }
    };

    fn expand(self: *ExpansionTree, id: FileId, worker: usize) !?SourceFileRow {
        const row = self.ws.files.get(id);
        // Disk jobs use the loader's thread-safe ArenaAllocator over smp_allocator.
        const alloc = switch (self.source) {
            .disk => self.gpa,
            .batch => self.ws.shards[worker].allocator(),
        };
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        const inherited = if (self.imports.get(id)) |defs| try std.mem.concat(scratch.allocator(), macro.MacroDef, &.{ self.scope.defs.items, defs.items }) else self.scope.defs.items;
        const a = scratch.allocator();
        // The qualified expansion pass resolves identifiers through imports and
        // treats kw_crate as the engine's local scope. Present our crate as an
        // import on a temporary token view, keeping source locations intact.
        const Origins = @import("../../front/edition.zig").Origins;
        var first: Origins = .{};
        var last: Origins = .{};
        var qualified: ?[]u8 = null;
        if (self.exports.defs.items.len != 0 and mayExpand(row, &self.exports)) {
            var tokens = try row.lexed.tokens.clone(a);
            const tags = tokens.items(.tag);
            for (tags, 0..) |tag, i| {
                if (tag == .kw_crate and i + 3 < tags.len and tags[i + 1] == .colon_colon and tags[i + 3] == .bang) tags[i] = .ident;
            }
            qualified = try macro.MacroEngine.expandLexed(a, row.src, &tokens, &self.cfg, .{ .max_depth = self.limit, .edition = self.scope.edition, .input_origins = row.origins, .origins = &first, .imports = &.{.{ .alias = "crate", .package_name = "crate", .engine = &self.exports }} });
        }
        const text = qualified orelse row.src;
        const lexed = if (qualified != null) try lexer.lex(a, text) else row.lexed;
        const local = try macro.MacroEngine.expandLexed(a, text, &lexed.tokens, &self.cfg, .{ .max_depth = self.limit, .edition = self.scope.edition, .input_origins = if (qualified != null) first else row.origins, .origins = &last, .inherited = inherited, .file_path = self.ws.interner.get(row.path) });
        const src = local orelse qualified orelse return null;
        var next = try parseExpanded(alloc, row, try alloc.dupe(u8, src), self.cfg, self.ws.compute_content_hashes);
        next.origins.runs = try (if (local != null) last else first).runs.clone(alloc);
        return next;
    }

    // Plan across module boundaries while the visible prefix is unchanged.
    // Declaration and macro_use barriers are resolved only by the ordered walk.
    const Plan = std.array_hash_map.Auto(FileId, Child);
    fn collect(self: *ExpansionTree, plan: *Plan, tmp: Allocator, row_id: FileId, nodes: []const parser.NodeIndex, depth: u32) Allocator.Error!void {
        if (depth >= self.ancestors.len) return;
        const row = self.ws.files.get(row_id);
        for (nodes) |node| {
            if (row.ast.cfg_disabled_nodes.contains(node) or (!self.ws.include_tests and row.ast.cfg_test_nodes.contains(node))) continue;
            if (row.ast.nodes.items(.tag)[node] == .item_macro_rules) break;
            if (row.ast.nodes.items(.tag)[node] != .item_mod) continue;
            const id = self.ws.lookupModFile(row_id, node) orelse continue;
            const child = self.ws.files.get(id);
            if (child.crate_id != row.crate_id) continue;
            const entry = try plan.getOrPut(tmp, id);
            if (!entry.found_existing) {
                entry.value_ptr.* = .{ .id = id, .input = child.src };
                try self.collect(plan, tmp, id, child.ast.rootItems(), depth + 1);
            }
            if (hasMacroAttr(row, row.ast.nodes.items(.main_tok)[node], "macro_use")) break;
        }
    }

    fn run(self: *ExpansionTree, plan: *Plan, tmp: Allocator) !void {
        var jobs: std.ArrayListUnmanaged(*Child) = .empty;
        for (plan.values()) |*child| {
            if (self.needsExpansion(child.id)) try jobs.append(tmp, child);
        }
        if (jobs.items.len == 0) return;
        // Small disk waves already overlap other crates in the loader.
        // Run them on the caller to avoid starting a nested pool.
        var bytes: usize = 0;
        for (jobs.items) |child| bytes += child.input.len;
        if (jobs.items.len == 1 or (self.source == .disk and bytes < 32 * 1024)) {
            for (jobs.items) |child| {
                child.result.row = self.expand(child.id, 0) catch |err| {
                    child.result.failure = err;
                    continue;
                };
            }
            return;
        }
        // Disk expansion runs inside the loader pool. Reacquiring its shared
        // lease would deadlock. Bound the nested pool by available file work.
        if (self.pool == null) self.pool = switch (self.source) {
            .disk => |io| try pool_api.acquirePool(io, @intCast(@min(18, jobs.items.len))),
            .batch => |b| try pool_api.acquirePool(b.io, b.jobs),
        };
        // Publish by FileId in visit, independent of dispatch order.
        std.mem.sortUnstable(*Child, jobs.items, {}, struct {
            fn larger(_: void, l: *Child, r: *Child) bool {
                return l.input.len > r.input.len;
            }
        }.larger);
        var tasks = Tasks{ .tree = self, .children = jobs.items };
        self.pool.?.pool.parallelForSteal(jobs.items.len, &tasks, Tasks.work);
    }

    fn visit(self: *ExpansionTree, id: FileId, depth: u32, inherited: ?*Plan) anyerror!void {
        if (depth >= self.ancestors.len) return error.ModuleDepthExceeded;
        if (std.mem.indexOfScalar(FileId, self.ancestors[0..depth], id) != null) return error.ModuleCycle;
        self.ancestors[depth] = id;
        var arena = std.heap.ArenaAllocator.init(self.gpa);
        defer arena.deinit();
        const tmp = arena.allocator();
        var plan = inherited;
        if (self.exports.defs.items.len != 0 or self.scope.defs.items.len != 0 or self.imports.contains(id)) {
            const slot = if (plan) |p| p.getPtr(id) else null;
            // Generated modules and aliases can change the input after planning.
            const next = if (slot != null and slot.?.input.ptr == self.ws.files.items(.src)[id].ptr) blk: {
                if (slot.?.result.failure) |err| return err;
                break :blk slot.?.result.row;
            } else if (self.needsExpansion(id)) try self.expand(id, 0) else null;
            if (next) |expanded| {
                try commitExpanded(self.ws, self.gpa, tmp, id, expanded);
                try self.source.discover(self.ws, self.gpa, tmp, id, false, depth, self.cfg);
            }
        }
        const row = self.ws.files.get(id);
        const nodes = row.ast.rootItems();
        var local: Plan = .empty;
        for (nodes, 0..) |node, i| {
            const tag = row.ast.nodes.items(.tag)[node];
            if (tag != .item_mod and tag != .item_macro_rules) continue;
            if (row.ast.cfg_disabled_nodes.contains(node) or (!self.ws.include_tests and row.ast.cfg_test_nodes.contains(node))) continue;
            const kw = row.ast.nodes.items(.main_tok)[node];
            if (tag == .item_macro_rules) {
                self.scope.input_origins = row.origins;
                try self.scope.registerDeclaration(row.src, &row.lexed.tokens, kw, row.ast.nodes.items(.rhs)[node]);
                plan = null;
            } else if (self.ws.lookupModFile(id, node)) |child| {
                if (self.ws.files.items(.crate_id)[child] != row.crate_id) continue;
                const mark = self.scope.defs.items.len;
                if (plan == null and mark != 0) {
                    local.clearRetainingCapacity();
                    try self.collect(&local, tmp, id, nodes[i..], depth + 1);
                    try self.run(&local, tmp);
                    plan = &local;
                }
                try self.visit(child, depth + 1, plan);
                if (hasMacroAttr(row, kw, "macro_use")) plan = null else self.scope.defs.shrinkRetainingCapacity(mark);
            }
        }
    }
};

pub const ParsedFileSlot = struct {
    compile_error: ?*macro.ExpansionDiagnostic = null,
    row: ?SourceFileRow = null,
    failure: ?anyerror = null,
};
