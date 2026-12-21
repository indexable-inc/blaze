const std = @import("std");
const Allocator = std.mem.Allocator;
const parser = @import("../../front/parser/mod.zig");
const ti = @import("../trait_index.zig");
const workspace = @import("../workspace/mod.zig");
const resolveWorkspace = @import("mod.zig").resolveWorkspace;
const SymId = @import("scopes.zig").SymId;
const FileId = @import("scopes.zig").FileId;
const ItemId = @import("scopes.zig").ItemId;
const TraitImplRow = @import("scopes.zig").TraitImplRow;
const ResolveResult = @import("scopes.zig").ResolveResult;
const selfParamToken = @import("declarations.zig").selfParamToken;
const tokText = @import("paths.zig").tokText;

pub fn virtualSignature(ws: *const workspace.Workspace, file: FileId, name: u32) bool {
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

pub fn inheritMethods(gpa: Allocator, ws: *const workspace.Workspace, out: *ResolveResult, trait: ItemId) Allocator.Error!void {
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

// Compact representations have no ItemId in a source-only workspace.
// For loaded Rust layouts compare the actual declaration, including reexports.
pub const LanguageItem = enum {
    Vec,
    Option,
    Result,

    const Path = struct { crate: []const u8, module: []const u8, head: ti.Head };
    const paths = std.EnumArray(LanguageItem, Path).init(.{
        .Vec = .{ .crate = "alloc", .module = "vec", .head = .vec },
        .Option = .{ .crate = "core", .module = "option", .head = .option },
        .Result = .{ .crate = "core", .module = "result", .head = .result },
    });

    pub fn declaration(item: LanguageItem, ws: *const workspace.Workspace, res: *const ResolveResult, file: FileId) ?ItemId {
        const path = paths.get(item);
        const crate = ws.interner.lookup(path.crate) orelse return null;
        const scope = res.externalScope(ws, file, crate) orelse return null;
        const module = res.lookupInScope(scope, ws.interner.lookup(path.module) orelse return null) orelse return null;
        const nested = res.mod_scopes.get(module) orelse return null;
        const decl = res.scopedType(nested, ws.interner.lookup(@tagName(item)) orelse return null) orelse return null;
        return res.nominalOwner(decl);
    }
};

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
            if (row.nominal_owner != null) break :blk .nominal;
            if (std.meta.stringToEnum(LanguageItem, name)) |item| break :blk LanguageItem.paths.get(item).head;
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

pub fn buildTraitIndex(gpa: Allocator, ws: *const workspace.Workspace, out: *ResolveResult) !void {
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
