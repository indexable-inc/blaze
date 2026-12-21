//! Collect declarations, settle imports, then index methods by resolved owner.

const std = @import("std");
const Allocator = std.mem.Allocator;
const frontier = @import("../../l1_frontier.zig");
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
pub const SymId = @import("scopes.zig").SymId;
pub const FileId = @import("scopes.zig").FileId;
pub const NodeIndex = @import("scopes.zig").NodeIndex;
pub const Intrinsic = @import("scopes.zig").Intrinsic;
pub const ItemId = @import("scopes.zig").ItemId;
pub const ScopeId = @import("scopes.zig").ScopeId;
pub const HostType = @import("scopes.zig").HostType;
pub const NONE = @import("scopes.zig").NONE;
pub const ItemKind = @import("scopes.zig").ItemKind;
pub const ItemFlags = @import("scopes.zig").ItemFlags;
pub const ItemRow = @import("scopes.zig").ItemRow;
pub const ScopeEntry = @import("scopes.zig").ScopeEntry;
pub const MethodKey = @import("scopes.zig").MethodKey;
pub const BlanketDefault = @import("scopes.zig").BlanketDefault;
pub const TraitImplRow = @import("scopes.zig").TraitImplRow;
pub const TestEntry = @import("scopes.zig").TestEntry;
pub const BlockNode = @import("scopes.zig").BlockNode;
pub const ResolveResult = @import("scopes.zig").ResolveResult;
const packScopeKey = @import("scopes.zig").packScopeKey;
const addItem = @import("scopes.zig").addItem;
const kahnTopoSort = @import("scopes.zig").kahnTopoSort;
const collectWorkspace = @import("parallel.zig").collectWorkspace;
const Import = @import("imports.zig").Import;
const settleImports = @import("imports.zig").settleImports;
pub const UseTarget = @import("imports.zig").UseTarget;
pub const UseAliases = @import("imports.zig").UseAliases;
pub const collectBlockUse = @import("imports.zig").collectBlockUse;
pub const neon_lanes = @import("imports.zig").neon_lanes;
pub const NeonType = @import("imports.zig").NeonType;
pub const NeonIntrinsic = @import("imports.zig").NeonIntrinsic;
const resolveAliases = @import("paths.zig").resolveAliases;
pub const io_error_owner = @import("paths.zig").io_error_owner;
const ImplOwner = @import("paths.zig").ImplOwner;
const implPath = @import("paths.zig").implPath;
const implOwner = @import("paths.zig").implOwner;
pub const extractTypeHead = @import("paths.zig").extractTypeHead;
pub const tokText = @import("paths.zig").tokText;
const inheritMethods = @import("traits.zig").inheritMethods;
const buildTraitIndex = @import("traits.zig").buildTraitIndex;

pub fn resolveWorkspace(gpa: Allocator, ws: *workspace.Workspace) !ResolveResult {
    return resolveWithMode(gpa, ws, .automatic);
}

pub fn resolveWorkspaceSerial(gpa: Allocator, ws: *workspace.Workspace) !ResolveResult {
    return resolveWithMode(gpa, ws, .serial);
}

const Mode = @import("parallel.zig").Mode;

fn resolveWithMode(gpa: Allocator, ws: *workspace.Workspace, mode: Mode) !ResolveResult {
    try workspace.sysroot_loader.attachLibrary(gpa, ws);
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

    // Keep an explicitly loaded core crate authoritative.
    if (ws.library_file) |file| {
        const core = try ws.interner.intern(gpa, "core");
        _ = try out.crate_scopes.getOrPutValue(gpa, core, out.file_scopes.items[file]);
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

    try settleImports(gpa, ws, &out, &dirty_imports);
    try resolveAliases(gpa, ws, &out);
    const kinds = out.items.items(.kind);
    const names = out.items.items(.name);
    const scopes = out.items.items(.scope);
    const file_ids = out.items.items(.file_id);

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
    const sysroot = workspace.sysroot_loader.findSysrootCrate(ws);
    for (kinds, 0..) |kind, id| {
        if (kinds.len - id > 8 and (kinds[id + 8] == .method_def or kinds[id + 8] == .const_def))
            frontier.prefetchRead(&ws.files.items(.ast)[file_ids[id + 8]]);
        if ((kind != .method_def and kind != .const_def) or out.items.items(.flags)[id].is_blanket) continue;
        const node = out.items.items(.impl_node)[id];
        if (node == parser.null_node or out.declaring_block.contains(@intCast(id))) continue;
        if (ws.files.items(.ast)[file_ids[id]].named_impls.get(node)) |tok| {
            const file = file_ids[id];
            const sym = ws.interner.lookup(tokText(ws.files.items(.src)[file], &ws.files.items(.lexed)[file], tok)) orelse continue;
            const witness_id = out.witness(scopes[id], sym) orelse continue;
            if (kind == .method_def) try out.witness_methods.put(gpa, .{ .witness = witness_id, .name = names[id] }, @intCast(id));
            continue;
        }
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
        if (kind == .method_def and trait_name == .empty and sysroot == ws.files.items(.crate_id)[last_file]) {
            const method_token = ws.files.items(.ast)[last_file].nodes.items(.main_tok)[out.items.items(.ast_node)[id]] + 1;
            if (ws.editionAt(last_file, method_token) == .blaze) {
                const owner: ImplOwner = switch (receiver) {
                    .item => |item| .{ .item = out.nominalOwner(item) },
                    .builtin => receiver,
                };
                const slot = try out.extensions.getOrPut(gpa, .{ .receiver = owner, .name = names[id] });
                if (slot.found_existing) try out.next_method.put(gpa, @intCast(id), slot.value_ptr.*);
                slot.value_ptr.* = @intCast(id);
                continue;
            }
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

    const core_intrinsics: ?ScopeId = blk: {
        const core = out.crate_scopes.get(ws.interner.lookup("core") orelse break :blk null) orelse break :blk null;
        const module = out.lookupInScope(core, ws.interner.lookup("intrinsics") orelse break :blk null) orelse break :blk null;
        break :blk out.mod_scopes.get(module);
    };
    for (kinds, 0..) |kind, id| {
        if (kind == .fn_def and (ws.library_file == file_ids[id] or scopes[id] == core_intrinsics)) {
            const ast = &ws.files.items(.ast)[file_ids[id]];
            const node = out.items.items(.ast_node)[id];
            if (ast.fnInfo(node).body == parser.null_node and (ws.library_file != file_ids[id] or !ws.deferred_bodies.contains(node))) {
                const name = ws.interner.get(names[id]);
                try out.intrinsics.put(gpa, @intCast(id), std.meta.stringToEnum(Intrinsic, name) orelse .unsupported);
            }
        }
        if (kind == .trait_def) try inheritMethods(gpa, ws, &out, @intCast(id));
    }
    try buildTraitIndex(gpa, ws, &out);
    try kahnTopoSort(gpa, &out);
    return out;
}
