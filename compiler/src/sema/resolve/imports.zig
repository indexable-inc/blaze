const std = @import("std");
const Allocator = std.mem.Allocator;
const frontier = @import("../../l1_frontier.zig");
const workspace = @import("../workspace/mod.zig");
const SymId = @import("scopes.zig").SymId;
const FileId = @import("scopes.zig").FileId;
const ItemId = @import("scopes.zig").ItemId;
const ScopeId = @import("scopes.zig").ScopeId;
const NONE = @import("scopes.zig").NONE;
const ScopeHash = @import("scopes.zig").ScopeHash;
const ResolveResult = @import("scopes.zig").ResolveResult;
const packScopeKey = @import("scopes.zig").packScopeKey;
const bindScope = @import("scopes.zig").bindScope;
const tokText = @import("paths.zig").tokText;

// Item indices are file-relative until ordered merge. Only use tokens
// consume cache slots, so sparsely distributed imports stay compact.
pub const Import = struct {
    item: ItemId,
    start: u32,
    end: u32,
    offset: usize = 0,
};

pub fn settleImports(gpa: Allocator, ws: *workspace.Workspace, out: *ResolveResult, dirty_imports: *std.ArrayList(Import)) Allocator.Error!void {
    const kinds = out.items.items(.kind);
    const names = out.items.items(.name);
    const scopes = out.items.items(.scope);
    const file_ids = out.items.items(.file_id);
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
                _ = try bindScope(gpa, out, scope, names[item_id], item_id);
                progress = true;
            } else {
                std.debug.assert(kind == .use_import);
                const dest: UseDestination = .{ .module = .{ .out = out, .imp = &imp, .names = &import_names } };
                const result = try resolveUseTree(gpa, ws, out, fi, scope, null, null, null, true, imp.start, imp.end, dest);
                if (result.added_any) progress = true;
                if (result.all_resolved) flags[item_id].resolved = true;
                if (!result.all_resolved or result.has_glob) {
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
    glob_heads: std.HashMapUnmanaged(u64, GlobCursor, ScopeHash, std.hash_map.default_max_load_percentage) = .empty,

    const GlobCursor = struct {
        head: u32 = NONE,
        builtins: usize = 0,
        enums: usize = 0,
    };
};

const UseDestination = union(enum) {
    module: struct { out: *ResolveResult, imp: *const Import, names: *ImportNames },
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
        const module = switch (dest) {
            .module => |m| m,
            .block => return ws.interner.intern(gpa, tokText(src, lexed, tok)),
        };
        const imp = module.imp;
        const entry = &module.names.tokens[imp.offset + (tok - imp.start)];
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
            const tag = tok_tags[k];
            if (depth == 1 and (tag == .comma or tag == .r_brace)) {
                if (k > elem_start) {
                    const sub = try resolveUseTree(gpa, ws, out, file_id, dest_scope, cur_scope, module_binding, builtin_prefix, is_root and cur_scope == null and builtin_prefix == null, elem_start, k, dest);
                    if (!sub.all_resolved) status.all_resolved = false;
                    if (sub.added_any) status.added_any = true;
                    if (sub.has_glob) status.has_glob = true;
                }
                if (tag == .r_brace) break;
                elem_start = k + 1;
            } else if (tag == .l_brace) {
                depth += 1;
            } else if (tag == .r_brace) {
                depth -= 1;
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
            if (dest == .module and base_builtin == null) dest.module.out.items.items(.name)[dest.module.imp.item] = binding;
            return status;
        }
        const orig_sym = try dest.intern(gpa, ws, file_id, oid);
        const source = cur_scope orelse dest_scope;
        const local = if (import_self) null else out.lookupInScope(source, orig_sym);
        if (!import_self and local == null) {
            if (out.lookupBuiltinAlias(source, orig_sym)) |alias| {
                const binding = if (alias_ident) |aid| try dest.intern(gpa, ws, file_id, aid) else orig_sym;
                status.added_any = try dest.bindBuiltin(gpa, dest_scope, binding, alias, .explicit);
                if (dest == .module) dest.module.out.items.items(.name)[dest.module.imp.item] = binding;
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
                module.out.items.items(.name)[module.imp.item] = bind_sym;
            },
            .block => |block| try block.aliases.append(gpa, .{ .name = bind_sym, .target = .{ .item = target } }),
        }
    }
    return status;
}
