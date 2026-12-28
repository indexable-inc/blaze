//! Whole-program closed-world devirtualization table built after monomorphization finishes.
//! Collects all constructed vtables, dyn-to-dyn upcasts, foreign/non-Rust-ABI edge signatures,
//! dynamic loaders, and crate visibility so `ir/opt/devirt.zig` can soundly devirtualize
//! closed `dyn Trait` calls while keeping library bodies and caches program-independent.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const ids = @import("../ids.zig");
const IdMap = @import("../map.zig").Map;
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const fold = types.fold;
const virtual = @import("../code/virtual.zig");
const records = @import("../code/records.zig");
const mono = @import("mod.zig");
const adapters = @import("dispatch.zig");
const linked = @import("linked.zig");
const Queue = mono.Queue;
const Def = ids.Def;
const T = ty.Term;
const A = std.mem.Allocator;
const OpenReason = ssa.Devirt.OpenReason;
const Hash = std.crypto.hash.Blake3;
const assert = std.debug.assert;
const mem = std.mem;
const ArrayList = std.ArrayList;

const max_fixpoint_rounds: usize = 64;
const max_type_walk_depth: u32 = 64;

const WorldEntry = struct {
    source: T,
    origin_interface: T,
    table: virtual.Table,
    before: u32,
};

const PrincipalWorld = struct {
    entries: ArrayList(WorldEntry) = .empty,
    open: OpenReason = .none,

    fn addEntry(self: *PrincipalWorld, a: A, entry: WorldEntry) !bool {
        const vt_off = entry.table.offset - entry.before;
        for (self.entries.items) |existing| {
            if (existing.source == entry.source and existing.table.offset - existing.before == vt_off) {
                return false;
            }
        }
        try self.entries.append(a, entry);
        return true;
    }
};

const UpcastEdge = struct {
    from: T,
    to: T,
    step_before: u32,
};

/// Populates `queue.out.module.devirt` from the completed monomorphization state.
pub fn build(queue: *Queue) !void {
    const site_methods = queue.dispatch.vtables.site_methods.items;
    if (site_methods.len == 0) return;

    // Never taint incremental read tracking or diagnostics with read-only devirt queries.
    const saved_reads = queue.q.reads;
    queue.q.reads = null;
    defer queue.q.reads = saved_reads;

    var scratch_arena = std.heap.ArenaAllocator.init(queue.scratch);
    defer scratch_arena.deinit();
    const tmp = scratch_arena.allocator();

    const lib_crates = try libraryCrates(tmp, queue);
    const vis = try buildVisibility(queue, lib_crates);

    // If no body in this program takes the world (e.g. every function is in the library layer),
    // skip building a world table.
    var any_takes_world = false;
    for (vis.fn_takes_world) |takes| {
        if (takes) {
            any_takes_world = true;
            break;
        }
    }
    if (!any_takes_world) {
        queue.out.module.devirt = .{ .visibility = vis };
        return;
    }

    var program_open = try wholeProgramOpen(queue, lib_crates);

    var world: IdMap(T, PrincipalWorld) = .empty;
    try seedWorld(tmp, queue, &world);
    if (try collectForeignEdges(tmp, queue, &world) and program_open == .none) {
        program_open = .foreign_edge;
    }
    try propagateUpcasts(tmp, queue, &world);

    const a = queue.a;
    const sites = try a.alloc(ssa.Devirt.Site, site_methods.len);
    var targets_list: ArrayList(ssa.Devirt.Target) = .empty;
    var target_crates: ArrayList(u32) = .empty;

    const site_digests = try tmp.alloc(u64, site_methods.len);
    for (site_methods, sites, site_digests) |method_key, *site_out, *digest_out| {
        site_out.* = try buildSite(
            tmp,
            queue,
            &world,
            lib_crates,
            program_open,
            method_key,
            &targets_list,
            &target_crates,
        );
        digest_out.* = site_out.digest;
    }

    mem.sort(u64, site_digests, {}, std.sort.asc(u64));
    var wh = Hash.init(.{});
    ssa.digest.add(&wh, program_open);
    ssa.digest.add(&wh, site_digests);
    var world_bytes: [Hash.digest_length]u8 = undefined;
    wh.final(&world_bytes);

    queue.out.module.devirt = .{
        .world_digest = mem.readInt(u64, world_bytes[0..8], .little),
        .program_open = program_open,
        .sites = sites,
        .targets = try targets_list.toOwnedSlice(a),
        .target_crates = try target_crates.toOwnedSlice(a),
        .visibility = vis,
    };
}

/// Marks crates belonging to the bottom standard library image (`core`, `alloc`, `std`, ...).
fn libraryCrates(a: A, queue: *const Queue) ![]const bool {
    const crates = queue.q.db.crates.unkept;
    const flags = try a.alloc(bool, crates.len);
    @memset(flags, false);
    if (queue.q.db.base) |first_base| {
        var bottom = first_base;
        while (bottom.base) |below| bottom = below;
        const limit = @min(bottom.crates.unkept.len, flags.len);
        @memset(flags[0..limit], true);
    }
    if (queue.root) |root| {
        for (root.options.libraries) |lib| {
            const idx = @backingInt(lib.options.id);
            if (idx < flags.len) flags[idx] = true;
        }
    }
    return flags;
}

fn isLibCrate(lib_crates: []const bool, crate_idx: u32) bool {
    return crate_idx < lib_crates.len and lib_crates[crate_idx];
}

fn buildVisibility(queue: *Queue, lib_crates: []const bool) !ssa.Devirt.Visibility {
    const a = queue.a;
    const crates = queue.q.db.crates.unkept;
    const crate_count: u32 = @intCast(crates.len);
    const crate_words: u32 = @intCast((crates.len + 63) / 64);
    const sees_bits = try a.alloc(u64, @as(usize, crate_count) * crate_words);
    @memset(sees_bits, 0);
    for (crates, 0..) |crate_a, i| {
        const row = i * crate_words;
        for (crates, 0..) |crate_b, j| {
            if (crate_a.sees(crate_b.options.id)) {
                sees_bits[row + (j / 64)] |= @as(u64, 1) << @intCast(j % 64);
            }
        }
    }
    const n = queue.out.owners.len;
    const fn_crate = try a.alloc(u32, n);
    const fn_takes_world = try a.alloc(bool, n);
    for (queue.out.owners, fn_crate, fn_takes_world) |owner, *crate_out, *takes_out| {
        if (owner.isMade()) {
            crate_out.* = ssa.NONE;
            takes_out.* = false;
        } else {
            crate_out.* = owner.crate;
            takes_out.* = !isLibCrate(lib_crates, owner.crate);
        }
    }
    return .{
        .crate_count = crate_count,
        .crate_words = crate_words,
        .sees_bits = sees_bits,
        .fn_crate = fn_crate,
        .fn_takes_world = fn_takes_world,
    };
}

fn wholeProgramOpen(queue: *Queue, lib_crates: []const bool) !OpenReason {
    if (queue.out.library) return .library;
    if (queue.out.loads != null or queue.out.cell != null) return .loaded_module;
    if (queue.open or queue.out.inspect_roots != null) return .open_crate;
    if (try hasDynamicLoader(queue, lib_crates)) return .dynamic_loader;
    if (try hasLinkedDylib(queue, lib_crates)) return .linked_dylib;
    return .none;
}

pub fn isLoaderSymbol(raw: []const u8) bool {
    var name = mem.cutPrefix(u8, raw, "\x01") orelse raw;
    if (mem.findScalar(u8, name, '!')) |bang| name = name[bang + 1 ..];
    name = mem.cutSuffix(u8, name, "?") orelse name;
    name = mem.cutPrefix(u8, name, "_") orelse name;
    return mem.eql(u8, name, "dlopen") or
        mem.eql(u8, name, "dlmopen") or
        mem.startsWith(u8, name, "LoadLibrary");
}

fn hasDynamicLoader(queue: *Queue, lib_crates: []const bool) !bool {
    if (queue.native_loader_import) return true;
    for (queue.foreign.items) |d| {
        if (d.isMade() or isLibCrate(lib_crates, d.crate)) continue;
        const name = adapters.resolveLinkName(queue, d) catch queue.q.text(queue.q.name(d));
        if (isLoaderSymbol(name)) return true;
    }
    for (queue.jobs.items) |job| {
        const how = queue.howOf(job);
        const sym_id = how.external orelse continue;
        const d = queue.ts.get(job.key).fn_def.def;
        if (d.isMade() or isLibCrate(lib_crates, d.crate)) continue;
        if (sym_id < queue.out.module.extern_syms.items.len and
            isLoaderSymbol(queue.out.module.extern_syms.items[sym_id]))
        {
            return true;
        }
    }
    return false;
}

fn isSystemLibraryName(name: []const u8) bool {
    return linked.isSystem(name);
}

fn matchesStaticArchive(queue: *const Queue, crate_id: u32, lib_name: []const u8) bool {
    for (queue.out.archives) |archive| {
        if ((archive.crate == crate_id or archive.crate == ssa.NONE) and mem.eql(u8, archive.name, lib_name)) {
            return true;
        }
    }
    return false;
}

fn hasLinkedDylib(queue: *const Queue, lib_crates: []const bool) !bool {
    if (queue.out.linked_dylibs_resolved) {
        for (queue.out.linked_dylibs) |lib| {
            if (lib.len != 0 and !isSystemLibraryName(lib)) return true;
        }
        for (queue.q.db.crates.unkept) |crate| {
            if (!queue.holds(crate)) continue;
            if (isLibCrate(lib_crates, @backingInt(crate.options.id))) continue;
            for (crate.unkeyed.links) |spec| {
                const eq = mem.findScalar(u8, spec, '=') orelse continue;
                if (!mem.startsWith(u8, spec[0..eq], "raw-dylib")) continue;
                var lib_name = spec[eq + 1 ..];
                if (mem.findScalar(u8, lib_name, ':')) |colon| lib_name = lib_name[colon + 1 ..];
                if (lib_name.len != 0 and !isSystemLibraryName(lib_name)) return true;
            }
        }
    } else {
        for (queue.q.db.crates.unkept) |crate| {
            if (!queue.holds(crate)) continue;
            const cid: u32 = @backingInt(crate.options.id);
            if (isLibCrate(lib_crates, cid)) continue;
            for (crate.unkeyed.links) |spec| {
                var lib_name = spec;
                const has_kind = mem.findScalar(u8, spec, '=');
                if (has_kind) |eq| {
                    const kind_part = spec[0..eq];
                    lib_name = spec[eq + 1 ..];
                    if (mem.startsWith(u8, kind_part, "static")) continue;
                    const is_dynamic = mem.startsWith(u8, kind_part, "dylib") or
                        mem.startsWith(u8, kind_part, "framework") or
                        mem.startsWith(u8, kind_part, "raw-dylib");
                    if (!is_dynamic) continue;
                }
                if (mem.findScalar(u8, lib_name, ':')) |colon| lib_name = lib_name[colon + 1 ..];
                if (lib_name.len == 0 or isSystemLibraryName(lib_name)) continue;
                // Bare `rustc-link-lib=NAME` (no `=`) may resolve to a static archive for this crate or a shared
                // library.
                if (has_kind == null and matchesStaticArchive(queue, cid, lib_name)) continue;
                return true;
            }
        }
    }
    const defs = queue.out.module.definitions.items;
    for (queue.out.module.extern_syms.items, 0..) |raw, sym_idx| {
        const imp = ssa.Import.parse(raw) catch continue;
        const lib = imp.library orelse continue;
        if (imp.fromHost() or isSystemLibraryName(lib)) continue;
        var from_archive = false;
        for (defs) |d| {
            if (d.sym == sym_idx) {
                from_archive = true;
                break;
            }
        }
        if (!from_archive) return true;
    }
    return false;
}

fn seedWorld(tmp: A, queue: *const Queue, world: *IdMap(T, PrincipalWorld)) !void {
    const vtables = &queue.dispatch.vtables;
    var it = vtables.tables.iterator();
    while (it.next()) |entry| {
        const key = entry.key_ptr.*;
        const table = entry.value_ptr.*;
        const iface = vtables.interfaces.get(key.interface) orelse continue;
        const principal = iface.trait orelse continue;
        const slot = try world.getOrPutValue(tmp, principal, .{});
        _ = try slot.value_ptr.addEntry(tmp, .{
            .source = key.source,
            .origin_interface = key.interface,
            .table = table,
            .before = 0,
        });
    }
}

fn principalOfObject(queue: *Queue, object: T) !?T {
    if (queue.dispatch.vtables.interfaces.get(object)) |iface| return iface.trait;
    const d = switch (queue.ts.get(object)) {
        .dynamic => |d| d,
        else => return null,
    };
    const preds = if (d.regions == 0) d.preds else blk: {
        const list = try queue.scratch.alloc(ty.Arg, d.regions);
        defer queue.scratch.free(list);
        @memset(list, .of(.region, .re_erased));
        break :blk try fold.open(queue.ts, d.preds, try queue.ts.list(list));
    };
    for (queue.ts.items(preds)) |pred| {
        if (queue.ts.tag(pred.term()) == .exists_trait) {
            const p = queue.ts.get(pred.term()).exists_trait;
            const norm = queue.normalized(p.args, T.no_args) catch p.args;
            return try queue.ts.make(.{ .exists_trait = .{ .trait = p.trait, .args = norm } });
        }
    }
    return null;
}

/// Walks `t` to mark any reachable trait-object principal as `.foreign_edge`.
/// Returns `true` if `max_type_walk_depth` was reached (caller conservatively opens the whole world).
fn markOpenEdgeTypes(
    tmp: A,
    queue: *Queue,
    world: *IdMap(T, PrincipalWorld),
    seen: *IdMap(T, void),
    t: T,
    depth: u32,
) anyerror!bool {
    if (depth >= max_type_walk_depth) return true;
    if ((try seen.getOrPut(tmp, t)).found_existing) return false;
    const ts = queue.ts;
    switch (ts.get(t)) {
        .dynamic => |d| {
            if (try principalOfObject(queue, t)) |principal| {
                const slot = try world.getOrPutValue(tmp, principal, .{});
                if (slot.value_ptr.open == .none) slot.value_ptr.open = .foreign_edge;
            }
            // Also walk trait arguments and associated-type projections inside `dyn Trait<..., Out = ...>`
            // so a foreign `dyn Factory<Output = &'static dyn Inner>` opens `Inner` too.
            const preds = if (d.regions == 0) d.preds else blk: {
                const list = try queue.scratch.alloc(ty.Arg, d.regions);
                defer queue.scratch.free(list);
                @memset(list, .of(.region, .re_erased));
                break :blk try fold.open(ts, d.preds, try ts.list(list));
            };
            for (ts.items(preds)) |pred| {
                switch (ts.get(pred.term())) {
                    .exists_trait => |p| for (ts.items(p.args)) |arg| {
                        if (arg.sort == .ty and
                            try markOpenEdgeTypes(tmp, queue, world, seen, arg.term(), depth + 1))
                        {
                            return true;
                        }
                    },
                    .exists_projection => |p| {
                        for (ts.items(p.args)) |arg| {
                            if (arg.sort == .ty and
                                try markOpenEdgeTypes(tmp, queue, world, seen, arg.term(), depth + 1))
                            {
                                return true;
                            }
                        }
                        if (p.term.sort == .ty and
                            try markOpenEdgeTypes(tmp, queue, world, seen, p.term.term(), depth + 1))
                        {
                            return true;
                        }
                    },
                    else => {},
                }
            }
        },
        .ref => |x| return markOpenEdgeTypes(tmp, queue, world, seen, x.ty, depth + 1),
        .ptr => |x| return markOpenEdgeTypes(tmp, queue, world, seen, x.ty, depth + 1),
        .slice => |x| return markOpenEdgeTypes(tmp, queue, world, seen, x.elem, depth + 1),
        .array => |x| return markOpenEdgeTypes(tmp, queue, world, seen, x.elem, depth + 1),
        .pattern => |x| return markOpenEdgeTypes(tmp, queue, world, seen, x.ty, depth + 1),
        .tuple => |x| for (ts.items(x.elems)) |arg| {
            if (arg.sort == .ty and try markOpenEdgeTypes(tmp, queue, world, seen, arg.term(), depth + 1)) return true;
        },
        .fn_ptr => |x| {
            const sig = ts.get(x.sig).sig;
            for (ts.items(sig.tys)) |arg| {
                if (arg.sort == .ty and try markOpenEdgeTypes(tmp, queue, world, seen, arg.term(), depth + 1)) {
                    return true;
                }
            }
        },
        .adt => |x| {
            for (ts.items(x.args)) |arg| {
                if (arg.sort == .ty and try markOpenEdgeTypes(tmp, queue, world, seen, arg.term(), depth + 1)) {
                    return true;
                }
            }
            if (queue.records.get(t)) |rec| {
                for (rec.fields) |field_ty| {
                    if (try markOpenEdgeTypes(tmp, queue, world, seen, field_ty, depth + 1)) return true;
                }
            }
            // Inspect nominal struct/enum/union variants so non-generic enums carrying `dyn Trait` are caught.
            if (!x.def.isMade()) {
                if (queue.q.adt(x.def)) |info| {
                    for (info.variants) |variant| {
                        for (variant.fields) |field_def| {
                            const raw_ft = queue.q.typeOf(field_def) catch continue;
                            const ft = queue.represent(raw_ft, x.args) catch continue;
                            if (try markOpenEdgeTypes(tmp, queue, world, seen, ft, depth + 1)) return true;
                        }
                    }
                } else |_| {}
            }
        },
        inline .closure, .coroutine_closure => |x| {
            for (ts.items(x.args)) |arg| {
                if (arg.sort == .ty and try markOpenEdgeTypes(tmp, queue, world, seen, arg.term(), depth + 1)) {
                    return true;
                }
            }
        },
        else => {},
    }
    return false;
}

/// Returns `true` if any foreign edge type exceeded `max_type_walk_depth` (requiring whole-program openness).
fn collectForeignEdges(tmp: A, queue: *Queue, world: *IdMap(T, PrincipalWorld)) !bool {
    var seen: IdMap(T, void) = .empty;
    // 1. Every foreign function the program calls.
    for (queue.foreign.items) |d| {
        if (d.isMade()) continue;
        const raw_sig = queue.q.signature(d) catch continue;
        const shape = queue.fnShape(raw_sig.sig, T.no_args) catch continue;
        for (shape.items(queue.ts)) |arg| {
            if (arg.sort == .ty and try markOpenEdgeTypes(tmp, queue, world, &seen, arg.term(), 0)) return true;
        }
    }
    // 2. Every non-Rust-ABI function defined or thunked by the program.
    for (queue.jobs.items) |job| {
        const how = queue.howOf(job);
        if (how.foreign == null and how.external == null) continue;
        const instance = queue.ids.get(job.key) orelse continue;
        for (instance.signature.items(queue.ts)) |arg| {
            if (arg.sort == .ty and try markOpenEdgeTypes(tmp, queue, world, &seen, arg.term(), 0)) return true;
        }
    }
    // 3. Every foreign static (`extern { static ...; }`, including `extern_weak`).
    var statics_it = queue.pool.statics.keyIterator();
    while (statics_it.next()) |d_ptr| {
        const d = d_ptr.*;
        if (d.isMade() or queue.q.kind(d) != .static) continue;
        const node = queue.q.node(d);
        if (node != .item_static or node.item_static.value != .none) continue;
        const raw_ty = queue.q.typeOf(d) catch continue;
        const static_ty = queue.represent(raw_ty, T.no_args) catch continue;
        if (try markOpenEdgeTypes(tmp, queue, world, &seen, static_ty, 0)) return true;
    }
    return false;
}

fn propagateUpcasts(tmp: A, queue: *const Queue, world: *IdMap(T, PrincipalWorld)) !void {
    const vtables = &queue.dispatch.vtables;
    var edges: ArrayList(UpcastEdge) = .empty;
    for (queue.dispatch.upcasts.keys()) |up| {
        const from_iface = vtables.interfaces.get(up.source) orelse continue;
        const to_iface = vtables.interfaces.get(up.interface) orelse continue;
        const from_p = from_iface.trait orelse continue;
        const to_p = to_iface.trait orelse continue;
        if (from_p == to_p) continue;
        const dist = vtables.distance(up.source, up.interface) catch continue;
        try edges.append(tmp, .{ .from = from_p, .to = to_p, .step_before = dist });
    }
    if (edges.items.len == 0) return;

    var round: usize = 0;
    while (round < max_fixpoint_rounds) : (round += 1) {
        var changed = false;
        for (edges.items) |edge| {
            const from_w = world.getPtr(edge.from) orelse continue;
            // Snapshot count before growing `world` (which may reallocate `world`'s storage).
            const open_reason = from_w.open;
            const entries_copy = try tmp.dupe(WorldEntry, from_w.entries.items);
            const to_slot = try world.getOrPutValue(tmp, edge.to, .{});
            if (open_reason != .none and to_slot.value_ptr.open == .none) {
                to_slot.value_ptr.open = open_reason;
                changed = true;
            }
            for (entries_copy) |entry| {
                const origin_iface = vtables.interfaces.get(entry.origin_interface) orelse continue;
                const wanted_before = entry.before + edge.step_before;
                const super = findSuper(origin_iface.supers, edge.to, wanted_before) orelse
                    findSuper(origin_iface.supers, edge.to, null) orelse continue;
                if (try to_slot.value_ptr.addEntry(tmp, .{
                    .source = entry.source,
                    .origin_interface = entry.origin_interface,
                    .table = entry.table,
                    .before = super.before,
                })) {
                    changed = true;
                }
            }
        }
        if (!changed) return;
    }
    // Fixpoint did not converge within bound: conservatively open every target of an upcast edge.
    for (edges.items) |edge| {
        const slot = try world.getOrPutValue(tmp, edge.to, .{});
        if (slot.value_ptr.open == .none) slot.value_ptr.open = .open_crate;
    }
}

fn findSuper(supers: []const virtual.Super, trait: T, before: ?u32) ?virtual.Super {
    for (supers) |s| {
        if (s.trait == trait and (before == null or before.? == s.before)) return s;
    }
    return null;
}

fn hasMethodWhereClauses(queue: *Queue, method_def: Def) !bool {
    if (method_def.isMade()) return false;
    const preds = queue.q.declaredPredicates(method_def) catch return true;
    return preds.len != 0;
}

const BoundMatch = enum { yes, no, unknown };

fn matchesObjectBounds(queue: *Queue, source: T, object: T) !BoundMatch {
    const ts = queue.ts;
    const d = switch (ts.get(object)) {
        .dynamic => |d| d,
        else => return .unknown,
    };
    const preds = if (d.regions == 0) d.preds else blk: {
        const list = try queue.scratch.alloc(ty.Arg, d.regions);
        defer queue.scratch.free(list);
        @memset(list, .of(.region, .re_erased));
        break :blk try fold.open(ts, d.preds, try ts.list(list));
    };
    var infer = types.infer.Table.codegen(queue.scratch, ts);
    defer infer.deinit();
    var solver = types.solve.Solver(*@TypeOf(queue.q.*)).init(queue.q, &infer, &queue.solve_cache, T.no_args);
    for (ts.items(preds)) |pred| {
        switch (ts.get(pred.term())) {
            .exists_trait => {},
            .exists_auto => |auto| {
                const goal = try ts.traitGoal(auto.trait, try ts.list(&.{.of(.ty, source)}));
                switch ((solver.prove(goal) catch return .unknown).status) {
                    .yes => {},
                    .no => return .no,
                    .ambiguous, .overflow => return .unknown,
                }
            },
            .exists_projection => |proj| {
                const old_args = ts.items(proj.args);
                const full = try queue.scratch.alloc(ty.Arg, old_args.len + 1);
                defer queue.scratch.free(full);
                full[0] = .of(.ty, source);
                @memcpy(full[1..], old_args);
                var alias = try ts.make(.{ .alias = .{
                    .kind = .projection,
                    .def = proj.def,
                    .args = try ts.list(full),
                } });
                const expected = queue.normalized(proj.term.term(), T.no_args) catch return .unknown;
                const status = (solver.normalize(&alias) catch return .unknown).status;
                if (status != .yes) return .unknown;
                const actual = queue.normalized(alias, T.no_args) catch return .unknown;
                if (actual != expected) return .no;
            },
            else => return .unknown,
        }
    }
    return .yes;
}

/// Returns `true` if `max_type_walk_depth` was reached (caller conservatively treats target as unseen).
fn collectTypeCrates(
    tmp: A,
    queue: *const Queue,
    lib_crates: []const bool,
    seen: *IdMap(T, void),
    out: *ArrayList(u32),
    t: T,
    depth: u32,
) !bool {
    if (depth >= max_type_walk_depth) return true;
    if ((try seen.getOrPut(tmp, t)).found_existing) return false;
    const ts = queue.ts;
    switch (ts.get(t)) {
        .adt => |x| {
            try addCrate(tmp, lib_crates, out, x.def);
            for (ts.items(x.args)) |arg| {
                if (arg.sort == .ty and
                    try collectTypeCrates(tmp, queue, lib_crates, seen, out, arg.term(), depth + 1))
                {
                    return true;
                }
            }
        },
        inline .closure, .coroutine_closure => |x| {
            try addCrate(tmp, lib_crates, out, x.def);
            for (ts.items(x.args)) |arg| {
                if (arg.sort == .ty and
                    try collectTypeCrates(tmp, queue, lib_crates, seen, out, arg.term(), depth + 1))
                {
                    return true;
                }
            }
        },
        .fn_def => |x| {
            try addCrate(tmp, lib_crates, out, x.def);
            for (ts.items(x.args)) |arg| {
                if (arg.sort == .ty and
                    try collectTypeCrates(tmp, queue, lib_crates, seen, out, arg.term(), depth + 1))
                {
                    return true;
                }
            }
        },
        .ref => |x| return collectTypeCrates(tmp, queue, lib_crates, seen, out, x.ty, depth + 1),
        .ptr => |x| return collectTypeCrates(tmp, queue, lib_crates, seen, out, x.ty, depth + 1),
        .slice => |x| return collectTypeCrates(tmp, queue, lib_crates, seen, out, x.elem, depth + 1),
        .array => |x| return collectTypeCrates(tmp, queue, lib_crates, seen, out, x.elem, depth + 1),
        .pattern => |x| return collectTypeCrates(tmp, queue, lib_crates, seen, out, x.ty, depth + 1),
        .tuple => |x| for (ts.items(x.elems)) |arg| {
            if (arg.sort == .ty and try collectTypeCrates(tmp, queue, lib_crates, seen, out, arg.term(), depth + 1)) {
                return true;
            }
        },
        else => {},
    }
    return false;
}

fn addCrate(tmp: A, lib_crates: []const bool, out: *ArrayList(u32), d: Def) !void {
    if (d.isMade() or isLibCrate(lib_crates, d.crate)) return;
    if (mem.findScalar(u32, out.items, d.crate) == null) try out.append(tmp, d.crate);
}

const ImplCheck = struct {
    impl_crate: u32 = ssa.NONE,
    specializable: bool = false,
};

fn inspectImpl(queue: *Queue, lib_crates: []const bool, method_key: T, source: T, entry_def: Def) !ImplCheck {
    var out: ImplCheck = .{};
    if (!entry_def.isMade() and !isLibCrate(lib_crates, entry_def.crate)) {
        out.impl_crate = entry_def.crate;
    }
    const ts = queue.ts;
    const f = ts.get(method_key).fn_def;
    if (f.def.isMade() or queue.q.kind(f.def) != .assoc_fn) return out;
    const trait_def = queue.q.parent(f.def) orelse return out;
    if (queue.q.kind(trait_def) != .trait) return out;
    const tr = queue.q.trait(trait_def) catch return out;
    if (tr.flags.specialization) out.specializable = true;

    const old_args = ts.items(f.args);
    if (old_args.len == 0) return out;
    const new_args = try queue.scratch.dupe(ty.Arg, old_args);
    defer queue.scratch.free(new_args);
    new_args[0] = .of(.ty, source);
    const trait_args = @import("../types/query.zig").front(
        queue.q,
        ts,
        trait_def,
        try ts.list(new_args),
    ) catch return out;
    var infer = types.infer.Table.codegen(queue.scratch, ts);
    defer infer.deinit();
    var solver = types.solve.Solver(*@TypeOf(queue.q.*)).init(queue.q, &infer, &queue.solve_cache, T.no_args);
    const chosen = (solver.selectImpl(trait_def, trait_args) catch return out) orelse return out;
    if (!chosen.def.isMade() and !isLibCrate(lib_crates, chosen.def.crate)) {
        out.impl_crate = chosen.def.crate;
    }
    const impl_info = queue.q.impl(chosen.def) catch return out;
    if (!impl_info.settles(queue.q, chosen.def, impl_info.provides(queue.q, f.def))) {
        out.specializable = true;
    }
    return out;
}

fn typeDigest64(queue: *Queue, t: T) !u64 {
    const id = try types.digest.of(queue.scratch, queue.a, queue.ts, queue.q, &queue.type_names, t);
    return @truncate(id ^ (id >> 64));
}

fn buildSite(
    tmp: A,
    queue: *Queue,
    world: *const IdMap(T, PrincipalWorld),
    lib_crates: []const bool,
    program_open: OpenReason,
    method_key: T,
    targets_out: *ArrayList(ssa.Devirt.Target),
    crates_out: *ArrayList(u32),
) !ssa.Devirt.Site {
    const vtables = &queue.dispatch.vtables;
    const m = vtables.methods.get(method_key) orelse
        return .{ .slot = 0, .slot_offset = virtual.entries_at, .open = .absent };
    const iface = vtables.interfaces.get(m.interface) orelse
        return .{ .slot = m.index, .slot_offset = virtual.entries_at + m.index * 4, .open = .absent };
    const slot_offset = virtual.entries_at + m.index * 4;
    const method_def = queue.ts.get(method_key).fn_def.def;

    var open_reason: OpenReason = program_open;
    const principal = iface.trait orelse {
        return finalizeSite(
            .{ .slot = m.index, .slot_offset = slot_offset, .open = .no_principal, .closed = false },
            &.{},
        );
    };
    const principal_digest = try typeDigest64(queue, principal);
    // Method-level where-clause refusal takes precedence over whole-program openness so profile
    // guards can never promote a method that must remain virtual.
    if (try hasMethodWhereClauses(queue, method_def)) {
        return finalizeSite(.{
            .slot = m.index,
            .slot_offset = slot_offset,
            .open = .method_where_clause,
            .closed = false,
            .principal_digest = principal_digest,
        }, &.{});
    }

    const pw = world.get(principal) orelse {
        return finalizeSite(.{
            .slot = m.index,
            .slot_offset = slot_offset,
            .open = open_reason,
            .closed = open_reason == .none,
            .principal_digest = principal_digest,
        }, &.{});
    };
    if (open_reason == .none and pw.open != .none) open_reason = pw.open;

    const start: u32 = @intCast(targets_out.items.len);
    var distinct_sources: IdMap(T, void) = .empty;
    const a = queue.a;

    for (pw.entries.items) |entry| {
        if (entry.origin_interface != m.interface) {
            switch (try matchesObjectBounds(queue, entry.source, m.interface)) {
                .yes => {},
                .no => continue,
                .unknown => {
                    if (open_reason == .none) open_reason = .open_crate;
                    continue;
                },
            }
        }
        const have_iface = vtables.interfaces.get(entry.origin_interface) orelse continue;
        const slot_in_table: u32 = if (entry.before == 0 and have_iface.trait == principal)
            m.index
        else blk: {
            const super = findSuper(have_iface.supers, principal, entry.before) orelse continue;
            if (m.index >= super.slots.len) continue;
            break :blk super.slots[m.index];
        };
        if (slot_in_table >= entry.table.entries.len) continue;
        const entry_key = entry.table.entries[slot_in_table];
        const instance = queue.ids.get(entry_key) orelse continue;
        const callee = if (m.location) instance.id else instance.pointer() catch continue;
        assert(callee < queue.out.module.functions.items.len);
        const entry_def = queue.ts.get(entry_key).fn_def.def;

        var refused: OpenReason = .none;
        if (!m.location and !entry_def.isMade() and try queue.dispatch.tracks(queue, entry_def)) {
            refused = .track_caller;
        }
        const impl_check = try inspectImpl(queue, lib_crates, method_key, entry.source, entry_def);
        if (refused == .none and impl_check.specializable) {
            refused = .specialization;
        }

        var extra_crates: ArrayList(u32) = .empty;
        var seen_tys: IdMap(T, void) = .empty;
        try addCrate(tmp, lib_crates, &extra_crates, entry_def);
        if (try collectTypeCrates(tmp, queue, lib_crates, &seen_tys, &extra_crates, entry.source, 0)) {
            if (refused == .none) refused = .unseen_target;
        }
        const crates_start: u32 = @intCast(crates_out.items.len);
        for (extra_crates.items) |c| {
            if (c != impl_check.impl_crate) try crates_out.append(a, c);
        }
        const crates_len: u32 = @intCast(crates_out.items.len - crates_start);

        const span = entry.table.span();
        const type_digest = try typeDigest64(queue, entry.source);
        try distinct_sources.put(tmp, entry.source, {});
        try targets_out.append(a, .{
            .vtable_offset = entry.table.offset - entry.before,
            .span_offset = span.offset,
            .span_len = span.len,
            .callee = callee,
            .type_digest = type_digest,
            .impl_crate = impl_check.impl_crate,
            .crates_start = crates_start,
            .crates_len = crates_len,
            .refused = refused,
        });
    }

    const slice = targets_out.items[start..];
    mem.sort(ssa.Devirt.Target, slice, {}, struct {
        fn less(_: void, x: ssa.Devirt.Target, y: ssa.Devirt.Target) bool {
            if (x.type_digest != y.type_digest) return x.type_digest < y.type_digest;
            if (x.vtable_offset != y.vtable_offset) return x.vtable_offset < y.vtable_offset;
            return x.callee < y.callee;
        }
    }.less);

    return finalizeSite(.{
        .slot = m.index,
        .slot_offset = slot_offset,
        .open = open_reason,
        .closed = open_reason == .none,
        .targets_start = start,
        .targets_len = @intCast(slice.len),
        .concrete_count = @intCast(distinct_sources.count()),
        .principal_digest = principal_digest,
    }, slice);
}

fn finalizeSite(base: ssa.Devirt.Site, targets: []const ssa.Devirt.Target) ssa.Devirt.Site {
    var out = base;
    var h = Hash.init(.{});
    ssa.digest.add(&h, .{ out.principal_digest, out.slot, out.open, out.closed, out.concrete_count, targets.len });
    for (targets) |t| ssa.digest.add(&h, .{ t.type_digest, t.refused });
    var bytes: [Hash.digest_length]u8 = undefined;
    h.final(&bytes);
    out.digest = mem.readInt(u64, bytes[0..8], .little);
    return out;
}
