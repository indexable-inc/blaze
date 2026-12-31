//! Resolve function addresses and closed-world virtual calls in SSA.
//! Never infer a closed world from the module's address-taken set: arguments and loads can supply
//! foreign targets. Whole-program virtual call devirtualization runs only from `module.devirt`
//! facts proved by monomorphization.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const passes = @import("../passes.zig");
const Trace = @import("../explain.zig").Trace;
const inliner = @import("inliner.zig");
const Address = @import("address.zig");
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;
const OpenReason = ssa.Devirt.OpenReason;
const assert = std.debug.assert;
const mem = std.mem;

pub const max_chain_arms: usize = 4;
const max_guards_per_fn: usize = 4;
const max_guard_caller_insts: usize = 2048;
const max_guard_caller_blocks: usize = 256;

const Domain = struct {
    module: *const ssa.Module,
    fuel: u8 = 48,
    target: ?u32 = null,
    exact: bool = true,

    fn found(d: *Domain, target: u32) void {
        if (d.target == null) d.target = target;
        if (d.target.? != target) d.exact = false;
    }

    fn visit(d: *Domain, f: *const ssa.Function, id: Id) void {
        if (d.fuel == 0 or id >= f.insts.len) {
            d.exact = false;
            return;
        }
        d.fuel -= 1;
        const v = f.insts.get(id);
        if (v.ty != .ptr and v.ty != .u64) {
            d.exact = false;
            return;
        }
        switch (v.op) {
            .copy, .reinterpret => d.visit(f, v.lhs),
            .fn_ptr => d.found(v.aux),
            .add => if (method(d.module, f, id)) |id_| d.found(id_) else {
                d.exact = false;
            },
            .select => {
                d.visit(f, v.rhs);
                d.visit(f, v.aux);
            },
            .phi => {
                if (v.rhs == 0 or v.rhs > d.fuel) {
                    d.exact = false;
                    return;
                }
                for (f.phiArgsOf(id)) |inc| d.visit(f, inc.value);
            },
            else => d.exact = false,
        }
    }
};

/// The function that an entry of a vtable leads to, if `sum` adds the distance that is stored there to where it is
/// stored. So a call through `&dyn Trait` whose type is known after all is a call of one function.
fn method(m: *const ssa.Module, f: *const ssa.Function, sum: Id) ?u32 {
    const address = Address.of(f, sum) orelse return null;
    if (address.scale != 1) return null;
    for (address.parts, [_]Id{ address.parts[1], address.parts[0] }) |distance, table| {
        const signed = f.insts.get(distance);
        if (signed.op != .asr or !by32(f, signed)) continue;
        const wide = f.insts.get(signed.lhs);
        if (wide.op != .shl or !by32(f, wide)) continue;
        const load = f.insts.get(wide.lhs);
        if (load.op != .load32) continue;
        const at = (constantPlace(f, load.lhs) orelse continue) + load.rhs;
        const start = f.insts.get(table);
        if (start.op != .str_ptr or start.lhs +% address.at != at) continue;
        const entries = m.vtable_entries.items;
        const i = std.sort.partitionPoint(ssa.VtableEntry, entries, at, struct {
            fn before(place: u64, e: ssa.VtableEntry) bool {
                return e.rodata_offset < place;
            }
        }.before);
        if (i != entries.len and entries[i].rodata_offset == at) return entries[i].callee;
    }
    return null;
}

const VirtualCall = struct {
    /// Base SSA value holding the vtable pointer (plus `vtable_delta` if non-zero).
    vtable_base: Id,
    vtable_delta: u64,
    slot_offset: u32,
    site_id: u32,
    load: Id,
};

/// Recovers `(vtable_ptr, slot_offset, site_id, load)` from the relative-offset vtable dispatch idiom
/// emitted by `rust/code/virtual.zig` even after scalar reassociation and address folding.
fn extractVirtualCall(m: *const ssa.Module, f: *const ssa.Function, sum: Id) ?VirtualCall {
    if (m.devirt.sites.len == 0 or sum >= f.insts.len) return null;
    const address = Address.of(f, sum) orelse return null;
    if (address.scale != 1) return null;
    for (address.parts, [_]Id{ address.parts[1], address.parts[0] }) |distance, table| {
        const signed = f.insts.get(distance);
        if (signed.op != .asr or !by32(f, signed)) continue;
        const wide = f.insts.get(signed.lhs);
        if (wide.op != .shl or !by32(f, wide)) continue;
        const load_id = wide.lhs;
        const load = f.insts.get(load_id);
        if (load.op != .load32 or load.aux == ssa.NONE or load.aux >= m.devirt.sites.len) continue;
        const site = m.devirt.sites[load.aux];
        const load_place = Address.known(f, load.lhs);
        const load_off = load_place.at +% load.rhs;
        const table_place = Address.known(f, table);
        const table_off = table_place.at +% address.at;
        if (load_place.from != table_place.from or load_off != table_off) continue;
        return .{
            .vtable_base = load_place.from,
            .vtable_delta = load_off -% site.slot_offset,
            .slot_offset = site.slot_offset,
            .site_id = load.aux,
            .load = load_id,
        };
    }
    return null;
}

const DeadChain = struct {
    ids: [8]Id = undefined,
    len: u8 = 0,
};

/// Collects the single-use chain from the vtable slot `load32` up to `site` if every node
/// feeds solely into `site` along pure arithmetic/copy ops. Replacing the whole chain with
/// `.nop` keeps SSA valid immediately before DCE and eliminates the dead vtable load from hot loops.
fn deadLoadChain(f: *const ssa.Function, start: Id, site: usize) DeadChain {
    var out: DeadChain = .{};
    var cur = start;
    for (0..out.ids.len) |_| {
        out.ids[out.len] = cur;
        out.len += 1;
        var unique_user: ?usize = null;
        for (0..f.insts.len) |idx| {
            const op = f.insts.items(.op)[idx];
            if (op == .nop or op == .block) continue;
            var ops = f.operands(idx);
            while (ops.next()) |u| {
                if (u.value != cur) continue;
                if (unique_user != null) return .{};
                if (idx == site and u.kind != .aux) return .{};
                unique_user = idx;
            }
        }
        const user = unique_user orelse return out;
        if (user == site) return out;
        if (!f.insts.items(.op)[user].isPureValue()) return .{};
        cur = @intCast(user);
    }
    return .{};
}

fn by32(f: *const ssa.Function, shift: ssa.Inst) bool {
    return f.insts.items(.op)[shift.rhs] == .const_u64 and f.constValueAt(shift.rhs) == 32;
}

/// How far into the constants of the module an address is.
fn constantPlace(f: *const ssa.Function, address: Id) ?u64 {
    const place = Address.known(f, address);
    const x = f.insts.get(place.from);
    return if (x.op == .str_ptr and place.at <= x.rhs) x.lhs + place.at else null;
}

/// Immutable value-only function metadata snapshot carrying zero slice pointers
/// so parallel pre-pass workers never alias or race with concurrent body rewrites.
pub const FnMeta = struct {
    convention: ssa.convention.Choice,
    param_count: u8,
    ret_type: ssa.IrType,
    param_types: [ssa.MAX_PARAMS]ssa.IrType,
    inst_len: usize,
    has_blocks: bool,
    profile_count: u64,
    noreturn_: bool,

    pub fn of(f: *const ssa.Function) FnMeta {
        return .{
            .convention = f.convention,
            .param_count = f.param_count,
            .ret_type = f.ret_type,
            .param_types = f.param_types,
            .inst_len = f.insts.len,
            .has_blocks = f.blocks.items.len != 0,
            .profile_count = f.profile_count,
            .noreturn_ = f.attrs.noreturn_,
        };
    }
};

fn signatureMatchesMeta(f: *const ssa.Function, call_idx: usize, callee: *const FnMeta) bool {
    if (callee.convention != .system or !callee.has_blocks) return false;
    const args = f.physicalArgs(call_idx);
    if (callee.param_count != args.len or callee.ret_type != f.insts.items(.ty)[call_idx]) return false;
    for (args, 0..) |arg, j| {
        if (arg >= f.insts.len or !f.insts.items(.ty)[arg].sameRegister(callee.param_types[j])) return false;
    }
    return true;
}

fn signatureMatches(f: *const ssa.Function, call_idx: usize, callee: *const ssa.Function) bool {
    const meta = FnMeta.of(callee);
    return signatureMatchesMeta(f, call_idx, &meta);
}

pub const Arm = struct {
    span_offset: u32,
    span_len: u32,
    vtable_offset: u32,
    callee: u32,
};

pub const Decision = union(enum) {
    skip,
    direct: u32,
    guarded: struct {
        arms: [max_chain_arms]Arm,
        len: u8,
    },
    kept: OpenReason,
};

/// Pure whole-program decision for virtual call `call_idx` in function `caller_id`.
pub fn decide(
    m: *const ssa.Module,
    funcs: []const ssa.Function,
    caller_id: usize,
    call_idx: usize,
    site_id: u32,
) Decision {
    return decideAny(m, funcs, caller_id, call_idx, site_id);
}

fn decideMeta(
    m: *const ssa.Module,
    metas: []const FnMeta,
    caller_id: usize,
    call_idx: usize,
    site_id: u32,
) Decision {
    return decideAny(m, metas, caller_id, call_idx, site_id);
}

fn decideAny(
    m: *const ssa.Module,
    callees: anytype,
    caller_id: usize,
    call_idx: usize,
    site_id: u32,
) Decision {
    assert(site_id < m.devirt.sites.len);
    const vis = m.devirt.visibility;
    const has_vis = vis.fn_takes_world.len != 0;
    if (has_vis and (caller_id >= vis.fn_takes_world.len or !vis.fn_takes_world[caller_id])) {
        return .skip;
    }
    const caller_crate: u32 = if (has_vis and caller_id < vis.fn_crate.len) vis.fn_crate[caller_id] else ssa.NONE;
    const f = &m.functions.items[caller_id];
    const site = m.devirt.sites[site_id];
    const site_targets = m.devirt.targets[site.targets_start..][0..site.targets_len];

    // Methods with their own where clauses or no principal trait are never devirtualized, even with a profile.
    if (site.open == .method_where_clause or site.open == .no_principal) {
        return .{ .kept = site.open };
    }

    // Open world or > 4 targets: compare hottest profiled target if available, else keep virtual with reason.
    if (!site.closed or site.open != .none) {
        if (!f.unwinds(call_idx) and !f.tailCall(call_idx)) {
            if (hottestTarget(m, callees, caller_id, call_idx, caller_crate, has_vis, site_targets)) |hot| {
                var arms: [max_chain_arms]Arm = undefined;
                arms[0] = hot;
                return .{ .guarded = .{ .arms = arms, .len = 1 } };
            }
        }
        return .{ .kept = if (site.open != .none) site.open else .open_crate };
    }

    if (site.concrete_count == 0 or site_targets.len == 0) {
        return .{ .kept = .absent };
    }

    if (site.concrete_count > max_chain_arms) {
        if (!f.unwinds(call_idx) and !f.tailCall(call_idx)) {
            if (hottestTarget(m, callees, caller_id, call_idx, caller_crate, has_vis, site_targets)) |hot| {
                var arms: [max_chain_arms]Arm = undefined;
                arms[0] = hot;
                return .{ .guarded = .{ .arms = arms, .len = 1 } };
            }
        }
        return .{ .kept = .too_many_targets };
    }

    var arms: [max_chain_arms]Arm = undefined;
    var arm_len: u8 = 0;
    var first_refusal: OpenReason = .none;
    var any_excluded = false;
    var unique_callee: ?u32 = null;
    var all_same_callee = true;

    for (site_targets) |t| {
        if (t.refused != .none) {
            any_excluded = true;
            if (first_refusal == .none) first_refusal = t.refused;
            continue;
        }
        if (has_vis and !targetVisible(m, caller_crate, t)) {
            any_excluded = true;
            if (first_refusal == .none) first_refusal = .unseen_target;
            continue;
        }
        const sig_ok = t.callee < callees.len and if (@TypeOf(callees) == []const FnMeta)
            signatureMatchesMeta(f, call_idx, &callees[t.callee])
        else
            signatureMatches(f, call_idx, &callees[t.callee]);
        if (!sig_ok) {
            any_excluded = true;
            if (first_refusal == .none) first_refusal = .signature_mismatch;
            continue;
        }
        if (unique_callee == null) {
            unique_callee = t.callee;
        } else if (unique_callee.? != t.callee) {
            all_same_callee = false;
        }
        // Deduplicate identical vtable addresses while keeping up to `max_chain_arms` compare arms.
        var dup = false;
        for (arms[0..arm_len]) |existing| {
            if (existing.vtable_offset == t.vtable_offset) {
                dup = true;
                break;
            }
        }
        if (!dup and arm_len < max_chain_arms) {
            arms[arm_len] = .{
                .span_offset = t.span_offset,
                .span_len = t.span_len,
                .vtable_offset = t.vtable_offset,
                .callee = t.callee,
            };
            arm_len += 1;
        }
    }

    if (site.concrete_count == 1 and !any_excluded and all_same_callee and unique_callee != null) {
        return .{ .direct = unique_callee.? };
    }
    if (arm_len == 0) {
        return .{ .kept = if (first_refusal != .none) first_refusal else .absent };
    }
    if (f.unwinds(call_idx) or f.tailCall(call_idx)) {
        return .{ .kept = .signature_mismatch };
    }
    return .{ .guarded = .{ .arms = arms, .len = arm_len } };
}

fn targetVisible(m: *const ssa.Module, caller_crate: u32, t: ssa.Devirt.Target) bool {
    return m.devirt.targetVisible(caller_crate, t);
}

fn hottestTarget(
    m: *const ssa.Module,
    callees: anytype,
    caller_id: usize,
    call_idx: usize,
    caller_crate: u32,
    has_vis: bool,
    targets: []const ssa.Devirt.Target,
) ?Arm {
    const f = &m.functions.items[caller_id];
    var best: ?Arm = null;
    var best_count: u64 = 0;
    for (targets) |t| {
        if (t.refused != .none) continue;
        if (has_vis and !targetVisible(m, caller_crate, t)) continue;
        const sig_ok = t.callee < callees.len and if (@TypeOf(callees) == []const FnMeta)
            signatureMatchesMeta(f, call_idx, &callees[t.callee])
        else
            signatureMatches(f, call_idx, &callees[t.callee]);
        if (!sig_ok) continue;
        const count = callees[t.callee].profile_count;
        if (count > best_count) {
            best_count = count;
            best = .{
                .span_offset = t.span_offset,
                .span_len = t.span_len,
                .vtable_offset = t.vtable_offset,
                .callee = t.callee,
            };
        }
    }
    return best;
}

pub fn run(a: Allocator, m: *ssa.Module, id: usize) !u32 {
    return promote(a, m, id, true);
}

pub fn promote(a: Allocator, m: *ssa.Module, id: usize, speculate: bool) !u32 {
    return promoteAny(a, m, id, m.functions.items, speculate);
}

/// Like `promote`, but reads callee metadata from the pointer-free `metas` snapshot so callers
/// run concurrently and deterministically without aliasing or racing against concurrent body rewrites.
pub fn promoteWithMeta(
    a: Allocator,
    m: *ssa.Module,
    id: usize,
    metas: []const FnMeta,
    speculate: bool,
) !u32 {
    return promoteAny(a, m, id, metas, speculate);
}

fn promoteAny(
    a: Allocator,
    m: *ssa.Module,
    id: usize,
    callees: anytype,
    speculate: bool,
) !u32 {
    const is_meta = @TypeOf(callees) == []const FnMeta;
    const f = &m.functions.items[id];
    if (mem.findScalar(ssa.Op, f.insts.items(.op), .call_indirect) == null) return 0;
    const trace = Trace.get(m, id);
    var count: u32 = 0;
    var candidate: ?struct { site: usize, target: u32 } = null;

    // Step 1: exact local resolution + whole-program direct calls (in-place, no CFG change).
    const whole = passes.runs(.devirt) and m.devirt.sites.len != 0;
    for (f.insts.items(.op), 0..) |*op, i| {
        if (op.* != .call_indirect) continue;
        var domain: Domain = .{ .module = m };
        domain.visit(f, f.insts.items(.aux)[i]);
        if (domain.target) |target| {
            const sig_ok = target < callees.len and if (is_meta)
                signatureMatchesMeta(f, i, &callees[target])
            else
                signatureMatches(f, i, &callees[target]);
            if (sig_ok) {
                const target_insts = if (is_meta) callees[target].inst_len else callees[target].insts.len;
                const target_has_blocks = if (is_meta)
                    callees[target].has_blocks
                else
                    callees[target].blocks.items.len != 0;
                if (domain.exact) {
                    op.* = .call;
                    f.insts.items(.aux)[i] = target;
                    count += 1;
                    continue;
                } else if (speculate and
                    candidate == null and
                    f.insts.items(.ty)[f.insts.items(.aux)[i]] == .ptr and
                    !f.unwinds(i) and
                    id != target and
                    f.insts.len <= 4096 and
                    target_insts <= 155 and
                    target_has_blocks)
                {
                    candidate = .{ .site = i, .target = target };
                    continue;
                }
            }
        }
        if (!whole) continue;
        const vc = extractVirtualCall(m, f, f.insts.items(.aux)[i]) orelse continue;
        const dec = if (is_meta) decideMeta(m, callees, id, i, vc.site_id) else decide(m, callees, id, i, vc.site_id);
        switch (dec) {
            .direct => |target| {
                const dead_chain = deadLoadChain(f, vc.load, i);
                op.* = .call;
                f.insts.items(.aux)[i] = target;
                for (dead_chain.ids[0..dead_chain.len]) |dead_id| {
                    f.insts.set(dead_id, .{ .op = .nop, .ty = .void });
                }
                count += 1;
                if (trace) |t| try t.recordDevirt(.{
                    .site = vc.site_id,
                    .kind = .direct,
                    .targets = 1,
                    .reason = .none,
                });
            },
            .kept => |reason| {
                if (trace) |t| try t.recordDevirt(.{
                    .site = vc.site_id,
                    .kind = .kept,
                    .targets = m.devirt.sites[vc.site_id].concrete_count,
                    .reason = reason,
                });
            },
            .guarded, .skip => {},
        }
    }

    // Step 2: closed-world guarded vtable compare chains (bounded per function; each rewrite
    // replaces the tagged `call_indirect` with direct arms plus an untagged fallback `call_indirect`).
    if (whole) {
        var guards_emitted: usize = 0;
        while (guards_emitted < max_guards_per_fn) : (guards_emitted += 1) {
            const found = findGuardedSite(m, callees, id) orelse break;
            const dead_chain = deadLoadChain(f, found.vc.load, found.call_idx);
            try guardChain(
                a,
                f,
                found.call_idx,
                found.vc.vtable_base,
                found.vc.vtable_delta,
                found.vc.slot_offset,
                dead_chain,
                found.arms[0..found.len],
            );
            count += 1;
            if (trace) |t| try t.recordDevirt(.{
                .site = found.vc.site_id,
                .kind = .guarded,
                .targets = found.len,
                .reason = .none,
            });
            // Guarding rewrites `f`, invalidating any earlier speculative `candidate` index.
            candidate = null;
        }
    }

    // One diamond per caller on the first inlining round only. A mixed
    // domain provides a hint, never a proof. Retain the original slow call.
    // Not for a call with a landing pad: both arms would need an edge to it.
    if (candidate) |c| {
        try guard(a, f, c.site, c.target);
        count += 1;
    }
    return count;
}

const FoundGuard = struct {
    call_idx: usize,
    vc: VirtualCall,
    arms: [max_chain_arms]Arm,
    len: u8,
};

fn findGuardedSite(m: *const ssa.Module, callees: anytype, id: usize) ?FoundGuard {
    const f = &m.functions.items[id];
    if (f.attrs.cold or f.insts.len > max_guard_caller_insts or f.blocks.items.len > max_guard_caller_blocks) {
        return null;
    }
    for (f.blocks.items, 0..) |blk, b_idx| {
        if (f.isRare(@intCast(b_idx))) continue;
        for (blk.inst_start..blk.inst_end) |i| {
            if (f.insts.items(.op)[i] != .call_indirect) continue;
            const vc = extractVirtualCall(m, f, f.insts.items(.aux)[i]) orelse continue;
            switch (decideAny(m, callees, id, i, vc.site_id)) {
                .guarded => |g| {
                    var self_call = false;
                    for (g.arms[0..g.len]) |arm| {
                        if (arm.callee == id) {
                            self_call = true;
                            break;
                        }
                    }
                    if (self_call) continue;
                    return .{
                        .call_idx = i,
                        .vc = vc,
                        .arms = g.arms,
                        .len = g.len,
                    };
                },
                else => {},
            }
        }
    }
    return null;
}

fn guardChain(
    a: Allocator,
    f: *ssa.Function,
    site: usize,
    vtable_base: Id,
    vtable_delta: u64,
    slot_offset: u32,
    dead_chain: DeadChain,
    arms: []const Arm,
) !void {
    assert(arms.len >= 1 and arms.len <= max_chain_arms);
    assert(site < f.insts.len and f.insts.items(.op)[site] == .call_indirect);
    var out = f.*;
    out.insts = .{};
    out.blocks = .empty;
    out.call_args = .empty;
    out.phi_incomings = .empty;
    out.block_preds = .empty;
    errdefer out.deinit(a);

    const k_count: u32 = @intCast(arms.len);
    const added_blocks: u32 = 2 * k_count + 1;
    const call = f.insts.get(site);
    const valued = call.ty != .void;
    const cast_vtable: u32 = @intFromBool(f.insts.items(.ty)[vtable_base] == .ptr);
    const adjust_vtable: u32 = if (vtable_delta != 0) 2 else 0;

    var emitted_at_site: u32 = cast_vtable + adjust_vtable;
    for (arms, 0..) |arm, k| {
        const extra_off: u32 = if (arm.vtable_offset != arm.span_offset) 2 else 0;
        // Check instructions: str_ptr, reinterpret, [const_u64, add], cmp_eq, branch (+ block marker for k > 0).
        emitted_at_site += (if (k == 0) @as(u32, 4) else 5) + extra_off;
        // Direct call arm: block, call, jump.
        emitted_at_site += 3;
    }
    // Fallback block: block, const(slot_offset), add, load32(aux=NONE), const(32), shl, asr, add, call_indirect, jump.
    emitted_at_site += 10;
    // Join block: block + optional phi.
    emitted_at_site += 1 + @as(u32, @intFromBool(valued));
    const inst_delta: u32 = emitted_at_site - 1;

    const map = try a.alloc(Id, f.insts.len);
    defer a.free(map);
    const starts = try a.alloc(Id, f.blocks.items.len);
    defer a.free(starts);
    const ends = try a.alloc(Id, starts.len);
    defer a.free(ends);

    var block_offset: u32 = 0;
    for (f.blocks.items, 0..) |b, bi| {
        starts[bi] = @as(u32, @intCast(bi)) + block_offset;
        if (b.inst_start <= site and site < b.inst_end) block_offset = added_blocks;
        ends[bi] = @as(u32, @intCast(bi)) + block_offset;
    }
    for (map, 0..) |*v, i| {
        v.* = @intCast(i);
        if (i >= site) v.* += inst_delta;
    }
    try out.insts.ensureTotalCapacity(a, f.insts.len + inst_delta);

    for (f.blocks.items, 0..) |b, bi| {
        var start: u32 = @intCast(out.insts.len);
        for (b.inst_start..b.inst_end) |i| {
            var inst = f.insts.get(i);
            try inliner.relocate(a, &out, f, i, &inst, map, .{ .starts = starts, .ends = ends });
            if (i != site) {
                try out.insts.append(a, inst);
                continue;
            }
            const base = starts[bi];
            const join_block = base + added_blocks;

            var vt_val = map[vtable_base];
            if (cast_vtable != 0) {
                const cast_id: u32 = @intCast(out.insts.len);
                try out.insts.append(a, .{ .op = .reinterpret, .ty = .u64, .lhs = vt_val });
                vt_val = cast_id;
            }
            if (vtable_delta != 0) {
                const delta_id: u32 = @intCast(out.insts.len);
                try out.insts.append(a, ssa.Inst.makeConst(.u64, vtable_delta));
                const adj_id: u32 = @intCast(out.insts.len);
                try out.insts.append(a, .{ .op = .add, .ty = .u64, .lhs = vt_val, .rhs = delta_id });
                vt_val = adj_id;
            }

            var incomings: [max_chain_arms + 1]ssa.PhiIncoming = undefined;
            for (arms, 0..) |arm, k| {
                const ku: u32 = @intCast(k);
                const arm_block = base + 2 * ku + 1;
                const miss_block = base + 2 * ku + 2;
                if (k != 0) {
                    const check_block = base + 2 * ku;
                    try out.insts.append(a, .{ .op = .block, .ty = .void, .aux = check_block });
                }
                const str_id: u32 = @intCast(out.insts.len);
                try out.insts.append(a, .{ .op = .str_ptr, .ty = .ptr, .lhs = arm.span_offset, .rhs = arm.span_len });
                var expected_vt: u32 = @intCast(out.insts.len);
                try out.insts.append(a, .{ .op = .reinterpret, .ty = .u64, .lhs = str_id });
                if (arm.vtable_offset != arm.span_offset) {
                    const off_id: u32 = @intCast(out.insts.len);
                    try out.insts.append(a, ssa.Inst.makeConst(.u64, arm.vtable_offset - arm.span_offset));
                    const sum_id: u32 = @intCast(out.insts.len);
                    try out.insts.append(a, .{ .op = .add, .ty = .u64, .lhs = expected_vt, .rhs = off_id });
                    expected_vt = sum_id;
                }
                const cmp_id: u32 = @intCast(out.insts.len);
                try out.insts.append(a, .{ .op = .cmp_eq, .ty = .i1, .lhs = vt_val, .rhs = expected_vt });
                try out.insts.append(a, .{
                    .op = .branch,
                    .ty = .void,
                    .lhs = cmp_id,
                    .rhs = arm_block,
                    .aux = miss_block,
                });
                // Close the block holding this check.
                try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });

                // Emit direct call arm `arm_block`.
                start = @intCast(out.insts.len);
                try out.insts.append(a, .{ .op = .block, .ty = .void, .aux = arm_block });
                const call_id: u32 = @intCast(out.insts.len);
                var dispatch = if (k == 0) inst else blk: {
                    var copy = call;
                    try inliner.relocate(a, &out, f, i, &copy, map, .{});
                    break :blk copy;
                };
                dispatch.op = .call;
                dispatch.aux = arm.callee;
                try out.insts.append(a, dispatch);
                incomings[k] = .{ .block = arm_block, .value = call_id };
                try out.insts.append(a, .{ .op = .jump, .ty = .void, .aux = join_block });
                try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
                start = @intCast(out.insts.len);
            }

            // Emit fallback `call_indirect` arm with a fresh untagged `load32` so the hot path
            // performs zero vtable loads and subsequent rounds never re-guard the fallback arm.
            const fallback_block = base + 2 * k_count;
            try out.insts.append(a, .{ .op = .block, .ty = .void, .aux = fallback_block });
            const off_c: u32 = @intCast(out.insts.len);
            try out.insts.append(a, ssa.Inst.makeConst(.u64, slot_offset));
            const entry_id: u32 = @intCast(out.insts.len);
            try out.insts.append(a, .{ .op = .add, .ty = .u64, .lhs = vt_val, .rhs = off_c });
            const raw_id: u32 = @intCast(out.insts.len);
            try out.insts.append(a, .{ .op = .load32, .ty = .u64, .lhs = entry_id, .rhs = 0, .aux = ssa.NONE });
            const shift_c: u32 = @intCast(out.insts.len);
            try out.insts.append(a, ssa.Inst.makeConst(.u64, 32));
            const wide_id: u32 = @intCast(out.insts.len);
            try out.insts.append(a, .{ .op = .shl, .ty = .u64, .lhs = raw_id, .rhs = shift_c });
            const delta_id: u32 = @intCast(out.insts.len);
            try out.insts.append(a, .{ .op = .asr, .ty = .u64, .lhs = wide_id, .rhs = shift_c });
            const fn_addr_id: u32 = @intCast(out.insts.len);
            try out.insts.append(a, .{ .op = .add, .ty = .u64, .lhs = entry_id, .rhs = delta_id });
            const fb_call_id: u32 = @intCast(out.insts.len);
            var fb_call = call;
            try inliner.relocate(a, &out, f, i, &fb_call, map, .{});
            fb_call.aux = fn_addr_id;
            try out.insts.append(a, fb_call);
            incomings[arms.len] = .{ .block = fallback_block, .value = fb_call_id };
            try out.insts.append(a, .{ .op = .jump, .ty = .void, .aux = join_block });
            try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });

            // Emit join block.
            start = @intCast(out.insts.len);
            try out.insts.append(a, .{ .op = .block, .ty = .void, .aux = join_block });
            if (valued) {
                try out.insts.append(a, .{
                    .op = .phi,
                    .ty = call.ty,
                    .lhs = @intCast(out.phi_incomings.items.len),
                    .rhs = k_count + 1,
                    .aux = join_block,
                });
                try out.phi_incomings.appendSlice(a, incomings[0 .. arms.len + 1]);
            }
            assert(out.insts.len == site + emitted_at_site);
        }
        try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
    }
    try @import("cfg.zig").rebuildPreds(a, &out);
    for (dead_chain.ids[0..dead_chain.len]) |dead_id| {
        out.insts.set(map[dead_id], .{ .op = .nop, .ty = .void });
    }
    f.deinit(a);
    f.* = out;
}

fn guard(a: Allocator, f: *ssa.Function, site: usize, target: u32) !void {
    var out = f.*;
    out.insts = .{};
    out.blocks = .empty;
    out.call_args = .empty;
    out.phi_incomings = .empty;
    out.block_preds = .empty;
    errdefer out.deinit(a);
    const map = try a.alloc(Id, f.insts.len);
    defer a.free(map);
    const starts = try a.alloc(Id, f.blocks.items.len);
    defer a.free(starts);
    const ends = try a.alloc(Id, starts.len);
    defer a.free(ends);
    const call = f.insts.get(site);
    const valued = call.ty != .void;
    var offset: u32 = 0;
    for (f.blocks.items, 0..) |b, bi| {
        starts[bi] = @as(u32, @intCast(bi)) + offset;
        if (b.inst_start <= site and site < b.inst_end) offset = 3;
        ends[bi] = @as(u32, @intCast(bi)) + offset;
    }
    // fn_ptr, comparison, branch, two (marker, call, jump) arms, marker, optional phi.
    for (map, 0..) |*v, i| {
        v.* = @intCast(i);
        if (i >= site) v.* += if (valued) @as(u32, 10) else 9;
    }
    try out.insts.ensureTotalCapacity(a, f.insts.len + 10);
    for (f.blocks.items, 0..) |b, bi| {
        var start: u32 = @intCast(out.insts.len);
        for (b.inst_start..b.inst_end) |i| {
            var inst = f.insts.get(i);
            try inliner.relocate(a, &out, f, i, &inst, map, .{ .starts = starts, .ends = ends });
            if (i != site) {
                try out.insts.append(a, inst);
                continue;
            }
            const base = starts[bi];
            const ptr: u32 = @intCast(out.insts.len);
            try out.insts.append(a, .{ .op = .fn_ptr, .ty = .ptr, .aux = target });
            try out.insts.append(a, .{ .op = .cmp_eq, .ty = .i1, .lhs = inst.aux, .rhs = ptr });
            try out.insts.append(a, .{ .op = .branch, .ty = .void, .lhs = ptr + 1, .rhs = base + 1, .aux = base + 2 });
            var arms: [2]ssa.PhiIncoming = undefined;
            for (&arms, 0..) |*arm, k| {
                try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
                start = @intCast(out.insts.len);
                const block = base + 1 + @as(u32, @intCast(k));
                try out.insts.append(a, .{ .op = .block, .ty = .void, .aux = block });
                arm.* = .{ .block = block, .value = start + 1 };
                var dispatch = inst;
                if (k == 0) {
                    dispatch.op = .call;
                    dispatch.aux = target;
                } else {
                    dispatch = call;
                    try inliner.relocate(a, &out, f, i, &dispatch, map, .{});
                }
                try out.insts.append(a, dispatch);
                try out.insts.append(a, .{ .op = .jump, .ty = .void, .aux = base + 3 });
            }
            try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
            start = @intCast(out.insts.len);
            try out.insts.append(a, .{ .op = .block, .ty = .void, .aux = base + 3 });
            if (valued) {
                try out.insts.append(a, .{
                    .op = .phi,
                    .ty = call.ty,
                    .lhs = @intCast(out.phi_incomings.items.len),
                    .rhs = 2,
                    .aux = base + 3,
                });
                try out.phi_incomings.appendSlice(a, &arms);
            }
        }
        try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
    }
    try @import("cfg.zig").rebuildPreds(a, &out);
    f.deinit(a);
    f.* = out;
}

test "a method that comes from a constant vtable is called by name" {
    const t = std.testing;
    const a = t.allocator;
    // Which entry the distance is read from, and to which the program adds it.
    // The number of that place is added to the start of the constants, or at last.
    for ([_][2]u32{ .{ 0, 0 }, .{ 1, 1 }, .{ 0, 1 }, .{ 2, 2 } }) |entry| {
        for ([_]bool{ false, true }) |last| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            for ([_][]const u8{ "drop", "write" }) |name| {
                var g = try ssa.SsaBuilder.init(a, name, &.{.u64}, .u64);
                defer g.deinit();
                g.switchToBlock(try g.createBlock());
                try g.ret(try g.param(0));
                _ = try m.addFunction(a, try g.finish());
            }
            const table = try m.addVtable(a, &@as([16]u8, @splat(0)), &.{ 0, 1 });
            var b = try ssa.SsaBuilder.init(a, "calls", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const base = try b.reinterpret(try b.strPtr(table, 24), .u64);
            const by = try b.constU64(32);
            const far = try b.asr(try b.shl(try b.load32(base, 16 + 4 * entry[0]), by), by);
            const place = try b.constU64(16 + 4 * entry[1]);
            const to = if (last) try b.add(try b.add(base, far), place) else try b.add(try b.add(base, place), far);
            try b.ret(try b.callIndirect(to, .u64, &.{try b.param(0)}));
            const id = try m.addFunction(a, try b.finish());
            const known = entry[0] == entry[1] and entry[0] < 2;
            try t.expectEqual(@intFromBool(known), try run(a, &m, id));
            const f = &m.functions.items[id];
            const call = mem.findScalar(ssa.Op, f.insts.items(.op), .call);
            try t.expectEqual(known, call != null);
            if (call) |i| try t.expectEqual(entry[0], f.insts.items(.aux)[i]);
        }
    }
}

test "closed-world devirt promotes 1-type direct, 3-type guarded chain, and respects open/absent/visibility" {
    const t = std.testing;
    const a = t.allocator;
    const header: [12]u8 = @splat(0);

    const buildCaller = struct {
        fn make(alloc: Allocator, site_id: u32, slot_off: u32) !ssa.Function {
            var b = try ssa.SsaBuilder.init(alloc, "dispatch", &.{ .u64, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const data = try b.param(0);
            const vtable = try b.param(1);
            const entry = try b.add(vtable, try b.constU64(slot_off));
            const raw = try b.load32(entry, 0);
            b.insts.items(.aux)[raw] = site_id;
            const by = try b.constU64(32);
            const delta = try b.asr(try b.shl(raw, by), by);
            const addr = try b.add(entry, delta);
            try b.ret(try b.callIndirect(addr, .u64, &.{data}));
            return b.finish();
        }
    }.make;

    // 1. Closed 1-type becomes direct call with no call_indirect left.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var impl0 = try ssa.SsaBuilder.init(a, "impl0", &.{.u64}, .u64);
        defer impl0.deinit();
        impl0.switchToBlock(try impl0.createBlock());
        try impl0.ret(try impl0.add(try impl0.param(0), try impl0.constU64(1)));
        const fn0 = try m.addFunction(a, try impl0.finish());
        const vt0 = try m.addVtable(a, &header, &.{ fn0, fn0 });
        const caller = try m.addFunction(a, try buildCaller(a, 0, 16));
        m.devirt = .{
            .sites = try a.dupe(ssa.Devirt.Site, &.{.{
                .slot = 1,
                .slot_offset = 16,
                .closed = true,
                .targets_start = 0,
                .targets_len = 1,
                .concrete_count = 1,
            }}),
            .targets = try a.dupe(ssa.Devirt.Target, &.{.{
                .vtable_offset = vt0,
                .span_offset = vt0,
                .span_len = 20,
                .callee = fn0,
                .type_digest = 1,
                .impl_crate = ssa.NONE,
            }}),
        };
        try ssa.validateModule(a, &m);
        try t.expectEqual(@as(u32, 1), try run(a, &m, caller));
        try ssa.validateModule(a, &m);
        const ops = m.functions.items[caller].insts.items(.op);
        try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops, .call));
        try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, ops, .call_indirect));
    }

    // 2. Closed 3-type emits 3 direct call arms and keeps 1 fallback call_indirect; second run is idempotent (0).
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var fns: [3]u32 = undefined;
        var vts: [3]u32 = undefined;
        for (0..3) |k| {
            var g = try ssa.SsaBuilder.init(a, "impl", &.{.u64}, .u64);
            defer g.deinit();
            g.switchToBlock(try g.createBlock());
            try g.ret(try g.add(try g.param(0), try g.constU64(k + 1)));
            fns[k] = try m.addFunction(a, try g.finish());
            vts[k] = try m.addVtable(a, &header, &.{ fns[k], fns[k] });
        }
        const caller = try m.addFunction(a, try buildCaller(a, 0, 16));
        m.devirt = .{
            .sites = try a.dupe(ssa.Devirt.Site, &.{.{
                .slot = 1,
                .slot_offset = 16,
                .closed = true,
                .targets_start = 0,
                .targets_len = 3,
                .concrete_count = 3,
            }}),
            .targets = try a.dupe(ssa.Devirt.Target, &.{
                .{
                    .vtable_offset = vts[0],
                    .span_offset = vts[0],
                    .span_len = 20,
                    .callee = fns[0],
                    .type_digest = 1,
                    .impl_crate = ssa.NONE,
                },
                .{
                    .vtable_offset = vts[1],
                    .span_offset = vts[1],
                    .span_len = 20,
                    .callee = fns[1],
                    .type_digest = 2,
                    .impl_crate = ssa.NONE,
                },
                .{
                    .vtable_offset = vts[2],
                    .span_offset = vts[2],
                    .span_len = 20,
                    .callee = fns[2],
                    .type_digest = 3,
                    .impl_crate = ssa.NONE,
                },
            }),
        };
        try ssa.validateModule(a, &m);
        try t.expectEqual(@as(u32, 1), try run(a, &m, caller));
        try ssa.validateModule(a, &m);
        // Must not re-guard the fallback arm on a second round.
        try t.expectEqual(@as(u32, 0), try run(a, &m, caller));
        const ops = m.functions.items[caller].insts.items(.op);
        try t.expectEqual(@as(usize, 3), mem.countScalar(ssa.Op, ops, .call));
        try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, ops, .call_indirect));
    }

    // 3. Open world, absent object, unseen crate, and track_caller target all stay virtual with exact reasons.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var impl0 = try ssa.SsaBuilder.init(a, "impl0", &.{.u64}, .u64);
        defer impl0.deinit();
        impl0.switchToBlock(try impl0.createBlock());
        try impl0.ret(try impl0.param(0));
        const fn0 = try m.addFunction(a, try impl0.finish());
        const vt0 = try m.addVtable(a, &header, &.{ fn0, fn0 });
        const caller = try m.addFunction(a, try buildCaller(a, 0, 16));

        // Open library
        m.devirt = .{
            .program_open = .library,
            .sites = try a.dupe(ssa.Devirt.Site, &.{.{
                .slot = 1,
                .slot_offset = 16,
                .open = .library,
                .closed = false,
                .targets_start = 0,
                .targets_len = 1,
                .concrete_count = 1,
            }}),
            .targets = try a.dupe(ssa.Devirt.Target, &.{.{
                .vtable_offset = vt0,
                .span_offset = vt0,
                .span_len = 20,
                .callee = fn0,
                .type_digest = 1,
                .impl_crate = 1,
            }}),
            .visibility = .{
                .crate_count = 2,
                .crate_words = 1,
                // Crate 0 sees only crate 0 (not crate 1); crate 1 sees 0 and 1.
                .sees_bits = try a.dupe(u64, &.{ 0b01, 0b11 }),
                .fn_crate = try a.dupe(u32, &.{ 1, 0 }),
                .fn_takes_world = try a.dupe(bool, &.{ true, true }),
            },
        };
        const call_idx = mem.findScalar(ssa.Op, m.functions.items[caller].insts.items(.op), .call_indirect).?;
        try t.expectEqual(Decision{ .kept = .library }, decide(&m, m.functions.items, caller, call_idx, 0));
        try t.expectEqual(@as(u32, 0), try run(a, &m, caller));

        // Closed, but crate 0 cannot see crate 1's impl -> unseen_target.
        @constCast(m.devirt.sites)[0].open = .none;
        @constCast(m.devirt.sites)[0].closed = true;
        try t.expectEqual(Decision{ .kept = .unseen_target }, decide(&m, m.functions.items, caller, call_idx, 0));

        // Make crate 0 see crate 1, but mark target track_caller -> track_caller.
        @constCast(m.devirt.visibility.sees_bits)[0] = 0b11;
        @constCast(m.devirt.targets)[0].refused = .track_caller;
        try t.expectEqual(Decision{ .kept = .track_caller }, decide(&m, m.functions.items, caller, call_idx, 0));

        // Absent object (0 targets) -> absent.
        @constCast(m.devirt.sites)[0].targets_len = 0;
        @constCast(m.devirt.sites)[0].concrete_count = 0;
        try t.expectEqual(Decision{ .kept = .absent }, decide(&m, m.functions.items, caller, call_idx, 0));
    }

    // 4. Callee pointer also passed as a call argument must NOT be removed by deadLoadChain.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var impl0 = try ssa.SsaBuilder.init(a, "impl0", &.{ .u64, .ptr }, .u64);
        defer impl0.deinit();
        impl0.switchToBlock(try impl0.createBlock());
        try impl0.ret(try impl0.param(0));
        const fn0 = try m.addFunction(a, try impl0.finish());
        const vt0 = try m.addVtable(a, &header, &.{ fn0, fn0 });

        var cb = try ssa.SsaBuilder.init(a, "caller_reuses_callee", &.{ .u64, .ptr }, .u64);
        defer cb.deinit();
        cb.switchToBlock(try cb.createBlock());
        const data = try cb.param(0);
        const vt = try cb.param(1);
        const slot = try cb.add(vt, try cb.constU64(16));
        const raw = try cb.load32(slot, 0);
        cb.insts.items(.aux)[raw] = 0;
        const by = try cb.constU64(32);
        const signed = try cb.asr(try cb.shl(raw, by), by);
        const addr = try cb.add(slot, signed);
        // Pass `addr` as BOTH the indirect callee AND a regular argument!
        const res = try cb.callIndirect(addr, .u64, &.{ data, addr });
        try cb.ret(res);
        const caller = try m.addFunction(a, try cb.finish());

        m.devirt = .{
            .sites = try a.dupe(ssa.Devirt.Site, &.{.{
                .slot = 1,
                .slot_offset = 16,
                .open = .none,
                .closed = true,
                .targets_start = 0,
                .targets_len = 1,
                .concrete_count = 1,
            }}),
            .targets = try a.dupe(ssa.Devirt.Target, &.{.{
                .vtable_offset = vt0,
                .span_offset = vt0,
                .span_len = 20,
                .callee = fn0,
                .type_digest = 42,
                .impl_crate = ssa.NONE,
            }}),
        };
        try t.expectEqual(@as(u32, 1), try run(a, &m, caller));
        // Clear tags before validateModule (or keep them valid) and verify SSA stays 100% valid!
        try ssa.validateModule(a, &m);
    }
}
