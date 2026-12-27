const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Function = ssa.Function;
const BlockId = ssa.BlockId;
const FnId = ssa.FnId;
const assert = std.debug.assert;

/// A slot in the initialized globals that holds an address in the image, in the globals or in an import.
pub const DataPointer = struct {
    at: u32,
    target: union(enum) { image: u32, global: u32, external: ssa.ImportAddress },
};
/// A shared library of Linux that a script or `#[link]` names: `name` as they spell it, `soname` as the loader finds
/// it.
pub const Needed = struct { name: []const u8, soname: []const u8 };
pub const Part = ssa.Machine.Ref.Part;
pub const GlobalPatch = struct {
    word_idx: u32,
    part: Part = .site,
    target: union(enum) {
        /// An offset in the globals.
        global: u32,
        /// The number of a thread-local. Each code generator says how long the site is and what it may change.
        thread: u32,
    },
    /// Bytes after the start of a thread-local, for a part of an address.
    offset: u32 = 0,
    rd: u5,
    /// Machine input has no SSA site and never enters the native store.
    site: ssa.ValueId = ssa.NONE,

    pub fn rebind(p: *GlobalPatch, f: *const Function) bool {
        if (p.site >= f.insts.len) return false;
        const op = f.insts.items(.op)[p.site];
        switch (p.target) {
            .global => {
                if (op != .global_addr) return false;
                p.target = .{ .global = f.insts.items(.lhs)[p.site] };
            },
            .thread => {
                if (op != .thread_addr) return false;
                p.target = .{ .thread = f.insts.items(.lhs)[p.site] };
            },
        }
        return true;
    }

    /// How many instructions of aarch64 the site is. An `adrp` and an `add` or a load give any other address.
    pub fn words(p: GlobalPatch) u32 {
        if (p.part != .site) return 1;
        return switch (p.target) {
            .global => 2,
            .thread => 4,
        };
    }

    /// For an image that has no place for thread-locals.
    pub fn global(p: GlobalPatch) error{UnsupportedThreadLocal}!u32 {
        return switch (p.target) {
            .global => |offset| offset,
            .thread => error.UnsupportedThreadLocal,
        };
    }
};

pub const ExternPatch = struct {
    word_idx: u32,
    part: Part = .site,
    sym_id: u32,
    rd: u5,
    /// Machine input has no SSA site and never enters the native store.
    site: ssa.ValueId = ssa.NONE,

    pub fn rebind(p: *ExternPatch, f: *const Function) bool {
        if (p.site >= f.insts.len or f.insts.items(.op)[p.site] != .extern_addr) return false;
        p.sym_id = f.insts.items(.lhs)[p.site];
        return true;
    }

    /// Like `GlobalPatch.words`.
    pub fn words(p: ExternPatch) u32 {
        return if (p.part == .site) 2 else 1;
    }
};

pub const LocTag = enum(u8) {
    none = 0,
    reg = 1,
    spill = 2,
    stack_obj = 3,
    remat = 4,
};

pub const Loc = struct {
    tag: LocTag = .none,
    /// Register number, byte offset from SP, or constant instruction index (.remat).
    val: u32 = 0,
};

pub const CallPatch = struct {
    word_idx: u32,
    callee: FnId,
    /// Machine input has no SSA site and never enters the native store.
    site: ssa.ValueId = ssa.NONE,

    pub fn rebind(p: *CallPatch, f: *const Function) bool {
        if (p.site >= f.insts.len or f.insts.items(.op)[p.site] != .call) return false;
        p.callee = f.insts.items(.aux)[p.site];
        return true;
    }
};

/// A call whose callee may unwind into this function, in code units (words on Arm, bytes on
/// x86-64). The unwinder looks up the unit before `returns`, the return address.
pub const Landing = struct {
    returns: u32,
    /// First unit of the landing pad. The emitter holds the block here until it has placed it.
    pad: u32,
    /// The panic stops here. The unwinder asks before it unwinds anything.
    catches: bool,

    /// Of the call `i`, which `Function.unwinds`.
    pub fn of(f: *const Function, i: usize, returns: u32) Landing {
        const pad = f.insts.items(.rhs)[i + 1];
        const caught = f.blocks.items[pad].inst_start + 1;
        return .{
            .returns = returns,
            .pad = pad,
            .catches = f.insts.items(.aux)[caught] == @backingInt(ssa.Op.Landing.catch_all),
        };
    }

    pub fn place(landings: []Landing, starts: anytype) void {
        for (landings) |*l| l.pad = @intCast(starts[l.pad]);
    }
};

pub const FnAddrPatch = struct {
    word_idx: u32,
    part: Part = .site,
    target_fn: FnId,
    rd: u5,
    /// Machine input has no SSA site and never enters the native store.
    site: ssa.ValueId = ssa.NONE,

    pub fn rebind(p: *FnAddrPatch, f: *const Function) bool {
        if (p.site >= f.insts.len or f.insts.items(.op)[p.site] != .fn_ptr) return false;
        p.target_fn = f.insts.items(.aux)[p.site];
        return true;
    }
};

pub const RodataPatch = struct {
    word_idx: u32,
    rodata_offset: u32,
    rd: u5,
    /// Machine input has no SSA site and never enters the native store.
    site: ssa.ValueId = ssa.NONE,

    pub fn rebind(p: *RodataPatch, f: *const Function) bool {
        if (p.site >= f.insts.len or f.insts.items(.op)[p.site] != .str_ptr) return false;
        p.rodata_offset = f.insts.items(.lhs)[p.site];
        return true;
    }
};

/// Tracks original SSA instruction indices in `orig` for every module-reference op
/// (`.call`, `.fn_ptr`, `.str_ptr`, `.global_addr`, `.extern_addr`, `.thread_addr`)
/// across backend lowering passes so cached machine code rebinds to the exact original sites.
pub const RefSites = struct {
    orig: *const Function,
    has_refs: bool,
    sites: []const u32 = &.{},

    pub fn isRef(op: ssa.Op) bool {
        return switch (op) {
            .call, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .thread_addr => true,
            else => false,
        };
    }

    pub fn targetOf(f: *const Function, i: usize) u32 {
        return switch (f.insts.items(.op)[i]) {
            .call, .fn_ptr => f.insts.items(.aux)[i],
            .str_ptr, .global_addr, .extern_addr, .thread_addr => f.insts.items(.lhs)[i],
            else => unreachable,
        };
    }

    pub fn init(orig: *const Function) RefSites {
        for (orig.insts.items(.op)) |op| {
            if (isRef(op)) return .{ .orig = orig, .has_refs = true };
        }
        return .{ .orig = orig, .has_refs = false };
    }

    pub fn at(self: RefSites, cur: *const Function, i: usize) u32 {
        const op = cur.insts.items(.op)[i];
        assert(isRef(op));
        const site: u32 = if (self.sites.len != 0) self.sites[i] else @intCast(i);
        assert(site < self.orig.insts.len);
        assert(self.orig.insts.items(.op)[site] == op);
        assert(targetOf(self.orig, site) == targetOf(cur, i));
        return site;
    }

    /// Tag all module-ref ops in `f` with their original site indices so block-duplicating
    /// or CFG-rewriting passes (`lowerLoops`, `joined_branches`) preserve exact provenance.
    pub fn tag(self: RefSites, tmp: Allocator, f: *const Function) !Function {
        var tagged = try f.clone(tmp);
        const ops = tagged.insts.items(.op);
        const lhs = tagged.insts.items(.lhs);
        const aux = tagged.insts.items(.aux);
        for (ops, lhs, aux, 0..) |op, *l, *a_slot, i| {
            const site: u32 = if (self.sites.len != 0) self.sites[i] else @intCast(i);
            switch (op) {
                .call, .fn_ptr => a_slot.* = site,
                .str_ptr, .global_addr, .extern_addr, .thread_addr => l.* = site,
                else => {},
            }
        }
        return tagged;
    }

    /// Extract original site indices from a tagged lowered function and restore real targets from `orig`.
    pub fn extract(self: *RefSites, tmp: Allocator, f: *Function) !void {
        if (!self.has_refs) return;
        const sites = try tmp.alloc(u32, f.insts.len);
        @memset(sites, ssa.NONE);
        const orig_ops = self.orig.insts.items(.op);
        const orig_lhs = self.orig.insts.items(.lhs);
        const orig_aux = self.orig.insts.items(.aux);
        const ops = f.insts.items(.op);
        const lhs = f.insts.items(.lhs);
        const aux = f.insts.items(.aux);
        for (ops, lhs, aux, 0..) |op, *l, *a_slot, i| {
            switch (op) {
                .call, .fn_ptr => {
                    const site = a_slot.*;
                    assert(site < orig_ops.len);
                    assert(orig_ops[site] == op);
                    sites[i] = site;
                    a_slot.* = orig_aux[site];
                },
                .str_ptr, .global_addr, .extern_addr, .thread_addr => {
                    const site = l.*;
                    assert(site < orig_ops.len);
                    assert(orig_ops[site] == op);
                    sites[i] = site;
                    l.* = orig_lhs[site];
                },
                else => {},
            }
        }
        self.sites = sites;
    }

    /// Snapshot the ordered sequence of original site IDs before order-preserving rewrites
    /// that may mutate `cur` in place.
    pub fn snapshot(self: RefSites, tmp: Allocator, cur: *const Function) ![]const u32 {
        if (!self.has_refs) return &.{};
        const ops = cur.insts.items(.op);
        var count: usize = 0;
        for (ops) |op| count += @intFromBool(isRef(op));
        const seq = try tmp.alloc(u32, count);
        var k: usize = 0;
        for (ops, 0..) |op, i| {
            if (!isRef(op)) continue;
            seq[k] = if (self.sites.len != 0) self.sites[i] else @intCast(i);
            k += 1;
        }
        assert(k == count);
        return seq;
    }

    /// Reconstruct `sites` after order-preserving rewrites from a prior `snapshot`.
    pub fn restoreOrder(self: *RefSites, tmp: Allocator, seq: []const u32, next_f: *const Function) !void {
        if (!self.has_refs) return;
        const sites = try tmp.alloc(u32, next_f.insts.len);
        @memset(sites, ssa.NONE);
        const orig_ops = self.orig.insts.items(.op);
        var k: usize = 0;
        for (next_f.insts.items(.op), 0..) |op, i| {
            if (!isRef(op)) continue;
            assert(k < seq.len);
            const site = seq[k];
            assert(site < orig_ops.len);
            assert(orig_ops[site] == op);
            assert(targetOf(self.orig, site) == targetOf(next_f, i));
            sites[i] = site;
            k += 1;
        }
        assert(k == seq.len);
        self.sites = sites;
    }

    /// Map original site indices across an explicit instruction map (`splits.map` / `Lower.follow`).
    pub fn remapByMap(
        self: *RefSites,
        tmp: Allocator,
        prev_f: *const Function,
        next_len: usize,
        map: []const u32,
    ) !void {
        if (!self.has_refs) return;
        const sites = try tmp.alloc(u32, next_len);
        @memset(sites, ssa.NONE);
        for (prev_f.insts.items(.op), map, 0..) |op, to, i| {
            if (!isRef(op)) continue;
            sites[to] = if (self.sites.len != 0) self.sites[i] else @intCast(i);
        }
        self.sites = sites;
    }
};

/// What replaces references to the imports that the module itself defines.
pub const Settled = struct {
    /// By import: its number among those that stay, or its definition.
    places: []const union(enum) { import: u32, code: u32, global: u32 },

    /// Drops the defined ones from `names`. `offsets`: where each function starts.
    pub fn init(
        a: Allocator,
        definitions: []const ssa.Definition,
        names: *std.ArrayListUnmanaged([]u8),
        offsets: []const u32,
    ) error{ OutOfMemory, UnsupportedOp }!Settled {
        const places = try a.alloc(std.meta.Elem(@FieldType(Settled, "places")), names.items.len);
        errdefer a.free(places);
        @memset(places, .{ .import = 0 });
        for (definitions) |d| {
            if (d.sym >= places.len or places[d.sym] != .import) return error.UnsupportedOp;
            places[d.sym] = switch (d.at) {
                .global => |offset| .{ .global = offset },
                .code => |c| if (c.function < offsets.len)
                    .{ .code = offsets[c.function] + c.offset }
                else
                    return error.UnsupportedOp,
            };
        }
        var kept: u32 = 0;
        for (places, names.items) |*place, name| switch (place.*) {
            .import => {
                place.import = kept;
                names.items[kept] = name;
                kept += 1;
            },
            .code, .global => a.free(name),
        };
        names.items.len = kept;
        return .{ .places = places };
    }

    pub fn pointers(s: Settled, list: []DataPointer) void {
        for (list) |*p| {
            if (p.target == .external) {
                const to = p.target.external;
                // It wraps as the loader's addition would.
                const distance: u32 = @bitCast(to.distance);
                p.target = switch (s.places[to.sym]) {
                    .import => |n| .{ .external = .{ .sym = n, .distance = to.distance } },
                    .code => |at| .{ .image = at +% distance },
                    .global => |at| .{ .global = at +% distance },
                };
            }
        }
    }
};

pub const Move = struct {
    dst: Loc,
    src: Loc,
    /// When true, narrow 32-bit float transfers leaving XMM zero-extend the upper 32 bits.
    narrow32: bool = false,
};

pub inline fn alignUp(val: u32, alignment: u32) u32 {
    return (val + alignment - 1) & ~(alignment - 1);
}

pub fn collectPhiMoves(
    allocator: Allocator,
    func: *const Function,
    pred_blk: BlockId,
    target_blk: BlockId,
    locs: []const Loc,
    out: *std.ArrayListUnmanaged(Move),
) !void {
    out.clearRetainingCapacity();
    const blk = func.blocks.items[target_blk];
    const ops = func.insts.items(.op);
    var i: u32 = blk.inst_start + 1;
    while (i < blk.inst_end and ops[i] == .phi) : (i += 1) {
        const dst = locs[i];
        if (dst.tag == .none) continue;
        for (func.phiArgsOf(i)) |inc| {
            if (inc.block == pred_blk) {
                const src = locs[inc.value];
                if (dst.tag != src.tag or dst.val != src.val) {
                    try out.append(allocator, .{
                        .dst = dst,
                        .src = src,
                        .narrow32 = func.insts.items(.ty)[i] == .f32,
                    });
                }
                break;
            }
        }
    }
}

/// Resolves simultaneous register/stack parallel moves (including cycles like `(a, b) = (b, a)`).
/// The emitter implements pub fn emitMove(self, dst: Loc, src: Loc) !void.
/// Its normal moves must preserve cycle_reg, which is outside the move set.
pub fn emitParallelMoves(allocator: Allocator, moves_in: []const Move, cycle_reg: u5, emitter: anytype) !void {
    if (moves_in.len == 0) return;
    const Emitter = switch (@typeInfo(@TypeOf(emitter))) {
        .pointer => |p| p.child,
        else => @TypeOf(emitter),
    };
    const has_kind = comptime @hasDecl(Emitter, "emitMoveKind");

    var pending: std.ArrayListUnmanaged(Move) = .empty;
    defer pending.deinit(allocator);
    try pending.ensureTotalCapacity(allocator, moves_in.len);
    // A move onto itself would look like a cycle and cost two moves.
    for (moves_in) |m| if (m.dst.tag != m.src.tag or m.dst.val != m.src.val) pending.appendAssumeCapacity(m);

    while (pending.items.len > 0) {
        // Find a move whose `dst` is not read as `src` by any remaining pending move.
        var ready_idx: ?usize = null;
        for (pending.items, 0..) |m, idx| {
            var blocked = false;
            for (pending.items) |other| {
                if (other.src.tag == m.dst.tag and other.src.val == m.dst.val) {
                    blocked = true;
                    break;
                }
            }
            if (!blocked) {
                ready_idx = idx;
                break;
            }
        }

        if (ready_idx) |idx| {
            const m = pending.swapRemove(idx);
            if (has_kind) {
                try emitter.emitMoveKind(m.dst, m.src, m.narrow32);
            } else {
                try emitter.emitMove(m.dst, m.src);
            }
        } else {
            // Save one source and redirect all reads of it.
            const saved = pending.items[0];
            if (has_kind) {
                try emitter.emitMoveKind(.{ .tag = .reg, .val = cycle_reg }, saved.src, saved.narrow32);
            } else {
                try emitter.emitMove(.{ .tag = .reg, .val = cycle_reg }, saved.src);
            }
            for (pending.items) |*m| {
                if (m.src.tag == saved.src.tag and m.src.val == saved.src.val) {
                    m.src = .{ .tag = .reg, .val = cycle_reg };
                }
            }
        }
    }
}
