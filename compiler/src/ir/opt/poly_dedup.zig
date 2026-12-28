//! Closed-module identical body folding after layout lowering. SSA already
//! erases nominal types and numbers values locally. Keep widths, opcodes
//! (including signedness), control flow and every module-relative reference.
//! These IDs are local to a single module, not cross-module cache keys.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Edges = ssa.remap.Edges;
const Allocator = std.mem.Allocator;
pub const ValId = @import("../../cas.zig").ContentId;
const mem = std.mem;

pub const Options = struct {
    /// Any externally referenced symbols whose names must survive.
    roots: []const ssa.FnId = &.{},
    /// Actual body lengths from the original code image, indexed by old FnId.
    /// Excludes inter-function padding and linker relaxation.
    code_sizes: ?[]const usize = null,
};

pub const Result = struct {
    /// Indexed by original FnId. Use for all handles outside Module.
    aliases: []ssa.FnId,
    folded: usize = 0,
    ir_bytes_saved: usize = 0,
    code_bytes_saved: ?usize = null,

    pub fn deinit(self: Result, a: Allocator) void {
        a.free(self.aliases);
    }
};

const Columns = [15][]const u8;

fn columns(f: *const ssa.Function) Columns {
    // Only dense columns, never struct padding, capacity or allocator state.
    comptime {
        if (@import("builtin").cpu.arch.endian() != .little or
            @sizeOf(ssa.BlockInfo) != 16 or @sizeOf(ssa.PhiIncoming) != 8 or
            @typeInfo(ssa.Function).@"struct".field_names.len != 16 or
            @typeInfo(ssa.Inst).@"struct".field_names.len != 5)
            @compileError("review SSA body key layout");
    }
    const bytes = mem.sliceAsBytes;
    return .{
        mem.asBytes(&f.attrs),
        mem.asBytes(&f.system_heap),
        mem.asBytes(&f.param_noalias_mask),
        bytes(f.param_types[0..f.param_count]),
        mem.asBytes(&f.ret_type),
        mem.asBytes(&f.convention),
        bytes(f.insts.items(.op)),
        bytes(f.insts.items(.ty)),
        bytes(f.insts.items(.lhs)),
        bytes(f.insts.items(.rhs)),
        bytes(f.insts.items(.aux)),
        bytes(f.blocks.items),
        bytes(f.block_preds.items),
        bytes(f.phi_incomings.items),
        bytes(f.call_args.items),
    };
}

pub fn valId(f: *const ssa.Function) ValId {
    var h = std.crypto.hash.Blake3.init(.{});
    h.update("blaze.ssa.body.v7");
    for (columns(f)) |data| {
        const len: u64 = data.len;
        h.update(mem.asBytes(&len));
        h.update(data);
    }
    var id: ValId = undefined;
    h.final(&id);
    return id;
}

// Only byte equality authorizes a rewrite.
fn equal(a: *const ssa.Function, b: *const ssa.Function) bool {
    for (columns(a), columns(b)) |x, y| {
        if (!mem.eql(u8, x, y)) return false;
    }
    return true;
}

/// Requires well-formed, owned SSA. All fallible work precedes mutation.
/// The allocator must be the one owning the original functions. Address-
/// taken functions stay unique so pointer equality is preserved.
pub fn deduplicateModule(a: Allocator, module: *ssa.Module, options: Options) !Result {
    const funcs = module.functions.items;
    if (funcs.len > ssa.NONE) return error.TooManyFunctions;
    if (options.code_sizes) |sizes| {
        if (sizes.len != funcs.len) return error.InvalidCodeSizes;
    }
    const pinned = try a.alloc(bool, funcs.len);
    defer a.free(pinned);
    @memset(pinned, false);
    for (options.roots) |id| {
        if (id >= funcs.len) return error.InvalidFunctionReference;
        pinned[id] = true;
    }
    if (module.personality) |id| {
        if (id >= funcs.len) return error.InvalidFunctionReference;
        pinned[id] = true;
    }
    for (module.vtable_entries.items) |entry| {
        if (entry.callee >= funcs.len) return error.InvalidFunctionReference;
        pinned[entry.callee] = true;
    }
    for (module.data_pointers.items) |p| {
        if (p.target == .function) {
            if (p.target.function >= funcs.len) return error.InvalidFunctionReference;
            pinned[p.target.function] = true;
        }
    }
    for (module.definitions.items) |d| {
        if (d.at == .code) {
            if (d.at.code.function >= funcs.len) return error.InvalidFunctionReference;
            pinned[d.at.code.function] = true;
        }
    }
    for (funcs) |*f| {
        var edges = Edges{ .ops = f.insts.items(.op) };
        while (edges.next(true)) |index| {
            const id = f.insts.items(.aux)[index];
            if (id >= funcs.len) return error.InvalidFunctionReference;
            if (edges.ops[index] == .fn_ptr) pinned[id] = true;
        }
        if (f.machine) |m| {
            for (m.refs) |*r| {
                if (r.target()) |id| {
                    if (id.* >= funcs.len) return error.InvalidFunctionReference;
                    if (r.kind == .function) pinned[id.*] = true;
                }
            }
        }
    }

    const result = try fold(a, module, pinned, options.code_sizes);
    if (module.personality) |*id| id.* = result.aliases[id.*];
    for (module.vtable_entries.items) |*entry| entry.callee = result.aliases[entry.callee];
    for (module.data_pointers.items) |*p| {
        if (p.target == .function) {
            p.target.function = result.aliases[p.target.function];
        }
    }
    for (module.definitions.items) |*d| {
        if (d.at == .code) {
            d.at.code.function = result.aliases[d.at.code.function];
        }
    }
    return result;
}

const Bodies = struct {
    funcs: []const ssa.Function,

    pub fn hash(self: Bodies, i: ssa.FnId) u64 {
        const digest = valId(&self.funcs[i]);
        return mem.readInt(u64, digest[0..8], .little);
    }

    pub fn eql(self: Bodies, i: ssa.FnId, j: ssa.FnId) bool {
        return equal(&self.funcs[i], &self.funcs[j]);
    }
};

fn fold(a: Allocator, module: *ssa.Module, pinned: []bool, sizes_opt: ?[]const usize) !Result {
    const funcs = module.functions.items;
    if (funcs.len > ssa.NONE) return error.TooManyFunctions;
    const aliases = try a.alloc(ssa.FnId, funcs.len);
    errdefer a.free(aliases);
    var result = Result{ .aliases = aliases, .code_bytes_saved = if (sizes_opt != null) 0 else null };
    const ctx = Bodies{ .funcs = funcs };
    var table: std.HashMapUnmanaged(ssa.FnId, void, Bodies, 80) = .empty;
    defer table.deinit(a);
    try table.ensureTotalCapacityContext(a, @intCast(funcs.len), ctx);
    var next: ssa.FnId = 0;
    for (funcs, pinned, 0..) |*f, keep, i| {
        if (f.param_count > ssa.MAX_PARAMS) return error.InvalidSignature;
        if (!keep and f.insts.len != 0 and !mem.eql(u8, f.name, "main") and !mem.eql(u8, f.name, "_start")) {
            const entry = table.getOrPutAssumeCapacityContext(@intCast(i), ctx);
            if (entry.found_existing) {
                aliases[i] = aliases[entry.key_ptr.*];
                result.folded += 1;

                for (columns(f)[3..]) |data| result.ir_bytes_saved += data.len;
                if (sizes_opt) |sizes| {
                    result.code_bytes_saved = try std.math.add(usize, result.code_bytes_saved.?, sizes[i]);
                }
                continue;
            }
        }
        aliases[i] = next;
        next += 1;
    }

    if (next == funcs.len) return result;
    for (funcs) |*f| {
        const insts = f.insts.slice();
        var edges = Edges{ .ops = insts.items(.op) };
        const targets = insts.items(.aux);
        while (edges.next(true)) |index| targets[index] = aliases[targets[index]];
        if (f.machine) |m| {
            for (m.refs) |*r| {
                if (r.target()) |id| {
                    id.* = aliases[id.*];
                }
            }
        }
    }
    // Aliases address retained code, but only the first owner contributes
    // debug origins and dirty bits to the compacted module.
    var write: usize = 0;
    for (funcs, aliases, 0..) |*f, dest, i| {
        if (dest != write) {
            // After the final lookup, aliases name already compacted owners.
            funcs[dest].profile_count +|= f.profile_count;
            funcs[dest].profile_cold = funcs[dest].profile_cold and f.profile_cold;
            f.deinit(a);
            continue;
        }
        if (write != i) funcs[write] = f.*;
        write += 1;
    }
    module.functions.items.len = write;
    return result;
}
