//! Closed-module identical body folding after layout lowering. SSA already
//! erases nominal types and numbers values locally. Keep widths, opcodes
//! (including signedness), control flow and every module-relative reference.
//! These IDs are local to a single module, not cross-module cache keys.
const std = @import("std");
const ssa = @import("../ssa.zig");
const Edges = @import("remap.zig").Edges;
const Allocator = std.mem.Allocator;
pub const ValId = @import("../../valid_store.zig").ValId;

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

const Columns = [11][]const u8;

fn columns(f: *const ssa.Function) Columns {
    // Only dense columns, never struct padding, capacity or allocator state.
    comptime {
        if (@import("builtin").cpu.arch.endian() != .little or
            @sizeOf(ssa.BlockInfo) != 16 or @sizeOf(ssa.PhiIncoming) != 8 or
            @typeInfo(ssa.Function).@"struct".field_names.len != 9 or
            @typeInfo(ssa.Inst).@"struct".field_names.len != 5)
            @compileError("review SSA body key layout");
    }
    const bytes = std.mem.sliceAsBytes;
    return .{
        bytes(f.param_types[0..f.param_count]),
        std.mem.asBytes(&f.ret_type),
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
    h.update("blaze.ssa.body.v1");
    for (columns(f)) |data| {
        const len: u64 = data.len;
        h.update(std.mem.asBytes(&len));
        h.update(data);
    }
    var id: ValId = undefined;
    h.final(&id);
    return id;
}

// BLAKE3 selects a candidate. Only byte equality authorizes a rewrite.
fn equal(a: *const ssa.Function, b: *const ssa.Function) bool {
    for (columns(a), columns(b)) |x, y| {
        if (!std.mem.eql(u8, x, y)) return false;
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
    for (module.vtable_entries.items) |entry| {
        if (entry.callee >= funcs.len) return error.InvalidFunctionReference;
        pinned[entry.callee] = true;
    }
    for (funcs, pinned) |*f, *keep| {
        if (f.param_count > ssa.MAX_PARAMS) return error.InvalidSignature;
        if (f.insts.len == 0 or std.mem.eql(u8, f.name, "main") or std.mem.eql(u8, f.name, "_start")) keep.* = true;
        var edges = Edges{ .ops = f.insts.items(.op) };
        while (edges.next(true)) |index| {
            const id = f.insts.items(.aux)[index];
            if (id >= funcs.len) return error.InvalidFunctionReference;
            if (edges.ops[index] == .fn_ptr) pinned[id] = true;
        }
    }

    const aliases = try a.alloc(ssa.FnId, funcs.len);
    errdefer a.free(aliases);
    var result = Result{ .aliases = aliases, .code_bytes_saved = if (options.code_sizes != null) 0 else null };
    var table: std.AutoHashMapUnmanaged(ValId, ssa.FnId) = .empty;
    defer table.deinit(a);
    var next: ssa.FnId = 0;
    for (funcs, pinned, 0..) |*f, keep, i| {
        if (!keep) {
            const entry = try table.getOrPut(a, valId(f));
            if (!entry.found_existing) {
                entry.value_ptr.* = @intCast(i);
            } else if (equal(f, &funcs[entry.value_ptr.*])) {
                aliases[i] = aliases[entry.value_ptr.*];
                result.folded += 1;
                for (columns(f)[2..]) |data| result.ir_bytes_saved += data.len;
                if (options.code_sizes) |sizes| {
                    result.code_bytes_saved = try std.math.add(usize, result.code_bytes_saved.?, sizes[i]);
                }
                continue;
            }
        }
        aliases[i] = next;
        next += 1;
    }

    // First occurrence order makes every alias point strictly behind the
    // write cursor. Move retained owners once, never duplicate allocations.
    var write: usize = 0;
    for (funcs, aliases) |*f, dest| {
        if (dest < write) {
            f.deinit(a);
            continue;
        }
        var edges = Edges{ .ops = f.insts.items(.op) };
        const targets = f.insts.items(.aux);
        while (edges.next(true)) |index| {
            targets[index] = aliases[targets[index]];
        }
        funcs[write] = f.*;
        write += 1;
    }
    module.functions.items.len = write;
    for (module.vtable_entries.items) |*entry| entry.callee = aliases[entry.callee];
    return result;
}
