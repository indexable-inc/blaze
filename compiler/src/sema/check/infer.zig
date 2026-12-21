//! Body-local variables share a u32 with the immutable workspace TypeIds.
//! A root points to itself until bound, then directly to a workspace type.
const std = @import("std");
const t = @import("../typeck/types.zig");
const Allocator = std.mem.Allocator;
pub const first_var: u32 = 0x8000_0000;

pub const Kind = enum {
    any,
    integer,
    float,

    fn accepts(k: Kind, ty: u32) bool {
        if (ty == t.TY_ERROR) return true;
        return switch (k) {
            .any => true,
            .integer => switch (ty) {
                t.TY_U8...t.TY_ISIZE, t.TY_U128, t.TY_I128 => true,
                else => false,
            },
            .float => ty == t.TY_F32 or ty == t.TY_F64,
        };
    }
};

const Row = struct { parent: u32, kind: Kind, rank: u8 = 0 };
const Undo = struct { index: u32, old: Row };
pub const Mark = struct { depth: usize, len: usize, changes: usize };

/// All storage belongs to the worker's body arena.
pub const Infer = struct {
    vars: std.MultiArrayList(Row) = .empty,
    changes: std.ArrayList(Undo) = .empty,
    depth: usize = 0,

    pub fn fresh(self: *Infer, a: Allocator, kind: Kind) Allocator.Error!u32 {
        if (self.vars.len >= first_var) return error.OutOfMemory;
        const id = first_var + @as(u32, @intCast(self.vars.len));
        try self.vars.append(a, .{ .parent = id, .kind = kind });
        return id;
    }

    pub fn checkpoint(self: *Infer) Mark {
        self.depth += 1;
        return .{ .depth = self.depth, .len = self.vars.len, .changes = self.changes.items.len };
    }

    pub fn rollback(self: *Infer, mark: Mark) void {
        std.debug.assert(self.depth == mark.depth);
        while (self.changes.items.len > mark.changes) {
            const undo = self.changes.pop().?;
            self.vars.set(undo.index, undo.old);
        }
        self.vars.shrinkRetainingCapacity(mark.len);
        self.depth -= 1;
    }

    pub fn commit(self: *Infer, mark: Mark) void {
        std.debug.assert(self.depth == mark.depth);
        self.depth -= 1;
        if (self.depth == 0) self.changes.clearRetainingCapacity();
    }

    pub fn resolve(self: *Infer, ty: u32) u32 {
        if (ty < first_var) return ty;
        const parents = self.vars.items(.parent);
        var root = ty;
        while (root >= first_var) {
            const next = parents[root - first_var];
            if (next == root) break;
            root = next;
        }
        // Keep speculative reads allocation-free and reversible. Rank bounds
        // their depth by log2(variable count) until the outermost commit.
        if (self.depth == 0) {
            var id = ty;
            while (id != root) {
                const link = &parents[id - first_var];
                id = link.*;
                link.* = root;
            }
        }
        return root;
    }

    pub fn kindOf(self: *Infer, ty: u32) ?Kind {
        const root = self.resolve(ty);
        if (root < first_var) return null;
        return self.vars.items(.kind)[root - first_var];
    }

    /// Apply fallback only after collecting all constraints. An unconstrained
    /// general variable provides no evidence for a successful check.
    pub fn defaultType(self: *Infer, ty: u32) u32 {
        const root = self.resolve(ty);
        if (root < first_var) return root;
        return switch (self.vars.items(.kind)[root - first_var]) {
            .integer => t.TY_I32,
            .float => t.TY_F64,
            .any => t.TY_ERROR,
        };
    }

    fn save(self: *Infer, index: u32) void {
        if (self.depth != 0)
            self.changes.appendAssumeCapacity(.{ .index = index, .old = self.vars.get(index) });
    }

    pub fn unify(self: *Infer, a: Allocator, x: u32, y: u32) Allocator.Error!bool {
        var lhs = self.resolve(x);
        var rhs = self.resolve(y);
        if (lhs == rhs) return true;
        if (lhs < first_var) std.mem.swap(u32, &lhs, &rhs);
        if (lhs < first_var) return lhs == t.TY_ERROR or rhs == t.TY_ERROR;

        const kinds = self.vars.items(.kind);
        if (rhs < first_var) {
            const index = lhs - first_var;
            if (!kinds[index].accepts(rhs)) return false;
            if (self.depth != 0) try self.changes.ensureUnusedCapacity(a, 1);
            self.save(index);
            self.vars.items(.parent)[index] = rhs;
            return true;
        }

        var i = lhs - first_var;
        var j = rhs - first_var;
        const ranks = self.vars.items(.rank);
        if (ranks[i] < ranks[j]) std.mem.swap(u32, &i, &j);
        if (kinds[i] != .any and kinds[j] != .any and kinds[i] != kinds[j]) return false;
        if (self.depth != 0) try self.changes.ensureUnusedCapacity(a, 2);
        self.save(i);
        self.save(j);
        if (kinds[i] == .any) kinds[i] = kinds[j];
        if (ranks[i] == ranks[j]) ranks[i] += 1;
        self.vars.items(.parent)[j] = first_var + i;
        return true;
    }
};

test "body inference: numeric constraints propagate through unions and reject conflicts" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: Infer = .{};
    const x = try table.fresh(a, .any);
    const y = try table.fresh(a, .integer);
    const z = try table.fresh(a, .float);
    try std.testing.expect(try table.unify(a, x, y));
    try std.testing.expect(!try table.unify(a, y, z));
    try std.testing.expect(!try table.unify(a, t.TY_BOOL, x));
    try std.testing.expectEqual(t.TY_I32, table.defaultType(x));
    try std.testing.expectEqual(t.TY_F64, table.defaultType(z));
    try std.testing.expect(try table.unify(a, t.TY_U128, y));
    try std.testing.expectEqual(t.TY_U128, table.resolve(x));
    try std.testing.expect(try table.unify(a, z, t.TY_ERROR));
    try std.testing.expectEqual(t.TY_ERROR, table.defaultType(z));
}

test "body inference: nested speculative bindings preserve aliases on rollback" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: Infer = .{};
    const x = try table.fresh(a, .any);
    const y = try table.fresh(a, .any);
    try std.testing.expect(try table.unify(a, x, y));
    const outer = table.checkpoint();
    const z = try table.fresh(a, .float);
    try std.testing.expect(try table.unify(a, x, z));
    const inner = table.checkpoint();
    try std.testing.expect(try table.unify(a, y, t.TY_F32));
    table.commit(inner);
    try std.testing.expectEqual(t.TY_F32, table.resolve(y));
    table.rollback(outer);
    try std.testing.expectEqual(t.TY_ERROR, table.defaultType(y));
    try std.testing.expectEqual(z, try table.fresh(a, .integer));
    try std.testing.expect(try table.unify(a, x, t.TY_BOOL));
    try std.testing.expectEqual(t.TY_BOOL, table.resolve(y));
}
