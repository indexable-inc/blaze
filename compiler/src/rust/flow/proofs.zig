//! Which bodies of the crates that programs share have the proof of their borrows. The first program that needs the
//! graph of such a body proves it, and no later one does. Two that need it at once may both do so: neither waits, since
//! a proof can need the graph of another body.
//! Only a proof that succeeds is here. Whoever meets a body without one tries again, so it finds the fault itself.
const std = @import("std");
const ids = @import("../ids.zig");
const IdMap = @import("../map.zig").Map;
const Lock = @import("../../fast/sync.zig").Lock;
const A = std.mem.Allocator;

pub const Proofs = struct {
    a: A,
    lock: Lock = .{},
    of: IdMap(Key, void) = .empty,

    /// A graph is all that a proof belongs to. `obligations` is `DB.obligations`, `in_const` that of `stored.graph`.
    pub const Key = struct { def: ids.Def, in_const: bool, obligations: bool };

    pub fn deinit(p: *Proofs) void {
        p.of.deinit(p.a);
    }

    pub fn has(p: *Proofs, key: Key) bool {
        p.lock.lock();
        defer p.lock.unlock();
        return p.of.contains(key);
    }

    pub fn add(p: *Proofs, key: Key) A.Error!void {
        p.lock.lock();
        defer p.lock.unlock();
        try p.of.put(p.a, key, {});
    }
};
