//! Evidence shared by diagnostics and flow.
const h = @import("hir.zig");
const laws = @import("../../base/laws.zig");

pub const Finding = struct {
    index: u32,
    origin: h.Origin,
    tried: u32,
    call: []const u8,
    law: bool = false,
    proof: ?enum { range, operation, all_values } = null,
    // Start of the deterministic sequence, before any edge-directed mutations.
    seed: u32 = 0,

    pub const State = enum { proven, tested, open, broken };

    pub fn state(f: Finding) State {
        const e = f.evidence() orelse return .open;
        return switch (e) {
            .proven => .proven,
            .tested => .tested,
            .broken => .broken,
        };
    }

    pub fn evidence(f: Finding) ?laws.Evidence {
        if (f.call.len != 0) return .{ .broken = f.call };
        if (f.proof != null) return .proven;
        if (f.tried != 0) return .{ .tested = f.tried };
        return null;
    }
};

/// A proved comparison of the returned scalar with a literal, an input or the length of an input. Never
/// export a test result, nor a comparison through a user-defined operator.
pub const Bound = struct { op: h.Op, number: u128 = 0, input: ?u32 = null, length: bool = false };
