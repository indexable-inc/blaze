//! Evidence shared by diagnostics and flow.
const h = @import("hir.zig");
const laws = @import("../../base/laws.zig");

pub const Finding = struct {
    index: u32,
    origin: h.Origin,
    tried: u32,
    call: []const u8,
    law: bool = false,
    proved: bool = false,

    pub fn evidence(f: Finding) ?laws.Evidence {
        if (f.call.len != 0) return .{ .broken = f.call };
        if (f.proved) return .proven;
        if (f.tried != 0) return .{ .tested = f.tried };
        return null;
    }
};

/// A proved comparison of the returned scalar with a literal or an input. Never
/// export a test result, nor a comparison through a user-defined operator.
pub const Bound = struct { op: h.Op, number: u128 = 0, input: ?u32 = null };
