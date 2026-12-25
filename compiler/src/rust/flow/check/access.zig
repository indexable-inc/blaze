//! Whether each place that a body changes, or borrows to change, may be changed.
//! The declared types and bindings decide this alone, without any loan.
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const Fault = @import("../fault.zig").Fault;
const Shapes = @import("shapes.zig").Shapes;

pub fn check(a: @import("std").mem.Allocator, ts: ty.Types, b: *const g.Body) !?Fault {
    var s: Shapes = .{ .a = a, .ts = ts, .b = b };
    for (b.statements, b.statement_origins) |st, o| {
        if (st != .assign) continue;
        const v = st.assign;
        switch (v.value) {
            .ref => |r| switch (r.kind) {
                .shared, .fake => {},
                .mutable, .two_phase => if (!(try reach(&s, r.place)).changes())
                    return .{ .origin = o, .code = .borrow_mut },
                // The closure may use an undeclared binding through what it points at.
                .unique_capture => if ((try reach(&s, r.place)).shared) return .{ .origin = o, .code = .borrow_mut },
            },
            .raw_ref => |r| if (r.mutability == .mut and !(try reach(&s, r.place)).changes())
                return .{ .origin = o, .code = .borrow_mut },
            else => {},
        }
        // Whether a whole local is assigned twice is a question for `init`.
        if (v.place.path.len != 0 and !(try reach(&s, v.place)).changes()) return .{ .origin = o, .code = .readonly };
    }
    for (b.blocks) |block| {
        if (block.terminator != .call) continue;
        const p = block.terminator.call.dest;
        if (p.path.len != 0 and !(try reach(&s, p)).changes()) return .{ .origin = block.origin, .code = .readonly };
    }
    return null;
}

const Reach = struct {
    /// The binding is `mut`, or a pointer has been followed since.
    declared: bool,
    /// Behind a shared reference or a `*const`.
    shared: bool = false,

    fn changes(r: Reach) bool {
        return r.declared and !r.shared;
    }
};

fn reach(s: *Shapes, p: g.Place) !Reach {
    var out: Reach = .{ .declared = s.b.locals[@backingInt(p.local)].mutable };
    var t = s.local(p.local);
    // Only the first field is a capture.
    var within = false;
    for (s.b.projection(p)) |x| {
        switch (x) {
            .deref => switch (s.ts.get(t)) {
                .ref => |v| out = .{ .declared = true, .shared = out.shared or v.mutability == .not },
                .ptr => |v| out = .{ .declared = true, .shared = v.mutability == .not },
                else => {},
            },
            .field => |f| if (@backingInt(p.local) == 1 and !within and f.index < s.b.frozen.len) {
                out.declared = !s.b.frozen[f.index];
            },
            .index, .constant_index, .subslice, .downcast => {},
        }
        within = within or x != .deref;
        t = try s.step(t, x);
    }
    return out;
}
