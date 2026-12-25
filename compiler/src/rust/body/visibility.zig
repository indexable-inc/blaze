const Def = @import("../ids.zig").Def;

pub fn visible(q: anytype, d: Def, from: Def) !bool {
    if (comptime @hasDecl(@TypeOf(q.*), "visible")) return q.visible(d, from);
    if (comptime !@hasDecl(@TypeOf(q.*), "row")) return error.VisibilityFacts;
    if (comptime @import("written.zig").known(@TypeOf(q))) {
        if (d.crate != from.crate and
            q.kind(d) == .field and
            q.db.crates.inReuseKey()[d.crate].options.edition == .blaze2027 and
            q.db.crates.inReuseKey()[from.crate].options.edition != .blaze2027)
        {
            const owner = q.parent(d) orelse return error.FieldVisibility;
            if (q.kind(owner) != .variant and (try q.adt(owner)).sealed) return false;
        }
    }
    switch (q.column(d, .vis)) {
        .public => return true,
        .restricted => |scope| return @import("../names/defs.zig").within(q, scope, from),
    }
}
