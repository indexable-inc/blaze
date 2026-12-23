const Def = @import("../ids.zig").Def;

pub fn visible(q: anytype, d: Def, from: Def) !bool {
    if (comptime @hasDecl(@TypeOf(q.*), "visible")) return q.visible(d, from);
    if (comptime !@hasDecl(@TypeOf(q.*), "row")) return error.VisibilityFacts;
    switch (q.column(d, .vis)) {
        .public => return true,
        .restricted => |scope| return within(q, scope, from),
    }
}

pub fn within(q: anytype, scope: Def, from: Def) !bool {
    var at = from;
    for (0..256) |_| {
        if (at == scope) return true;
        at = q.parent(at) orelse return false;
    }
    return error.VisibilityDepth;
}
