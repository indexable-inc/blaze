const Def = @import("../ids.zig").Def;

pub fn visible(q: anytype, d: Def, from: Def) !bool {
    if (comptime @hasDecl(@TypeOf(q.*), "visible")) return q.visible(d, from);
    if (comptime !@hasDecl(@TypeOf(q.*), "row")) return error.VisibilityFacts;
    switch (q.column(d, .vis)) {
        .public => return true,
        .restricted => |scope| return @import("../names/defs.zig").within(q, scope, from),
    }
}
