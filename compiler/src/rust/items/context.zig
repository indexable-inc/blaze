const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const query = @import("../types/query.zig");
const Def = @import("../ids.zig").Def;

pub const Context = struct {
    regions: u32 = 0,
    input: bool = false,
    impl_region: ?u32 = null,
    output: ?ty.Region = null,
    object: ?ty.Region = null,
    binder: tree.List = .{},
    depth: u32 = 0,
    /// Outside the nearest trait object or `fn` pointer, one binder further out.
    around: ?*Context = null,
    /// An elided lifetime does not come from `around`, as in the output of `Fn(..)` and `fn(..)`.
    /// Otherwise it does: `&mut dyn Iterator<Item = &T>` elides both alike.
    shut: bool = false,
    generics: ?*const query.Generics = null,
    /// Where `_` gets its variable. A declaration has none.
    holes: ?*@import("../types/infer.zig").Table = null,

    pub fn hole(c: Context, q: anytype, d: Def, sort: ty.Sort) query.Error!ty.Term {
        const table = c.holes orelse return q.fail(d, "E0121");
        return table.fresh(sort, .general) catch |err| switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            else => q.failed(d, err),
        };
    }
};
