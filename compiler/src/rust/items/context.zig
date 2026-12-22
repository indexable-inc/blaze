const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const query = @import("query.zig");

pub const Context = struct {
    regions: u32 = 0,
    input: bool = false,
    impl_region: ?u32 = null,
    output: ?ty.Region = null,
    object: ?ty.Region = null,
    binder: tree.List = .{},
    depth: u32 = 0,
    generics: ?*const query.Generics = null,
};
