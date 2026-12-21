const std = @import("std");
const lower = @import("../sema/lower.zig");
const jit = @import("../codegen/jit.zig");
const Allocator = std.mem.Allocator;
const ItemId = lower.ItemId;
const parser = lower.parser;

/// Only synthetic array methods are owned. Other resolver tables are borrowed.
pub const Demand = struct {
    ws: *lower.workspace.Workspace,
    res: lower.resolve.ResolveResult,
    tc: *lower.typeck.TypeContext,
    opts: lower.LowerOptions,
    cloned: bool = false,
    out: *lower.LoweredModule = undefined,
    lowered_fn_count: usize = 0,

    pub fn deinit(self: *Demand, a: Allocator) void {
        if (self.cloned) self.res.items.deinit(a);
    }

    pub fn start(self: *Demand, gpa: Allocator) !lower.LoweredModule {
        var out: lower.LoweredModule = .{};
        errdefer out.deinit(gpa);
        const res = &self.res;
        const ws = self.ws;
        out.array_methods_start = res.items.len;
        try @import("../sema/lower/traits.zig").registerArrays(gpa, ws, res);
        self.cloned = res.items.len != out.array_methods_start;
        const kinds = res.items.items(.kind);
        const names = res.items.items(.name);
        const file_ids = res.items.items(.file_id);
        const ast_nodes = res.items.items(.ast_node);
        // Preserve distinct impls for T, &T and &mut T under the same nominal owner.
        if (ws.interner.lookup("into_iter")) |method| {
            for (names, 0..) |name, i| {
                if (name == method and kinds[i] == .method_def)
                    try out.into_iter_items.put(gpa, .{ .file = file_ids[i], .node = ast_nodes[i] }, @intCast(i));
            }
        }

        // 1. Discover `main` in root crate (crate 0), preferring crate 0 root file.
        var main_item: ?ItemId = null;
        for (res.topo_order.items) |item_id| {
            if (kinds[item_id] != .fn_def) continue;
            const fi = file_ids[item_id];
            const ast = &ws.files.items(.ast)[fi];
            if (ast.fnInfo(ast_nodes[item_id]).body == parser.null_node) continue;
            if (std.mem.eql(u8, ws.interner.get(names[item_id]), "main")) {
                const is_root = (ws.crates.len > 0 and ws.crates.items(.root_file)[0] == fi);
                if (main_item == null or is_root) {
                    main_item = item_id;
                }
            }
        }

        const item = main_item orelse return error.NoMain;
        const id = try lower.ensureMonoFn(gpa, ws, res, self.tc, &out, item, lower.typeck.TY_ERROR, @splat(lower.typeck.TY_ERROR));
        out.main_fn = id;
        out.entry_fn = id;
        try self.body(gpa, &out, id);
        return out;
    }

    fn body(self: *Demand, a: Allocator, out: *lower.LoweredModule, id: lower.FnId) !void {
        if (out.module.functions.items[id].blocks.items.len != 0) return;
        try @import("../sema/lower/core/driver.zig").lowerSingleFunction(a, self.ws, &self.res, self.tc, out, self.opts, id);
        if (out.module.functions.items[id].blocks.items.len == 0) return error.MissingBody;
        self.lowered_fn_count += 1;
    }

    fn request(ctx: *anyopaque, a: Allocator, id: lower.FnId) anyerror!void {
        const self: *Demand = @ptrCast(@alignCast(ctx));
        try self.body(a, self.out, id);
    }

    pub fn attach(self: *Demand, lazy: *jit.Lazy, out: *lower.LoweredModule) void {
        self.out = out;
        lazy.lowering = .{ .ctx = self, .request = request };
    }
};
