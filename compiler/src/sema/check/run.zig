//! Freeze the interner before dispatch. Workers own scratch and publish
//! results into disjoint slots. Only the ordered join mutates TypeContext.
const std = @import("std");
const A = std.mem.Allocator;
const pool = @import("../../fast/work_pool.zig");
const parser = @import("../../front/parser/mod.zig");
const Workspace = @import("../workspace/mod.zig").Workspace;
const Resolve = @import("../resolve/mod.zig").ResolveResult;
const Context = @import("../typeck/context.zig").TypeContext;
const types = @import("../typeck/types.zig");
const recordError = @import("../typeck/intern.zig").recordError;
const body = @import("body.zig");
const names = @import("names.zig");
const goals = @import("goals.zig");

const Outcome = union(enum) {
    checked: []const body.Literal,
    incomplete: []const u8,
    issue: body.Issue,
};

const Lane = struct {
    scratch: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
    output: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
};

const Job = struct {
    index: u32,
    weight: u32,

    fn larger(_: void, l: Job, r: Job) bool {
        return l.weight > r.weight;
    }
};

const Batch = struct {
    ws: *const Workspace,
    res: *const Resolve,
    ctx: *const Context,
    str_ref: u32,
    closed: bool,
    goals: *goals.Cache,
    jobs: []const Job,
    ids: []const u32,
    results: []A.Error!Outcome,
    lanes: []Lane,

    fn work(self: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const index = self.jobs[i].index;
        self.results[index] = self.one(self.ids[index], &self.lanes[worker.worker_id]);
    }

    fn one(self: *const Batch, id: u32, lane: *Lane) A.Error!Outcome {
        _ = lane.scratch.reset(.retain_capacity);
        const out = lane.output.allocator();
        const fi = self.res.items.items(.file_id)[id];
        const ast = &self.ws.files.items(.ast)[fi];
        const node = self.res.items.items(.ast_node)[id];
        const sig = self.ctx.fn_sigs.rows[id] orelse return .{ .incomplete = "unresolved signature" };
        var b = body.Body{
            .a = lane.scratch.allocator(),
            .item = id,
            .ws = self.ws,
            .res = self.res,
            .ctx = self.ctx,
            .scope = self.res.items.items(.scope)[id],
            .ast = ast,
            .src = self.ws.files.items(.src)[fi],
            .lex = &self.ws.files.items(.lexed)[fi],
            .tag = ast.nodes.items(.tag),
            .left = ast.nodes.items(.lhs),
            .right = ast.nodes.items(.rhs),
            .tok = ast.nodes.items(.main_tok),
            .closed = self.closed,
            .goals = self.goals,
            .ret = sig.ret_ty,
            .str_ref = self.str_ref,
        };
        try b.check(node);
        if (b.issue) |issue| return .{ .issue = .{
            .token = issue.token,
            .code = issue.code,
            .message = try out.dupe(u8, issue.message),
        } };
        if (b.reason) |reason| return .{ .incomplete = reason };
        return .{ .checked = try out.dupe(body.Literal, b.literals.items) };
    }
};

pub fn checkForEmission(gpa: A, ws: *const Workspace, res: *const Resolve, ctx: *Context) !void {
    try check(gpa, ws, res, ctx);
    if (ctx.error_count == 0) try @import("../typeck/contextual.zig").refuseEmission(gpa, ws, ctx);
}

pub fn check(gpa: A, ws: *const Workspace, res: *const Resolve, ctx: *Context) !void {
    _ = try analyze(gpa, ws, res, ctx, null);
}
const Snapshot = @import("snapshot.zig").Snapshot;
pub fn analyze(gpa: A, ws: *const Workspace, res: *const Resolve, ctx: *Context, snapshot: ?Snapshot) !u32 {
    const closed = names.closed(ws, res);
    try names.imports(gpa, ws, res, ctx, closed);
    const ids = try gpa.alloc(u32, res.items.len);
    defer gpa.free(ids);
    const jobs = try gpa.alloc(Job, res.items.len);
    defer gpa.free(jobs);
    var n: u32 = 0;
    for (res.items.items(.kind), res.items.items(.file_id), res.items.items(.ast_node), 0..) |kind, fi, node, id| {
        if (kind != .fn_def and kind != .method_def) continue;
        if (ws.files.items(.crate_id)[fi] != 0 and std.fs.path.isAbsolute(ws.interner.get(ws.files.items(.path)[fi]))) continue;
        const ast = &ws.files.items(.ast)[fi];
        const info = ast.fnInfo(node);
        if (info.body == parser.null_node) continue;
        // Nodes are emitted in postorder. The last signature node is
        // adjacent to the start of the body, except for a where clause.
        const last = if (info.ret_ty != parser.null_node) info.ret_ty else if (info.params.len > 0) info.params[info.params.len - 1] else if (id > 0 and res.items.items(.file_id)[id - 1] == fi) res.items.items(.ast_node)[id - 1] else 0;
        ids[n] = @intCast(id);
        jobs[n] = .{ .index = n, .weight = info.body -| last };
        n += 1;
    }
    if (n == 0) return 0;
    if (snapshot) |s| if (try s.restore(gpa, ctx, n)) return n;
    const results = try gpa.alloc(A.Error!Outcome, n);
    defer gpa.free(results);
    var lease = if (n >= 64) try pool.acquireSharedPool() else null;
    defer if (lease) |l| l.release();
    const lanes = try gpa.alloc(Lane, if (lease) |l| l.pool.threadCount() else 1);
    defer gpa.free(lanes);
    @memset(lanes, .{});
    defer for (lanes) |*lane| {
        lane.scratch.deinit();
        lane.output.deinit();
    };
    var cache: goals.Cache = .{};
    const batch = Batch{
        .ws = ws,
        .res = res,
        .ctx = ctx,
        .closed = closed,
        .str_ref = try ctx.internRef(gpa, types.TY_STR, false),
        .goals = &cache,
        .lanes = lanes,
        .jobs = jobs[0..n],
        .ids = ids[0..n],
        .results = results,
    };
    if (lease) |l| {
        std.mem.sortUnstable(Job, jobs[0..n], {}, Job.larger);
        l.pool.parallelForLpt(n, &batch, Batch.work);
        l.release();
        lease = null;
    } else {
        for (batch.ids, results) |id, *r| r.* = batch.one(id, &lanes[0]);
    }
    ctx.bodies.total = n;
    defer ctx.signature_name = .empty;
    for (batch.ids, results) |id, result| {
        const fi = res.items.items(.file_id)[id];
        switch (try result) {
            .issue => |issue| {
                ctx.signature_name = res.items.items(.name)[id];
                try recordError(ctx, gpa, ws, fi, issue.token, issue.code, issue.message);
                ctx.bodies.errors += 1;
            },
            .incomplete => |reason| {
                const entry = try ctx.bodies.reasons.getOrPut(gpa, reason);
                if (!entry.found_existing) entry.value_ptr.* = 0;
                entry.value_ptr.* += 1;
            },
            .checked => |literals| {
                for (literals) |lit| try ctx.checked_literals.put(gpa, .{ .file = fi, .node = lit.node }, lit.ty);
                ctx.bodies.checked += 1;
            },
        }
    }
    if (snapshot) |s| try s.save(ctx, results);
    return 0;
}

test {
    _ = @import("tests.zig");
}
