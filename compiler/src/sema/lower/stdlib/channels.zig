const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const SymId = root.SymId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const appendRuntimeHelper = @import("runtime_fns.zig").appendRuntimeHelper;

// Unresolved endpoint parameters retain their name but lose the type argument.
// Recover it only when the declarations agree on the queue layout.
fn channelParamElement(self: *FnLowerer, endpoint: []const u8, recv_node: NodeIndex) !?TypeId {
    if (self.macro_ast != null or self.item_id == NONE or self.res.items.items(.file_id)[self.item_id] != self.file_id) return null;
    const kind = self.res.items.items(.kind)[self.item_id];
    if (kind != .fn_def and kind != .method_def) return null;
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    const tokens = self.lexed().tokens.items(.tag);
    const binding = try self.localPathSym(recv_node);
    if (binding == .empty) return null;
    var found: ?TypeId = null;
    for (a.fnInfo(self.res.items.items(.ast_node)[self.item_id]).params) |param| {
        const pat = lhs[param];
        if (pat == parser.null_node or tags[pat] != .pat_ident or !std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[pat]), self.ws.interner.get(binding))) continue;
        var node = rhs[param];
        while (node != parser.null_node and tags[node] == .ty_ref) node = lhs[node];
        if (node == parser.null_node or tags[node] != .ty_path) continue;
        var open = lhs[node];
        const end = rhs[node];
        while (open < end and tokens[open] != .lt) open += 1;
        if (open == lhs[node] or open >= end or !std.mem.eql(u8, self.tokSlice(open - 1), endpoint)) continue;
        var cursor = open + 1;
        const span = typeck.nextGenericArg(tokens, &cursor, end - 1) orelse return null;
        const elem = try self.resolveTypeSpan(span[0], span[1]);
        if (elem == typeck.TY_ERROR or (found != null and found.? != elem)) return null;
        found = elem;
    }
    return found;
}

// Follow a local binding or a destructured field back to its annotation.
fn receiverAnnotation(self: *FnLowerer, recv_node: NodeIndex) !?TypeId {
    if (self.macro_ast != null or recv_node == parser.null_node or self.item_id == NONE or self.res.items.items(.file_id)[self.item_id] != self.file_id) return null;
    const kind = self.res.items.items(.kind)[self.item_id];
    if (kind != .fn_def and kind != .method_def) return null;
    const a = self.ast();
    const body = a.fnInfo(self.res.items.items(.ast_node)[self.item_id]).body;
    if (body == parser.null_node) return null;
    const tags = a.nodes.items(.tag);
    const main = a.nodes.items(.main_tok);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    const tokens = self.lexed().tokens.items(.tag);
    var source = recv_node;
    var annotation = parser.null_node;
    if (tags[source] == .expr_path) {
        const name = self.tokSlice(main[source]);
        var i = source;
        while (i > 0) {
            i -= 1;
            if (main[i] <= main[body]) continue;
            const pat = switch (tags[i]) {
                .stmt_let => a.letInfo(i).pat,
                .expr_let_cond => lhs[i],
                else => continue,
            };
            if (pat == parser.null_node) continue;
            const binding = if (tags[pat] == .pat_tuple_struct and rhs[pat] == lhs[pat] + 1) a.extra_data.items[lhs[pat]] else pat;
            if (tags[binding] != .pat_ident or !std.mem.eql(u8, name, self.tokSlice(main[binding]))) continue;
            if (tags[i] == .stmt_let) annotation = a.letInfo(i).ty;
            source = rhs[i];
            break;
        }
    }
    if (annotation == parser.null_node) {
        while (source != parser.null_node and tags[source] == .expr_unary) source = lhs[source];
        if (source == parser.null_node or tags[source] != .expr_field) return null;
        const local = self.lookupLocal(try self.localPathSym(lhs[source])) orelse return null;
        const owner = self.tctx.structNameSym(self.tctx.derefAll(local.ty)) orelse return null;
        for (tags, 0..) |tag, i| {
            if (tag != .item_struct or !std.mem.eql(u8, self.tokSlice(main[i] + 1), self.ws.interner.get(owner))) continue;
            for (a.extra_data.items[lhs[i]..rhs[i]]) |field| {
                if (std.mem.eql(u8, self.tokSlice(main[field]), self.tokSlice(main[source]))) annotation = rhs[field];
            }
        }
    }
    var node = annotation;
    while (node != parser.null_node and tags[node] == .ty_ref) node = a.nodes.items(.lhs)[node];
    if (node == parser.null_node or tags[node] != .ty_path) return null;
    var open = a.nodes.items(.lhs)[node] + 1;
    const end = a.nodes.items(.rhs)[node];
    while (open < end) : (open += 1) {
        if (tokens[open] != .lt or !std.mem.eql(u8, self.tokSlice(open - 1), "Receiver")) continue;
        var close = open + 1;
        var depth: usize = 1;
        while (close < end) : (close += 1) {
            switch (tokens[close]) {
                .lt => depth += 1,
                .gt => depth -= 1,
                .shr => depth -|= 2,
                else => {},
            }
            if (depth == 0) break;
        }
        if (close >= end) return null;
        return try self.resolveTypeSpan(open + 1, close);
    }
    return null;
}

// The fourth queue word starts at zero (one sender, live receiver).
// Bit zero marks receiver drop. The upper bits count extra senders,
// wrapping to all ones when the final sender drops.
pub const ChannelState = struct {
    const bound = 8;
    const received = 16;
    pub const offset = 24;

    pub fn drop(self: *FnLowerer, queue: ValueId, receiver: bool) anyerror!void {
        const b = &self.b;
        const ctrl = try ChannelCtrl.lock(self, queue);
        const state = try b.load64(queue, offset);
        const next = if (receiver)
            try b.bitOr(state, try b.constU64(receiver_closed))
        else
            try b.sub(state, try b.constU64(sender_step));
        try b.store64(queue, next, offset);
        try ChannelCtrl.wake(self, ctrl);
        try ChannelCtrl.unlock(self, ctrl);
    }

    pub const receiver_closed = 1;
    pub const sender_step = 2;
    pub const disconnected = std.math.maxInt(u64) - 1;
};

// Darwin pthread mutex and condition occupy the first 64 and 48 bytes.
const ChannelCtrl = struct {
    const cond = 64;
    const data = 112;
    const head = 120;
    const len = 128;
    const cap = 136;

    fn invoke(self: *FnLowerer, name: []const u8, args: []const ValueId) !void {
        const b = &self.b;
        const sym = try self.out.module.internExternSym(self.gpa, name);
        const unfair = std.mem.startsWith(u8, name, "os_unfair_lock_");
        const rc = try b.callIndirect(try b.externAddr(sym), if (unfair) .void else .u32, args);
        if (unfair) return;
        const ok = try b.cmp(.cmp_eq, rc, try b.constU64(0));
        if (std.mem.eql(u8, name, "pthread_cond_timedwait")) {
            const expired = try b.cmp(.cmp_eq, rc, try b.constU64(60)); // Darwin ETIMEDOUT
            try self.emitBoundsCheck(try b.bitOr(ok, expired));
        } else try self.emitBoundsCheck(ok);
    }

    fn lock(self: *FnLowerer, queue: ValueId) !ValueId {
        const b = &self.b;
        const slow = try b.createBlock();
        const init = try b.createBlock();
        const release = try b.createBlock();
        const ready = try b.createBlock();
        try b.branch(try b.load64(queue, 0), ready, slow);
        b.switchToBlock(slow);
        try b.sealBlock(slow);
        const guard = try b.globalAddr(runtime_helpers.MPSC_INIT_LOCK_OFF);
        try invoke(self, "os_unfair_lock_lock", &.{guard});
        try b.branch(try b.load64(queue, 0), release, init);
        b.switchToBlock(init);
        try b.sealBlock(init);
        const ptr = try b.call(try self.helper(.box_alloc), .ptr, &.{try b.constU64(160)});
        const zero = try b.constU64(0);
        try invoke(self, "pthread_mutex_init", &.{ ptr, zero });
        try invoke(self, "pthread_cond_init", &.{ try b.gep(ptr, try b.constU64(cond), 1), zero });
        inline for (.{ data, head, len, cap }) |off| try b.store64(ptr, zero, off);
        // Publish the initialized mutex before another thread can observe its address.
        _ = try b.callIndirect(try b.externAddr(try self.out.module.internExternSym(self.gpa, "OSMemoryBarrier")), .void, &.{});
        try b.store64(queue, ptr, 0);
        try b.jump(release);
        b.switchToBlock(release);
        try b.sealBlock(release);
        try invoke(self, "os_unfair_lock_unlock", &.{guard});
        try b.jump(ready);
        b.switchToBlock(ready);
        try b.sealBlock(ready);
        const ctrl = try b.load64(queue, 0);
        try invoke(self, "pthread_mutex_lock", &.{ctrl});
        return ctrl;
    }

    fn unlock(self: *FnLowerer, ctrl: ValueId) !void {
        try invoke(self, "pthread_mutex_unlock", &.{ctrl});
    }

    fn push(self: *FnLowerer, ctrl: ValueId, value: Val) !void {
        const b = &self.b;
        const count = try b.load64(ctrl, len);
        const one = try b.constU64(1);
        const stride = self.tctx.layoutOf(value.ty).size;
        if (stride != 0) {
            const grow = try b.createBlock();
            const put = try b.createBlock();
            const capacity = try b.load64(ctrl, cap);
            try b.branch(try b.cmp(.cmp_eq, count, capacity), grow, put);
            b.switchToBlock(grow);
            try b.sealBlock(grow);
            const width = try b.constU64(stride);
            try self.emitBoundsCheck(try b.cmp(.cmp_ule, capacity, try b.constU64(@as(u64, std.math.maxInt(i64)) / 2 / stride)));
            const size = try b.select(.u64, capacity, try b.add(capacity, capacity), try b.constU64(16));
            const buf = try b.call(try self.helper(.box_alloc), .ptr, &.{try b.mul(size, width)});
            const old = try b.load64(ctrl, data);
            const start = try b.load64(ctrl, head);
            const first = try b.sub(count, start);
            try self.moveBytes(buf, try b.gep(old, start, stride), try b.mul(first, width), null);
            try self.moveBytes(try b.gep(buf, first, stride), old, try b.mul(start, width), null);
            _ = try b.call(try self.helper(.box_free), .void, &.{old});
            try b.store64(ctrl, buf, data);
            try b.store64(ctrl, try b.constU64(0), head);
            try b.store64(ctrl, size, cap);
            try b.jump(put);
            b.switchToBlock(put);
            try b.sealBlock(put);
            const mask = try b.sub(try b.load64(ctrl, cap), one);
            const tail = try b.bitAnd(try b.add(try b.load64(ctrl, head), count), mask);
            try self.emitStoreTyped(try b.gep(try b.load64(ctrl, data), tail, stride), 0, value.ty, value);
        }
        try b.store64(ctrl, try b.add(count, one), len);
        try wake(self, ctrl);
    }

    // Producers and the consumer share one condition. Waking a single
    // producer can leave the receiver asleep with a full queue.
    fn wake(self: *FnLowerer, ctrl: ValueId) !void {
        const b = &self.b;
        try invoke(self, "pthread_cond_broadcast", &.{try b.gep(ctrl, try b.constU64(cond), 1)});
    }

    fn realtime(self: *FnLowerer, ts: ValueId) !ValueId {
        const b = &self.b;
        try invoke(self, "clock_gettime", &.{ try b.constU64(0), ts });
        return b.add(try b.mul(try b.load64(ts, 0), try b.constU64(std.time.ns_per_s)), try b.load64(ts, 8));
    }

    const Mode = enum { poll, blocking, timed, iterator };

    fn receive(self: *FnLowerer, queue: ValueId, slot: ValueId, elem: TypeId, mode: Mode, duration: ?ValueId) !void {
        const b = &self.b;
        const ctrl = try lock(self, queue);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const ts = if (mode == .poll) NONE else try self.emitEntryAlloca(16, 8);
        const deadline = if (duration) |ns| blk: {
            const now = try realtime(self, ts);
            const sum = try b.add(now, ns);
            break :blk try b.select(.u64, try b.cmp(.cmp_ult, sum, now), try b.constU64(std.math.maxInt(u64)), sum);
        } else null;
        const check = try b.createBlock();
        const take = try b.createBlock();
        const empty = try b.createBlock();
        const failed = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(check);
        b.switchToBlock(check);
        const count = try b.load64(ctrl, len);
        try b.branch(count, take, empty);
        b.switchToBlock(empty);
        try b.sealBlock(empty);
        const disconnected = try b.cmp(.cmp_eq, try b.load64(queue, ChannelState.offset), try b.constU64(ChannelState.disconnected));
        if (mode == .poll) {
            try b.jump(failed);
        } else {
            const wait = try b.createBlock();
            try b.branch(disconnected, failed, wait);
            b.switchToBlock(wait);
            try b.sealBlock(wait);
            const now = try realtime(self, ts);
            var until = try b.add(now, try b.constU64(2 * std.time.ns_per_ms));
            if (deadline) |limit| {
                const pending = try b.createBlock();
                try b.branch(try b.cmp(.cmp_ult, now, limit), pending, failed);
                b.switchToBlock(pending);
                try b.sealBlock(pending);
                until = try b.select(.u64, try b.cmp(.cmp_ult, limit, until), limit, until);
            }
            const second = try b.constU64(std.time.ns_per_s);
            try b.store64(ts, try b.udiv(until, second), 0);
            try b.store64(ts, try b.urem(until, second), 8);
            try invoke(self, "pthread_cond_timedwait", &.{ try b.gep(ctrl, try b.constU64(cond), 1), ctrl, ts });
            try b.jump(check);
        }
        try b.sealBlock(check);
        b.switchToBlock(failed);
        try b.sealBlock(failed);
        try b.store64(slot, if (mode == .iterator) zero else one, 0);
        if (mode == .poll or mode == .timed) try b.store64(slot, disconnected, 8);
        try b.jump(done);
        b.switchToBlock(take);
        try b.sealBlock(take);
        try b.store64(slot, if (mode == .iterator) one else zero, 0);
        const stride = self.tctx.layoutOf(elem).size;
        if (stride != 0) {
            const start = try b.load64(ctrl, head);
            const src = try b.gep(try b.load64(ctrl, data), start, stride);
            try self.emitStoreTyped(slot, 8, elem, try self.emitLoadTyped(src, 0, elem));
            const mask = try b.sub(try b.load64(ctrl, cap), one);
            try b.store64(ctrl, try b.bitAnd(try b.add(start, one), mask), head);
        }
        try b.store64(ctrl, try b.sub(count, one), len);
        try b.store64(queue, try b.add(try b.load64(queue, ChannelState.received), one), ChannelState.received);
        try wake(self, ctrl);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try unlock(self, ctrl);
    }

    fn iterator(self: *FnLowerer, queue: ValueId, elem: TypeId) !Val {
        const name = "__blaze_channel_next";
        const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, 2, .void);
        var child = try self.helperBody(id, self.self_ty, name, &.{ .ptr, .ptr });
        defer child.deinit();
        const dest = try child.b.param(0);
        const source = try child.b.param(1);
        child.b.switchToBlock(child.body_entry);
        try receive(&child, source, dest, elem, .iterator, null);
        _ = try child.finishHelperBody(id, null);
        const offset = try self.out.module.addVtable(self.gpa, &.{id});
        const trait = try self.tctx.internDynTrait(self.gpa, try self.ws.interner.intern(self.gpa, "Iterator"), elem);
        return .{ .kind = .dyn_obj, .ty = try self.tctx.internBox(self.gpa, trait), .val = queue, .len = try self.b.strPtr(offset, 4) };
    }
};

pub fn mpscMethod(self: *FnLowerer, recv: Val, ty: TypeId, name: []const u8, args: []const NodeIndex, hint_ty: TypeId, recv_node: NodeIndex) anyerror!?Val {
    if (ty >= self.tctx.types.len) return null;
    const sym: SymId = if (self.tctx.types.items(.tag)[ty] == .generic_param)
        @fromBackingInt(@intCast(self.tctx.types.items(.a)[ty]))
    else
        self.tctx.structNameSym(ty) orelse return null;
    var owner = self.ws.interner.get(sym);
    for ([_][]const u8{ "$mpsc::", "mpsc::", "std::sync::mpsc::" }) |prefix| {
        if (std.mem.startsWith(u8, owner, prefix)) {
            owner = owner[prefix.len..];
            break;
        }
    }
    const sender = std.mem.eql(u8, owner, "Sender");
    if (!sender and !std.mem.eql(u8, owner, "Receiver")) return null;
    const timeout = std.mem.eql(u8, name, "recv_timeout");
    const poll = std.mem.eql(u8, name, "try_recv");
    if (sender) {
        if (!(args.len == 0 and std.mem.eql(u8, name, "clone")) and !(args.len == 1 and std.mem.eql(u8, name, "send"))) return null;
    } else if (timeout) {
        if (args.len != 1) return null;
    } else if (args.len != 0 or !(poll or std.mem.eql(u8, name, "recv") or std.mem.eql(u8, name, "iter"))) return null;

    const lowerArgument = @import("../call.zig").lowerArgument;
    var sent: ?Val = null;
    const elem = blk: {
        if (self.tctx.nominalSubst(ty)) |subst| {
            if (subst.len == 1 and subst.args[0] != typeck.TY_ERROR) break :blk subst.args[0];
        }
        if (self.tctx.lookupStructFieldByIndex(ty, 0)) |field| {
            const inner = self.tctx.derefAll(field.ty);
            if (self.tctx.types.items(.tag)[inner] == .vec_ty and self.bufferElem(inner) != typeck.TY_ERROR) break :blk self.bufferElem(inner);
        }
        if (try channelParamElement(self, owner, recv_node)) |elem_ty| break :blk elem_ty;
        if (sender and args.len == 1) {
            sent = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal();
            break :blk sent.?.ty;
        }
        if (!sender and hint_ty < self.tctx.types.len) switch (self.tctx.types.items(.tag)[hint_ty]) {
            .result_ty, .option_ty => if (self.tctx.types.items(.a)[hint_ty] != typeck.TY_ERROR) break :blk self.tctx.types.items(.a)[hint_ty],
            else => {},
        };
        break :blk if (sender) typeck.TY_ERROR else try receiverAnnotation(self, recv_node) orelse typeck.TY_ERROR;
    };
    const b = &self.b;
    const end = try self.loadThroughRefs(recv);
    const queue = if (end.kind == .scalar) end.val else try b.load64(end.val, 0);
    if (sender and args.len == 0) {
        const ctrl = try ChannelCtrl.lock(self, queue);
        const state = try b.load64(queue, ChannelState.offset);
        try b.store64(queue, try b.add(state, try b.constU64(ChannelState.sender_step)), ChannelState.offset);
        try ChannelCtrl.unlock(self, ctrl);
        if (end.kind == .scalar) return end;
        const copy = try self.emitEntryAlloca(8, 8);
        try b.store64(copy, queue, 0);
        return .{ .kind = .agg_ptr, .ty = ty, .val = copy };
    }
    if (sender) {
        const value = sent orelse (try lowerArgument(self, args[0], elem) orelse return try self.poisonVal());
        try self.consumeLocal(args[0], .move);
        if (value.ty != elem) return error.UnsupportedConstruct;
        const result_ty = try sendResult(self, elem);
        const result = try self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, result_ty);
        const ctrl = try ChannelCtrl.lock(self, queue);
        const bound = try b.load64(queue, ChannelState.bound);
        const zero = try b.constU64(0);
        const rendezvous = try b.cmp(.cmp_eq, bound, zero);
        const capacity = try b.select(.u64, rendezvous, try b.constU64(1), bound);
        const condition = try b.gep(ctrl, try b.constU64(ChannelCtrl.cond), 1);
        const check = try b.createBlock();
        const space = try b.createBlock();
        const wait = try b.createBlock();
        const ack = try b.createBlock();
        const pending = try b.createBlock();
        const wait_ack = try b.createBlock();
        const push = try b.createBlock();
        const closed = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(check);
        b.switchToBlock(check);
        const state = try b.load64(queue, ChannelState.offset);
        try b.branch(try b.bitAnd(state, try b.constU64(ChannelState.receiver_closed)), closed, space);
        b.switchToBlock(space);
        try b.sealBlock(space);
        try b.branch(try b.cmp(.cmp_ult, try b.load64(ctrl, ChannelCtrl.len), capacity), push, wait);
        b.switchToBlock(wait);
        try b.sealBlock(wait);
        try ChannelCtrl.invoke(self, "pthread_cond_wait", &.{ condition, ctrl });
        try b.jump(check);
        try b.sealBlock(check);
        b.switchToBlock(closed);
        try b.store64(result.val, try b.constU64(1), 0);
        try self.emitStoreTyped(result.val, 8, elem, value);
        try b.jump(done);
        b.switchToBlock(push);
        try b.sealBlock(push);
        // A zero bound permits one outstanding offer. Its sender waits
        // for a dequeue, even if another sender refills the slot first.
        const before = try b.load64(queue, ChannelState.received);
        try ChannelCtrl.push(self, ctrl, value);
        try b.branch(rendezvous, ack, done);
        b.switchToBlock(ack);
        try b.branch(try b.cmp(.cmp_eq, before, try b.load64(queue, ChannelState.received)), pending, done);
        b.switchToBlock(pending);
        try b.sealBlock(pending);
        try b.branch(try b.bitAnd(try b.load64(queue, ChannelState.offset), try b.constU64(ChannelState.receiver_closed)), closed, wait_ack);
        try b.sealBlock(closed);
        b.switchToBlock(wait_ack);
        try b.sealBlock(wait_ack);
        try ChannelCtrl.invoke(self, "pthread_cond_wait", &.{ condition, ctrl });
        try b.jump(ack);
        try b.sealBlock(ack);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try ChannelCtrl.unlock(self, ctrl);
        return result;
    }
    if (std.mem.eql(u8, name, "iter")) return try ChannelCtrl.iterator(self, queue, elem);
    const ns = if (timeout) blk: {
        const duration = try lowerArgument(self, args[0], typeck.TY_DURATION) orelse return try self.poisonVal();
        if (duration.ty != typeck.TY_DURATION) return error.UnsupportedConstruct;
        break :blk duration.val;
    } else null;
    const err_name: []const u8 = if (timeout) "RecvTimeoutError" else if (poll) "TryRecvError" else "RecvError";
    const err_sym = try self.ws.interner.intern(self.gpa, err_name);
    const err_ty = if (poll or timeout)
        try self.tctx.createAnonStruct(self.gpa, err_sym, &.{.empty}, &.{typeck.TY_U64})
    else
        try self.tctx.createAnonStruct(self.gpa, err_sym, &.{}, &.{});
    const result_ty = try self.tctx.internResult(self.gpa, elem, err_ty);
    const layout = self.tctx.layoutOf(result_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    try ChannelCtrl.receive(self, queue, slot, elem, if (timeout) .timed else if (poll) .poll else .blocking, ns);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn sendResult(self: *FnLowerer, elem: TypeId) !TypeId {
    const err = try self.tctx.createAnonStruct(self.gpa, try self.ws.interner.intern(self.gpa, "$mpsc::SendError"), &.{.empty}, &.{elem});
    return self.tctx.internResult(self.gpa, typeck.TY_VOID, err);
}
