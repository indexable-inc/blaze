const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const pair128 = FnLowerer.pair128;

pub fn nowNanos(self: *FnLowerer) !ValueId {
    const b = &self.b;
    const tv = try self.emitEntryAlloca(16, 8);
    const sym = try self.out.module.internExternSym(self.gpa, "clock_gettime");
    const rc = try b.callIndirect(try b.externAddr(sym), .u64, &.{ try b.constU64(6), tv });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, rc, try b.constU64(0)));
    const secs = try b.mul(try b.load64(tv, 0), try b.constU64(std.time.ns_per_s));
    return b.add(secs, try b.load64(tv, 8));
}

fn wallClock(self: *FnLowerer) !ValueId {
    const b = &self.b;
    const tv = try self.emitEntryAlloca(16, 8);
    const zero = try b.constU64(0);
    const rc = try b.syscall(116, &.{ tv, zero, zero });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, rc, zero));
    const nanos = try b.mul(try b.load32(tv, 8), try b.constU64(std.time.ns_per_us));
    try b.store64(tv, nanos, 8);
    return tv;
}

pub fn durationConstructor(self: *FnLowerer, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const b = &self.b;
    const new = std.mem.eql(u8, name, "new");
    if (args.len != (if (new) @as(usize, 2) else 1)) return null;
    const scale: u64 = if (new or std.mem.eql(u8, name, "from_secs"))
        std.time.ns_per_s
    else if (std.mem.eql(u8, name, "from_millis"))
        std.time.ns_per_ms
    else if (std.mem.eql(u8, name, "from_micros"))
        std.time.ns_per_us
    else if (std.mem.eql(u8, name, "from_nanos"))
        1
    else
        return null;
    const count = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_U64));
    const extra = if (new) try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_U32)) else try b.constU64(0);
    if (scale > 1) {
        // Duration uses one nanosecond word. Match saturating_add at the
        // representation limit so long timeouts cannot wrap or trap.
        const max = try b.constU64(std.math.maxInt(u64));
        if (new) {
            const carry = try b.udiv(extra, try b.constU64(std.time.ns_per_s));
            try self.emitBoundsCheck(try b.cmp(.cmp_ule, count, try b.sub(max, carry)));
        }
        const unit = try b.constU64(scale);
        const limit = try b.udiv(try b.sub(max, extra), unit);
        const nanos = try b.add(try b.mul(count, unit), extra);
        return Val{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = try b.select(.u64, try b.cmp(.cmp_ule, count, limit), nanos, max) };
    }
    return Val{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = count };
}

pub fn timeMethod(self: *FnLowerer, recv: Val, ty: TypeId, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const b = &self.b;
    var v = recv;
    while (v.ty != ty) v = try self.emitLoadTyped(v.val, 0, self.tctx.types.items(.a)[v.ty]);
    const minimum = std.mem.eql(u8, name, "min");
    if (args.len == 1 and (minimum or std.mem.eql(u8, name, "max"))) {
        const rhs = try self.toScalar(try self.lowerExprWithHint(args[0], ty));
        const first = try b.cmp(.cmp_ule, v.val, rhs);
        return Val{ .kind = .scalar, .ty = ty, .val = try b.select(.u64, first, if (minimum) v.val else rhs, if (minimum) rhs else v.val) };
    }
    const checked_arithmetic = std.mem.eql(u8, name, "checked_add") or std.mem.eql(u8, name, "checked_sub");
    if (ty == typeck.TY_INSTANT and !(args.len == 1 and checked_arithmetic)) {
        const elapsed = std.mem.eql(u8, name, "elapsed");
        const checked = std.mem.eql(u8, name, "checked_duration_since");
        if (elapsed) {
            if (args.len != 0) return null;
        } else if (args.len != 1 or !(checked or std.mem.eql(u8, name, "duration_since") or std.mem.eql(u8, name, "saturating_duration_since"))) return null;
        const end = if (elapsed) try self.nowNanos() else v.val;
        const start = if (elapsed) v.val else try self.toScalar(try self.lowerExprWithHint(args[0], ty));
        const valid = try b.cmp(.cmp_ule, start, end);
        const diff = try b.select(.u64, valid, try b.sub(end, start), try b.constU64(0));
        const duration = Val{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = diff };
        if (!checked) return duration;
        const opt = try self.emitOptionSome(duration, typeck.TY_ERROR);
        try b.store64(opt.val, valid, 0);
        return opt;
    }
    const ns = v.val;
    if (args.len == 2 and std.mem.eql(u8, name, "clamp")) {
        const lo = try self.toScalar(try self.lowerExprWithHint(args[0], ty));
        const hi = try self.toScalar(try self.lowerExprWithHint(args[1], ty));
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, lo, hi));
        const bounded = try b.select(.u64, try b.cmp(.cmp_ult, ns, lo), lo, ns);
        return Val{ .kind = .scalar, .ty = ty, .val = try b.select(.u64, try b.cmp(.cmp_ult, hi, bounded), hi, bounded) };
    }
    if (args.len == 1) {
        const Arithmetic = enum { checked_add, checked_sub, saturating_add, saturating_sub };
        const op = std.meta.stringToEnum(Arithmetic, name) orelse return null;
        const rhs = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_DURATION));
        const add = op == .checked_add or op == .saturating_add;
        const raw = if (add) try b.add(ns, rhs) else try b.sub(ns, rhs);
        const valid = if (add) try b.cmp(.cmp_ule, ns, raw) else try b.cmp(.cmp_ule, rhs, ns);
        if (op == .saturating_add or op == .saturating_sub) {
            const bound = try b.constU64(if (add) std.math.maxInt(u64) else 0);
            return Val{ .kind = .scalar, .ty = ty, .val = try b.select(.u64, valid, raw, bound) };
        }
        const opt = try self.emitOptionSome(.{ .kind = .scalar, .ty = ty, .val = raw }, typeck.TY_ERROR);
        try b.store64(opt.val, valid, 0);
        return opt;
    }
    if (args.len != 0) return null;
    if (std.mem.eql(u8, name, "is_zero"))
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, ns, try b.constU64(0)) };
    const second = try b.constU64(std.time.ns_per_s);
    if (std.mem.eql(u8, name, "as_secs"))
        return Val{ .kind = .scalar, .ty = typeck.TY_U64, .val = try b.udiv(ns, second) };
    const single = std.mem.eql(u8, name, "as_secs_f32");
    if (single or std.mem.eql(u8, name, "as_secs_f64")) {
        const secs = try b.fdiv(try b.u64ToF64(ns), try b.u64ToF64(second));
        return Val{ .kind = .scalar, .ty = if (single) typeck.TY_F32 else typeck.TY_F64, .val = if (single) try self.expandF32(try self.packF32(secs)) else secs };
    }
    inline for (.{ "millis", "micros", "nanos" }, .{ std.time.ns_per_ms, std.time.ns_per_us, 1 }) |unit, scale| {
        if (std.mem.eql(u8, name, "as_" ++ unit))
            return pair128(typeck.TY_U128, try b.udiv(ns, try b.constU64(scale)), try b.constU64(0));
        if (std.mem.eql(u8, name, "subsec_" ++ unit))
            return Val{ .kind = .scalar, .ty = typeck.TY_U32, .val = try b.udiv(try b.urem(ns, second), try b.constU64(scale)) };
    }
    return null;
}

pub fn systemTimeCall(self: *FnLowerer, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    if (args.len == 0 and std.mem.eql(u8, name, "now"))
        return Val{ .kind = .agg_ptr, .ty = try self.tctx.internSystemTime(self.gpa), .val = try wallClock(self) };
    if (args.len == 2 and std.mem.eql(u8, name, "duration_since"))
        return try systemTimeMethod(self, try systemTimeArg(self, args[0]), name, args[1..]);
    return null;
}

fn systemTimeArg(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    const ty = try self.tctx.internSystemTime(self.gpa);
    const a = self.ast();
    if (a.nodes.items(.tag)[node] == .expr_path) {
        const path = self.collectPathSegments(a.nodes.items(.lhs)[node], a.nodes.items(.rhs)[node]);
        if (path.len != 0 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "UNIX_EPOCH")) {
            const slot = try self.emitEntryAlloca(16, 8);
            const zero = try self.b.constU64(0);
            try self.b.store64(slot, zero, 0);
            try self.b.store64(slot, zero, 8);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
    }
    const arg = try self.loadThroughRefs(try self.lowerExprWithHint(node, ty));
    if (arg.ty != ty) return error.UnsupportedConstruct;
    return arg;
}

pub fn systemTimeMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const elapsed = args.len == 0 and std.mem.eql(u8, name, "elapsed");
    if (!elapsed and !(args.len == 1 and std.mem.eql(u8, name, "duration_since"))) return null;
    if (self.tctx.derefAll(recv.ty) != try self.tctx.internSystemTime(self.gpa)) return null;
    const b = &self.b;
    const base = (try self.loadThroughRefs(recv)).val;
    const end = if (elapsed) try wallClock(self) else base;
    const start = if (elapsed) base else (try systemTimeArg(self, args[0])).val;
    const s = try b.load64(start, 0);
    const n = try b.load64(start, 8);
    const t = try b.load64(end, 0);
    const m = try b.load64(end, 8);
    const backwards = try b.bitOr(try b.cmp(.cmp_lt, t, s), try b.bitAnd(try b.cmp(.cmp_eq, t, s), try b.cmp(.cmp_ult, m, n)));
    const seconds = try b.select(.u64, backwards, try b.sub(s, t), try b.sub(t, s));
    const frac = try b.select(.u64, backwards, try b.sub(n, m), try b.sub(m, n));
    const zero = try b.constU64(0);
    const borrow = try b.cmp(.cmp_lt, frac, zero);
    const whole = try b.sub(seconds, borrow);
    const scale = try b.constU64(std.time.ns_per_s);
    const remainder = try b.add(frac, try b.select(.u64, borrow, scale, zero));
    // Duration stores total nanoseconds in a single u64.
    const limit = try b.sub(try b.constU64(std.math.maxInt(u64)), remainder);
    try self.emitBoundsCheck(try b.cmp(.cmp_ule, whole, try b.udiv(limit, scale)));
    const ns = try b.add(try b.mul(whole, scale), remainder);
    const ty = try self.tctx.internResult(self.gpa, typeck.TY_DURATION, typeck.TY_DURATION);
    const result = try self.emitResultOk(.{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = ns }, ty);
    try b.store64(result.val, backwards, 0);
    return result;
}
