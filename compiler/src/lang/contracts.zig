const std = @import("std");
const lang = @import("mod.zig");
const S = []const u8;
const A = std.mem.Allocator;
const Tokens = []const lang.Token;
const Error = lang.Error;
const List = std.ArrayList(S);

pub const ContractSpec = struct {
    fn_name: S,
    params: S,
    ret_ty: S = "()",
    binder: ?S = null,
    requires: []const S = &.{},
    ensures: []const S = &.{},
    proof_lemmas: []const S = &.{},
    kind: enum { runtime, proof, ghost } = .runtime,
    spec_valid: S = "",

    // Hash a canonical JSON record with the digest field cleared.
    pub fn digest(self: ContractSpec, a: A) ![64]u8 {
        var copy = self;
        copy.spec_valid = "";
        const bytes = try std.json.Stringify.valueAlloc(a, copy, .{});
        defer a.free(bytes);
        var hash: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(bytes, &hash, .{});
        return std.fmt.bytesToHex(hash, .lower);
    }
};

pub const Result = struct { source: S, specs: []const ContractSpec };

fn at(ts: Tokens, i: usize, word: S) bool {
    return i < ts.len and ts[i].is(word);
}
fn span(src: S, ts: Tokens) S {
    return src[ts[0].start..ts[ts.len - 1].end];
}
fn close(ts: Tokens, i: usize) Error!usize {
    return lang.match(ts, i) catch return error.MalformedContract;
}
fn blank(out: []u8, ts: Tokens) void {
    for (out[ts[0].start..ts[ts.len - 1].end]) |*c| if (c.* != '\n') {
        c.* = ' ';
    };
}

// Structural expression grammar. Check balanced groups and operand positions
// before any clause is erased. Logical validity belongs to the verifier.
fn expression(ts: Tokens, depth: usize) Error!void {
    if (depth >= 128) return error.MalformedContract;
    var operand = true;
    var i: usize = 0;
    while (i < ts.len) : (i += 1) {
        const t = ts[i];
        if (t.is("(") or t.is("[")) {
            const end = try close(ts, i);
            if (end == i + 1 and (operand or t.is("["))) return error.MalformedContract;
            if (end > i + 1) try expression(ts[i + 1 .. end], depth + 1);
            i = end;
            operand = false;
        } else if (operand) {
            if (t.is("!") or t.is("-") or t.is("*") or t.is("&")) continue;
            if (!lang.isIdentCont(t.text[0]) and t.text[0] != '"' and t.text[0] != '\'') return error.MalformedContract;
            operand = false;
        } else {
            if (t.is(",") and depth == 0) return error.MalformedContract;
            for ([_]S{ "+", "-", "*", "/", "%", "==", "!=", "<", ">", "<=", ">=", "&&", "||", "&", "|", "^", "<<", ">>", ".", "::", "as", "," }) |op| {
                if (t.is(op)) break;
            } else return error.MalformedContract;
            operand = true;
        }
    }
    if (operand) return error.MalformedContract;
}

// All slices borrow the input or the caller's arena.
pub fn lower(a: A, src: S) Error!Result {
    const ts = try lang.codeTokens(a, src);
    const out = try a.dupe(u8, src);
    var specs: std.ArrayList(ContractSpec) = .empty;
    var erased: std.StringHashMapUnmanaged(void) = .empty;
    var i: usize = 0;
    while (i < ts.len) : (i += 1) {
        const start = i;
        const ghost = ts[i].is("ghost");
        if (ghost and (at(ts, i + 1, "{") or at(ts, i + 1, "let"))) {
            if (at(ts, i + 1, "{")) i = try close(ts, i + 1) else {
                i += 2;
                while (i < ts.len and !ts[i].is(";")) : (i += 1) {
                    if (ts[i].is("}")) return error.MalformedContract;
                    if (ts[i].is("(") or ts[i].is("[") or ts[i].is("{")) i = try close(ts, i);
                }
                if (i >= ts.len or i == start + 2) return error.MalformedContract;
            }
            blank(out, ts[start .. i + 1]);
            continue;
        }
        const erase = (ghost or ts[i].is("proof")) and at(ts, i + 1, "fn");
        if (erase) i += 1;
        if (!ts[i].is("fn") or i + 2 >= ts.len or !lang.isIdentStart(ts[i + 1].text[0])) continue;
        const name = ts[i + 1].text;
        var p = i + 2;
        if (at(ts, p, "<")) p = (try close(ts, p)) + 1;
        if (!at(ts, p, "(")) {
            if (erase) return error.MalformedContract;
            continue;
        }
        const end = try close(ts, p);
        var spec: ContractSpec = .{ .fn_name = name, .params = src[ts[p].end..ts[end].start], .kind = if (erase) (if (ghost) .ghost else .proof) else .runtime };
        var req: List = .empty;
        var ens: List = .empty;
        p = end + 1;
        if (at(ts, p, "->")) {
            p += 1;
            const ty = p;
            if (at(ts, p, "(") and at(ts, p + 2, ":")) {
                const r = try close(ts, p);
                if (r <= p + 3 or !lang.isIdentStart(ts[p + 1].text[0])) return error.MalformedContract;
                spec.binder = ts[p + 1].text;
                spec.ret_ty = span(src, ts[p + 3 .. r]);
                blank(out, ts[p .. p + 3]);
                blank(out, ts[r .. r + 1]);
                p = r + 1;
            } else {
                while (p < ts.len and !ts[p].is("{") and !ts[p].is(";") and !ts[p].is("requires") and !ts[p].is("ensures") and !ts[p].is("using") and !ts[p].is("where")) : (p += 1) {
                    if (ts[p].is("(") or ts[p].is("[")) p = try close(ts, p);
                }
                if (p == ty) return error.MalformedContract;
                spec.ret_ty = span(src, ts[ty..p]);
            }
        }
        while (p < ts.len and !ts[p].is("{") and !ts[p].is(";")) {
            if (ts[p].is("requires") or ts[p].is("ensures")) {
                if (!at(ts, p + 1, "(")) return error.MalformedContract;
                const r = try close(ts, p + 1);
                const expr = ts[p + 2 .. r];
                try expression(expr, 0);
                try (if (ts[p].is("requires")) &req else &ens).append(a, span(src, expr));
                blank(out, ts[p .. r + 1]);
                p = r + 1;
            } else {
                if (req.items.len + ens.items.len != 0) return error.MalformedContract;
                p += 1;
            }
        }
        if (!erase and req.items.len + ens.items.len == 0 and spec.binder == null) continue;
        if (p >= ts.len) return error.MalformedContract;
        spec.requires = req.items;
        spec.ensures = ens.items;
        if (erase) {
            try erased.put(a, name, {});
            i = if (ts[p].is("{")) try close(ts, p) else p;
            spec.proof_lemmas = try a.dupe(S, &.{span(src, ts[start .. i + 1])});
            const first = if (start > 0 and ts[start - 1].is("pub")) start - 1 else start;
            blank(out, ts[first .. i + 1]);
        } else i = p - 1;
        spec.spec_valid = try a.dupe(u8, &try spec.digest(a));
        try specs.append(a, spec);
    }
    if (erased.count() != 0) for (ts, 0..) |t, j| {
        if (out[t.start] == ' ' or !erased.contains(t.text)) continue;
        if (at(ts, j + 1, "(") or at(ts, j + 1, "::") or at(ts, j + 1, ";")) return error.RuntimeErasedCall;
    };
    return .{ .source = out, .specs = specs.items };
}

pub fn transform(gpa: A, src: S) Error!?[]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const result = try lower(arena.allocator(), src);
    return if (std.mem.eql(u8, result.source, src)) null else try gpa.dupe(u8, result.source);
}
