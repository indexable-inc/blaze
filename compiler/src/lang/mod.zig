pub const contracts = @import("contracts.zig");
const std = @import("std");
const S = []const u8;
const A = std.mem.Allocator;
pub const Error = error{ MalformedContract, RuntimeErasedCall, OutOfMemory, MissingCapability, DuplicateCapability, UnionMatchNotExhaustive, UnionTypeMismatch, LinearNotConsumed, LinearUsedTwice, LinearBranchMismatch, ComptimeEvalError, ReflectUnknownStruct, InvalidBlazeSyntax };
pub fn isIdentStart(c: u8) bool {
    return std.ascii.isAlphabetic(c) or c == '_' or c >= 128;
}
pub fn isIdentCont(c: u8) bool {
    return isIdentStart(c) or std.ascii.isDigit(c);
}
pub fn readIdent(s: S, start: usize) usize {
    var i = start;
    while (i < s.len and isIdentCont(s[i])) i += 1;
    return i;
}
pub fn isKeywordAt(s: S, i: usize, k: S) bool {
    return i < s.len and (i == 0 or !isIdentCont(s[i - 1])) and std.mem.startsWith(u8, s[i..], k) and (i + k.len == s.len or !isIdentCont(s[i + k.len]));
}
pub fn skipWsAndComments(s: S, start: usize) usize {
    var i = start;
    while (i < s.len) {
        if (std.ascii.isWhitespace(s[i])) {
            i += 1;
            continue;
        }
        if (std.mem.startsWith(u8, s[i..], "//")) i = std.mem.findScalarPos(u8, s, i, '\n') orelse s.len else if (std.mem.startsWith(u8, s[i..], "/*")) {
            var depth: usize = 1;
            i += 2;
            while (i < s.len and depth != 0) {
                if (std.mem.startsWith(u8, s[i..], "/*")) {
                    depth += 1;
                    i += 2;
                } else if (std.mem.startsWith(u8, s[i..], "*/")) {
                    depth -= 1;
                    i += 2;
                } else i += 1;
            }
        } else break;
    }
    return i;
}
pub fn skipString(s: S, start: usize) usize {
    var i = start;
    const raw = s[i] == 'r';
    if (raw) {
        i += 1;
        while (i < s.len and s[i] == '#') i += 1;
    }
    if (i == s.len or s[i] != '"') return start;
    const hashes = s[@min(start + 1, i)..i];
    i += 1;
    while (i < s.len) : (i += 1) {
        if (!raw and s[i] == '\\') {
            if (i + 1 < s.len) i += 1;
            continue;
        }
        if (s[i] == '"' and std.mem.startsWith(u8, s[i + 1 ..], hashes)) return i + 1 + hashes.len;
    }
    return s.len;
}
pub fn skipChar(s: S, start: usize) usize {
    var i = start + 1;
    if (i >= s.len) return i;
    if (s[i] == '\\') {
        i += 1;
        if (i >= s.len) return i;
        if (s[i] == 'u') i = std.mem.findScalarPos(u8, s, i, '}') orelse return start + 1;
        if (s[i] == 'x') i += 2;
        i += 1;
    } else {
        i += 1;
        while (i < s.len and s[i] & 0xc0 == 0x80) i += 1;
    }
    return if (i < s.len and s[i] == '\'') i + 1 else start + 1;
}
pub const Token = struct {
    text: S,
    start: usize,
    end: usize,
    pub fn is(self: Token, s: S) bool {
        return std.mem.eql(u8, self.text, s);
    }
};
fn next(s: S, pos: *usize) ?Token {
    const i = skipWsAndComments(s, pos.*);
    if (i == s.len) return null;
    const q = i + @as(usize, @intFromBool(s[i] == 'b' or s[i] == 'c'));
    var j = if (q < s.len and (s[q] == 'r' or s[q] == '"')) skipString(s, q) else q;
    if (j == q) {
        if (s[i] == '\'') j = skipChar(s, i) else if (isIdentCont(s[i])) j = readIdent(s, i) else {
            j = i + 1;
            if (j < s.len) for ([_]S{ "->", "=>", "::", "..", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>" }) |op| {
                if (std.mem.eql(u8, s[i .. i + 2], op)) {
                    j += 1;
                    break;
                }
            };
        }
    }
    pos.* = j;
    return .{ .start = i, .end = j, .text = s[i..j] };
}
pub fn tokenize(a: A, s: S) Error![]Token {
    var out: std.ArrayList(Token) = .empty;
    errdefer out.deinit(a);
    var i: usize = 0;
    while (next(s, &i)) |t| try out.append(a, t);
    return out.toOwnedSlice(a);
}
pub fn match(ts: []const Token, i: usize) Error!usize {
    if (i >= ts.len) return error.InvalidBlazeSyntax;
    const close: S = if (ts[i].is("(")) ")" else if (ts[i].is("{")) "}" else if (ts[i].is("[")) "]" else if (ts[i].is("<")) ">" else return error.InvalidBlazeSyntax;
    var depth: usize = 1;
    for (ts[i + 1 ..], i + 1..) |t, j| {
        if (t.is(ts[i].text)) depth += 1;
        if (t.is(close)) depth -= 1;
        if (depth == 0) return j;
    }
    return error.InvalidBlazeSyntax;
}
fn closing(s: S, start: usize, l: S, r: S) ?usize {
    var i = start;
    var depth: usize = 0;
    while (next(s, &i)) |t| {
        if (t.is(l)) depth += 1;
        if (depth == 0) return null;
        if (t.is(r)) depth -= 1;
        if (depth == 0) return t.start;
    }
    return null;
}
pub fn findMatchingBrace(s: S, i: usize) ?usize {
    return closing(s, i, "{", "}");
}
pub fn findMatchingParen(s: S, i: usize) ?usize {
    return closing(s, i, "(", ")");
}
pub fn findInsertAfterInnerAttrs(s: S) usize {
    var i = skipWsAndComments(s, 0);
    while (std.mem.startsWith(u8, s[i..], "#!")) {
        const end = closing(s, i + 2, "[", "]") orelse break;
        i = skipWsAndComments(s, end + 1);
    }
    return i;
}
fn follows(s: S, start: usize, sequence: []const S) bool {
    var i = start;
    for (sequence) |word| {
        const t = next(s, &i) orelse return false;
        if (if (word.len == 0) !isIdentStart(t.text[0]) else !t.is(word)) return false;
    }
    return true;
}
pub fn mayContainBlaze2026(s: S) bool {
    var i: usize = 0;
    while (next(s, &i)) |t| {
        if (t.is("requires") or t.is("ensures") or t.is("proof") or t.is("ghost") or (t.is("->") and follows(s, i, &.{ "(", "", ":" }))) return true;
        if (t.is("->") and follows(s, i, &.{ "", "|" })) return true;
        if (t.is("#") and (follows(s, i, &.{ "[", "blaze", "::", "linear" }) or follows(s, i, &.{ "[", "blaze", "::", "reflect" }) or follows(s, i, &.{ "[", "repr", "(", "soa" }))) return true;
        if (t.is(".") and follows(s, i, &.{"do"})) return true;
        if (t.is("using") and follows(s, i, &.{ "", ":" })) return true;
        if ((t.is("provide") or t.is("region")) and follows(s, i, &.{ "", "=" })) return true;
        if (t.is("inline") and follows(s, i, &.{"for"})) return true;
        if ((t.is("machine") or t.is("comptime")) and follows(s, i, &.{"fn"})) return true;
        if (t.is("comptime") and follows(s, i, &.{"{"})) return true;
        if ((t.is("fields_of") or t.is("field_count")) and follows(s, i, &.{ "::", "<" })) return true;
    }
    return false;
}
pub fn expandBlazeSource(gpa: A, path_or_name: S, src: S) Error!?[]u8 {
    _ = path_or_name;
    if (!mayContainBlaze2026(src)) return null;
    var owned: ?[]u8 = null;
    errdefer if (owned) |buf| gpa.free(buf);
    inline for (.{ contracts.transform, @import("comptime_reflect.zig").transform, @import("linear_check.zig").checkAndStrip, @import("union_errors.zig").transform, @import("using_caps.zig").transform }) |pass| {
        if (try pass(gpa, owned orelse src)) |buf| {
            if (owned) |prev| gpa.free(prev);
            owned = buf;
        }
    }
    return owned;
}
