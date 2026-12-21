pub const contracts = @import("contracts.zig");
const std = @import("std");
const S = []const u8;
const A = std.mem.Allocator;
pub const Error = error{ IncludePathEscape, IncludeReadFailed, IncludeInvalidUtf8, MalformedContract, RuntimeErasedCall, OutOfMemory, MissingCapability, DuplicateCapability, UnionMatchNotExhaustive, UnionTypeMismatch, LinearNotConsumed, LinearUsedTwice, LinearBranchMismatch, ComptimeEvalError, ReflectUnknownStruct, InvalidBlazeSyntax };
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
// Keep attribute payloads opaque while preserving source offsets for edits.
fn nextCode(s: S, pos: *usize) ?Token {
    while (next(s, pos)) |tok| {
        if (!tok.is("#") or follows(s, pos.*, &.{ "[", "blaze", "::", "linear", "]" })) return tok;
        var j = pos.*;
        if (follows(s, j, &.{"!"})) _ = next(s, &j);
        const end = closing(s, j, "[", "]") orelse return tok;
        pos.* = end + 1;
    }
    return null;
}
pub fn codeTokens(a: A, s: S) Error![]Token {
    var out: std.ArrayList(Token) = .empty;
    errdefer out.deinit(a);
    var i: usize = 0;
    while (nextCode(s, &i)) |t| try out.append(a, t);
    return out.toOwnedSlice(a);
}
pub fn match(ts: []const Token, i: usize) Error!usize {
    if (i >= ts.len) return error.InvalidBlazeSyntax;
    const close: S = if (ts[i].is("(")) ")" else if (ts[i].is("{")) "}" else if (ts[i].is("[")) "]" else if (ts[i].is("<")) ">" else return error.InvalidBlazeSyntax;
    var depth: usize = 1;
    for (ts[i + 1 ..], i + 1..) |t, j| {
        if (t.is(ts[i].text)) depth += 1;
        if (t.is(close)) depth -= 1;
        if (close[0] == '>' and t.is(">>")) depth -|= 2;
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
fn detect(s: S) Features {
    var flags: Features = .{};
    var i: usize = 0;
    while (next(s, &i)) |t| {
        if (patchToken(t, s, i)) flags.patches = true;
        if ((t.is("include_bytes") or t.is("include_str")) and follows(s, i, &.{"!"})) flags.embed = true;
        if (flags.blaze) continue;
        if (t.is("requires") or t.is("ensures") or t.is("proof") or t.is("ghost") or (t.is("->") and follows(s, i, &.{ "(", "", ":" }))) flags.blaze = true;
        if (t.is("->") and follows(s, i, &.{ "", "|" })) flags.blaze = true;
        if (t.is("#") and (follows(s, i, &.{ "[", "blaze", "::", "linear" }) or follows(s, i, &.{ "[", "blaze", "::", "reflect" }) or follows(s, i, &.{ "[", "repr", "(", "soa" }))) flags.blaze = true;
        if (t.is(".") and follows(s, i, &.{"do"})) flags.blaze = true;
        if (t.is("using") and (follows(s, i, &.{ "", ":" }) or follows(s, i, &.{"("}))) flags.blaze = true;
        if ((t.is("provide") or t.is("region")) and follows(s, i, &.{ "", "=" })) flags.blaze = true;
        if (t.is("inline") and follows(s, i, &.{"for"})) flags.blaze = true;
        if ((t.is("machine") or t.is("comptime")) and follows(s, i, &.{"fn"})) flags.blaze = true;
        if (t.is("comptime") and follows(s, i, &.{"{"})) flags.blaze = true;
        if ((t.is("type_info") or t.is("fields_of") or t.is("field_count")) and follows(s, i, &.{ "::", "<" })) flags.blaze = true;
    }
    return flags;
}
pub fn expandBlazeSource(gpa: A, path_or_name: S, src: S) Error!?[]u8 {
    _ = path_or_name;
    var names: [registry.PatchRegistry.entries.len]S = undefined;
    var mask = disabled.load(.acquire);
    var n: usize = 0;
    while (mask != 0) : (mask &= mask - 1) {
        names[n] = registry.PatchRegistry.entries[@ctz(mask)].crate_name;
        n += 1;
    }
    return transform(gpa, src, .{ .native_markers = true, .patches = .{ .disabled_crates = names[0..n], .disable_all = n == names.len } });
}
pub fn transform(gpa: A, src: S, options: TransformOptions) Error!?[]u8 {
    const f = detect(src);
    var owned: ?[]u8 = if (f.patches and !options.patches.disable_all) try @import("patches/transform.zig").run(gpa, src, options) else null;
    errdefer if (owned) |buf| gpa.free(buf);
    if (f.embed) {
        const replacement = try embed(gpa, owned orelse src, options.workspace orelse std.Io.Dir.cwd());
        if (owned) |prev| gpa.free(prev);
        owned = replacement;
    }
    if (!f.blaze) return owned;
    try applyPasses(gpa, src, &owned, .{ .contract = true, .reflect = true, .linear = true, .unions = true, .caps = true });
    return owned;
}

const Passes = struct {
    contract: bool = false,
    reflect: bool = false,
    linear: bool = false,
    unions: bool = false,
    caps: bool = false,
};

fn applyPasses(a: A, src: S, owned: *?[]u8, f: Passes) Error!void {
    inline for (.{
        .{ f.contract, contracts.transform },
        .{ f.reflect, @import("comptime_reflect.zig").transform },
        .{ f.linear, @import("linear_check.zig").checkAndStrip },
        .{ f.unions, @import("union_errors.zig").transform },
        .{ f.caps, usingCaps },
    }) |pass| {
        if (pass[0]) {
            if (try pass[1](a, owned.* orelse src)) |buf| {
                if (owned.*) |prev| a.free(prev);
                owned.* = buf;
            }
        }
    }
}
const Features = struct { embed: bool = false, blaze: bool = false, patches: bool = false };
const patch_attributes = std.StaticStringMap(void).initComptime(.{ .{"derive"}, .{"instrument"}, .{"tracing"}, .{"tokio"}, .{"pin_project"} });
fn patchToken(t: Token, s: S, i: usize) bool {
    if (t.is("paste")) return follows(s, i, &.{"!"});
    if (!t.is("#")) return false;
    var j = i;
    if (!(next(s, &j) orelse return false).is("[")) return false;
    const attr = next(s, &j) orelse return false;
    return patch_attributes.has(attr.text);
}
pub fn mayContainBlaze2026(s: S) bool {
    const f = detect(s);
    return f.embed or f.blaze or f.patches;
}
pub const registry = @import("patches/registry.zig");
pub const PatchConfig = registry.PatchConfig;
pub const TransformOptions = struct {
    workspace: ?std.Io.Dir = null,
    patches: PatchConfig = .{},
    stats: ?*registry.ComptimePatchStats = null,
    /// The driver consumes derive flags directly for traits with dedicated lowering.
    native_markers: bool = false,
};

// Disk loader workers share one CLI invocation. Publish only registry bits,
// never pointers into argv or a command's stack.
var disabled = std.atomic.Value(u32).init(0);
pub fn setDisabled(config: PatchConfig) u32 {
    var mask: u32 = 0;
    for (registry.PatchRegistry.entries, 0..) |entry, i| {
        if (!registry.enabled(config, entry.crate_name)) mask |= @as(u32, 1) << @intCast(i);
    }
    return disabled.swap(mask, .acq_rel);
}
pub fn restoreDisabled(mask: u32) void {
    disabled.store(mask, .release);
}

// Disk Rust already has a token stream. Only tokenize again for an actual
// patch candidate, avoiding whole-file language detection on every dependency.
pub fn patchRust(gpa: A, src: S, lexed: *const @import("../front/lexer.zig").LexResult, config: PatchConfig) Error!?[]u8 {
    // Invalid language constructs must reach typeck in their original source
    // so diagnostics use the correct file and spelling.
    const lowered = lowerCheckedRust(gpa, src, lexed) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => return null,
    };
    errdefer if (lowered) |buf| gpa.free(buf);
    if (config.disable_all) return lowered;
    const tags = lexed.tokens.items(.tag);
    scan: for (tags, 0..) |tag, i| {
        if (tag == .bang and i > 0 and std.mem.eql(u8, lexed.slice(src, i - 1), "paste")) break;
        if (tag != .pound or i + 2 >= tags.len or tags[i + 1] != .l_bracket) continue;
        const attr = lexed.slice(src, i + 2);
        if (!patch_attributes.has(attr)) continue;
        if (!std.mem.eql(u8, attr, "derive")) break;
        var j = i + 3;
        while (j < tags.len and tags[j] != .r_bracket) : (j += 1) {
            const name = registry.crateForDerive(lexed.slice(src, j)) orelse continue;
            if (registry.enabled(config, name)) break :scan;
        }
    } else return lowered;
    const patched = try @import("patches/transform.zig").run(gpa, lowered orelse src, .{ .patches = config, .native_markers = true }) orelse return lowered;
    if (lowered) |buf| gpa.free(buf);
    return patched;
}

// Open one component per descriptor. A lexical check alone would allow
// a parent symlink to redirect a later lookup outside the workspace.
fn readInclude(a: A, io: std.Io, root: std.Io.Dir, path: S) Error![]u8 {
    if (std.mem.indexOfAny(u8, path, "\\:\x00") != null) return error.IncludePathEscape;
    var parts = std.mem.splitScalar(u8, path, '/');
    while (parts.next()) |part| {
        if (part.len == 0 or std.mem.eql(u8, part, "..") or std.mem.eql(u8, part, ".")) return error.IncludePathEscape;
    }
    parts.reset();
    var child: ?std.Io.Dir = null;
    defer if (child) |d| d.close(io);
    while (parts.next()) |part| {
        const parent = child orelse root;
        const stat = parent.statFile(io, part, .{ .follow_symlinks = false }) catch return error.IncludeReadFailed;
        if (stat.kind == .sym_link) return error.IncludePathEscape;
        if (parts.peek() != null) {
            const d = parent.openDir(io, part, .{ .follow_symlinks = false }) catch return error.IncludeReadFailed;
            if (child) |old| old.close(io);
            child = d;
            continue;
        }
        if (stat.kind != .file) return error.IncludeReadFailed;
        const file = parent.openFile(io, part, .{ .follow_symlinks = false, .allow_directory = false }) catch return error.IncludeReadFailed;
        defer file.close(io);
        const info = file.stat(io) catch return error.IncludeReadFailed;
        if (info.kind != .file or info.size > 16 * 1024 * 1024) return error.IncludeReadFailed;
        const bytes = try a.alloc(u8, @intCast(info.size));
        errdefer a.free(bytes);
        if ((file.readPositionalAll(io, bytes, 0) catch return error.IncludeReadFailed) != bytes.len) return error.IncludeReadFailed;
        return bytes;
    }
    return error.IncludePathEscape;
}

fn embed(a: A, src: S, root: std.Io.Dir) Error![]u8 {
    var threaded = std.Io.Threaded.init(a, .{});
    defer threaded.deinit();
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(a);
    var pos: usize = 0;
    var start: usize = 0;
    while (next(src, &pos)) |tok| {
        const binary = tok.is("include_bytes");
        if (!(binary or tok.is("include_str")) or !follows(src, pos, &.{"!"})) continue;
        _ = next(src, &pos);
        if (!(next(src, &pos) orelse return error.InvalidBlazeSyntax).is("(")) return error.InvalidBlazeSyntax;
        const lit = (next(src, &pos) orelse return error.InvalidBlazeSyntax).text;
        if (lit.len < 2 or lit[0] != '"' or lit[lit.len - 1] != '"') return error.InvalidBlazeSyntax;
        var close = next(src, &pos) orelse return error.InvalidBlazeSyntax;
        if (close.is(",")) close = next(src, &pos) orelse return error.InvalidBlazeSyntax;
        if (!close.is(")")) return error.InvalidBlazeSyntax;
        const bytes = try readInclude(a, threaded.io(), root, lit[1 .. lit.len - 1]);
        defer a.free(bytes);
        if (!binary and !std.unicode.utf8ValidateSlice(bytes)) return error.IncludeInvalidUtf8;
        try out.appendSlice(a, src[start..tok.start]);
        if (binary) try out.append(a, 'b');
        try out.append(a, '"');
        for (bytes) |c| switch (c) {
            '\n' => try out.appendSlice(a, "\\n"),
            '\r' => try out.appendSlice(a, "\\r"),
            '\t' => try out.appendSlice(a, "\\t"),
            '"', '\\' => try out.appendSlice(a, &.{ '\\', c }),
            else => if (c < 32 or c == 127 or (binary and c >= 128)) try out.print(a, "\\x{x:0>2}", .{c}) else try out.append(a, c),
        };
        try out.append(a, '"');
        start = pos;
    }
    try out.appendSlice(a, src[start..]);
    return out.toOwnedSlice(a);
}

const lexer = @import("../front/lexer.zig");

pub fn checkSource(a: A, src: S) Error!void {
    var lexed = try lexer.lex(a, src);
    defer lexed.deinit(a);
    try checkBlazeLangConstructs(a, src, &lexed);
}

pub fn checkBlazeLangConstructs(a: A, src: S, lexed: *const lexer.LexResult) Error!void {
    if (try lowerCheckedRust(a, src, lexed)) |buf| a.free(buf);
}

/// Reuse workspace tags. Ordinary Rust files allocate nothing, and comments,
/// strings and unrelated uses of names like "requires" don't trigger lowering.
fn lowerCheckedRust(a: A, src: S, lexed: *const lexer.LexResult) Error!?[]u8 {
    const tags = lexed.tokens.items(.tag);
    var signature = false;
    var passes = Passes{};
    var attr_depth: usize = 0;
    for (tags, 0..) |tag, i| {
        if (attr_depth != 0) {
            if (tag == .l_bracket) attr_depth += 1;
            if (tag == .r_bracket) attr_depth -= 1;
            continue;
        }
        if (tag == .l_bracket and i > 0 and (tags[i - 1] == .pound or (i >= 2 and tags[i - 1] == .bang and tags[i - 2] == .pound))) {
            attr_depth = 1;
            continue;
        }
        switch (tag) {
            .kw_fn => signature = true,
            .l_brace, .semi => signature = false,
            .pound => {
                if (i + 5 < tags.len and tags[i + 1] == .l_bracket and tags[i + 3] == .colon_colon and tags[i + 5] == .r_bracket and
                    std.mem.eql(u8, lexed.slice(src, i + 2), "blaze") and std.mem.eql(u8, lexed.slice(src, i + 4), "linear")) passes.linear = true;
            },
            .pipe => {
                if (signature and i >= 2 and tags[i - 2] == .arrow and tags[i - 1] == .ident) passes.unions = true;
            },
            .ident => {
                if (!signature or i == 0 or tags[i - 1] == .kw_fn) continue;
                const name = lexed.slice(src, i);
                if (tags[i + 1] == .l_paren and (std.mem.eql(u8, name, "requires") or std.mem.eql(u8, name, "ensures"))) passes.contract = true;
                if ((tags[i + 1] == .l_paren or (i + 2 < tags.len and tags[i + 2] == .colon)) and std.mem.eql(u8, name, "using")) passes.caps = true;
            },
            else => {},
        }
    }
    var owned: ?[]u8 = null;
    errdefer if (owned) |buf| a.free(buf);
    try applyPasses(a, src, &owned, passes);
    return owned;
}

/// Adapt parenthesized signature lists to the existing capability checker.
/// Keep ordinary calls named using untouched.
fn usingCaps(a: A, src: S) Error!?[]u8 {
    const transformCaps = @import("using_caps.zig").transform;
    if (std.mem.find(u8, src, "using") == null) return transformCaps(a, src);
    var out: std.ArrayList(u8) = .empty;
    defer out.deinit(a);
    var pos: usize = 0;
    var start: usize = 0;
    var signature = false;
    while (nextCode(src, &pos)) |t| {
        if (t.is("fn")) {
            _ = next(src, &pos);
            signature = true;
        } else if (t.is("{") or t.is(";")) {
            signature = false;
        } else if (signature and t.is("using") and follows(src, pos, &.{"("})) {
            const open = next(src, &pos) orelse return error.InvalidBlazeSyntax;
            const close = findMatchingParen(src, open.start) orelse return error.InvalidBlazeSyntax;
            try out.appendSlice(a, src[start..t.start]);
            if (skipWsAndComments(src, pos) < close) {
                try out.appendSlice(a, "using ");
                // Omitted types become inferred parameter types.
                var cursor = pos;
                var depth: usize = 0;
                var first = true;
                while (next(src[0..close], &pos)) |part| {
                    if (first and isIdentStart(part.text[0])) {
                        const after = skipWsAndComments(src, pos);
                        if (after == close or src[after] == ',') {
                            try out.appendSlice(a, src[cursor..pos]);
                            try out.appendSlice(a, ": _");
                            cursor = pos;
                        }
                    }
                    if (part.is("(") or part.is("[") or part.is("<")) depth += 1;
                    if (part.is(")") or part.is("]") or part.is(">")) depth -|= 1;
                    if (part.is(">>")) depth -|= 2;
                    first = depth == 0 and part.is(",");
                }
                try out.appendSlice(a, src[cursor..close]);
            }
            start = close + 1;
            pos = start;
        }
    }
    if (start == 0) return transformCaps(a, src);
    try out.appendSlice(a, src[start..]);
    return (try transformCaps(a, out.items)) orelse try out.toOwnedSlice(a);
}
