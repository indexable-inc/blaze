const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../lexer.zig");
const MacroEngine = @import("mod.zig").MacroEngine;
const MacroImport = @import("mod.zig").MacroImport;
const MacroDef = @import("mod.zig").MacroDef;
const ExpandOptions = @import("mod.zig").ExpandOptions;
const ExpandError = @import("mod.zig").ExpandError;
const MToken = @import("token.zig").MToken;
const isOpenDelim = @import("token.zig").isOpenDelim;
const matchingClose = @import("token.zig").matchingClose;
const findMatchingDelim = @import("token.zig").findMatchingDelim;
const skipFollowingItem = @import("token.zig").skipFollowingItem;
const lexToMTokens = @import("token.zig").lexToMTokens;
const toMTokens = @import("token.zig").toMTokens;
const Tracker = @import("token.zig").Tracker;
const renderRuns = @import("token.zig").renderRuns;
const CfgEnv = @import("cfg.zig").CfgEnv;
const evalCfgMTokens = @import("cfg.zig").evalCfgMTokens;
const Budget = @import("budget.zig").Budget;
const builtins = @import("builtins.zig").builtins;
const isQualifiedBuiltin = @import("builtins.zig").isQualifiedBuiltin;
const readIncludedFile = @import("builtins.zig").readIncludedFile;
const Qualified = struct { def: MacroDef, qualifier: []const u8, open: usize };
// Integration targets see their package library through the extern prelude.
// The directory loader groups them with the library, so there is no dep edge.
fn integrationLibrary(lib: *MacroEngine, toks: []const MToken, cfg: *const CfgEnv, opts: ExpandOptions) ExpandError!?MacroImport {
    const base = opts.base_dir orelse return null;
    if (opts.io == null) return null;
    if (!cfg.is_test or !std.mem.eql(u8, std.fs.path.basename(base), "tests")) return null;
    for (toks, 0..) |tok, i| {
        if (tok.tag == .bang and i >= 3 and toks[i - 2].tag == .colon_colon) break;
    } else return null;
    const root = std.fs.path.dirname(base) orelse return null;
    const a = lib.alloc();
    var files = opts;
    files.base_dir = root;
    const data = readIncludedFile(a, files, "Cargo.toml") orelse return null;
    const m = @import("../manifest.zig").parse(a, data) catch |err| switch (err) {
        error.InvalidEscape => return error.InvalidLiteral,
        error.OutOfMemory => return error.OutOfMemory,
    };
    const alias = try a.dupe(u8, m.lib_name orelse m.package.name);
    std.mem.replaceScalar(u8, alias, '-', '_');
    for (toks, 0..) |tok, i| {
        if (i + 3 < toks.len and toks[i + 1].tag == .colon_colon and toks[i + 3].tag == .bang and std.mem.eql(u8, tok.text, alias)) break;
    } else return null;
    const src = readIncludedFile(a, files, m.lib_path orelse "src/lib.rs") orelse return null;
    const lexed = try lexer.lex(a, src);
    var env = cfg.*;
    env.is_test = false;
    const ast = try @import("../parser/mod.zig").parseWithCfg(a, src, &lexed.tokens, &env);
    const tokens = try toMTokens(a, src, &lexed.tokens, .{ .edition = lib.edition });
    for (ast.rootItems()) |node| {
        if (ast.nodes.items(.tag)[node] != .item_macro_rules or ast.cfg_disabled_nodes.contains(node) or ast.cfg_test_nodes.contains(node)) continue;
        const kw = ast.nodes.items(.main_tok)[node];
        var end: usize = kw;
        while (end > 0) {
            const start = outerAttributeStart(tokens, end);
            if (start == end) break;
            if (start + 2 < end and std.mem.eql(u8, tokens[start + 2].text, "macro_export")) {
                try lib.registerDeclaration(src, &lexed.tokens, kw, ast.nodes.items(.rhs)[node]);
                break;
            }
            end = start;
        }
    }
    return .{ .alias = alias, .package_name = m.package.name, .engine = lib };
}

fn qualified(self: *const MacroEngine, toks: []const MToken, i: usize, opts: ExpandOptions) ?Qualified {
    if (i > 0 and toks[i - 1].tag == .colon_colon) return null;
    // Do not treat the suffix of a longer module path as an absolute crate path.
    if (toks[i].tag == .colon_colon and i > 0) {
        const prev = toks[i - 1].tag;
        if (prev.isIdentLike() or prev == .kw_crate or prev == .kw_self or prev == .kw_super) return null;
    }
    const j = if (toks[i].tag == .colon_colon) i + 1 else i;
    if (j + 4 >= toks.len or toks[j + 1].tag != .colon_colon or toks[j + 3].tag != .bang or
        !isOpenDelim(toks[j + 4].tag)) return null;
    if (toks[j].tag == .kw_crate) {
        const idx = self.findDefIndex(toks[j + 2].text) orelse return null;
        return .{ .def = self.defs.items[idx], .qualifier = "crate", .open = j + 4 };
    }
    for (opts.imports) |imp| {
        if (!std.mem.eql(u8, imp.alias, toks[j].text)) continue;
        if (MacroImport.preserveCall(imp.package_name, toks[j + 2].text)) return null;
        const idx = imp.engine.findDefIndex(toks[j + 2].text) orelse continue;
        return .{ .def = imp.engine.defs.items[idx], .qualifier = imp.alias, .open = j + 4 };
    }
    return null;
}

inline fn possibleCall(toks: []const MToken, i: usize) bool {
    // name!, path::name! or ::path::name!
    const rest = toks[i..];
    return (rest.len > 2 and rest[1].tag == .bang) or
        (rest.len > 4 and rest[3].tag == .bang) or
        (rest.len > 5 and rest[0].tag == .colon_colon and rest[4].tag == .bang);
}

// Return the name token so a replacement consumes the entire path while
// line! and column! still refer to the identifier in the original input.
fn localCall(toks: []const MToken, i: usize) ?usize {
    if (i > 0 and toks[i - 1].tag == .colon_colon) return null;
    const j = i + @as(usize, @intFromBool(toks[i].tag == .colon_colon));
    if (j + 2 >= toks.len) return null;
    if (j == i and toks[j].tag.isIdentLike() and toks[j + 1].tag == .bang and isOpenDelim(toks[j + 2].tag)) return j;
    if (j + 4 >= toks.len or toks[j + 1].tag != .colon_colon or toks[j + 3].tag != .bang or !isOpenDelim(toks[j + 4].tag)) return null;
    if (j != i and i > 0 and toks[i - 1].tag.isIdentLike()) return null;
    const root = toks[j].text;
    const name = toks[j + 2].text;
    if ((std.mem.eql(u8, root, "std") or std.mem.eql(u8, root, "core")) and
        isQualifiedBuiltin(name)) return j + 2;
    return null;
}

/// Evaluates top-level `#[cfg(...)]` attributes on emitted items/blocks and drops
/// disabled branches (so `cfg_if!` expansions leave only the active branch!).
pub fn filterCfgItems(self: *MacroEngine, toks: []const MToken, cfg_env: *const CfgEnv) ExpandError![]const MToken {
    const a = self.budget.output;
    var out: std.ArrayListUnmanaged(MToken) = .empty;
    var pending: usize = 0;
    var i: usize = 0;
    while (i < toks.len) {
        // Macro arguments are token trees. In particular the attributes in
        // cfg_if! belong to its branch grammar, not the surrounding items.
        if (toks[i].tag == .bang and i + 1 < toks.len and isOpenDelim(toks[i + 1].tag)) {
            i = (findMatchingDelim(toks, i + 1) orelse return error.NoMatchingRule) + 1;
            continue;
        }
        if (toks[i].tag == .kw_macro_rules and i + 3 < toks.len and isOpenDelim(toks[i + 3].tag)) {
            i = (findMatchingDelim(toks, i + 3) orelse return error.NoMatchingRule) + 1;
            continue;
        }
        if (toks[i].tag == .pound and i + 4 < toks.len and toks[i + 1].tag == .l_bracket and
            std.mem.eql(u8, toks[i + 2].text, "cfg") and toks[i + 3].tag == .l_paren)
        {
            const attr_close = findMatchingDelim(toks, i + 1) orelse return error.NoMatchingRule;
            const pred_close = findMatchingDelim(toks, i + 3) orelse return error.NoMatchingRule;
            const active = evalCfgMTokens(cfg_env, toks[i + 4 .. pred_close]);
            const start = if (active) i else beforeOuterAttributes(toks, pending, i);
            try out.appendSlice(a, toks[pending..start]);
            i = if (active) attr_close + 1 else skipFollowingItem(toks, attr_close + 1);
            pending = i;
            continue;
        }
        i += 1;
    }
    if (pending == 0) return toks;
    try out.appendSlice(a, toks[pending..]);
    return out.items;
}

fn isSourceMacro(self: *const MacroEngine, name: []const u8) bool {
    return switch (builtins.get(name) orelse .other) {
        .other, .cfg, .env, .option_env => self.findDefIndex(name) != null,
        .x86_feature, .aarch64_feature, .arm_feature, .cfg_select, .line, .column, .file, .module_path, .compile_error, .stringify, .concat, .include, .include_str, .include_bytes, .thread_local => true,
    };
}

/// Unresolved macro inputs are syntax owned by the outer macro. Walking
/// inside can expand a recursive call which the outer macro would discard.
fn opaqueEnd(toks: []const MToken, i: usize) ExpandError!?usize {
    if (i + 2 >= toks.len or !toks[i].tag.isIdentLike() or toks[i + 1].tag != .bang or
        !isOpenDelim(toks[i + 2].tag) or @import("builtins.zig").takesExpressions(toks[i].text)) return null;
    return (findMatchingDelim(toks, i + 2) orelse return error.NoMatchingRule) + 1;
}

fn isExpandable(self: *const MacroEngine, name: []const u8) bool {
    return builtins.has(name) or self.findDefIndex(name) != null;
}

/// Expand user macros and literal-producing builtins before parsing.
pub fn expandSource(
    gpa: Allocator,
    src: []const u8,
    cfg_env: *const CfgEnv,
    opts: ExpandOptions,
) ExpandError!?[]u8 {
    if (opts.inherited.len == 0 and opts.imports.len == 0 and MacroEngine.expansion(src) == .none and std.mem.indexOf(u8, src, "macro_use") == null) return null;

    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    return expandLexed(gpa, src, &lexed.tokens, cfg_env, opts);
}

/// A null result lets the parser reuse the original token stream.
pub fn expandLexed(
    gpa: Allocator,
    src: []const u8,
    tokens: *const lexer.TokenList,
    cfg_env: *const CfgEnv,
    opts: ExpandOptions,
) ExpandError!?[]u8 {
    var engine = MacroEngine.init(gpa);
    defer engine.deinit();
    const a = engine.alloc();
    engine.edition = opts.edition;
    engine.budget = Budget.init(a, opts);
    if (opts.max_depth == null) engine.budget.max_depth = try @import("budget.zig").recursionLimit(a, src, tokens);
    // The source probe also sees comments, strings and suffix matches.
    // Reject those on the compact tag stream before materializing MToken.
    // Keep cfg diagnostics and macro_use module loading on the full path.
    if (opts.imports.len == 0 and opts.inherited.len == 0) {
        const tags = tokens.items(.tag);
        const starts = tokens.items(.start);
        const lens = tokens.items(.len);
        for (tags, 0..) |tag, i| {
            if (tag == .ident and std.mem.eql(u8, src[starts[i]..][0..lens[i]], "macro")) break;
            if (tag == .bang and i != 0) {
                if (tags[i - 1] == .kw_macro_rules or (i >= 2 and tags[i - 2] == .colon_colon)) break;
                const name = src[starts[i - 1]..][0..lens[i - 1]];
                if (builtins.has(name)) break;
            }
            if (tag == .pound and i + 2 < tags.len and tags[i + 1] == .l_bracket) {
                const attr = src[starts[i + 2]..][0..lens[i + 2]];
                if (std.mem.eql(u8, attr, "cfg") or std.mem.eql(u8, attr, "macro_use")) break;
            }
        } else return null;
    }
    const toks = try toMTokens(a, src, tokens, .{ .edition = opts.edition, .origins = opts.input_origins });
    var track = Tracker{ .current = opts.edition, .origins = opts.origins };
    // Only splice changed calls on the graph pass. The remaining source
    // already underwent local expansion and must retain its token spacing.
    if (opts.imports.len != 0) {
        var bytes: std.ArrayListUnmanaged(u8) = .empty;
        errdefer bytes.deinit(gpa);
        const starts = tokens.items(.start);
        var cursor: usize = 0;
        var pending: usize = 0;
        var pos: usize = 0;
        while (pos < toks.len) {
            if (toks[pos].tag == .kw_macro_rules and pos + 3 < toks.len and isOpenDelim(toks[pos + 3].tag)) {
                pos = (findMatchingDelim(toks, pos + 3) orelse return error.NoMatchingRule) + 1;
            } else if (qualified(&engine, toks, pos, opts)) |call| {
                const close = findMatchingDelim(toks, call.open) orelse return error.NoMatchingRule;
                if (close <= call.open or toks[close].tag != matchingClose(toks[call.open].tag)) return error.NoMatchingRule;
                const repl = try engine.invoke(.{ .qualified = .{ .def = call.def, .qualifier = call.qualifier } }, toks[call.open + 1 .. close], cfg_env, opts, 0);
                try copyOriginal(gpa, &bytes, &track, src[cursor..starts[pos]], cursor, starts[pending..pos], toks[pending..pos]);
                try @import("token.zig").appendRuns(gpa, &bytes, &.{repl}, &track);
                pending = close + 1;
                cursor = starts[close] + tokens.items(.len)[close];
                pos = close + 1;
            } else pos = try opaqueEnd(toks, pos) orelse pos + 1;
        }
        if (cursor == 0) return null;
        try copyOriginal(gpa, &bytes, &track, src[cursor..], cursor, starts[pending..toks.len], toks[pending..]);
        return try bytes.toOwnedSlice(gpa);
    }
    try engine.defs.ensureTotalCapacityPrecise(a, opts.inherited.len);
    try engine.shadows.ensureTotalCapacityPrecise(a, opts.inherited.len);
    try engine.latest.ensureTotalCapacity(a, @intCast(opts.inherited.len));
    for (opts.inherited) |def| try engine.pushDef(def);
    var lib = MacroEngine.init(gpa);
    defer lib.deinit();
    lib.edition = opts.edition;
    var local = opts;
    var imports: [1]MacroImport = undefined;
    if (try integrationLibrary(&lib, toks, cfg_env, opts)) |imp| {
        imports[0] = imp;
        local.imports = &imports;
    }
    const expanded = try expandItems(&engine, toks, cfg_env, local, 0) orelse return null;
    return try renderRuns(gpa, expanded, &track);
}

fn copyOriginal(gpa: Allocator, bytes: *std.ArrayList(u8), track: *Tracker, src: []const u8, base: usize, starts: []const u32, toks: []const MToken) Allocator.Error!void {
    if (track.origins != null) {
        for (starts, toks) |offset, tok| try track.mark(gpa, bytes.items.len + (offset - base), tok.edition);
    }
    try bytes.appendSlice(gpa, src);
}

pub fn expandItems(engine: *MacroEngine, toks: []const MToken, cfg_env: *const CfgEnv, opts: ExpandOptions, depth: u32) ExpandError!?[]const []const MToken {
    const a = engine.budget.output;
    var out: std.ArrayListUnmanaged([]const MToken) = .empty;
    var scopes: std.ArrayListUnmanaged(struct { mark: usize, module: bool }) = .empty;
    // Borrow runs until rendering. Only include! needs contiguous tokens.
    var pending: usize = 0;

    var i: usize = 0;
    while (i < toks.len) {
        if (toks[i].tag == .l_brace) {
            const export_scope = i >= 6 and toks[i - 2].tag == .kw_mod and
                toks[i - 3].tag == .r_bracket and std.mem.eql(u8, toks[i - 4].text, "macro_use");
            try scopes.append(a, .{
                .mark = if (export_scope) std.math.maxInt(usize) else engine.defs.items.len,
                .module = i >= 2 and toks[i - 2].tag == .kw_mod,
            });
        } else if (toks[i].tag == .r_brace) {
            if (scopes.pop()) |scope| {
                const mark = scope.mark;
                if (mark < engine.defs.items.len) engine.shrinkDefs(mark);
            }
        }
        // Handle `#[cfg(...)]` attributes before `mod`/items/macro invocations.
        if (toks[i].tag == .pound and i + 4 < toks.len and toks[i + 1].tag == .l_bracket and
            std.mem.eql(u8, toks[i + 2].text, "cfg") and toks[i + 3].tag == .l_paren)
        {
            const attr_close = findMatchingDelim(toks, i + 1) orelse return error.NoMatchingRule;
            const pred_close = findMatchingDelim(toks, i + 3) orelse return error.NoMatchingRule;
            const pred = toks[i + 4 .. pred_close];
            const active = evalCfgMTokens(cfg_env, pred);
            const after_attr = attr_close + 1;

            if (!active and after_attr + 2 < toks.len and toks[after_attr].tag == .pound and
                toks[after_attr + 1].tag == .l_bracket and std.mem.eql(u8, toks[after_attr + 2].text, "macro_use"))
            {
                i = skipFollowingItem(toks, after_attr);
                continue;
            }

            // If `#[cfg(test)]` is disabled, copy the entire gated item verbatim so the
            // parser records it in `cfg_test_nodes` without expanding macros inside it.
            if (!active and pred.len == 1 and pred[0].tag == .ident and std.mem.eql(u8, pred[0].text, "test")) {
                const item_end = skipFollowingItem(toks, after_attr);
                i = item_end;
                continue;
            }

            // If a disabled `#[cfg(...)]` gates a user macro invocation or `macro_rules!`,
            // drop both attribute and invocation so disabled branches don't collide.
            if (!active and after_attr + 2 < toks.len and
                ((toks[after_attr].tag == .kw_macro_rules and toks[after_attr + 1].tag == .bang) or
                    (toks[after_attr].tag.isIdentLike() and toks[after_attr + 1].tag == .bang and
                        isOpenDelim(toks[after_attr + 2].tag) and
                        isSourceMacro(engine, toks[after_attr].text))))
            {
                var skip_end = if (toks[after_attr].tag == .kw_macro_rules and after_attr + 3 < toks.len and isOpenDelim(toks[after_attr + 3].tag))
                    (findMatchingDelim(toks, after_attr + 3) orelse return error.NoMatchingRule) + 1
                else
                    (findMatchingDelim(toks, after_attr + 2) orelse return error.NoMatchingRule) + 1;
                if (skip_end < toks.len and toks[skip_end].tag == .semi) skip_end += 1;
                try out.append(a, toks[pending..i]);
                pending = skip_end;
                i = skip_end;
                continue;
            }
            if (!active) {
                i = skipFollowingItem(toks, after_attr);
                continue;
            }
        }

        // Keep the template opaque until invocation.
        if (toks[i].tag == .ident and std.mem.eql(u8, toks[i].text, "macro") and
            i + 2 < toks.len and toks[i + 1].tag.isIdentLike() and isOpenDelim(toks[i + 2].tag))
        {
            const open = i + 2;
            const close = findMatchingDelim(toks, open) orelse return error.NoMatchingRule;
            const shorthand = toks[open].tag == .l_paren;
            const end = if (shorthand) blk: {
                if (close + 1 >= toks.len or toks[close + 1].tag != .l_brace) return error.NoMatchingRule;
                break :blk findMatchingDelim(toks, close + 1) orelse return error.NoMatchingRule;
            } else close;
            if (!builtinDeclaration(toks, i)) {
                const rules = if (shorthand) toks[open .. end + 1] else toks[open + 1 .. end];
                try engine.registerRules(toks[i + 1].text, if (depth == 0) .{ .stable = rules } else .{ .frame = rules }, if (shorthand) .shorthand else .rules);
            }
            i = end + 1;
            continue;
        }

        // Register `macro_rules! name { ... }` and preserve it verbatim (without expanding its body).
        if (toks[i].tag == .kw_macro_rules and i + 3 < toks.len and
            toks[i + 1].tag == .bang and toks[i + 2].tag.isIdentLike() and
            isOpenDelim(toks[i + 3].tag))
        {
            const name = toks[i + 2].text;
            const body_open = i + 3;
            const body_close = findMatchingDelim(toks, body_open) orelse return error.NoMatchingRule;
            if (body_close > body_open) {
                if (!builtinDeclaration(toks, i)) {
                    const rules = toks[body_open + 1 .. body_close];
                    try engine.registerRules(name, if (depth == 0) .{ .stable = rules } else .{ .frame = rules }, .rules);
                }
                i = body_close + 1;
                continue;
            }
        }

        // Register sibling macros in textual order before parsing. A call
        // can itself declare out-of-line modules for the workspace loader.
        if (i + 6 < toks.len and toks[i].tag == .pound and toks[i + 1].tag == .l_bracket and
            std.mem.eql(u8, toks[i + 2].text, "macro_use") and toks[i + 3].tag == .r_bracket and
            toks[i + 4].tag == .kw_mod and toks[i + 5].tag.isIdentLike() and toks[i + 6].tag == .semi)
        {
            for (@import("../../sema/workspace/mod.zig").module_suffixes) |suffix| {
                const path = try std.mem.concat(a, u8, &.{ toks[i + 5].text, suffix });
                const source = for (opts.virtual_files) |vf| {
                    if (std.mem.eql(u8, vf.path, path)) break vf.content;
                } else readIncludedFile(a, opts, path) orelse continue;
                _ = try engine.registerFromSource(source);
                break;
            }
            i += 7;
            continue;
        }

        if (!possibleCall(toks, i)) {
            i += 1;
            continue;
        }
        if (opts.imports.len != 0) if (qualified(engine, toks, i, opts)) |call| {
            const close = findMatchingDelim(toks, call.open) orelse return error.NoMatchingRule;
            if (toks[close].tag != matchingClose(toks[call.open].tag)) return error.NoMatchingRule;
            const repl = try engine.invoke(.{ .qualified = .{ .def = call.def, .qualifier = call.qualifier } }, toks[call.open + 1 .. close], cfg_env, opts, depth);
            try out.append(a, toks[pending..i]);
            try out.append(a, repl);
            i = close + 1;
            pending = i;
            continue;
        };
        if (localCall(toks, i)) |id| {
            const name = toks[id].text;
            if (isExpandable(engine, name)) {
                const open_tag = toks[id + 2].tag;
                const close = findMatchingDelim(toks, id + 2) orelse return error.NoMatchingRule;
                const inner = toks[id + 3 .. close];
                if (engine.invoke(.{ .local = toks[id] }, inner, cfg_env, opts, depth)) |repl| {
                    const filtered = try filterCfgItems(engine, repl, cfg_env);
                    // A call with no surviving items must not leave its
                    // attributes on the next declaration or at EOF.
                    const start = if (filtered.len == 0) beforeOuterAttributes(toks, pending, i) else i;
                    try out.append(a, toks[pending..start]);
                    try out.append(a, filtered);
                    i = close + 1;
                    // Consume trailing `;` after an item-producing macro call `foo!(...);`.
                    const item_scope = if (scopes.getLastOrNull()) |scope| scope.module else depth == 0;
                    if (i < toks.len and toks[i].tag == .semi and open_tag != .l_brace and
                        (filtered.len == 0 or ((item_scope or std.mem.eql(u8, name, "thread_local")) and
                            (filtered[filtered.len - 1].tag == .r_brace or filtered[filtered.len - 1].tag == .semi))))
                    {
                        i += 1;
                    }
                    pending = i;
                    continue;
                } else |err| {
                    if (err == error.CompileError) {
                        if (opts.diagnostic) |sink| try sink.record(name, inner);
                        return err;
                    }
                    if (err == error.ExpansionLimit or err == error.MaxExpansionDepth or err == error.OutOfMemory or (depth != 0 and err != error.UnknownMacro)) return err;
                    if (std.mem.eql(u8, name, "include") and err != error.UnknownMacro) return err;
                    i = close + 1;
                    continue;
                }
            }
        }

        i = try opaqueEnd(toks, i) orelse i + 1;
    }

    if (pending == 0) return null;
    try out.append(a, toks[pending..]);
    return out.items;
}

test "macro_use sibling exposes generated modules before parsing" {
    const gpa = std.testing.allocator;
    const expanded = try MacroEngine.expandSource(gpa, "#[macro_use] mod defs; declare!();", &.{}, .{
        .virtual_files = &.{.{ .path = "defs.rs", .content = "macro_rules! declare { () => { pub mod generated; } }" }},
    }) orelse return error.ExpectedExpansion;
    defer gpa.free(expanded);
    try std.testing.expect(std.mem.indexOf(u8, expanded, "pub mod generated;") != null);
}

fn beforeOuterAttributes(toks: []const MToken, pending: usize, end: usize) usize {
    var start = end;
    while (start > pending) {
        const prev = outerAttributeStart(toks, start);
        if (prev == start or prev < pending) break;
        start = prev;
    }
    return start;
}

fn outerAttributeStart(toks: []const MToken, end: usize) usize {
    if (end == 0 or toks[end - 1].tag != .r_bracket) return end;
    var depth: usize = 1;
    var j = end - 1;
    while (j > 1) {
        j -= 1;
        if (toks[j].tag == .r_bracket) depth += 1;
        if (toks[j].tag == .l_bracket) depth -= 1;
        if (depth == 0) return if (toks[j - 1].tag == .pound) j - 1 else end;
    }
    return end;
}

pub fn builtinDeclaration(toks: []const MToken, kw: usize) bool {
    var end = kw;
    while (true) {
        const start = outerAttributeStart(toks, end);
        if (start == end) return false;
        if (std.mem.eql(u8, toks[start + 2].text, "rustc_builtin_macro")) return true;
        end = start;
    }
}

test "pending include path preserves the invocation and sibling modules" {
    const gpa = std.testing.allocator;
    const expanded = try MacroEngine.expandSource(gpa, "#[macro_use] mod defs; declare!();", &.{}, .{
        .virtual_files = &.{.{ .path = "defs.rs", .content =
        \\macro_rules! declare { () => {
        \\    pub mod generated;
        \\    include!(concat!(env!("OUT_DIR"), "/private.rs"));
        \\} }
        }},
    }) orelse return error.ExpectedExpansion;
    defer gpa.free(expanded);
    try std.testing.expect(std.mem.indexOf(u8, expanded, "pub mod generated;") != null);
    try std.testing.expect(std.mem.indexOf(u8, expanded, "include") != null);
    try std.testing.expect(std.mem.indexOf(u8, expanded, "OUT_DIR") != null);
}

test "source builtins preserve original positions and quote paths" {
    const gpa = std.testing.allocator;
    const src = "core::file!(); std::module_path!();\n/*é*/ column!(); line!();";
    const result = try MacroEngine.expandSource(gpa, src, &.{}, .{
        .file_path = "a\\b.rs",
        .module_path = "a::b",
    }) orelse return error.ExpectedExpansion;
    defer gpa.free(result);
    try std.testing.expectEqualStrings("\"a\\\\b.rs\"; \"a::b\"; 7; 2;", result);
}

test "compile_error is reached only in active expansions" {
    const gpa = std.testing.allocator;
    const src =
        \\macro_rules! cfg_if { ($($t:tt)*) => {}; }
        \\macro_rules! fail { () => { compile_error!("unused") } }
        \\#[cfg(false)] fn f<T: Into<Vec<u8>>>() -> Result<T, ()> where T: A, T: B { fail!(); }
        \\cfg_if! { if #[cfg(any())] { compile_error!("off"); } else { line!() } }
    ;
    const result = try MacroEngine.expandSource(gpa, src, &.{}, .{}) orelse return error.ExpectedExpansion;
    defer gpa.free(result);
    try std.testing.expect(std.mem.endsWith(u8, result, "4"));
    inline for (.{ "compile_error!(\"msg\")", "core::compile_error!(concat!(\"a\", \"b\"))", src ++ "\nfail!();" }) |active|
        try std.testing.expectError(error.CompileError, MacroEngine.expandSource(gpa, active, &.{}, .{}));
}

test "generic item boundaries and missing delimiters" {
    var engine = MacroEngine.init(std.testing.allocator);
    defer engine.deinit();
    inline for (.{
        "struct Foo<A, B> { x: A, y: B }",
        "struct Bar<A, B>(A, B);",
        "impl<A, B> Trait<A> for Foo<A, B> {}",
        "type T<A, B> = Result<Vec<A>, B>;",
        "fn f<T: Into<Vec<u8>>>() -> Result<T, ()> where T: A, T: B {}",
    }) |item| {
        const tokens = try lexToMTokens(engine.alloc(), item ++ " next", .{});
        try std.testing.expectEqual(tokens.len - 1, skipFollowingItem(tokens, 0));
    }
    try std.testing.expect(findMatchingDelim(&.{}, 0) == null);
    try std.testing.expectError(error.NoMatchingRule, MacroEngine.expandSource(std.testing.allocator, "line!(", &.{}, .{}));
}

test "front integration transcribed declarations share block scope" {
    const a = std.testing.allocator;
    const result = try MacroEngine.expandSource(a,
        \\macro_rules! install { () => {
        \\    macro_rules! emit { () => { struct Local; static COUNT: i32 = 42; } }
        \\    emit!();
        \\} }
        \\fn f() { install!(); emit!(); }
        \\fn g() { emit!(); }
    , &.{}, .{}) orelse return error.ExpectedExpansion;
    defer a.free(result);
    try std.testing.expectEqual(4, std.mem.count(u8, result, "COUNT"));
}

test "front integration shorthand macro" {
    const a = std.testing.allocator;
    const result = try MacroEngine.expandSource(a,
        \\macro define($name:ident, $ret:ty $body:block) { fn $name() -> $ret $body }
        \\fn f() { define!(answer, u32 { 42 }); }
    , &.{}, .{}) orelse return error.ExpectedExpansion;
    defer a.free(result);
    try std.testing.expect(std.mem.indexOf(u8, result, "fn answer") != null);
}

test "front integration included macro accepts closure parameter commas" {
    const a = std.testing.allocator;
    const result = try MacroEngine.expandSource(a,
        \\macro_rules! apply { ($op:expr, $x:expr) => { const VALUE: u8 = $x; } }
        \\include!("calls.rs");
    , &.{}, .{ .virtual_files = &.{.{ .path = "calls.rs", .content = "apply!(move |a: u8, b: u8| a | b, 1);" }} }) orelse return error.ExpectedExpansion;
    defer a.free(result);
    try std.testing.expect(std.mem.indexOf(u8, result, "VALUE : u8 = 1;") != null);
}

test "front integration empty nested invocation leaves no attributed semicolon" {
    const a = std.testing.allocator;
    const result = try MacroEngine.expandSource(a,
        \\macro_rules! erase { () => {} }
        \\macro_rules! emit { () => { erase!(); struct Kept; } }
        \\#[cfg(all())] emit!();
    , &.{}, .{}) orelse return error.ExpectedExpansion;
    defer a.free(result);
    var lexed = try lexer.lex(a, result);
    defer lexed.deinit(a);
    var ast = try @import("../parser/mod.zig").parse(a, result, &lexed.tokens);
    defer ast.deinit(a);
    try std.testing.expectEqual(0, ast.summary.error_count);
    try std.testing.expectEqual(3, ast.rootItems().len);
}

test "front integration nested concat consumes grouped expr literals" {
    const a = std.testing.allocator;
    const result = try MacroEngine.expandSource(a,
        \\macro_rules! symbol { ($ty:expr) => { concat!("_RMC0", $ty, "E") } }
        \\symbol!(concat!("TT", "p", "B3_"));
    , &.{}, .{}) orelse return error.ExpectedExpansion;
    defer a.free(result);
    try std.testing.expect(std.mem.endsWith(u8, result, "\"_RMC0TTpB3_E\";"));
}

test "source edition follows template and captured names across graph splices and re-expansion" {
    const a = std.testing.allocator;
    var lib = MacroEngine.init(a);
    defer lib.deinit();
    lib.edition = .blaze;
    _ = try lib.registerFromSource("macro_rules! emit { ($method:ident) => { x.with().$method().via() } }");
    var first: @import("../edition.zig").Origins = .{};
    defer first.deinit(a);
    const expanded = try MacroEngine.expandSource(a, "dep::emit!(using).linear(); line!();", &.{}, .{
        .edition = .rust2018,
        .imports = &.{.{ .alias = "dep", .package_name = "dep", .engine = &lib }},
        .origins = &first,
    }) orelse return error.ExpectedExpansion;
    defer a.free(expanded);
    var second: @import("../edition.zig").Origins = .{};
    defer second.deinit(a);
    const again = try MacroEngine.expandSource(a, expanded, &.{}, .{
        .edition = .rust2018,
        .input_origins = first,
        .origins = &second,
        .inherited = lib.defs.items,
    }) orelse return error.ExpectedExpansion;
    defer a.free(again);
    for ([_][]const u8{ expanded, again }, [_]@import("../edition.zig").Origins{ first, second }) |src, origins| {
        for ([_][]const u8{ "with", "via" }) |name| try std.testing.expectEqual(.blaze, origins.at(std.mem.indexOf(u8, src, name).?, .rust2018));
        for ([_][]const u8{ "using", "linear" }) |name| try std.testing.expectEqual(.rust2018, origins.at(std.mem.indexOf(u8, src, name).?, .rust2018));
    }
}
