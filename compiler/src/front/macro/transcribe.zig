//! Macro transcription. Charge output before reserving space, including fast paths.
const std = @import("std");
const Allocator = std.mem.Allocator;
const token = @import("token.zig");
const MToken = token.MToken;
const HygieneId = token.HygieneId;
const findMatchingDelim = token.findMatchingDelim;
const decodeStringToken = token.decodeStringToken;
const lexToMTokens = token.lexToMTokens;
const matching = @import("match.zig");
const BindingValue = matching.BindingValue;
const Bindings = matching.Bindings;
const Budget = @import("budget.zig").Budget;
const ExpandError = @import("mod.zig").ExpandError;

fn resolveBinding(a: Allocator, val: *BindingValue, indices: []const usize) Allocator.Error!?*BindingValue {
    var cur = val;
    for (indices) |idx| {
        try cur.materialize(a);
        switch (cur.*) {
            .raw_tt_slice => unreachable,
            .tokens => return cur, // outer non-repeated capture remains accessible inside repetition
            .list => |*lst| {
                if (idx >= lst.items.len) return null;
                cur = &lst.items[idx];
            },
        }
    }
    return cur;
}

const Output = struct {
    budget: *Budget,
    tokens: *std.ArrayListUnmanaged(MToken),

    fn reserve(self: Output, count: usize) ExpandError!void {
        try self.budget.produce(count);
        try self.tokens.ensureUnusedCapacity(self.budget.output, count);
    }

    fn append(self: Output, value: MToken) ExpandError!void {
        try self.reserve(1);
        self.tokens.appendAssumeCapacity(value);
    }

    fn appendNumber(self: Output, value: usize, hygiene: HygieneId, edition: @import("../edition.zig").Edition) ExpandError!void {
        try self.reserve(1);
        const text = try std.fmt.allocPrint(self.budget.text, "{d}", .{value});
        self.tokens.appendAssumeCapacity(.{ .tag = .int_lit, .text = text, .edition = edition, .hygiene = hygiene });
    }

    fn appendSlice(self: Output, values: []const MToken) ExpandError!void {
        try self.reserve(values.len);
        self.tokens.appendSliceAssumeCapacity(values);
    }
};

pub fn substInto(
    budget: *Budget,
    a: Allocator,
    tmpl: []const MToken,
    bindings: *Bindings,
    indices: []const usize,
    rep_stack: *[16]usize,
    hygiene: HygieneId,
    tokens: *std.ArrayListUnmanaged(MToken),
) ExpandError!void {
    const out = Output{ .budget = budget, .tokens = tokens };
    var i: usize = 0;
    while (i < tmpl.len) {
        // Stamp literal runs together, reserving once per run.
        if (tmpl[i].tag != .dollar) {
            const start = i;
            while (i < tmpl.len and tmpl[i].tag != .dollar) i += 1;
            try out.reserve(i - start);
            for (tmpl[start..i]) |literal| {
                var tok = literal;
                if (tok.hygiene == 0) tok.hygiene = hygiene;
                tokens.appendAssumeCapacity(tok);
            }
            continue;
        }
        // ignore still drives findRepCount through its nested capture.
        if (i + 5 < tmpl.len and tmpl[i + 1].tag == .l_brace and tmpl[i + 3].tag == .l_paren) {
            const op = tmpl[i + 2].text;
            if (std.mem.eql(u8, op, "count") and i + 7 < tmpl.len and tmpl[i + 4].tag == .dollar and tmpl[i + 6].tag == .r_paren and tmpl[i + 7].tag == .r_brace) {
                const binding = bindings.get(tmpl[i + 5].text) orelse return error.NoMatchingRule;
                const value = try resolveBinding(a, binding, indices) orelse return error.NoMatchingRule;
                try value.materialize(a);
                if (value.* != .list) return error.NoMatchingRule;
                try out.appendNumber(value.list.items.len, hygiene, tmpl[i].edition);
                i += 8;
                continue;
            }
            if (std.mem.eql(u8, op, "index") and tmpl[i + 4].tag == .r_paren and tmpl[i + 5].tag == .r_brace) {
                if (indices.len == 0) return error.NoMatchingRule;
                try out.appendNumber(indices[indices.len - 1], hygiene, tmpl[i].edition);
                i += 6;
                continue;
            }
            if (std.mem.eql(u8, op, "ignore") and i + 7 < tmpl.len and tmpl[i + 4].tag == .dollar and tmpl[i + 6].tag == .r_paren and tmpl[i + 7].tag == .r_brace) {
                if (bindings.get(tmpl[i + 5].text) == null) return error.NoMatchingRule;
                i += 8;
                continue;
            }
        }
        // Repetition `$( ... ) sep? (* | + | ?)`
        if (i + 1 < tmpl.len and tmpl[i + 1].tag == .l_paren) {
            if (indices.len >= rep_stack.len) return budget.fail(.depth);
            const rep = matching.Repetition.parse(tmpl, i) orelse return error.NoMatchingRule;
            const sub = rep.body;
            const sep = rep.separator;
            const next_i = rep.end;

            if (sep == null and sub.len == 2 and
                sub[0].tag == .dollar and sub[1].tag.isAnyKeywordOrIdent())
            {
                if (bindings.get(sub[1].text)) |root| {
                    if (try resolveBinding(a, root, indices)) |value| {
                        if (value.* == .raw_tt_slice) {
                            try out.appendSlice(value.raw_tt_slice);
                            i = next_i;
                            continue;
                        }
                    }
                }
            }
            const rep_count = try findRepCount(a, sub, bindings, indices);
            const depth = indices.len;
            for (0..rep_count) |idx| {
                if (idx > 0) {
                    if (sep) |s| try out.append(s);
                }
                rep_stack[depth] = idx;
                try substInto(budget, a, sub, bindings, rep_stack[0 .. depth + 1], rep_stack, hygiene, tokens);
            }
            i = next_i;
            continue;
        }

        // ${concat(...)} creates one identifier in the expansion's hygiene.
        if (i + 3 < tmpl.len and tmpl[i + 1].tag == .l_brace and
            std.mem.eql(u8, tmpl[i + 2].text, "concat") and tmpl[i + 3].tag == .l_paren)
        {
            const close = findMatchingDelim(tmpl, i + 3) orelse return error.NoMatchingRule;
            if (close + 1 >= tmpl.len or tmpl[close + 1].tag != .r_brace) return error.NoMatchingRule;
            try out.reserve(1);
            var name: std.ArrayListUnmanaged(u8) = .empty;
            var j = i + 4;
            while (j < close) {
                var part = tmpl[j];
                if (part.tag == .dollar) {
                    j += 1;
                    if (j == close) return error.NoMatchingRule;
                    const binding = bindings.get(tmpl[j].text) orelse return error.NoMatchingRule;
                    const value = try resolveBinding(a, binding, indices) orelse return error.NoMatchingRule;
                    if (value.* != .tokens or value.tokens.slice.len != 1) return error.NoMatchingRule;
                    part = value.tokens.slice[0];
                }
                if (part.tag == .str_lit or part.tag == .raw_str_lit) {
                    try name.appendSlice(a, try decodeStringToken(a, part));
                } else if (part.tag.isAnyKeywordOrIdent() or part.tag == .int_lit) {
                    try name.appendSlice(a, if (part.tag == .raw_ident) part.text[2..] else part.text);
                } else return error.InvalidLiteral;
                j += 1;
                if (j == close) break;
                if (tmpl[j].tag != .comma) return error.NoMatchingRule;
                j += 1;
            }
            const joined = try lexToMTokens(a, name.items, .{ .hygiene = hygiene, .edition = tmpl[i].edition });
            if (joined.len != 1 or !joined[0].tag.isAnyKeywordOrIdent() or joined[0].text.len != name.items.len) return error.InvalidLiteral;
            var ident = joined[0];
            ident.text = try budget.text.dupe(u8, ident.text);
            tokens.appendAssumeCapacity(ident);

            i = close + 2;
            continue;
        }

        // Variable substitution `$name`.
        if (i + 1 < tmpl.len and tmpl[i + 1].tag.isAnyKeywordOrIdent()) {
            const var_name = tmpl[i + 1].text;
            if (bindings.get(var_name)) |root_val| {
                if (try resolveBinding(a, root_val, indices)) |resolved| {
                    switch (resolved.*) {
                        .tokens => |t| {
                            const wrap = t.group_expr and t.slice.len > 1 and
                                !(t.slice[0].tag == .l_paren and findMatchingDelim(t.slice, 0) == t.slice.len - 1);
                            if (wrap) try out.append(.{ .tag = .l_paren, .text = "(", .edition = tmpl[i].edition, .hygiene = hygiene });
                            try out.appendSlice(t.slice);
                            if (wrap) try out.append(.{ .tag = .r_paren, .text = ")", .edition = tmpl[i].edition, .hygiene = hygiene });
                        },
                        .list, .raw_tt_slice => {},
                    }
                }
                i += 2;
                continue;
            }
        }

        var tok = tmpl[i];
        // Stamp newly introduced template tokens with the expansion site's hygiene ID.
        if (tok.hygiene == 0) tok.hygiene = hygiene;
        try out.append(tok);
        i += 1;
    }
}

fn findRepCount(a: Allocator, sub: []const MToken, bindings: *Bindings, indices: []const usize) Allocator.Error!usize {
    var i: usize = 0;
    while (i < sub.len) : (i += 1) {
        if (sub[i].tag == .dollar and i + 1 < sub.len and sub[i + 1].tag.isAnyKeywordOrIdent()) {
            if (bindings.get(sub[i + 1].text)) |root_val| {
                if (try resolveBinding(a, root_val, indices)) |resolved| {
                    try resolved.materialize(a);
                    if (resolved.* == .list) return resolved.list.items.len;
                }
            }
        }
    }
    return 0;
}
