//! Match a macOS `sample(1)` or Linux ELF (`perf script`, `perf report`, or raw PC) report to a binary map.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt;
const mem = std.mem;
const math = std.math;
const assert = std.debug.assert;
const heap = std.heap;

const ambiguous_sym = math.maxInt(usize);

pub fn rowsOf(text: S) mem.SplitIterator(u8, .scalar) {
    return mem.splitScalar(u8, mem.trimEnd(u8, text, "\r\n"), '\n');
}

/// What stands between the first `before` and the next `after`.
pub fn between(text: S, before: S, after: S) ?S {
    const from = (mem.find(u8, text, before) orelse return null) + before.len;
    const to = mem.findPos(u8, text, from, after) orelse return null;
    return text[from..to];
}

fn imageBase(images: S, uuid: S) !u64 {
    if (uuid.len != 32) return error.InvalidMap;
    var lines = rowsOf(images);
    while (lines.next()) |line| {
        const id = between(line, "<", ">") orelse continue;
        if (!matchesHexId(id, uuid)) continue;
        var fields = mem.tokenizeAny(u8, line, " \t");
        const start = fields.next() orelse return error.InvalidImage;
        if (!mem.startsWith(u8, start, "0x")) return error.InvalidImage;
        return fmt.parseInt(u64, start[2..], 16);
    }
    return error.ProfileImageMismatch;
}

fn matchesHexId(raw: S, want_lower_32: S) bool {
    assert(want_lower_32.len == 32);
    var at: usize = 0;
    for (raw) |c| {
        if (c == '-' or c == ' ' or c == '\t' or c == '\r') continue;
        if (at == want_lower_32.len or std.ascii.toLower(c) != want_lower_32[at]) return false;
        at += 1;
    }
    return at == want_lower_32.len;
}

fn validHexId(text: S) bool {
    if (text.len != 32) return false;
    for (text) |c| if (!std.ascii.isHex(c)) return false;
    return true;
}

fn compare(pc: u64, start: u64) math.Order {
    return math.order(pc, start);
}

const Span = struct {
    start: u64,
    end: u64,
    index: usize,

    fn lessThan(_: void, a: Span, b: Span) bool {
        if (a.start != b.start) return a.start < b.start;
        return a.index < b.index;
    }

    fn comparePc(pc: u64, span: Span) math.Order {
        return math.order(pc, span.start);
    }
};

const Lookup = union(enum) {
    monotonic: []const u64,
    spans: []const Span,

    fn find(self: Lookup, pc: u64) ?usize {
        return switch (self) {
            .monotonic => |starts| if (starts.len == 0 or pc < starts[0])
                null
            else
                // Only the last function at a shared offset owns instructions.
                std.sort.upperBound(u64, starts, pc, compare) - 1,
            .spans => |spans| blk: {
                if (spans.len == 0 or pc < spans[0].start) break :blk null;
                const slot = std.sort.upperBound(Span, spans, pc, Span.comparePc);
                if (slot == 0) break :blk null;
                const span = spans[slot - 1];
                break :blk if (pc < span.end) span.index else null;
            },
        };
    }
};

fn parseSpans(
    a: A,
    info: *mem.TokenIterator(u8, .scalar),
    n: usize,
    limit: u64,
    has_code: []bool,
    span_lens: ?[]u64,
) ![]const Span {
    assert(has_code.len == n);
    if (span_lens) |lens| assert(lens.len == n);
    const spans = try a.alloc(Span, n);
    var span_count: usize = 0;
    for (0..n) |i| {
        const token = info.next() orelse return error.InvalidMap;
        const colon = mem.findScalar(u8, token, ':') orelse return error.InvalidMap;
        const start = try fmt.parseInt(u64, token[0..colon], 16);
        const len = try fmt.parseInt(u64, token[colon + 1 ..], 16);
        const span_end = math.add(u64, start, len) catch return error.InvalidMap;
        if (span_end > limit) return error.InvalidMap;
        has_code[i] = len != 0;
        if (span_lens) |lens| lens[i] = len;
        if (len != 0) {
            spans[span_count] = .{ .start = start, .end = span_end, .index = i };
            span_count += 1;
        }
    }
    if (span_count == 0 or info.next() != null) return error.InvalidMap;
    mem.sort(Span, spans[0..span_count], {}, Span.lessThan);
    for (1..span_count) |i| {
        if (spans[i].start < spans[i - 1].end) return error.InvalidMap;
    }
    return spans[0..span_count];
}

fn accumulateMachoFrames(graph: S, base: u64, lookup: Lookup, end: u64, counts: []u64) !void {
    var lines = rowsOf(graph);
    var seen = false;
    while (lines.next()) |line| {
        if (mem.startsWith(u8, line, "Total number in stack") or mem.startsWith(u8, line, "Sort by top of stack")) {
            break;
        }
        const marker = mem.findLast(u8, line, "[0x") orelse continue;
        // sample collapses multiple PCs of one frame. The count is for the
        // entire row, including PCs elided with an ellipsis.
        const addresses = line[marker + 3 ..];
        const stop = mem.findAny(u8, addresses, ",]") orelse return error.InvalidFrame;
        const address = try fmt.parseInt(u64, addresses[0..stop], 16);
        if (address < base) continue;
        const pc = address - base;
        if (pc >= end) continue;
        const index = lookup.find(pc) orelse continue;
        const rest = mem.trimStart(u8, line, " \t+!:|");
        const space = mem.findAny(u8, rest, " \t") orelse return error.InvalidFrame;
        const hits = try fmt.parseInt(u64, rest[0..space], 10);
        counts[index] = try math.add(u64, counts[index], hits);
        seen = seen or hits != 0;
    }
    if (!seen) return error.NoProgramSamples;
}

const ElfContext = struct {
    digest: S,
    text_addr: u64,
    text_size: u64,
    lookup: Lookup,
    symbols: std.StringHashMapUnmanaged(usize),
    span_lens: []const u64,
    counts: []u64,
    load_bias: u64 = 0,
    expected_dso: ?S = null,
    seen: bool = false,

    fn creditIndex(self: *ElfContext, idx: usize, hits: u64) !void {
        assert(idx < self.counts.len);
        self.counts[idx] = try math.add(u64, self.counts[idx], hits);
        self.seen = self.seen or hits != 0;
    }

    fn creditPc(self: *ElfContext, addr: u64, hits: u64) !bool {
        if (addr < self.load_bias) return false;
        const vaddr = addr - self.load_bias;
        if (vaddr < self.text_addr) return false;
        const rel = vaddr - self.text_addr;
        if (rel >= self.text_size) return false;
        const idx = self.lookup.find(rel) orelse return false;
        try self.creditIndex(idx, hits);
        return true;
    }

    fn creditSymbol(self: *ElfContext, token: S, hits: u64) !bool {
        var name = token;
        var offset: ?u64 = null;
        if (mem.findScalar(u8, token, '+')) |plus| {
            name = token[0..plus];
            const tail = token[plus + 1 ..];
            offset = parseHexPrefixed(tail) orelse return false;
        }
        name = mem.cutPrefix(u8, name, "\x01") orelse name;
        const idx = self.symbols.get(name) orelse return false;
        if (idx == ambiguous_sym) return false;
        if (offset) |off| if (off >= self.span_lens[idx]) return false;
        try self.creditIndex(idx, hits);
        return true;
    }

    fn acceptsDso(self: *const ElfContext, raw_dso: S) bool {
        const dso = basenameOf(raw_dso);
        if (dso.len == 0 or dso[0] == '[') return false;
        if (mem.endsWith(u8, dso, ".so") or mem.find(u8, dso, ".so.") != null) return false;
        if (self.expected_dso) |want| {
            // Preserve exact path binding when `# dso:` specifies a path (e.g. `/app/bench`);
            // match by basename when `# dso:` is a plain binary name (as in `perf report` Shared Object).
            if (mem.findScalar(u8, want, '/') != null) return mem.eql(u8, raw_dso, want);
            return mem.eql(u8, dso, want);
        }
        return true;
    }
};

fn basenameOf(path: S) S {
    return if (mem.findScalarLast(u8, path, '/')) |slash| path[slash + 1 ..] else path;
}

/// Extract the trailing `(<dso>)` path from a `perf script` sample or stack frame line, if present.
fn perfScriptDso(line: S) ?S {
    if (line.len < 3 or line[line.len - 1] != ')') return null;
    const open = mem.findScalarLast(u8, line, '(') orelse return null;
    return line[open + 1 .. line.len - 1];
}

fn parseHexPrefixed(token: S) ?u64 {
    if (token.len < 3 or token[0] != '0' or (token[1] != 'x' and token[1] != 'X')) return null;
    return fmt.parseInt(u64, token[2..], 16) catch null;
}

fn parseHexAny(token: S) ?u64 {
    const digits = if (token.len >= 2 and token[0] == '0' and (token[1] == 'x' or token[1] == 'X'))
        token[2..]
    else
        token;
    if (digits.len == 0) return null;
    return fmt.parseInt(u64, digits, 16) catch null;
}

fn allDigits(token: S) bool {
    if (token.len == 0) return false;
    for (token) |c| if (!std.ascii.isDigit(c)) return false;
    return true;
}

fn parsePercentHundredths(token: S) ?u64 {
    if (token.len < 2 or token[token.len - 1] != '%') return null;
    const body = token[0 .. token.len - 1];
    if (mem.findScalar(u8, body, '.')) |dot| {
        const whole_s = body[0..dot];
        const frac_s = body[dot + 1 ..];
        if (!allDigits(whole_s) or !allDigits(frac_s) or frac_s.len > 6) return null;
        const whole = fmt.parseInt(u64, whole_s, 10) catch return null;
        var frac: u64 = 0;
        for (0..2) |k| {
            frac = frac * 10 + (if (k < frac_s.len) @as(u64, frac_s[k] - '0') else 0);
        }
        return (math.mul(u64, whole, 100) catch return null) +| frac;
    }
    if (!allDigits(body)) return null;
    const whole = fmt.parseInt(u64, body, 10) catch return null;
    return math.mul(u64, whole, 100) catch return null;
}

fn parseElfComment(trimmed: S, ctx: *ElfContext) !void {
    const body = mem.trimStart(u8, trimmed[1..], " \t");
    if (mem.cutPrefix(u8, body, "elf-digest:") orelse mem.cutPrefix(u8, body, "digest:")) |val| {
        if (!matchesHexId(mem.trim(u8, val, " \t"), ctx.digest)) return error.ProfileImageMismatch;
    } else if (mem.cutPrefix(u8, body, "load-bias:") orelse mem.cutPrefix(u8, body, "base:")) |val| {
        ctx.load_bias = parseHexAny(mem.trim(u8, val, " \t")) orelse return error.InvalidFrame;
    } else if (mem.cutPrefix(u8, body, "dso:") orelse mem.cutPrefix(u8, body, "image:")) |val| {
        const name = mem.trim(u8, val, " \t");
        if (name.len == 0) return error.InvalidFrame;
        ctx.expected_dso = name;
    }
}

/// Parses `perf report --stdio` rows in both single-percentage (`Overhead [Samples]`) and
/// default call-graph two-percentage (`Children Self [Samples]`) layouts, filtering out
/// kernel frames and external shared libraries via the Shared Object column.
/// In `Children Self` layouts, inclusive `Children` hundredths are used rather than self-only
/// `Samples` so hot callers with few self samples are not misclassified as cold.
fn parsePerfReportRow(trimmed: S, ctx: *ElfContext) !bool {
    var tok = mem.tokenizeAny(u8, trimmed, " \t");
    const first = tok.next() orelse return false;
    const primary_pct = parsePercentHundredths(first) orelse return false;
    var hits = primary_pct;
    var next = tok.next() orelse return true;
    const has_children = parsePercentHundredths(next) != null;
    if (has_children) {
        next = tok.next() orelse return true;
    }
    if (allDigits(next)) {
        const count = try fmt.parseInt(u64, next, 10);
        if (!has_children) hits = count;
        next = tok.next() orelse return true;
    }
    var prev_word: S = "";
    var cur: ?S = next;
    while (cur) |word| : (cur = tok.next()) {
        if (mem.eql(u8, word, "[.]") or mem.eql(u8, word, "[u]")) {
            if (!ctx.acceptsDso(prev_word)) return true;
            const sym = tok.next() orelse return true;
            _ = try ctx.creditSymbol(sym, hits);
            return true;
        }
        if (mem.eql(u8, word, "[k]") or mem.eql(u8, word, "[g]") or mem.eql(u8, word, "[H]")) return true;
        prev_word = word;
    }
    return true;
}

fn isTimestampToken(token: S) bool {
    if (token.len < 4 or token[token.len - 1] != ':') return false;
    const body = token[0 .. token.len - 1];
    const dot = mem.findScalar(u8, body, '.') orelse return false;
    return allDigits(body[0..dot]) and allDigits(body[dot + 1 ..]);
}

const PerfScriptHeader = struct {
    weight: u64,
    inline_pc: ?S,
};

fn parsePerfScriptHeader(trimmed: S) !?PerfScriptHeader {
    assert(trimmed.len != 0);
    var tok = mem.tokenizeAny(u8, trimmed, " \t");
    var saw_ts = false;
    while (tok.next()) |word| {
        if (isTimestampToken(word)) {
            saw_ts = true;
            break;
        }
    }
    if (!saw_ts) return null;
    var weight: u64 = 1;
    var prev_digits: ?S = null;
    while (tok.next()) |word| {
        if (word.len > 1 and word[word.len - 1] == ':') {
            if (prev_digits) |d| weight = try fmt.parseInt(u64, d, 10);
            return .{ .weight = weight, .inline_pc = tok.next() };
        }
        prev_digits = if (allDigits(word)) word else null;
    }
    return null;
}

fn accumulateElfReport(report: S, ctx: *ElfContext) !void {
    var lines = rowsOf(report);
    var block_weight: u64 = 1;
    while (lines.next()) |raw| {
        const line = mem.trimEnd(u8, raw, "\r");
        const trimmed = mem.trim(u8, line, " \t");
        if (trimmed.len == 0) {
            block_weight = 1;
            continue;
        }
        if (trimmed[0] == '#') {
            try parseElfComment(trimmed, ctx);
            continue;
        }
        if (try parsePerfReportRow(trimmed, ctx)) {
            block_weight = 1;
            continue;
        }
        if (try parsePerfScriptHeader(trimmed)) |hdr| {
            if (hdr.inline_pc) |pc_tok| {
                const addr = parseHexAny(pc_tok) orelse return error.InvalidFrame;
                if (perfScriptDso(trimmed)) |dso| {
                    if (!ctx.acceptsDso(dso)) {
                        block_weight = 1;
                        continue;
                    }
                }
                _ = try ctx.creditPc(addr, hdr.weight);
                block_weight = 1;
            } else {
                block_weight = hdr.weight;
            }
            continue;
        }
        try parseElfSampleLine(trimmed, block_weight, ctx);
    }
    if (!ctx.seen) return error.NoProgramSamples;
}

fn parseElfSampleLine(trimmed: S, block_weight: u64, ctx: *ElfContext) !void {
    if (perfScriptDso(trimmed)) |dso| {
        if (!ctx.acceptsDso(dso)) return;
    }
    var tok = mem.tokenizeAny(u8, trimmed, " \t");
    const first = tok.next() orelse return;
    const second = tok.next();
    const third = tok.next();
    // Exact two-column `<decimal_count> 0x<hex_pc>` syntax (e.g. `uniq -c` over addresses).
    // Stack frames carry a trailing `(<dso>)` token (`third != null`) and never enter this path.
    if (second != null and third == null) {
        if (parseHexPrefixed(second.?)) |addr| {
            if (allDigits(first)) {
                const hits = try fmt.parseInt(u64, first, 10);
                _ = try ctx.creditPc(addr, hits);
                return;
            }
        }
    }
    if (parseHexPrefixed(first)) |addr| {
        _ = try ctx.creditPc(addr, block_weight);
        return;
    }
    if (parseHexAny(first)) |addr| {
        if (try ctx.creditPc(addr, block_weight) or third != null) return;
    }
    if (second != null and third == null and allDigits(first)) {
        _ = try ctx.creditSymbol(second.?, try fmt.parseInt(u64, first, 10));
        return;
    }
    if (second == null) _ = try ctx.creditSymbol(first, 1);
}

fn indexElfSymbols(
    a: A,
    rows: mem.SplitIterator(u8, .scalar),
    has_code: []const bool,
) !std.StringHashMapUnmanaged(usize) {
    var symbols: std.StringHashMapUnmanaged(usize) = .empty;
    var scan = rows;
    for (has_code, 0..) |present, i| {
        const row = scan.next() orelse return error.InvalidMap;
        if (!mem.startsWith(u8, row, "-\t")) return error.InvalidMap;
        if (!present) continue;
        const rest = row[2..];
        const raw_name = if (mem.findScalar(u8, rest, '\t')) |tab| rest[tab + 1 ..] else rest;
        const name = mem.cutPrefix(u8, raw_name, "\x01") orelse raw_name;
        if (name.len == 0) continue;
        const entry = try symbols.getOrPut(a, name);
        entry.value_ptr.* = if (entry.found_existing) ambiguous_sym else i;
    }
    return symbols;
}

fn formatCounts(
    a: A,
    header: S,
    rows: *mem.SplitIterator(u8, .scalar),
    counts: []const u64,
    has_code: []const bool,
) !S {
    assert(counts.len == has_code.len);
    var out: std.Io.Writer.Allocating = .init(a);
    try out.writer.print("{s}\n", .{header});
    for (counts, has_code) |count, present| {
        const row = rows.next() orelse return error.InvalidMap;
        if (!mem.startsWith(u8, row, "-\t")) return error.InvalidMap;
        // A body with no instructions cannot be sampled. Leave its count
        // unknown so applying the profile does not mark it cold.
        if (!present) {
            assert(count == 0);
            try out.writer.print("{s}\n", .{row});
        } else {
            try out.writer.print("{d}{s}\n", .{ count, row[1..] });
        }
        if (out.written().len > 64 << 20) return error.ProfileTooLarge;
    }
    return out.written();
}

fn convertElf(
    a: A,
    info: *mem.TokenIterator(u8, .scalar),
    rows: *mem.SplitIterator(u8, .scalar),
    map_len: usize,
    report: S,
) !S {
    const digest = info.next() orelse return error.InvalidMap;
    if (!validHexId(digest)) return error.InvalidMap;
    const text_addr = try fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
    const text_offset = try fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
    const text_size = try fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
    if (text_size == 0) return error.InvalidMap;
    _ = math.add(u64, text_addr, text_size) catch return error.InvalidMap;
    _ = math.add(u64, text_offset, text_size) catch return error.InvalidMap;

    const header = rows.next() orelse return error.InvalidMap;
    if (!mem.startsWith(u8, header, "blaze-samples-v1 ")) return error.InvalidMap;
    const n = mem.countScalar(u8, rows.rest(), '\n') + 1;
    if (n > map_len / 4) return error.InvalidMap;

    const counts = try a.alloc(u64, n);
    @memset(counts, 0);
    const has_code = try a.alloc(bool, n);
    const span_lens = try a.alloc(u64, n);
    const spans = try parseSpans(a, info, n, text_size, has_code, span_lens);
    const symbols = try indexElfSymbols(a, rows.*, has_code);
    var ctx: ElfContext = .{
        .digest = digest,
        .text_addr = text_addr,
        .text_size = text_size,
        .lookup = .{ .spans = spans },
        .symbols = symbols,
        .span_lens = span_lens,
        .counts = counts,
    };
    try accumulateElfReport(report, &ctx);
    return formatCounts(a, header, rows, counts, has_code);
}

fn convertMacho(
    a: A,
    is_v2: bool,
    info: *mem.TokenIterator(u8, .scalar),
    rows: *mem.SplitIterator(u8, .scalar),
    map_len: usize,
    report: S,
) !S {
    const uuid = info.next() orelse return error.InvalidMap;
    const end = try fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
    const header = rows.next() orelse return error.InvalidMap;
    if (!mem.startsWith(u8, header, "blaze-samples-v1 ")) return error.InvalidMap;
    const n = mem.countScalar(u8, rows.rest(), '\n') + 1;
    if (n > map_len / 4) return error.InvalidMap;

    const images = mem.find(u8, report, "\nBinary Images:") orelse return error.MissingBinaryImages;
    const base = try imageBase(report[images..], uuid);
    const graph = between(report, "Call graph:\n", "\nBinary Images:") orelse return error.MissingCallGraph;
    const counts = try a.alloc(u64, n);
    @memset(counts, 0);
    const has_code = try a.alloc(bool, n);

    if (is_v2) {
        const spans = try parseSpans(a, info, n, end, has_code, null);
        try accumulateMachoFrames(graph, base, .{ .spans = spans }, end, counts);
    } else {
        const starts = try a.alloc(u64, n);
        for (starts, 0..) |*start, i| {
            start.* = try fmt.parseInt(u64, info.next() orelse return error.InvalidMap, 16);
            // The linker retains a slot for every function. Empty bodies share
            // the next start, or the exclusive end when they come last.
            if (start.* > end or (i != 0 and start.* < starts[i - 1])) return error.InvalidMap;
        }
        if (starts[0] == end or info.next() != null) return error.InvalidMap;
        for (0..n) |i| {
            const limit = if (i + 1 < n) starts[i + 1] else end;
            has_code[i] = starts[i] != limit;
        }
        try accumulateMachoFrames(graph, base, .{ .monotonic = starts }, end, counts);
    }
    return formatCounts(a, header, rows, counts, has_code);
}

pub fn convert(a: A, map: S, report: S) !S {
    var rows = rowsOf(map);
    var info = mem.tokenizeScalar(u8, rows.first(), ' ');
    const tag = info.next() orelse "";
    if (mem.eql(u8, tag, "blaze-elf-v1")) {
        return convertElf(a, &info, &rows, map.len, report);
    }
    const is_v2 = mem.eql(u8, tag, "blaze-macho-v2");
    if (!is_v2 and !mem.eql(u8, tag, "blaze-macho-v1")) return error.ExpectedProfileMap;
    return convertMacho(a, is_v2, &info, &rows, map.len, report);
}

const test_elf_map =
    "blaze-elf-v1 0123456789abcdef0123456789abcdef 401000 1000 60 40:20 0:20 20:0 20:20\n" ++
    "blaze-samples-v1 x86_64-unknown-linux-gnu 1\n" ++
    "-\t1111111111111111\tcold_fn\n" ++
    "-\t2222222222222222\thot_a\n" ++
    "-\t3333333333333333\tabsent_fn\n" ++
    "-\t4444444444444444\thot_b\n";

test "sample_report v2 maps reordered function spans and skips empty functions" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const map =
        "blaze-macho-v2 abababababababababababababababab 4050 4030:10 4000:20 4020:0 4020:10\n" ++
        "blaze-samples-v1 arm 1\n-\tcold\n-\thot_a\n-\tabsent\n-\thot_b\n";
    const report =
        \\Call graph:
        \\  6 hot_a [0x104004]
        \\  4 hot_b [0x104024]
        \\  1 cold [0x104038]
        \\Binary Images:
        \\  0x100000 - 0x110000 +app (0) <ABABABAB-ABAB-ABAB-ABAB-ABABABABABAB> /app
    ;
    try t.expectEqualStrings(
        "blaze-samples-v1 arm 1\n1\tcold\n6\thot_a\n-\tabsent\n4\thot_b\n",
        try convert(a, map, report),
    );
}

test "sample_report elf v1 parses padded perf script headers, callgraphs, and unresolved frames" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Covers right-aligned command headers, unresolved `401004 0x401004 (/app/bench)` frames,
    // shared-library DSO filtering, and digest verification.
    const report =
        \\# elf-digest: 01234567-89ab-cdef-0123-456789abcdef
        \\# dso: /app/bench
        \\          bench 1234 100.123456:   250 cycles:u:  401008 hot_a+0x8 (/app/bench)
        \\          bench 1234 100.223456:   100 cycles:u:
        \\        401024 hot_b+0x4 (/app/bench)
        \\        401004 0x401004 (/app/bench)
        \\        401008 hot_a+0x8 (/other/bench)
        \\        401008 hot_a+0x8 (/usr/lib/libother.so)
        \\        7f1234567890 malloc+0x10 (/usr/lib/libc.so.6)
        \\
        \\bench 1234 100.323456:    10 cycles:u:  401048 cold_fn+0x8 (/app/bench)
    ;
    try t.expectEqualStrings(
        "blaze-samples-v1 x86_64-unknown-linux-gnu 1\n" ++
            "10\t1111111111111111\tcold_fn\n" ++
            "350\t2222222222222222\thot_a\n" ++
            "-\t3333333333333333\tabsent_fn\n" ++
            "100\t4444444444444444\thot_b\n",
        try convert(a, test_elf_map, report),
    );
}

test "sample_report elf v1 parses perf report single and children+self layouts and filters DSOs" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const children_report =
        \\# dso: bench
        \\# Children      Self       Samples  Command  Shared Object  Symbol
        \\    60.00%     0.00%             0  bench    bench          [.] hot_a
        \\    30.00%    30.00%           300  bench    bench          [.] hot_b+0x4
        \\    20.00%    20.00%           999  bench    libother.so    [.] hot_a
        \\    10.00%    10.00%           888  bench    other_bin      [.] cold_fn
        \\     5.00%     5.00%           100  bench    [kernel]       [k] native_irq
    ;
    try t.expectEqualStrings(
        "blaze-samples-v1 x86_64-unknown-linux-gnu 1\n" ++
            "0\t1111111111111111\tcold_fn\n" ++
            "6000\t2222222222222222\thot_a\n" ++
            "-\t3333333333333333\tabsent_fn\n" ++
            "3000\t4444444444444444\thot_b\n",
        try convert(a, test_elf_map, children_report),
    );
    const single_col =
        \\# Overhead       Samples  Command  Shared Object  Symbol
        \\    75.00%           750  bench    bench          [.] hot_a
        \\    25.00%           250  bench    libother.so    [.] cold_fn
    ;
    try t.expectEqualStrings(
        "blaze-samples-v1 x86_64-unknown-linux-gnu 1\n" ++
            "0\t1111111111111111\tcold_fn\n" ++
            "750\t2222222222222222\thot_a\n" ++
            "-\t3333333333333333\tabsent_fn\n" ++
            "0\t4444444444444444\thot_b\n",
        try convert(a, test_elf_map, single_col),
    );
}

test "sample_report elf v1 parses raw PCs with load-bias and rejects bad digests or overflows" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const raw_pcs =
        \\# load-bias: 0x100000
        \\  7 0x501004
        \\0x501028
        \\50102c
    ;
    try t.expectEqualStrings(
        "blaze-samples-v1 x86_64-unknown-linux-gnu 1\n" ++
            "0\t1111111111111111\tcold_fn\n" ++
            "7\t2222222222222222\thot_a\n" ++
            "-\t3333333333333333\tabsent_fn\n" ++
            "2\t4444444444444444\thot_b\n",
        try convert(a, test_elf_map, raw_pcs),
    );
    try t.expectError(
        error.ProfileImageMismatch,
        convert(a, test_elf_map, "# elf-digest: ffffffffffffffffffffffffffffffff\n0x401004\n"),
    );
    try t.expectError(error.NoProgramSamples, convert(a, test_elf_map, "0x401060\n0x7fff0000\n"));
    try t.expectError(
        error.Overflow,
        convert(a, test_elf_map, "18446744073709551615 0x401004\n1 0x401004\n"),
    );
}

test "sample_report emits unknown dash for zero-length spans at all boundaries in elf-v1 and macho-v2" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Zero-length spans at start (0:0), middle sharing a live boundary (20:0), and end (40:0),
    // alongside a sampled hot function (0:20) and an unsampled cold function with code (20:20).
    const elf_map =
        "blaze-elf-v1 0123456789abcdef0123456789abcdef 401000 1000 40 0:0 0:20 20:0 20:20 40:0\n" ++
        "blaze-samples-v1 x86_64-unknown-linux-gnu 1\n" ++
        "-\t1111111111111111\tinlined_start\n" ++
        "-\t2222222222222222\thot_fn\n" ++
        "-\t3333333333333333\tinlined_mid\n" ++
        "-\t4444444444444444\tcold_fn\n" ++
        "-\t5555555555555555\tinlined_end\n";
    // Even if perf report mentions a zero-length symbol name, it cannot be credited and stays `-`.
    const perf_report =
        \\# Overhead       Samples  Command  Shared Object  Symbol
        \\    80.00%           800  bench    bench          [.] hot_fn
        \\    20.00%           200  bench    bench          [.] inlined_mid
    ;
    try t.expectEqualStrings(
        "blaze-samples-v1 x86_64-unknown-linux-gnu 1\n" ++
            "-\t1111111111111111\tinlined_start\n" ++
            "800\t2222222222222222\thot_fn\n" ++
            "-\t3333333333333333\tinlined_mid\n" ++
            "0\t4444444444444444\tcold_fn\n" ++
            "-\t5555555555555555\tinlined_end\n",
        try convert(a, elf_map, perf_report),
    );
    const macho_map =
        "blaze-macho-v2 abababababababababababababababab 4040 4000:0 4000:20 4020:0 4020:20 4040:0\n" ++
        "blaze-samples-v1 arm 1\n" ++
        "-\tinlined_start\n" ++
        "-\thot_fn\n" ++
        "-\tinlined_mid\n" ++
        "-\tcold_fn\n" ++
        "-\tinlined_end\n";
    const macho_report =
        \\Call graph:
        \\  9 hot_fn [0x104000]
        \\Binary Images:
        \\  0x100000 - 0x110000 +app (0) <ABABABAB-ABAB-ABAB-ABAB-ABABABABABAB> /app
    ;
    try t.expectEqualStrings(
        "blaze-samples-v1 arm 1\n-\tinlined_start\n9\thot_fn\n-\tinlined_mid\n0\tcold_fn\n-\tinlined_end\n",
        try convert(a, macho_map, macho_report),
    );
}
