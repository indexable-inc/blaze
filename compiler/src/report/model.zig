//! Immutable report data. All slices borrow from the producer until rendering ends.
//! Coordinates are one-based. Timings are milliseconds throughout the model.
const std = @import("std");

pub const Format = enum {
    tty,
    plain,
    json,
    agent,
    html,
};

pub const Severity = enum {
    ok,
    info,
    hint,
    warn,
    err,
};

pub const PhaseKind = enum {
    lex,
    parse,
    sema,
    lower,
    opt,
    codegen,
    jit,
    link,
    exec,
    cache,
    io,
    other,
};

pub const TestStatus = enum {
    pass,
    fail,
    ignored,
    timeout,
};

pub const ClimbStatus = enum {
    pass,
    lex,
    parse,
    sema,
    lower,
    opt,
    codegen,
    exec,
    fail,
    timeout,
    skipped,
};

pub const Header = struct {
    command: []const u8,
    subject: []const u8,
    status: Severity,
    summary: []const u8,
    total_ms: ?f64 = null,
    version_tag: ?[]const u8 = null,
    target_triple: ?[]const u8 = null,
};

pub const PhaseBar = struct {
    name: []const u8,
    kind: PhaseKind = .other,
    duration_ms: f64,
    items: ?u64 = null,
    cached: bool = false,
};

pub const MetricChip = struct {
    label: []const u8,
    value: []const u8,
    unit: ?[]const u8 = null,
    tone: Severity = .info,
    detail: ?[]const u8 = null,
};

pub const Snippet = struct {
    file: []const u8,
    line: u32,
    col: u32,
    span_len: u32 = 1,
    source_line: []const u8,
    context_before: ?[]const u8 = null,
    context_after: ?[]const u8 = null,
    label: ?[]const u8 = null,
    is_primary: bool = true,
};

pub const FixOption = struct {
    title: []const u8,
    command: []const u8,
    explanation: ?[]const u8 = null,
    is_primary: bool = true,
};

pub const FixBox = struct {
    title: []const u8,
    summary: ?[]const u8 = null,
    options: []const FixOption,
    tone: Severity = .ok,
};

pub const Diagnostic = struct {
    severity: Severity,
    code: ?[]const u8 = null,
    title: []const u8,
    subject: ?[]const u8 = null,
    detail: ?[]const u8 = null,
    risk_badge: ?[]const u8 = null,
    risk_high: bool = false,
    snippets: []const Snippet = &.{},
    fix: ?FixBox = null,
    folded_count: u32 = 0,
    folded_summary: ?[]const u8 = null,
};

pub const Hint = struct {
    label: []const u8 = "hint",
    text: []const u8,
    command: ?[]const u8 = null,
    metric: ?[]const u8 = null,
};

pub const TestCase = struct {
    name: []const u8,
    status: TestStatus,
    duration_ms: f64,
    detail: ?[]const u8 = null,
};

pub const TestSummary = struct {
    passed: u32,
    failed: u32,
    ignored: u32 = 0,
    timed_out: u32 = 0,
    total_ms: f64,
    cases: []const TestCase = &.{},
    show_passing: bool = false,
};

pub const ClimbRow = struct {
    depth: u32,
    name: []const u8,
    version: []const u8,
    status: ClimbStatus,
    elapsed_ms: f64,
    passed_tests: u32 = 0,
    failed_tests: u32 = 0,
    diff_status: []const u8 = "n/a",
};

pub const BlockerRow = struct {
    bellman_ev: u64,
    hits: u32,
    exclusive_crates: u32,
    affected_crates: u32,
    module_path: []const u8,
    error_class: []const u8,
    symbol: []const u8,
};

pub const RenderOptions = struct {
    width: u16 = 88,
    unicode: bool = true,
    truecolor: bool = true,
    color: bool = true,
    show_phases: bool = true,
    title_override: ?[]const u8 = null,
};

pub const BodySummary = struct {
    pub const Reason = struct {
        name: []const u8,
        count: u32,
        pub fn before(_: void, l: Reason, r: Reason) bool {
            if (l.count != r.count) return l.count > r.count;
            return std.mem.lessThan(u8, l.name, r.name);
        }
    };

    status: []const u8,
    checked: u32,
    total: u32,
    errors: u32,
    reasons: []const Reason,

    pub fn describe(self: BodySummary, a: std.mem.Allocator) ![]const u8 {
        var out = std.Io.Writer.Allocating.init(a);
        try out.writer.print("{s}, {d}/{d} bodies checked", .{ self.status, self.checked, self.total });
        for (self.reasons[0..@min(5, self.reasons.len)]) |r| {
            try out.writer.print(", {s} ({d})", .{ r.name, r.count });
        }
        return out.written();
    }
};

pub const Report = struct {
    bodies: ?BodySummary = null,
    header: Header,
    metrics: []const MetricChip = &.{},
    phases: []const PhaseBar = &.{},
    diagnostics: []const Diagnostic = &.{},
    fixes: []const FixBox = &.{},
    hints: []const Hint = &.{},
    tests: ?TestSummary = null,
    climb_rows: []const ClimbRow = &.{},
    blockers: []const BlockerRow = &.{},
    footer: ?[]const u8 = null,
};

/// Returns a view into buf or a static marker for unavailable measurements.
pub fn formatDuration(ms: f64, buf: []u8) []const u8 {
    if (!std.math.isFinite(ms) or ms < 0) return "n/a";
    if (ms < 1) return std.fmt.bufPrint(buf, "{d:.0}us", .{ms * 1000}) catch "n/a";
    if (ms < 1000) return std.fmt.bufPrint(buf, "{d:.1}ms", .{ms}) catch "n/a";
    return std.fmt.bufPrint(buf, "{d:.2}s", .{ms / 1000}) catch "n/a";
}

pub fn digitCount(n: u32) usize {
    var digits: usize = 1;
    var rest = n;
    while (rest >= 10) : (rest /= 10) digits += 1;
    return digits;
}

/// Only positive finite observations contribute to the timeline.
pub fn totalPhaseMs(phases: []const PhaseBar) f64 {
    var sum: f64 = 0;
    for (phases) |phase| {
        const ms = phase.duration_ms;
        if (ms > 0 and std.math.isFinite(ms)) sum += ms;
    }
    return sum;
}

/// Reserve the next line number too when trailing context crosses a power of ten.
pub fn sharedMinGutter(snippets: []const Snippet) usize {
    var last: u32 = 0;
    for (snippets) |s| {
        last = @max(last, s.line +| @as(u32, @intFromBool(s.context_after != null)));
    }
    return digitCount(last);
}

pub fn severityLabel(s: Severity) []const u8 {
    return switch (s) {
        .ok => "ok",
        .info => "info",
        .hint => "hint",
        .warn => "warning",
        .err => "error",
    };
}

pub fn climbStatusLabel(s: ClimbStatus) []const u8 {
    return switch (s) {
        .pass => "PASS",
        .lex => "LEX",
        .parse => "PARSE",
        .sema => "SEMA",
        .lower => "LOWER",
        .opt => "OPT",
        .codegen => "CG",
        .exec => "EXEC",
        .fail => "FAIL",
        .timeout => "TIME",
        .skipped => "SKIP",
    };
}

pub fn testStatusLabel(s: TestStatus) []const u8 {
    return switch (s) {
        .pass => "PASS",
        .fail => "FAIL",
        .ignored => "IGNORED",
        .timeout => "TIME",
    };
}

pub fn phaseKindLabel(kind: PhaseKind) []const u8 {
    return switch (kind) {
        .codegen => "cg",
        else => @tagName(kind),
    };
}
