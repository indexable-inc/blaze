//! Borrowed report constructors and streaming projections. The caller owns
//! the underlying data and flushes the writer after the last report.
const builtin = @import("builtin");
const std = @import("std");

pub const model = @import("model.zig");
pub const ansi = @import("ansi.zig");
pub const tty = @import("tty.zig");
pub const html = @import("html.zig");
pub const json = @import("json.zig");

pub const Format = model.Format;
pub const Severity = model.Severity;
pub const PhaseKind = model.PhaseKind;
pub const TestStatus = model.TestStatus;
pub const ClimbStatus = model.ClimbStatus;
pub const Header = model.Header;
pub const PhaseBar = model.PhaseBar;
pub const MetricChip = model.MetricChip;
pub const Snippet = model.Snippet;
pub const FixOption = model.FixOption;
pub const FixBox = model.FixBox;
pub const Diagnostic = model.Diagnostic;
pub const Hint = model.Hint;
pub const TestCase = model.TestCase;
pub const TestSummary = model.TestSummary;
pub const ClimbRow = model.ClimbRow;
pub const BlockerRow = model.BlockerRow;
pub const RenderOptions = model.RenderOptions;
pub const Report = model.Report;

pub const Caps = ansi.Caps;
pub const ColorMode = ansi.ColorMode;
pub const Rgb = ansi.Rgb;
pub const Palette = ansi.Palette;
pub const Pen = ansi.Pen;

pub fn render(report: Report, format: Format, writer: *std.Io.Writer) !void {
    try renderWithOptions(report, format, .{}, writer);
}

/// Presentation options leave machine records intact.
pub fn renderWithOptions(
    report: Report,
    format: Format,
    options: RenderOptions,
    writer: *std.Io.Writer,
) !void {
    var view = report;
    if (!options.show_phases) view.phases = &.{};
    if (options.title_override) |title| view.header.subject = title;
    switch (format) {
        .json => try json.renderJson(report, writer),
        .agent => try json.renderAgent(report, writer),
        .html => try html.renderHtml(view, writer),
        .tty, .plain => {
            var terminal = options;
            terminal.title_override = null;
            if (format == .plain) {
                terminal.unicode = false;
                terminal.color = false;
                terminal.truecolor = false;
            }
            try tty.render(view, terminal, writer);
        },
    }
}

pub fn parseFormat(raw: []const u8) ?Format {
    return std.meta.stringToEnum(Format, raw);
}

/// Pass normalized environment flags (empty values and FORCE=0 are false).
/// Explicit format wins. Under automatic selection, NO_COLOR wins over FORCE.
pub fn detectFormat(
    is_tty: bool,
    env_no_color: bool,
    env_clicolor_force: bool,
    env_ci: bool,
    flag: ?Format,
) Format {
    if (flag) |format| return format;
    if (env_no_color) return .plain;
    if (env_clicolor_force) return .tty;
    return if (is_tty and !env_ci) .tty else .plain;
}

pub fn detectCaps(
    is_tty: bool,
    env_no_color: bool,
    env_clicolor_force: bool,
    env_ci: bool,
    flag: ?Format,
) Caps {
    const width = (RenderOptions{}).width;
    return switch (detectFormat(is_tty, env_no_color, env_clicolor_force, env_ci, flag)) {
        .tty => Caps.rich(width),
        .plain, .json, .agent, .html => Caps.plain(width),
    };
}

fn completed(command: []const u8, subject: []const u8, summary: []const u8, ms: f64) Report {
    return .{ .header = .{
        .command = command,
        .subject = subject,
        .summary = summary,
        .status = .ok,
        .total_ms = ms,
    } };
}

pub fn buildReport(
    subject: []const u8,
    total_ms: f64,
    phases: []const PhaseBar,
    metrics: []const MetricChip,
) Report {
    var report = completed("build", subject, "Build complete", total_ms);
    report.phases = phases;
    report.metrics = metrics;
    return report;
}

pub fn checkReport(
    subject: []const u8,
    total_ms: f64,
    diagnostics: []const Diagnostic,
) Report {
    var report = completed("check", subject, "Check complete", total_ms);
    report.diagnostics = diagnostics;
    for (diagnostics) |d| {
        switch (d.severity) {
            .err => {
                report.header.status = .err;
                report.header.summary = "Check failed";
                break;
            },
            .warn => {
                report.header.status = .warn;
                report.header.summary = "Check completed with warnings";
            },
            .ok, .hint, .info => {},
        }
    }
    return report;
}

pub fn testReport(subject: []const u8, summary: TestSummary) Report {
    var report = completed("test", subject, "Tests passed", summary.total_ms);
    report.tests = summary;
    if (summary.failed != 0 or summary.timed_out != 0) {
        report.header.status = .err;
        report.header.summary = "Tests failed";
    } else if (summary.passed == 0) {
        report.header.status = .info;
        report.header.summary = "No tests ran";
    }
    return report;
}

pub fn climbReport(
    subject: []const u8,
    total_ms: f64,
    rows: []const ClimbRow,
    blockers: []const BlockerRow,
) Report {
    var report = completed("climb", subject, "Climb complete", total_ms);
    report.climb_rows = rows;
    report.blockers = blockers;
    for (rows) |row| {
        switch (row.status) {
            .pass => {},
            .skipped => report.header.status = .warn,
            .lex, .parse, .sema, .lower, .opt, .codegen, .exec, .fail, .timeout => {
                report.header.status = .err;
                break;
            },
        }
    }
    if (blockers.len != 0) report.header.status = .err;
    if (report.header.status == .err) report.header.summary = "Climb blocked";
    if (report.header.status == .warn) report.header.summary = "Some crates skipped";
    return report;
}

pub fn errorReport(
    command: []const u8,
    subject: []const u8,
    summary: []const u8,
    diagnostics: []const Diagnostic,
) Report {
    return .{
        .header = .{
            .command = command,
            .subject = subject,
            .summary = summary,
            .status = .err,
        },
        .diagnostics = diagnostics,
    };
}

pub fn importHint(metric: ?[]const u8) Hint {
    return .{
        .text = "Save ~26.4 ms/run (429 files) — run `blaze explain fast-run` for details",
        .command = "blaze explain fast-run",
        .metric = metric,
    };
}

const fast_run_fixes = [_]FixBox{
    .{
        .title = "Snapshot workspace once (content-addressed ValId)",
        .summary = "Imports and validates source files once into the local CAS store, then runs from the `b3:` digest with 0.00 ms parse.",
        .options = &.{
            .{ .title = "Import workspace and capture ValId", .command = "ID=$(blaze import .)" },
            .{ .title = "Run directly from ValId", .command = "blaze run \"$ID\" -- <args>" },
        },
    },
    .{
        .title = "Keep a hot workspace daemon running",
        .summary = "Tracks item-level dirty sets in memory over a local socket for sub-millisecond incremental runs.",
        .options = &.{
            .{ .title = "Start background daemon", .command = "blaze daemon start" },
            .{ .title = "Check daemon status", .command = "blaze daemon status" },
        },
    },
};

const inc_test_fixes = [_]FixBox{.{
    .title = "Enable incremental test execution",
    .summary = "Hashes each test's transitive SSA call graph and capability mask; unchanged passing tests skip codegen and execution.",
    .options = &.{
        .{ .title = "Run tests with incremental cache", .command = "blaze test --inc ." },
        .{ .title = "Emit machine-readable JSON results", .command = "blaze test --inc --format=json ." },
        .{ .title = "Force a clean uncached run", .command = "blaze test --no-cache ." },
    },
}};

const superopt_fixes = [_]FixBox{.{
    .title = "Enable persistent e-graph superoptimization",
    .summary = "Saturates integer expression DAGs to eliminate redundant instructions and persists verified rewrites by DAG hash.",
    .options = &.{
        .{ .title = "Build with default superopt cache", .command = "blaze build --superopt -o app ." },
        .{ .title = "Build with custom cache path", .command = "blaze build --superopt-cache ./superopt.cache -o app ." },
    },
}};

const all_explain_fixes = [_]FixBox{
    fast_run_fixes[0],
    fast_run_fixes[1],
    inc_test_fixes[0],
    superopt_fixes[0],
};

pub fn explainReport(topic: []const u8) ?Report {
    if (std.mem.eql(u8, topic, "fast-run")) {
        return .{
            .header = .{
                .command = "explain",
                .subject = "fast-run",
                .status = .hint,
                .summary = "Skip repeated source lex/parse with content-addressed ValIds or the live daemon",
            },
            .metrics = &.{
                .{ .label = "Parse Cost", .value = "0.00", .unit = "ms", .tone = .ok, .detail = "with `b3:` ValId or daemon" },
                .{ .label = "Workflow", .value = "ValId / Daemon", .tone = .info },
            },
            .fixes = &fast_run_fixes,
            .footer = "See also `blaze explain inc-test` and `blaze explain superopt`.",
        };
    }
    if (std.mem.eql(u8, topic, "inc-test")) {
        return .{
            .header = .{
                .command = "explain",
                .subject = "inc-test",
                .status = .hint,
                .summary = "Re-run only tests affected by edited functions or capability inputs",
            },
            .metrics = &.{
                .{ .label = "Warm Replay", .value = "sub-ms", .tone = .ok, .detail = "cached passing tests skipped" },
                .{ .label = "Cache", .value = "inc_exec.bxec", .tone = .info },
            },
            .fixes = &inc_test_fixes,
            .footer = "See also `blaze explain fast-run` and `blaze explain superopt`.",
        };
    }
    if (std.mem.eql(u8, topic, "superopt")) {
        return .{
            .header = .{
                .command = "explain",
                .subject = "superopt",
                .status = .hint,
                .summary = "Cache verified e-graph algebraic simplifications across builds by DAG hash",
            },
            .metrics = &.{
                .{ .label = "Lookup", .value = "O(1) mmap", .tone = .ok, .detail = "content-addressed by SSA DAG" },
                .{ .label = "Cache", .value = "superopt.cache", .tone = .info },
            },
            .fixes = &superopt_fixes,
            .footer = "See also `blaze explain fast-run` and `blaze explain inc-test`.",
        };
    }
    if (std.mem.eql(u8, topic, "all")) {
        return .{
            .header = .{
                .command = "explain",
                .subject = "workflows",
                .status = .hint,
                .summary = "High-leverage workflows for 0.00 ms parse, incremental tests, and superoptimization",
            },
            .metrics = &.{
                .{ .label = "Topics", .value = "3", .tone = .info, .detail = "`fast-run` `inc-test` `superopt`" },
            },
            .fixes = &all_explain_fixes,
            .footer = "Run `blaze explain fast-run`, `blaze explain inc-test`, or `blaze explain superopt` for focused details.",
        };
    }
    return null;
}

/// All preview slices have static lifetime.
pub fn sampleRipgrepReport() Report {
    var report = buildReport("ripgrep 16.0.0", 271.4, &.{
        .{ .name = "lex", .kind = .lex, .duration_ms = 18.2, .items = 429 },
        .{ .name = "sema", .kind = .sema, .duration_ms = 12.1, .items = 1842, .cached = true },
        .{ .name = "lower", .kind = .lower, .duration_ms = 171.0, .items = 4281 },
        .{ .name = "opt", .kind = .opt, .duration_ms = 43.4, .items = 4281 },
        .{ .name = "cg", .kind = .codegen, .duration_ms = 24.1, .items = 4281 },
        .{ .name = "link", .kind = .link, .duration_ms = 2.6 },
    }, &.{
        .{ .label = "Files", .value = "429", .detail = "26.4 ms import" },
        .{ .label = "L1D Hit", .value = "98.4", .unit = "%", .tone = .ok, .detail = "warm items" },
        .{ .label = "Mach-O", .value = "1.12", .unit = "MB", .tone = .info, .detail = "arm64 native" },
        .{ .label = "ValId", .value = "b3:7f9a2c4e", .tone = .hint, .detail = "content-addressed" },
    });
    report.header.summary = "Built `rg` native arm64 Mach-O in release mode";
    report.header.version_tag = "blaze 0.17 · cbc342ae";
    report.header.target_triple = "aarch64-apple-darwin";
    report.hints = &.{comptime importHint("26.4 ms")};
    report.diagnostics = &.{.{
        .severity = .err,
        .code = "E0308",
        .title = "Expected `usize`, found `u16`",
        .subject = "integration tests",
        .detail = "Convert the match limit before passing it to `take`.",
        .risk_badge = "lossless",
        .snippets = &.{
            .{
                .file = "tests/search.rs",
                .line = 124,
                .col = 14,
                .span_len = 5,
                .source_line = "matches.take(limit);",
                .label = "expected `usize`",
            },
            .{
                .file = "tests/search.rs",
                .line = 7,
                .col = 12,
                .span_len = 3,
                .source_line = "let limit: u16 = 20;",
                .label = "declared here",
                .is_primary = false,
            },
        },
        .folded_count = 3,
        .fix = .{
            .title = "Widen the limit",
            .summary = "Replace `limit` with `usize::from(limit)` and check the tests.",
            .options = &.{.{
                .title = "Verify the change",
                .command = "blaze check . --test",
            }},
        },
    }};
    report.tests = .{
        .passed = 1,
        .failed = 1,
        .total_ms = 4.7,
        .cases = &.{
            .{ .name = "literal", .status = .pass, .duration_ms = 1.2 },
            .{ .name = "limit", .status = .fail, .duration_ms = 3.5, .detail = "Unexpected match count" },
        },
    };
    report.climb_rows = &.{
        .{ .depth = 0, .name = "memchr", .version = "2.7.4", .status = .pass, .elapsed_ms = 4.2 },
        .{ .depth = 1, .name = "search-tests", .version = "0.1.0", .status = .lower, .elapsed_ms = 12.1 },
    };
    report.blockers = &.{.{
        .bellman_ev = 12,
        .hits = 4,
        .exclusive_crates = 2,
        .affected_crates = 3,
        .module_path = "search",
        .error_class = "type mismatch",
        .symbol = "limit",
    }};
    report.footer = "Preview includes test and dependency diagnostics.";
    return report;
}

pub const renderHint = tty.renderHint;

pub fn detectFormatFromEnv(is_tty: bool, flag: ?Format) Format {
    const no = std.mem.span(@import("../store/os_fast.zig").getenv("NO_COLOR") orelse "");
    const force = std.mem.span(@import("../store/os_fast.zig").getenv("CLICOLOR_FORCE") orelse "");
    const ci = std.mem.span(@import("../store/os_fast.zig").getenv("CI") orelse "");
    return detectFormat(is_tty, no.len != 0, force.len != 0 and !std.mem.eql(u8, force, "0"), ci.len != 0 and !std.mem.eql(u8, ci, "0") and !std.ascii.eqlIgnoreCase(ci, "false"), flag);
}

pub const OutputConfig = struct {
    explicit_format: ?Format = null,
    format: Format = .plain,
    report_html: ?[]const u8 = null,

    pub fn init(flag: ?Format, path: ?[]const u8) OutputConfig {
        const is_tty = if (builtin.os.tag == .windows) false else std.c.isatty(2) != 0;
        return .{ .explicit_format = flag, .format = detectFormatFromEnv(is_tty, flag), .report_html = path };
    }

    pub fn unified(self: OutputConfig) bool {
        return self.format == .tty or self.explicit_format != null or self.report_html != null;
    }

    /// Caller advances past the flag. Consume only a separate value here.
    pub fn consume(self: *OutputConfig, args: []const []const u8, i: *usize) !bool {
        const arg = args[i.*];
        for ([_][]const u8{ "--format", "--report-html" }) |name| {
            const invalid = if (std.mem.eql(u8, name, "--format")) error.InvalidFormat else error.MissingReportPath;
            const value = if (std.mem.eql(u8, arg, name)) blk: {
                if (i.* + 1 >= args.len or std.mem.startsWith(u8, args[i.* + 1], "--")) return invalid;
                i.* += 1;
                break :blk args[i.*];
            } else if (std.mem.startsWith(u8, arg, name) and arg.len > name.len and arg[name.len] == '=') arg[name.len + 1 ..] else continue;
            if (value.len == 0) return invalid;
            if (std.mem.eql(u8, name, "--format")) {
                self.format = parseFormat(value) orelse return invalid;
                self.explicit_format = self.format;
            } else self.report_html = value;
            return true;
        }
        return false;
    }
};

pub fn writeHtmlReport(io: std.Io, path: []const u8, rep: Report) !void {
    const cwd = std.Io.Dir.cwd();
    if (std.fs.path.dirname(path)) |dir| {
        if (dir.len != 0) {
            if (cwd.openDir(io, dir, .{})) |opened| {
                opened.close(io);
            } else |err| {
                if (err != error.FileNotFound) return err;
                try cwd.createDirPath(io, dir);
            }
        }
    }
    const file = if (std.fs.path.isAbsolute(path))
        try std.Io.Dir.createFileAbsolute(io, path, .{})
    else
        try cwd.createFile(io, path, .{});
    defer file.close(io);
    var buf: [8192]u8 = undefined;
    var out = file.writer(io, &buf);
    try render(rep, .html, &out.interface);
    try out.interface.flush();
}
