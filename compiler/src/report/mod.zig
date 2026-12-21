//! Borrowed report constructors and streaming projections. The caller owns
//! the underlying data and flushes the writer after the last report.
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
        .text = "Imported 429 source files — use `blaze import .` + `blaze run b3:...` or `blaze daemon` for 0.00 ms parse.",
        .command = "blaze import .",
        .metric = metric,
    };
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
