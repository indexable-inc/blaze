//! Static markup remains usable with scripting disabled. Report text never
//! enters script or style contexts. Commands are copied from text nodes.
const std = @import("std");
const model = @import("model.zig");
const Writer = std.Io.Writer;
const Text = []const u8;

const head =
    \\<!DOCTYPE html>
    \\<html lang="en"><head><meta charset="utf-8">
    \\<meta name="viewport" content="width=device-width,initial-scale=1">
    \\<title>Blaze report</title>
    \\<style>
    \\:root{color-scheme:dark;--void:#07090f;--panel:#0d111a;--surface:#0f172a;--ink:#eef2ff;
    \\ --muted:#94a3b8;--slate:#64748b;--line:rgba(148,163,184,.14);--line-hi:rgba(125,211,252,.35);
    \\ --glacier:#2dd4bf;--mint:#5eead4;--cyan:#7dd3fc;--sky:#38bdf8;--indigo:#818cf8;
    \\ --periwinkle:#a5b4fc;--violet:#c084fc;--rose:#fb7185;
    \\ --mono:"JetBrains Mono","SF Mono",ui-monospace,monospace}
    \\*{box-sizing:border-box}
    \\body{margin:auto;padding:clamp(14px,4vw,60px);max-width:1140px;color:var(--ink);
    \\ background:radial-gradient(ellipse 80% 50% at 15% -10%,rgba(56,189,248,.09),transparent 60%),
    \\  radial-gradient(ellipse 60% 45% at 85% 0%,rgba(129,140,248,.08),transparent 55%),var(--void);
    \\ font:15px/1.55 Inter,system-ui,-apple-system,sans-serif;font-variant-numeric:tabular-nums;overflow-wrap:anywhere}
    \\header,article,details,section,aside{background:var(--panel);backdrop-filter:blur(16px);
    \\ border:1px solid var(--line);border-radius:14px;padding:20px;margin-bottom:16px}
    \\header,.strip,.cmd,.legend{display:flex;align-items:center;gap:12px;flex-wrap:wrap}
    \\header{justify-content:space-between;padding:26px}
    \\h1,h2,p{margin:0 0 8px}h1{font-size:clamp(22px,4vw,36px);letter-spacing:-.04em;color:var(--ink)}
    \\h2{font-size:16px;letter-spacing:-.01em}small,footer,th{color:var(--muted)}
    \\.duration{font:700 28px var(--mono);background:rgba(45,212,191,.09);color:var(--mint);
    \\ border:1px solid rgba(45,212,191,.24);padding:10px 16px;border-radius:12px}
    \\.strip{align-items:stretch}.strip article{flex:1 1 140px}.strip strong{display:block;font-size:24px;margin-top:4px}
    \\.ok,.pass,.low{color:var(--glacier)}.err,.fail,.timeout,.high{color:var(--rose)}
    \\.warn,.ignored,.lower,.opt{color:var(--violet)}.hint,.lex,.parse,.sema{color:var(--indigo)}
    \\.info,.codegen,.exec,code{color:var(--cyan)}.skipped{color:var(--slate)}
    \\.pill,button,input,code{border-radius:7px;padding:3px 8px;background:var(--surface);border:1px solid var(--line)}
    \\.pill{font:600 12px var(--mono);letter-spacing:.02em}
    \\.pill.ok{background:rgba(45,212,191,.1);border-color:rgba(45,212,191,.28);color:var(--mint)}
    \\.pill.err,.pill.high{background:rgba(251,113,133,.1);border-color:rgba(251,113,133,.28);color:var(--rose)}
    \\.pill.warn{background:rgba(192,132,252,.1);border-color:rgba(192,132,252,.28);color:var(--violet)}
    \\.pill.hint{background:#1e1b4b;border-color:rgba(129,140,248,.36);color:var(--periwinkle)}
    \\.pill.info{background:rgba(125,211,252,.1);border-color:rgba(125,211,252,.28);color:var(--cyan)}
    \\button,input{color:var(--ink);padding:6px 12px;max-width:100%}
    \\button,summary{cursor:pointer}button:hover,button[aria-pressed=true]{border-color:var(--indigo);color:var(--periwinkle);background:rgba(129,140,248,.12)}
    \\code,pre,td{font-family:var(--mono)}pre{background:#090d16;border:1px solid var(--line);border-radius:10px;padding:14px;overflow:auto;color:var(--ink)}
    \\pre b{color:var(--rose)}pre b.sec{color:var(--cyan)}summary{font-size:17px;font-weight:600}details[open] summary{margin-bottom:14px}
    \\aside{border-left:2px solid var(--indigo);background:rgba(129,140,248,.05);margin:12px 0}
    \\.cmd{background:#090d16;border:1px solid var(--line);border-radius:10px;padding:9px 12px;margin:8px 0}
    \\.cmd:hover{border-color:var(--line-hi)}
    \\.cmd code{flex:1;white-space:pre-wrap;color:var(--cyan);background:transparent;border:0;padding:0}
    \\.rail{display:flex;height:14px;border-radius:7px;overflow:hidden;margin:14px 0;background:#090d16;border:1px solid var(--line)}
    \\.rail span:hover{filter:brightness(1.3)}.legend{font:13px var(--mono);color:var(--muted)}
    \\.legend i{display:inline-block;width:10px;height:10px;border-radius:3px;margin-right:5px}
    \\.scroll{overflow:auto}table{border-collapse:collapse;width:100%;font-size:13px;white-space:nowrap}
    \\td,th{border-bottom:1px solid var(--line);padding:10px;text-align:left}
    \\.filters{display:flex;gap:6px;flex-wrap:wrap;margin:12px 0}.filters button{border-radius:20px}
    \\</style></head><body>
;

const tail =
    \\<script>
    \\for(const b of document.querySelectorAll('.cmd button')){
    \\ b.onclick=async()=>{
    \\  const code=b.previousElementSibling;
    \\  try{await navigator.clipboard.writeText(code.textContent); b.textContent='Copied'}
    \\  catch{
    \\   const r=document.createRange();r.selectNodeContents(code);
    \\   const s=getSelection();s.removeAllRanges();s.addRange(r);b.textContent='Selected';
    \\  }
    \\  setTimeout(()=>b.textContent='Copy',1800)
    \\ }
    \\}
    \\for(const bar of document.querySelectorAll('.filters')){
    \\ const rows=[...bar.parentElement.querySelectorAll('tbody tr')], search=bar.querySelector('input');
    \\ let status=null;
    \\ function apply(){
    \\  const query=search.value.toLowerCase();
    \\  for(const r of rows)r.hidden=(status!==null && r.dataset.status!==status)||!r.textContent.toLowerCase().includes(query)
    \\ }
    \\ search.oninput=apply;
    \\ for(const key of [null,...new Set(rows.map(r=>r.dataset.status))]){
    \\  const b=document.createElement('button');b.textContent=key??'All';
    \\  b.setAttribute('aria-pressed',key===null);bar.append(b);
    \\  b.onclick=()=>{
    \\   status=key;apply();
    \\   for(const x of bar.querySelectorAll('button'))x.setAttribute('aria-pressed',x===b)
    \\  }
    \\ }
    \\}
    \\</script></body></html>
;

fn escape(w: *Writer, text: Text) !void {
    var start: usize = 0;
    for (text, 0..) |c, i| {
        const entity: Text = switch (c) {
            '&' => "&amp;",
            '<' => "&lt;",
            '>' => "&gt;",
            '"' => "&quot;",
            39 => "&#39;",
            96 => "&#96;",
            else => continue,
        };
        try w.writeAll(text[start..i]);
        try w.writeAll(entity);
        start = i + 1;
    }
    try w.writeAll(text[start..]);
}

fn rich(w: *Writer, text: Text) !void {
    var rest = text;
    while (std.mem.findScalar(u8, rest, 96)) |i| {
        const after = rest[i + 1 ..];
        const end = std.mem.findScalar(u8, after, 96) orelse break;
        try escape(w, rest[0..i]);
        try w.writeAll("<code>");
        try escape(w, after[0..end]);
        try w.writeAll("</code>");
        rest = after[end + 1 ..];
    }
    try escape(w, rest);
}

fn note(w: *Writer, text: ?Text) !void {
    if (text) |t| {
        try w.writeAll(" <small>");
        try rich(w, t);
        try w.writeAll("</small>");
    }
}

fn duration(w: *Writer, ms: f64) !void {
    var buf: [40]u8 = undefined;
    try escape(w, model.formatDuration(ms, &buf));
}

fn command(w: *Writer, cmd: Text) !void {
    try w.writeAll("<div class=\"cmd\"><code>");
    try escape(w, cmd);
    try w.writeAll("</code><button>Copy</button></div>");
}

fn fix(w: *Writer, box: model.FixBox) !void {
    try w.writeAll("<aside><h2 class=\"hint\">◆ Fix · ");
    try rich(w, box.title);
    try w.writeAll("</h2>");
    try note(w, box.summary);
    for (box.options) |option| {
        try w.writeAll("<div>");
        if (option.is_primary) try w.writeAll("<strong>");
        try rich(w, option.title);
        if (option.is_primary) try w.writeAll("</strong>");
        try note(w, option.explanation);
        try command(w, option.command);
        try w.writeAll("</div>");
    }
    try w.writeAll("</aside>");
}

fn phaseColorHex(kind: model.PhaseKind) Text {
    return switch (kind) {
        .lex, .exec => "#38bdf8",
        .sema, .jit => "#818cf8",
        .lower => "#a78bfa",
        .opt, .cache => "#2dd4bf",
        .codegen, .io => "#94a3b8",
        .parse, .link => "#cbd5e1",
        .other => "#64748b",
    };
}

fn timeline(w: *Writer, phases: []const model.PhaseBar) !void {
    const total = model.totalPhaseMs(phases);
    try w.writeAll("<section><h2>Phase breakdown</h2><div class=\"rail\">");
    for (phases) |p| {
        const color = phaseColorHex(p.kind);
        const percent = if (total > 0 and p.duration_ms > 0 and std.math.isFinite(p.duration_ms)) p.duration_ms / total * 100 else 0;
        try w.print("<span style=\"width:{d:.5}%;background:{s}\" title=\"", .{ percent, color });
        try escape(w, p.name);
        try w.print(" · {d:.1}% · {d:.2} ms", .{ percent, p.duration_ms });
        if (p.items) |n| try w.print(" · {d} items", .{n});
        if (p.cached) try w.writeAll(" · cached");
        try w.writeAll("\"></span>");
    }
    try w.writeAll("</div><div class=\"legend\">");
    for (phases) |p| {
        try w.print("<span><i style=\"background:{s}\"></i>", .{phaseColorHex(p.kind)});
        try escape(w, p.name);
        try w.writeByte(' ');
        try duration(w, p.duration_ms);
        try w.writeAll("</span>");
    }
    try w.writeAll("</div></section>");
}

fn source(w: *Writer, gutter: usize, line: u32, text: Text) !void {
    try w.splatByteAll(' ', gutter -| model.digitCount(line));
    try w.print("{d} │ ", .{line});
    try escape(w, text);
    try w.writeByte('\n');
}

fn diagnostic(w: *Writer, d: model.Diagnostic) !void {
    try w.print("<details open><summary><span class=\"pill {s}\">{s}</span> ", .{ @tagName(d.severity), model.severityLabel(d.severity) });
    try note(w, d.code);
    try w.writeByte(' ');
    try rich(w, d.title);
    if (d.risk_badge) |risk| {
        try w.writeAll(if (d.risk_high) " <span class=\"pill high\">" else " <span class=\"pill\">");
        try escape(w, risk);
        try w.writeAll("</span>");
    }
    try w.writeAll("</summary>");
    try note(w, d.subject);
    if (d.detail) |t| {
        try w.writeAll("<p>");
        try rich(w, t);
        try w.writeAll("</p>");
    }
    const gutter = model.sharedMinGutter(d.snippets);
    for (d.snippets) |s| {
        try w.writeAll("<pre>");
        if (s.is_primary) try w.writeAll("→ ");
        try escape(w, s.file);
        try w.print(":{d}:{d}\n", .{ s.line, s.col });
        if (s.context_before) |t| try source(w, gutter, s.line -| 1, t);
        try source(w, gutter, s.line, s.source_line);
        try w.splatByteAll(' ', gutter);
        try w.writeAll(if (s.is_primary) " │ <b>" else " │ <b class=\"sec\">");
        const offset = @min(s.col -| 1, s.source_line.len);
        try w.splatByteAll(' ', offset);
        try w.splatByteAll('^', @max(1, @min(s.span_len, s.source_line.len - offset)));
        if (s.label) |label| {
            try w.writeByte(' ');
            try rich(w, label);
        }
        try w.writeAll("</b>\n");
        if (s.context_after) |t| try source(w, gutter, s.line +| 1, t);
        try w.writeAll("</pre>");
    }
    if (d.folded_count > 0 or d.folded_summary != null) {
        try w.writeAll("<span class=\"pill\">");
        if (d.folded_summary) |t| try rich(w, t) else try w.print("+ {d} related errors folded", .{d.folded_count});
        try w.writeAll("</span>");
    }
    if (d.fix) |f| try fix(w, f);
    try w.writeAll("</details>");
}

fn table(w: *Writer, comptime columns: []const Text) !void {
    try w.writeAll("<div class=\"filters\"><input type=\"search\" placeholder=\"Search\" aria-label=\"Filter rows\"></div>");
    try w.writeAll("<div class=\"scroll\"><table><thead><tr>");
    for (columns) |col| try w.print("<th>{s}</th>", .{col});
    try w.writeAll("</tr></thead><tbody>");
}

const endTable = "</tbody></table></div></section>";

fn row(w: *Writer, status: Text) !void {
    try w.writeAll("<tr data-status=\"");
    try escape(w, status);
    try w.writeAll("\">");
}

fn cell(w: *Writer, text: Text) !void {
    try w.writeAll("<td>");
    try escape(w, text);
    try w.writeAll("</td>");
}

fn tables(w: *Writer, r: model.Report) !void {
    if (r.tests) |tests| {
        try w.writeAll("<section><h2>Tests · ");
        try duration(w, tests.total_ms);
        try w.print("</h2>{d} passed · {d} failed · {d} ignored · {d} timed out", .{ tests.passed, tests.failed, tests.ignored, tests.timed_out });
        try table(w, &.{ "Status", "Case", "Time", "Detail" });
        for (tests.cases) |t| {
            try row(w, model.testStatusLabel(t.status));
            try w.print("<td class=\"{s}\">{s}</td>", .{ @tagName(t.status), model.testStatusLabel(t.status) });
            try cell(w, t.name);
            try w.writeAll("<td>");
            try duration(w, t.duration_ms);
            try w.writeAll("</td><td>");
            try rich(w, t.detail orelse "");
            try w.writeAll("</td></tr>");
        }
        try w.writeAll(endTable);
    }
    if (r.climb_rows.len != 0) {
        try w.writeAll("<section><h2>Climb</h2>");
        try table(w, &.{ "Depth", "Crate", "Version", "Status", "Time", "Passed", "Failed", "Diff" });
        for (r.climb_rows) |c| {
            const label = model.climbStatusLabel(c.status);
            try row(w, label);
            try w.print("<td>{d}</td>", .{c.depth});
            try cell(w, c.name);
            try cell(w, c.version);
            try w.print("<td class=\"{s}\">{s}</td><td>", .{ @tagName(c.status), label });
            try duration(w, c.elapsed_ms);
            try w.print("</td><td>{d}</td><td>{d}</td>", .{ c.passed_tests, c.failed_tests });
            try cell(w, c.diff_status);
            try w.writeAll("</tr>");
        }
        try w.writeAll(endTable);
    }
    if (r.blockers.len != 0) {
        try w.writeAll("<section><h2>Blockers</h2>");
        try table(w, &.{ "EV", "Hits", "Exclusive", "Affected", "Module", "Class", "Symbol" });
        for (r.blockers) |b| {
            try row(w, b.error_class);
            try w.print("<td>{d}</td><td>{d}</td><td>{d}</td><td>{d}</td>", .{ b.bellman_ev, b.hits, b.exclusive_crates, b.affected_crates });
            try cell(w, b.module_path);
            try cell(w, b.error_class);
            try cell(w, b.symbol);
            try w.writeAll("</tr>");
        }
        try w.writeAll(endTable);
    }
}

pub fn renderHtml(report: model.Report, writer: *Writer) !void {
    const w = writer;
    const h = report.header;
    try w.writeAll(head);
    try w.print("<header><div><span class=\"pill {s}\">{s}</span> ", .{ @tagName(h.status), model.severityLabel(h.status) });
    try escape(w, h.command);
    try w.writeAll("<h1>");
    try rich(w, h.subject);
    try w.writeAll("</h1><p>");
    try rich(w, h.summary);
    try w.writeAll("</p>");
    try note(w, h.version_tag);
    try note(w, h.target_triple);
    try w.writeAll("</div>");
    if (h.total_ms) |ms| {
        try w.writeAll("<div class=\"duration\">");
        try duration(w, ms);
        try w.writeAll("</div>");
    }
    try w.writeAll("</header><div class=\"strip\">");
    for (report.metrics) |m| {
        try w.writeAll("<article>");
        try rich(w, m.label);
        try w.print("<strong class=\"{s}\">", .{@tagName(m.tone)});
        try rich(w, m.value);
        try note(w, m.unit);
        try w.writeAll("</strong>");
        try note(w, m.detail);
        try w.writeAll("</article>");
    }
    try w.writeAll("</div>");
    if (report.phases.len > 0) try timeline(w, report.phases);
    for (report.diagnostics) |d| try diagnostic(w, d);
    for (report.fixes) |f| try fix(w, f);
    for (report.hints) |hint| {
        try w.writeAll("<aside><span class=\"pill hint\">◆ ");
        try escape(w, hint.label);
        try w.writeAll("</span> ");
        try rich(w, hint.text);
        try note(w, hint.metric);
        if (hint.command) |cmd| try command(w, cmd);
        try w.writeAll("</aside>");
    }
    try tables(w, report);
    if (report.footer) |f| {
        try w.writeAll("<footer>");
        try rich(w, f);
        try w.writeAll("</footer>");
    }
    try w.writeAll(tail);
}

test "escape markup and filter values" {
    var out = Writer.Allocating.init(std.testing.allocator);
    defer out.deinit();
    try renderHtml(.{
        .header = .{ .command = "test", .status = .ok, .subject = "sample", .summary = "<script>alert(1)</script>" },
        .blockers = &.{.{ .bellman_ev = 1, .hits = 1, .exclusive_crates = 1, .affected_crates = 1, .module_path = "app", .error_class = "\"'&<>", .symbol = "run" }},
    }, &out.writer);
    try std.testing.expect(std.mem.find(u8, out.written(), "&lt;script&gt;alert(1)&lt;/script&gt;") != null);
    try std.testing.expect(std.mem.find(u8, out.written(), "data-status=\"&quot;&#39;&amp;&lt;&gt;\"") != null);
}
