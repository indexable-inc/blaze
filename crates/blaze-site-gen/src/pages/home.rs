//! Pure Blaze HTML renderer for `/` (`index.html`) and `/charter` (`charter.html`).
//!
//! Replaces `site/gen/home.ts` and `site/gen/film.ts` cleanly using `SiteWorld` (`blaze-ecs`)
//! and typed HTML builders.

use blaze_own::text::format_into;
use blaze_own::Alloc;

use super::push_json_str;
use crate::html::{HtmlDoc, write_escaped, write_href};
use crate::schema::{Block, Description, FilmBeat, FilmChapter, FilmNum, FilmText, Served};
use crate::world::SiteWorld;
use crate::{BuildInputs, RenderBuffer, SiteGenError};

const IX_MARK_SVG: &str = "<svg class=\"ix-mark\" viewBox=\"2 2 20 20\" width=\"20\" height=\"20\" shape-rendering=\"geometricPrecision\" aria-hidden=\"true\"><path d=\"M12 2L2 7l10 5 10-5-10-5zM2 17l10 5 10-5M2 12l10 5 10-5\" fill=\"currentColor\"/></svg>";

const DEFAULT_FLAME: &[&str] = &[
    "..........k.....",
    ".........krk....",
    "........krrk....",
    ".......krrk.....",
    "......krrok.....",
    "..k..krrook..k..",
    ".krk.kroook.krk.",
    ".krrkrrooorkrrk.",
    ".krrrrooyoorrrk.",
    ".krrooyyyyoorrk.",
    ".krooyywwyyoork.",
    ".krooywwwwyoork.",
    ".krooywwwwyyork.",
    "..krooywwyyork..",
    "...krrooooork...",
    "....kkkkkkkk....",
];

const CHECK_PX: &[&str] = &["......a", ".....aa", "a...aa.", "aa.aa..", ".aaa...", "..a...."];
const CROSS_PX: &[&str] = &["a...a", ".a.a.", "..a..", ".a.a.", "a...a"];
const SPROUT_PX: &[&str] = &[".aa...aa.", "aaba.abaa", "aabbabbaa", ".aabbbaa.", "...aba...", "....a....", "....a....", "..ccccc.."];
const PLAY_PX: &[&str] = &["a....", "aa...", "aaa..", "aaaa.", "aaaaa", "aaaa.", "aaa..", "aa...", "a...."];
const STAR_PX: &[&str] = &["....a....", "....a....", "...aaa...", "aaaaaaaaa", ".aaaaaaa.", "..aaaaa..", "..aaaaa..", ".aaa.aaa.", ".a.....a."];
const SHEETS_PX: &[&str] = &["...aaaaa", "...a...a", "aaaaa..a", "a...a..a", "a...a..a", "a...aaaa", "a...a...", "a...a...", "aaaaa..."];

const BAYER: [[u8; 4]; 4] = [
    [0, 8, 2, 10],
    [12, 4, 14, 6],
    [3, 11, 1, 9],
    [15, 7, 13, 5],
];

const INSTALL_UNIX: &str = "curl -fsSL https://ix.dev/blaze | sh";
const INSTALL_WIN: &str = "irm https://ix.dev/blaze/install.ps1 | iex";

struct SpeedRow {
    label: &'static str,
    note: &'static str,
    cargo_ms: u32,
    blaze_ms: u32,
}

const SPEED_ROWS: &[SpeedRow] = &[
    SpeedRow { label: "bevy", note: "3D game engine", cargo_ms: 22_810, blaze_ms: 884 },
    SpeedRow { label: "bun", note: "JS runtime", cargo_ms: 10_630, blaze_ms: 486 },
    SpeedRow { label: "helix", note: "Code editor", cargo_ms: 6_840, blaze_ms: 82 },
    SpeedRow { label: "nushell", note: "Shell", cargo_ms: 7_200, blaze_ms: 323 },
    SpeedRow { label: "just", note: "Task runner", cargo_ms: 1_510, blaze_ms: 43 },
    SpeedRow { label: "ripgrep", note: "Text search", cargo_ms: 1_180, blaze_ms: 62 },
];

fn write_pixel_paths<'a>(out: &mut RenderBuffer<'a>, rows: &[&str], inks: &[(u8, &str)]) {
    for &(ch, cls) in inks {
        out.push_str("<path class=\"");
        out.push_str(cls);
        out.push_str("\" d=\"");
        for (y, row) in rows.iter().enumerate() {
            let bytes = row.as_bytes();
            let mut x = 0usize;
            while x < bytes.len() {
                let start = x;
                if bytes[x] != ch {
                    x += 1;
                    continue;
                }
                while x < bytes.len() && bytes[x] == ch {
                    x += 1;
                }
                let w = x.abs_diff(start);
                format_into(out, format_args!("M{start} {y}h{w}v1h-{w}z"));
            }
        }
        out.push_str("\"/>");
    }
}

fn write_dither_pattern<'a>(out: &mut RenderBuffer<'a>, id: &str, cls: &str) {
    let levels: [u8; 8] = [15, 13, 11, 9, 7, 5, 3, 1];
    out.push_str("<pattern id=\"");
    out.push_str(id);
    out.push_str("\" width=\"4\" height=\"8\" patternUnits=\"userSpaceOnUse\" patternTransform=\"scale(2)\"><path class=\"");
    out.push_str(cls);
    out.push_str("\" d=\"");
    for (y, (&lv, row)) in levels.iter().zip(BAYER.iter().cycle()).enumerate() {
        for (x, &t) in row.iter().enumerate() {
            if t < lv {
                format_into(out, format_args!("M{x} {y}h1v1h-1z"));
            }
        }
    }
    out.push_str("\"/></pattern>");
}

fn write_defs<'a>(out: &mut RenderBuffer<'a>) {
    out.push_str("<svg class=\"defs\" width=\"0\" height=\"0\" aria-hidden=\"true\" focusable=\"false\"><defs>");
    write_dither_pattern(out, "dither-moss", "dz-moss");
    write_dither_pattern(out, "dither-page", "dz-page");
    write_dither_pattern(out, "dither-night", "dz-night");
    out.push_str("<symbol id=\"px-flame\" viewBox=\"0 0 16 16\">");
    write_pixel_paths(out, DEFAULT_FLAME, &[(b'k', "pf-k"), (b'r', "pf-a"), (b'o', "pf-b"), (b'y', "pf-c"), (b'w', "pf-w")]);
    out.push_str("</symbol><symbol id=\"px-ok\" viewBox=\"0 0 7 6\">");
    write_pixel_paths(out, CHECK_PX, &[(b'a', "pm")]);
    out.push_str("</symbol><symbol id=\"px-no\" viewBox=\"0 0 5 5\">");
    write_pixel_paths(out, CROSS_PX, &[(b'a', "pm")]);
    out.push_str("</symbol><symbol id=\"px-play\" viewBox=\"0 0 5 9\">");
    write_pixel_paths(out, PLAY_PX, &[(b'a', "pm")]);
    out.push_str("</symbol><symbol id=\"px-star\" viewBox=\"0 0 9 9\">");
    write_pixel_paths(out, STAR_PX, &[(b'a', "pm")]);
    out.push_str("</symbol><symbol id=\"px-copy\" viewBox=\"0 0 8 9\">");
    write_pixel_paths(out, SHEETS_PX, &[(b'a', "pm")]);
    out.push_str("</symbol><symbol id=\"px-sprout\" viewBox=\"0 0 9 8\">");
    write_pixel_paths(out, SPROUT_PX, &[(b'a', "ps-a"), (b'b', "ps-b"), (b'c', "ps-c")]);
    out.push_str("</symbol></defs></svg>\n");
}

fn write_px<'a>(out: &mut RenderBuffer<'a>, id: &str, w: u32, h: u32, cls: &str) {
    out.push_str("<svg class=\"px");
    if !cls.is_empty() {
        out.push(' ');
        out.push_str(cls);
    }
    format_into(out, format_args!("\" width=\"{w}\" height=\"{h}\" aria-hidden=\"true\" focusable=\"false\"><use href=\"#{id}\"/></svg>"));
}

fn write_dither<'a>(out: &mut RenderBuffer<'a>, cls: &str, ink: &str) {
    out.push_str("<svg class=\"dither");
    if !cls.is_empty() {
        out.push(' ');
        out.push_str(cls);
    }
    format_into(out, format_args!("\" width=\"100%\" height=\"16\" aria-hidden=\"true\" focusable=\"false\"><rect width=\"100%\" height=\"100%\" fill=\"url(#dither-{ink})\"/></svg>"));
}

// Milliseconds are u32. Even the largest scale (10,000) plus rounding fits in u64.
fn scaled_time(ms: u32, factor: u32, rounding: u32, scale: u32) -> u64 {
    let numerator = u64::from(ms).saturating_mul(u64::from(factor)).saturating_add(u64::from(rounding));
    // Chart ratios use a minimum time of one millisecond.
    let divisor = u64::from(scale);
    if divisor == 0 { numerator } else { numerator / divisor }
}

fn write_fmt_ms<'a>(out: &mut RenderBuffer<'a>, ms: u32) {
    if ms >= 10_000 {
        let tenths = scaled_time(ms, 1, 50, 100);
        format_into(out, format_args!("{}.{} s", tenths / 10, tenths % 10));
    } else if ms >= 1_000 {
        let hundredths = scaled_time(ms, 1, 5, 10);
        format_into(out, format_args!("{}.{:02} s", hundredths / 100, hundredths % 100));
    } else {
        format_into(out, format_args!("{ms} ms"));
    }
}

fn write_fmt_ratio<'a>(out: &mut RenderBuffer<'a>, cargo_ms: u32, blaze_ms: u32) {
    let tenths = scaled_time(cargo_ms, 10, blaze_ms / 2, blaze_ms);
    if tenths >= 100 {
        format_into(out, format_args!("{}\u{00d7}", tenths.saturating_add(5) / 10));
    } else {
        format_into(out, format_args!("{}.{}\u{00d7}", tenths / 10, tenths % 10));
    }
}

fn write_bar_pct<'a>(out: &mut RenderBuffer<'a>, ms: u32, scale: u32) {
    let hundredths = scaled_time(ms, 10_000, 0, scale).max(50);
    format_into(out, format_args!("{}.{:02}", hundredths / 100, hundredths % 100));
}

fn write_bar_svg<'a>(out: &mut RenderBuffer<'a>, cls: &str, ms: u32, scale: u32, name: &str) {
    out.push_str("<svg class=\"sp-svg\" aria-hidden=\"true\"><g class=\"");
    out.push_str(cls);
    out.push_str("\"><rect data-bar=\"");
    out.push_str(name);
    out.push_str("\" x=\"0\" y=\"0\" width=\"");
    write_bar_pct(out, ms, scale);
    out.push_str("%\" height=\"100%\" /><rect class=\"sp-shade\" data-bar=\"");
    out.push_str(name);
    out.push_str("\" x=\"0\" y=\"67%\" width=\"");
    write_bar_pct(out, ms, scale);
    out.push_str("%\" height=\"33%\" /></g></svg>");
}

fn write_head_assets<'a>(out: &mut RenderBuffer<'a>, served: Served, title_fonts: bool) {
    if title_fonts {
        out.push_str("<link rel=\"preload\" href=\"");
        write_href(out, served, "/fonts/Jersey10-Regular-subset.woff2");
        out.push_str("\" as=\"font\" type=\"font/woff2\" crossorigin />\n");
        out.push_str("<link rel=\"preload\" href=\"");
        write_href(out, served, "/fonts/Jersey15-Regular-subset.woff2");
        out.push_str("\" as=\"font\" type=\"font/woff2\" media=\"(max-resolution: 1.49dppx)\" crossorigin />\n");
    }
    for font in [
        "/fonts/InterVariable-latin.woff2",
        "/fonts/BerkeleyMono-Variable.woff2",
        "/fonts/DepartureMono-Regular-subset.woff2",
    ] {
        out.push_str("<link rel=\"preload\" href=\"");
        write_href(out, served, font);
        out.push_str("\" as=\"font\" type=\"font/woff2\" crossorigin />\n");
    }
    out.push_str("<link rel=\"stylesheet\" href=\"");
    write_href(out, served, "/blaze-home.css");
    out.push_str("\" />\n");
}

// Keep the bundled artwork inline for CSS. Custom artwork is rendered in an
// image context, with no input bytes interpreted as HTML.
fn write_artwork<'a>(out: &mut RenderBuffer<'a>, svg: &str, bundled: &str) {
    if svg.trim() == bundled.trim() {
        out.push_str(bundled.trim());
    } else if !svg.is_empty() {
        out.push_str("<img alt=\"\" src=\"data:image/svg+xml,");
        for byte in svg.bytes() {
            format_into(out, format_args!("%{byte:02X}"));
        }
        out.push_str("\" />");
    }
}

fn write_bar<'a>(out: &mut RenderBuffer<'a>, served: Served, yc_svg: &str, is_charter: bool) {
    out.push_str("<header class=\"bar\"><div class=\"bar-left\"><a class=\"logo wordmark lnk\" href=\"");
    write_href(out, served, "/");
    out.push_str("\">");
    if is_charter {
        out.push_str("<picture class=\"logo-mark\"><source media=\"(prefers-color-scheme: light)\" srcset=\"");
        write_href(out, served, "/brand/lockup-light.png");
        out.push_str("\" /><img src=\"");
        write_href(out, served, "/brand/lockup-dark.png");
        out.push_str("\" width=\"56\" height=\"16\" alt=\"blaze\" decoding=\"async\" /></picture>");
    } else {
        out.push_str("<span class=\"logo-mark\"><img src=\"");
        write_href(out, served, "/brand/lockup-dark.png");
        out.push_str("\" width=\"56\" height=\"16\" alt=\"blaze\" decoding=\"async\" /></span>");
    }
    out.push_str("</a><span class=\"bar-by\"><span class=\"by-ix\"><span class=\"by-word\" aria-hidden=\"true\">by</span><a class=\"brand-ix lnk\" href=\"https://ix.dev\" aria-label=\"Indexable\" title=\"Indexable\">");
    out.push_str(IX_MARK_SVG);
    out.push_str("</a></span><span class=\"backed\"><a class=\"lnk\" href=\"https://www.ycombinator.com\" target=\"_blank\" rel=\"noopener noreferrer\"><span class=\"ico\" aria-hidden=\"true\">");
    write_artwork(out, yc_svg, include_str!("../../../blaze-site/assets/yc.svg"));
    out.push_str("</span>Backed by Y Combinator</a></span></span></div><nav class=\"bar-links\" aria-label=\"Primary\">");
    out.push_str("<a class=\"lnk hud-chip\" href=\"");
    write_href(out, served, "/paper.pdf");
    out.push_str("\">Paper</a><a class=\"lnk hud-chip");
    if is_charter {
        out.push_str(" lnk-here\" aria-current=\"page");
    }
    out.push_str("\" href=\"");
    write_href(out, served, "/charter");
    out.push_str("\">Charter</a><a class=\"lnk hud-chip\" href=\"");
    write_href(out, served, "/rfcs");
    out.push_str("\">RFCs</a><a class=\"lnk hud-chip\" href=\"https://github.com/indexable-inc/blaze\" target=\"_blank\" rel=\"noopener noreferrer\">GitHub<span class=\"chip-ext\" aria-hidden=\"true\">\u{2197}</span></a></nav></header>\n");
}

fn write_install_block<'a>(out: &mut RenderBuffer<'a>, served: Served, where_tag: &str) {
    out.push_str("<div class=\"install\" data-os=\"unix\"><div class=\"install-os\" role=\"tablist\" aria-label=\"Install platform\">");
    format_into(out, format_args!(
        "<button type=\"button\" class=\"os-tab\" role=\"tab\" aria-selected=\"true\" data-os-pick=\"unix\" data-cmd=\"{INSTALL_UNIX}\" data-prompt=\"$ \" data-done=\"Copied\" data-track=\"install-os-unix-{where_tag}\">macOS / Linux</button>"
    ));
    format_into(out, format_args!(
        "<button type=\"button\" class=\"os-tab\" role=\"tab\" aria-selected=\"false\" data-os-pick=\"windows\" data-cmd=\"{INSTALL_WIN}\" data-prompt=\"&gt; \" data-done=\"Copied\" data-track=\"install-os-windows-{where_tag}\">Windows <span class=\"os-note\">(experimental)</span></button></div>"
    ));
    format_into(out, format_args!(
        "<code class=\"cmd\" role=\"button\" tabindex=\"0\" data-copy=\"{INSTALL_UNIX}\" data-track=\"copy-install-{where_tag}\"><span class=\"cmd-text\"><span class=\"cmd-prompt\" aria-hidden=\"true\">$ </span><span class=\"cmd-line\">{INSTALL_UNIX}</span></span><span class=\"cmd-hint\" aria-hidden=\"true\"><kbd class=\"cmd-key\">C</kbd>"
    ));
    write_px(out, "px-copy", 16, 18, "cmd-mark");
    out.push_str("<span class=\"cmd-label\">Copy</span></span><span class=\"cmd-done\" aria-hidden=\"true\">Copied</span></code><span class=\"sr\" role=\"status\" data-cmd-said></span>");
    out.push_str("<a class=\"repo\" href=\"https://github.com/indexable-inc/blaze\" target=\"_blank\" rel=\"noopener noreferrer\" data-gh-endpoint=\"");
    write_href(out, served, "/github.json");
    out.push_str("\"><span class=\"repo-name\">indexable-inc/blaze on GitHub</span><span class=\"repo-stars\">");
    write_px(out, "px-star", 18, 18, "repo-star");
    out.push_str("<span data-gh-stars>3,131</span><span class=\"sr\"> stars</span></span></a></div>\n");
}

fn write_film_json<'a>(sw: &SiteWorld<'a>, out: &mut RenderBuffer<'a>) -> Result<(), SiteGenError> {
    out.push_str("{\"chapters\":[");
    let mut separator = "";
    for &ch_ent in sw.world.parent_children_slice(sw.film_root) {
        let Some(ch) = sw.world.get::<FilmChapter>(ch_ent)? else { continue };
        if !ch.seconds.is_finite() {
            return Err(SiteGenError::InvalidData { what: "non-finite chapter duration" });
        }
        out.push_str(separator);
        separator = ",";
        out.push_str("{\"id\":");
        push_json_str(out, ch.id);
        out.push_str(",\"title\":");
        push_json_str(out, ch.title);
        out.push_str(",\"scene\":");
        push_json_str(out, ch.scene.as_str());
        format_into(out, format_args!(",\"seconds\":{},\"beats\":[", ch.seconds));
        let mut has_beats = false;
        for &kid in sw.world.parent_children_slice(ch_ent) {
            if let Some(beat) = sw.world.get::<FilmBeat>(kid)? {
                if !beat.from.is_finite() || !beat.to.is_finite() {
                    return Err(SiteGenError::InvalidData { what: "non-finite beat time" });
                }
                if has_beats {
                    out.push(',');
                }
                has_beats = true;
                out.push_str("{\"text\":");
                push_json_str(out, beat.text);
                format_into(out, format_args!(",\"from\":{},\"to\":{}", beat.from, beat.to));
                if beat.card {
                    out.push_str(",\"card\":true");
                }
                out.push('}');
            }
        }
        out.push_str("],\"nums\":{");
        let mut has_numbers = false;
        for &kid in sw.world.parent_children_slice(ch_ent) {
            if let Some(num) = sw.world.get::<FilmNum>(kid)? {
                if has_numbers {
                    out.push(',');
                }
                has_numbers = true;
                if !num.value.is_finite() {
                    return Err(SiteGenError::InvalidData { what: "non-finite film number" });
                }
                push_json_str(out, num.key);
                format_into(out, format_args!(":{}", num.value));
            }
        }
        out.push_str("},\"texts\":{");
        let mut has_text = false;
        for &kid in sw.world.parent_children_slice(ch_ent) {
            if let Some(txt) = sw.world.get::<FilmText>(kid)? {
                if has_text {
                    out.push(',');
                }
                has_text = true;
                push_json_str(out, txt.key);
                out.push(':');
                push_json_str(out, txt.text);
            }
        }
        out.push_str("}}");
    }
    out.push_str("]}");
    Ok(())
}

/// Render `/` (`dist/index.html`) directly from Blaze + `blaze-ecs`.
pub(crate) fn render_home<'a>(
    sw: &SiteWorld<'a>,
    served: Served,
    inputs: &BuildInputs<'_>,
    alloc: Alloc<'a>,
) -> Result<RenderBuffer<'a>, SiteGenError> {
    let mut doc = HtmlDoc::new_in(32 * 1024, alloc);
    let page_title = "blaze: the Rust compiler built for AI agents";
    let desc = "blaze rebuilds your edits in milliseconds, so an agent can check every change it makes. It is a drop-in: your existing Rust projects work unchanged.";

    doc.raw("<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\" />\n")
        .meta("viewport", "width=device-width, initial-scale=1")
        .meta("color-scheme", "light dark")
        .meta("theme-color", "#121713")
        .raw("<title>")
        .text(page_title)
        .raw("</title>\n<link rel=\"icon\" href=\"");
    write_href(&mut doc.buf, served, "/brand/favicon.ico");
    doc.raw("\" sizes=\"16x16 32x32 48x48\" />\n<link rel=\"icon\" type=\"image/svg+xml\" href=\"");
    write_href(&mut doc.buf, served, "/brand/icon.svg");
    doc.raw("\" />\n");
    doc.meta("description", desc)
        .meta("twitter:card", "summary_large_image")
        .meta_prop("og:type", "website")
        .meta_prop("og:site_name", "blaze")
        .meta_prop("og:title", page_title)
        .meta_prop("og:description", desc);
    if !served.origin.is_empty() {
        let origin = served.origin;
        doc.raw("<link rel=\"canonical\" href=\"").text(origin).text(served.base)
            .raw("/\" />\n<meta property=\"og:url\" content=\"").text(origin).text(served.base)
            .raw("/\" />\n<meta property=\"og:image\" content=\"").text(origin).text(served.base)
            .raw("/og.png\" />\n");
    }
    doc.raw("<link rel=\"preload\" href=\"");
    write_href(&mut doc.buf, served, "/brand/first-fire-phone.webp");
    doc.raw("\" as=\"image\" type=\"image/webp\" media=\"(max-width: 700px)\" fetchpriority=\"high\" />\n<link rel=\"preload\" href=\"");
    write_href(&mut doc.buf, served, "/brand/first-fire.webp");
    doc.raw("\" as=\"image\" type=\"image/webp\" media=\"not all and (max-width: 700px)\" fetchpriority=\"high\" />\n");
    write_head_assets(&mut doc.buf, served, true);
    doc.script_module_shim(served, "/blaze_shim.js", "/blaze_site.wasm");
    doc.raw("</head>\n<body class=\"home\">\n");
    write_defs(&mut doc.buf);

    doc.raw("<main class=\"page-home\" data-events=\"");
    write_href(&mut doc.buf, served, "/e");
    doc.raw("\">\n");

    // Hero
    doc.raw("<section class=\"hero machine\" id=\"top\">\n");
    write_bar(&mut doc.buf, served, inputs.yc_svg, false);
    doc.raw("<figure class=\"print\"><picture class=\"print-still\"><source media=\"(max-width: 700px)\" srcset=\"");
    write_href(&mut doc.buf, served, "/brand/first-fire-phone.webp");
    doc.raw("\" width=\"400\" height=\"500\" /><img src=\"");
    write_href(&mut doc.buf, served, "/brand/first-fire.webp");
    doc.raw("\" width=\"1200\" height=\"675\" fetchpriority=\"high\" alt=\"An isometric pixel-art clearing with a robot at a terminal wired to a furnace-engine and a flame-tailed fox.\" /></picture><canvas class=\"print-live\" aria-hidden=\"true\"></canvas><span class=\"print-shade\" aria-hidden=\"true\"></span></figure>\n");
    write_dither(&mut doc.buf, "dither-hero", "page");
    doc.raw("<div class=\"hero-words\"><h1 class=\"title\"><span>The Rust compiler built for AI agents.</span></h1><p class=\"hero-sub\">");
    doc.text(desc);
    doc.raw("</p><div class=\"hero-dock\">");
    write_install_block(&mut doc.buf, served, "top");
    doc.raw("<nav class=\"paths\" aria-label=\"Start here\"><a class=\"path path-on\" href=\"#drop-in\">");
    write_px(&mut doc.buf, "px-play", 10, 18, "path-cur");
    doc.raw("I write Rust</a><a class=\"path\" href=\"#why\">");
    write_px(&mut doc.buf, "px-play", 10, 18, "path-cur");
    doc.raw("I write Python, Go or TypeScript</a></nav></div></div></section>\n");

    // Scoreboard
    doc.raw("<div class=\"page\">\n<section class=\"score\" id=\"proof\" aria-labelledby=\"proof-heading\"><header class=\"score-head\"><p class=\"score-tag\"><span class=\"tag\"><span class=\"tag-text\">Instant</span><a class=\"lnk sup\" href=\"#note-1\" data-tip=\"note-1\" aria-label=\"Footnote 1\">1</a></span></p><h2 class=\"view-title score-claim\" id=\"proof-heading\"><span class=\"claim-x\">19\u{00d7}<span class=\"claim-to\"> to </span>83\u{00d7}</span> <span class=\"claim-w\">faster rebuilds than cargo.</span></h2></header>");
    doc.raw("<div class=\"board machine\" data-score data-first=\"ripgrep\"><p class=\"board-top\"><span class=\"board-title\">Rebuild after one edit</span><span class=\"chart-key\"><span class=\"key key-c\" aria-hidden=\"true\"></span>cargo<span class=\"key key-b\" aria-hidden=\"true\"></span>blaze</span></p>");
    doc.raw("<p class=\"pick-head\" aria-hidden=\"true\"><span></span><span>Project</span><span>One scale: the track is 22.8 s</span><span class=\"ph-r\">cargo</span><span class=\"ph-r\">blaze</span><span class=\"ph-r\">faster</span></p><div class=\"picks\" role=\"group\" aria-label=\"Projects\">");
    let scale = 22_810u32;
    for row in SPEED_ROWS {
        format_into(&mut doc.buf, format_args!(
            "<button type=\"button\" class=\"pick\" data-pick=\"{}\" data-cargo-ms=\"{}\" data-blaze-ms=\"{}\" aria-pressed=\"false\">",
            row.label, row.cargo_ms, row.blaze_ms
        ));
        write_px(&mut doc.buf, "px-play", 10, 18, "pick-cur");
        format_into(&mut doc.buf, format_args!(
            "<span class=\"pick-name\">{}<span class=\"pick-kind\">{}</span></span><span class=\"pick-bars\">",
            row.label, row.note
        ));
        write_bar_svg(&mut doc.buf, "sp-cargo", row.cargo_ms, scale, "cargo");
        write_bar_svg(&mut doc.buf, "sp-blaze", row.blaze_ms, scale, "blaze");
        doc.raw("</span><span class=\"pick-c\"><span data-v=\"cargo\">");
        write_fmt_ms(&mut doc.buf, row.cargo_ms);
        doc.raw("</span></span><span class=\"pick-b\"><span data-v=\"blaze\">");
        write_fmt_ms(&mut doc.buf, row.blaze_ms);
        doc.raw("</span></span><span class=\"pick-x\">");
        write_fmt_ratio(&mut doc.buf, row.cargo_ms, row.blaze_ms);
        doc.raw("</span></button>");
    }
    doc.raw("</div><div class=\"board-run\"><button type=\"button\" class=\"run-btn\" data-run>");
    write_px(&mut doc.buf, "px-play", 10, 18, "run-ico");
    doc.raw("<span data-run-label>Run it</span></button></div></div></section>\n");
    doc.raw("<p class=\"note\" id=\"note-1\"><span class=\"sup\">1</span> Not instant. Really f<span class=\"scramble\" aria-hidden=\"true\">****</span><span class=\"sr\">ucki</span>ng fast.</p>\n");

    // Manual header + 7-entry contents tray
    doc.raw("<header class=\"series\" id=\"views\"><div class=\"series-head\"><div><p class=\"hud\" aria-hidden=\"true\">Contents</p><p class=\"series-title\">The blaze manual</p></div><img class=\"fox fox-sit\" src=\"");
    write_href(&mut doc.buf, served, "/brand/fox-sit.svg");
    doc.raw("\" width=\"96\" height=\"96\" alt=\"\" /></div><nav class=\"contents\" aria-label=\"The seven entries\">");
    for &(id, no, label, next) in &[
        ("instant", "01", "Instant", false),
        ("drop-in", "02", "Drop-in", false),
        ("why", "03", "Why Rust", false),
        ("disk", "04", "Disk and sandbox", false),
        ("opt-in", "05", "Opt-in", false),
        ("verified", "06", "Proofs", true),
        ("gpu", "07", "GPUs", true),
    ] {
        format_into(&mut doc.buf, format_args!(
            "<a class=\"ci{}\" href=\"#{id}\"><span class=\"ci-no\" aria-hidden=\"true\">{no}</span><span class=\"ci-label\">{label}</span>",
            if next { " ci-next" } else { "" }
        ));
        write_px(&mut doc.buf, "px-play", 5, 9, "ci-go");
        doc.raw("</a>");
    }
    doc.raw("</nav></header>\n");

    // Manual sections 01..05
    write_manual_sections(&mut doc.buf, served);

    // Coming next 06..07
    doc.raw("<section class=\"next\" id=\"next\" aria-labelledby=\"next-heading\"><header class=\"next-head\"><h2 class=\"group-title\" id=\"next-heading\">");
    write_px(&mut doc.buf, "px-sprout", 36, 32, "sprout");
    doc.raw("Coming next</h2><p class=\"group-line\"><span class=\"tag tag-next\">Not ready</span>Started, and not yet ready to rely on.</p></header><div class=\"next-cards\">");
    doc.raw("<article class=\"ncard view-next\" id=\"verified\"><div class=\"ncard-in\"><p class=\"view-head\"><span class=\"view-no\" aria-hidden=\"true\">06</span><span class=\"tag\">Proofs</span></p><h3 class=\"view-title ncard-title\"><a class=\"lnk\" href=\"#verified\">Proofs checked inside the compiler.</a></h3><p class=\"view-lede\">blaze embeds the Lean 4 proof checker, so proofs about your code are checked as part of the build.</p></div></article>");
    doc.raw("<article class=\"ncard view-next\" id=\"gpu\"><div class=\"ncard-in\"><p class=\"view-head\"><span class=\"view-no\" aria-hidden=\"true\">07</span><span class=\"tag\">GPUs</span></p><h3 class=\"view-title ncard-title\"><a class=\"lnk\" href=\"#gpu\">One language, from CPU to GPU.</a></h3><p class=\"view-lede\">Write GPU kernels and shaders in plain Rust, next to the rest of your app.</p></div></article>");
    doc.raw("</div></section>\n</div>\n");

    // Ending & founder note
    doc.raw("<section class=\"ending machine\" id=\"install\" aria-labelledby=\"install-heading\">");
    write_dither(&mut doc.buf, "dither-end", "page");
    doc.raw("<picture class=\"ending-still\"><source media=\"(max-width: 700px)\" srcset=\"");
    write_href(&mut doc.buf, served, "/brand/first-fire-night-phone.webp");
    doc.raw("\" width=\"400\" height=\"500\" /><img src=\"");
    write_href(&mut doc.buf, served, "/brand/first-fire-night.webp");
    doc.raw("\" width=\"1200\" height=\"675\" loading=\"lazy\" decoding=\"async\" alt=\"The clearing at night, fire lit.\" /></picture><span class=\"ending-shade\" aria-hidden=\"true\"></span><div class=\"ending-words\"><h2 class=\"title ending-title\" id=\"install-heading\">Install blaze</h2>");
    write_install_block(&mut doc.buf, served, "end");
    doc.raw("<div class=\"sign\" id=\"sign\"><div class=\"letter\"><p class=\"closing\">I hope you enjoy using blaze. If you have any thoughts, please reach out. I would love to work with your team.</p><div class=\"sig-row\"><div class=\"sig-svg\" aria-hidden=\"true\">");
    write_artwork(&mut doc.buf, inputs.signature_svg, include_str!("../../../blaze-site/assets/signature.svg"));
    doc.raw("</div>");
    write_px(&mut doc.buf, "px-flame", 48, 48, "flame flame-l");
    doc.raw("</div><p class=\"sign-line\">Andrew Gazelka, CEO of Indexable</p><p class=\"sign-contact\"><a class=\"lnk\" href=\"mailto:andrew@ix.dev\">andrew@ix.dev</a><a class=\"lnk\" href=\"https://x.com/andrewgazelka\" target=\"_blank\" rel=\"noopener noreferrer\">@andrewgazelka on X</a></p></div></div></div></section>\n");

    // Night footer
    doc.raw("<footer class=\"footer footer-night machine\"><div class=\"footer-in\"><a class=\"logo foot-logo lnk\" href=\"#top\" aria-label=\"blaze: back to top\"><span class=\"logo-mark\"><img src=\"");
    write_href(&mut doc.buf, served, "/brand/lockup-dark.png");
    doc.raw("\" width=\"56\" height=\"16\" alt=\"\" loading=\"lazy\" decoding=\"async\" /></span></a><span class=\"footer-links\"><a class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/paper.pdf");
    doc.raw("\">Paper</a><a class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/charter");
    doc.raw("\">Charter</a><a class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/install");
    doc.raw("\">Install</a><a class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/rfcs");
    doc.raw("\">RFCs</a><a class=\"lnk\" href=\"https://github.com/indexable-inc/blaze\" target=\"_blank\" rel=\"noopener noreferrer\">GitHub</a></span><span class=\"footer-copy\">&copy; 2026 Indexable, Inc.</span></div></footer>\n</main>\n");

    doc.raw("<div class=\"tip-pop\" id=\"tip-pop\" hidden role=\"tooltip\"></div>\n<script type=\"application/json\" id=\"film-script\">");
    write_film_json(sw, &mut doc.buf)?;
    doc.raw("</script>\n</body>\n</html>\n");
    Ok(doc.finish()?)
}

fn write_manual_sections<'a>(out: &mut RenderBuffer<'a>, served: Served) {
    let entries: &[(&str, &str, &str, &str, &str, &[&str], Option<&str>)] = &[
        (
            "instant", "01", "Instant", "Rebuild only what changed.",
            "blaze tracks what every function and test depends on, so an edit recompiles and reruns only what it touched.",
            &[
                "<code class=\"chip\">blaze test</code> skips every test your edit cannot affect, so large suites answer in milliseconds.",
                "Dev builds stay fast with profiles saved across runs. Release builds are standalone native binaries.",
                "blaze owns every step from source to machine code.",
            ],
            Some("tapes"),
        ),
        (
            "drop-in", "02", "Drop-in", "Works on the Rust you already have.",
            "Point blaze at any Cargo workspace. Your crates, dependencies and flags work unchanged.",
            &[
                "<code class=\"chip\">blaze {build,run,test,check}</code> takes the same flags as Cargo.",
                "blaze already builds, checks, tests and ships itself, with no cargo or rustc.",
                "Open source under Apache-2.0, guided by a public Charter.",
            ],
            Some("crates"),
        ),
        (
            "why", "03", "Why Rust", "Rust catches the mistakes AI makes.",
            "Rust runs at native speed, and its compiler rejects whole classes of bugs before the code runs. blaze removes the wait, so one language can do everything.",
            &["<code class=\"chip\">blaze check</code> is a superset of Clippy, with short errors and auto-fixes."],
            None,
        ),
        (
            "disk", "04", "Disk and sandbox", "Small on disk. Sandboxed by default.",
            "Every checkout of a project shares one build store that cleans itself, in place of a full <code class=\"chip\">target/</code> folder each.",
            &[
                "Build scripts and proc macros run in a sandbox: no access to your files, the OS or the network.",
                "Deterministic simulation replays a whole test run from one seed, so a failure reproduces every time.",
            ],
            Some("barrels"),
        ),
        (
            "opt-in", "05", "Opt-in", "Opt in to more, one piece at a time.",
            "Standard Rust keeps working. When you want stricter checks or a bigger library, add them where you need them.",
            &[
                "Types that catch more: linear types, value ranges (<code class=\"chip\">u32 is 0..=100</code>) and union errors (<code class=\"chip\">ErrA | ErrB</code>).",
                "One library, <code class=\"chip\">bstd</code>, for HTTP/3, CLIs, UI, data formats and post-quantum crypto, next to <code class=\"chip\">std</code>.",
                "Programs name what they may touch. This one can print and read one folder, nothing else.",
            ],
            Some("terminal"),
        ),
    ];

    for &(id, no, label, title, lede, points, art) in entries {
        format_into(out, format_args!(
            "<section class=\"view\" id=\"{id}\"><div class=\"view-text\"><p class=\"view-head\"><span class=\"view-no\" aria-hidden=\"true\">{no}</span><span class=\"view-meta\"><span class=\"tag\"><span class=\"tag-text\">{label}</span></span></span></p><h2 class=\"view-title\"><a class=\"lnk\" href=\"#{id}\">{title}</a></h2><p class=\"view-lede\">{lede}</p><ul class=\"view-points\">"
        ));
        for &pt in points {
            format_into(out, format_args!("<li>{pt}</li>"));
        }
        out.push_str("</ul></div><div class=\"view-fig\">");
        if let Some(name) = art {
            out.push_str("<picture class=\"art\"><source media=\"(prefers-color-scheme: dark)\" srcset=\"");
            write_href(out, served, "/brand/world/");
            out.push_str(name);
            out.push_str("-night.webp\" /><img src=\"");
            write_href(out, served, "/brand/world/");
            out.push_str(name);
            out.push_str("-day.webp\" width=\"1480\" height=\"520\" alt=\"\" loading=\"lazy\" decoding=\"async\" /></picture>");
        }
        if id == "opt-in" {
            out.push_str("<figure class=\"plate screen code-card\"><pre><code><span class=\"c-kw\">fn</span> main(out: <span class=\"c-ty\">Out</span>, dir: <span class=\"c-ty\">Dir</span>&lt;<span class=\"c-ty\">ReadOnly</span>&gt;) {\n    <span class=\"c-cm\">// may print and read one folder</span>\n}</code></pre></figure>");
        }
        out.push_str("</div></section>\n");
    }
}

/// Render `/charter` (`dist/charter.html`) directly from the `blaze-ecs` `page_charter` entity.
pub(crate) fn render_charter<'a>(
    sw: &SiteWorld<'a>,
    served: Served,
    inputs: &BuildInputs<'_>,
    alloc: Alloc<'a>,
) -> Result<RenderBuffer<'a>, SiteGenError> {
    let desc = sw
        .world
        .get::<Description>(sw.page_charter)?
        .map(|d| d.text)
        .unwrap_or("The blaze engineering charter.");

    let mut doc = HtmlDoc::new_in(12 * 1024, alloc);
    doc.raw("<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\" />\n")
        .meta("viewport", "width=device-width, initial-scale=1")
        .meta("color-scheme", "light dark")
        .raw("<title>blaze Charter</title>\n")
        .meta("description", desc);
    write_head_assets(&mut doc.buf, served, false);
    doc.script_module_shim(served, "/blaze_shim.js", "/blaze_site.wasm");
    doc.raw("</head>\n<body class=\"charter\">\n");
    write_defs(&mut doc.buf);
    doc.raw("<main class=\"page page-doc\">\n");
    write_bar(&mut doc.buf, served, inputs.yc_svg, true);
    doc.raw("<section class=\"hero-charter\"><div class=\"charter-head\"><h1 class=\"title\">Charter</h1></div></section>\n<nav class=\"charter-toc\" aria-label=\"Charter sections\">");

    for &sec_ent in sw.world.parent_children_slice(sw.page_charter) {
        if let Some(Block::Section { id, title }) = sw.world.get::<Block>(sec_ent)? {
            let (num, name) = title.split_once(". ").unwrap_or(("", title));
            doc.raw("<a class=\"ctoc-item\" href=\"#");
            write_escaped(&mut doc.buf, id);
            doc.raw("\"><span class=\"ctoc-num\">");
            write_escaped(&mut doc.buf, num);
            doc.raw("</span><span>");
            write_escaped(&mut doc.buf, name);
            doc.raw("</span></a>");
        }
    }
    doc.raw("</nav>\n");

    let mut cites = crate::html::Citations::new(crate::world::ALL_REFS, alloc);
    for &sec_ent in sw.world.parent_children_slice(sw.page_charter) {
        if let Some(Block::Section { id, title }) = sw.world.get::<Block>(sec_ent)? {
            doc.raw("<section class=\"sec sec-prose\" id=\"");
            write_escaped(&mut doc.buf, id);
            doc.raw("\"><h2 class=\"sec-title\"><a class=\"lnk\" href=\"#");
            write_escaped(&mut doc.buf, id);
            doc.raw("\">");
            write_escaped(&mut doc.buf, title);
            doc.raw("</a></h2>");
            for &kid in sw.world.parent_children_slice(sec_ent) {
                if let Some(Block::Paragraph(body)) = sw.world.get::<Block>(kid)? {
                    doc.raw("<p class=\"charter-body\">");
                    crate::html::render_inline(body, served, &mut cites, &mut doc.buf)?;
                    doc.raw("</p>");
                }
            }
            doc.raw("</section>\n");
        }
    }

    doc.raw("<footer class=\"footer\">");
    write_dither(&mut doc.buf, "dither-foot", "moss");
    doc.raw("<span class=\"footer-links\"><a class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/");
    doc.raw("\">\u{2190} blaze</a><a class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/paper.pdf");
    doc.raw("\">Paper</a></span><span class=\"footer-copy\">&copy; 2026 Indexable, Inc.</span></footer>\n</main>\n</body>\n</html>\n");

    Ok(doc.finish()?)
}
