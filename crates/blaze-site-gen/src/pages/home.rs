//! Pure Blaze HTML renderer for `/` (`index.html`) and `/charter` (`charter.html`).
//!
//! Replaces `site/gen/home.ts` and `site/gen/film.ts` cleanly using `SiteWorld` (`blaze-ecs`)
//! and typed HTML builders.

mod one_edit;

use blaze_own::text::format_into;
use blaze_own::{Alloc, FixedString};

use super::push_json_str;
use crate::html::{HtmlDoc, write_escaped, write_href};
use crate::schema::{Block, Description, FilmBeat, FilmChapter, FilmNum, FilmText, Served};
use crate::world::SiteWorld;
use crate::{BuildInputs, RenderBuffer, SiteGenError};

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

const HELIX: SpeedRow = SpeedRow { label: "helix", note: "Code editor", cargo_ms: 6_840, blaze_ms: 82 };
const SPEED_ROWS: &[SpeedRow] = &[
    HELIX,
    SpeedRow { label: "just", note: "Task runner", cargo_ms: 1_510, blaze_ms: 43 },
    SpeedRow { label: "bevy", note: "3D game engine", cargo_ms: 22_810, blaze_ms: 884 },
    SpeedRow { label: "nushell", note: "Shell", cargo_ms: 7_200, blaze_ms: 323 },
    SpeedRow { label: "bun", note: "JS runtime", cargo_ms: 10_630, blaze_ms: 486 },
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
            while let Some(&pixel) = bytes.get(x) {
                if pixel != ch {
                    x += 1;
                    continue;
                }
                let mut w = 1usize;
                while bytes.get(x + w) == Some(&ch) {
                    w += 1;
                }
                format_into(out, format_args!("M{x} {y}h{w}v1h-{w}z"));
                x += w;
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
    out.push_str(r##"<linearGradient id="fire-bar"><stop stop-color="var(--amber)"/><stop offset=".55" stop-color="var(--copper)"/><stop offset="1" stop-color="#c64c24"/></linearGradient>"##);
    write_dither_pattern(out, "dither-moss", "dz-moss");
    write_dither_pattern(out, "dither-page", "dz-page");
    write_dither_pattern(out, "dither-night", "dz-night");
    out.push_str("<symbol id=\"px-flame\" viewBox=\"0 0 16 16\">");
    write_pixel_paths(out, DEFAULT_FLAME, &[(b'k', "pf-k"), (b'r', "pf-a"), (b'o', "pf-b"), (b'y', "pf-c"), (b'w', "pf-w")]);
    out.push_str("</symbol><symbol id=\"px-play\" viewBox=\"0 0 5 9\">");
    write_pixel_paths(out, PLAY_PX, &[(b'a', "pm")]);
    out.push_str("</symbol><symbol id=\"px-star\" viewBox=\"0 0 9 9\">");
    write_pixel_paths(out, STAR_PX, &[(b'a', "pm")]);
    out.push_str("</symbol><symbol id=\"px-copy\" viewBox=\"0 0 8 9\">");
    write_pixel_paths(out, SHEETS_PX, &[(b'a', "pm")]);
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

fn write_fmt_ms<'a>(out: &mut RenderBuffer<'a>, ms: u32) {
    if ms >= 1_000 {
        let hundredths = (ms + 5) / 10;
        format_into(out, format_args!("{}.{:02} s", hundredths / 100, hundredths % 100));
    } else {
        format_into(out, format_args!("{ms} ms"));
    }
}

fn speedup(row: &SpeedRow) -> u32 {
    (row.cargo_ms + row.blaze_ms / 2) / row.blaze_ms
}

fn write_speedup(out: &mut RenderBuffer<'_>, ratio: u32) {
    format_into(out, format_args!("{ratio}×"));
}

fn write_bar_pct<'a>(out: &mut RenderBuffer<'a>, ms: u32, scale: u32) {
    let hundredths = ((u64::from(ms) * 10_000) / u64::from(scale.max(1))).max(50);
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

/// On scene artwork the lettering is always cream. Reading pages follow the OS theme.
pub(super) fn write_wordmark<'a>(out: &mut RenderBuffer<'a>, served: Served, themed: bool) {
    let mark = crate::world::WORDMARK;
    out.push_str("<picture class=\"logo-mark\">");
    if themed {
        out.push_str("<source media=\"(prefers-color-scheme: light) and (prefers-reduced-motion: reduce)\" srcset=\"");
        write_href(out, served, "/brand/fire/still-light.svg");
        out.push_str("\" /><source media=\"(prefers-color-scheme: light)\" srcset=\"");
        write_href(out, served, mark.light);
        out.push_str("\" />");
    }
    out.push_str("<source media=\"(prefers-reduced-motion: reduce)\" srcset=\"");
    write_href(out, served, "/brand/fire/still-dark.svg");
    out.push_str("\" /><img src=\"");
    write_href(out, served, mark.dark);
    format_into(out, format_args!("\" width=\"{}\" height=\"{}\" alt=\"blaze\" /></picture>", mark.width, mark.height));
}

fn write_bar<'a>(out: &mut RenderBuffer<'a>, served: Served, is_charter: bool) {
    out.push_str("<header class=\"bar\"><div class=\"bar-left\"><a class=\"logo wordmark lnk\" href=\"");
    write_href(out, served, "/");
    out.push_str("\">");
    write_wordmark(out, served, is_charter);
    out.push_str("</a><span class=\"bar-by\"><a class=\"lnk\" href=\"https://www.ycombinator.com\" target=\"_blank\" rel=\"noopener noreferrer\"><img src=\"");
    write_href(out, served, "/brand/yc.svg");
    out.push_str("\" width=\"18\" height=\"18\" alt=\"\" />Backed by Y Combinator</a></span></div><nav class=\"bar-links\" aria-label=\"Primary\">");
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
    format_into(out, format_args!("<button type=\"button\" class=\"os-tab\" role=\"tab\" aria-selected=\"true\" data-os-pick=\"unix\" data-cmd=\"{INSTALL_UNIX}\" data-prompt=\"$ \" data-done=\"Copied\" data-track=\"install-os-unix-{where_tag}\">macOS / Linux</button>"
    ));
    format_into(out, format_args!("<button type=\"button\" class=\"os-tab\" role=\"tab\" aria-selected=\"false\" data-os-pick=\"windows\" data-cmd=\"{INSTALL_WIN}\" data-prompt=\"&gt; \" data-done=\"Copied\" data-track=\"install-os-windows-{where_tag}\">Windows <span class=\"os-note\">(experimental)</span></button></div>"
    ));
    format_into(out, format_args!("<code class=\"cmd\" data-copy=\"{INSTALL_UNIX}\" data-track=\"copy-install-{where_tag}\"><span class=\"cmd-text\"><span class=\"cmd-prompt\" aria-hidden=\"true\">$ </span><span class=\"cmd-line\">{INSTALL_UNIX}</span></span><button type=\"button\" class=\"cmd-hint\" aria-label=\"Copy install command\">"
    ));
    write_px(out, "px-copy", 16, 18, "cmd-mark");
    out.push_str("<span class=\"cmd-label\">Copy</span></button><span class=\"cmd-done\" aria-hidden=\"true\">Copied</span></code><span class=\"sr\" role=\"status\" data-cmd-said></span>");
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
        let mut bi = 0usize;
        for &kid in sw.world.parent_children_slice(ch_ent) {
            if let Some(beat) = sw.world.get::<FilmBeat>(kid)? {
                if !beat.from.is_finite() || !beat.to.is_finite() {
                    return Err(SiteGenError::InvalidData { what: "non-finite beat time" });
                }
                if bi > 0 {
                    out.push(',');
                }
                bi += 1;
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
        let mut ni = 0usize;
        for &kid in sw.world.parent_children_slice(ch_ent) {
            if let Some(num) = sw.world.get::<FilmNum>(kid)? {
                if ni > 0 {
                    out.push(',');
                }
                ni += 1;
                if !num.value.is_finite() {
                    return Err(SiteGenError::InvalidData { what: "non-finite film number" });
                }
                push_json_str(out, num.key);
                format_into(out, format_args!(":{}", num.value));
            }
        }
        out.push_str("},\"texts\":{");
        let mut ti = 0usize;
        for &kid in sw.world.parent_children_slice(ch_ent) {
            if let Some(txt) = sw.world.get::<FilmText>(kid)? {
                if ti > 0 {
                    out.push(',');
                }
                ti += 1;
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
    let page_title = "blaze: the Rust compiler built for AI agents";
    let mut min_speedup = u32::MAX;
    let mut max_speedup = 0;
    let mut max_ms = 0;
    for row in SPEED_ROWS {
        let ratio = speedup(row);
        min_speedup = min_speedup.min(ratio);
        max_speedup = max_speedup.max(ratio);
        max_ms = max_ms.max(row.cargo_ms);
    }
    let mut description = FixedString::<128>::new();
    format_into(&mut description, format_args!("Across six projects, median warm rebuilds were {min_speedup}× to {max_speedup}× faster with Blaze than with Cargo."));
    let desc = description.text().map_err(|_| SiteGenError::InvalidData { what: "homepage description exceeds 128 bytes" })?;
    let mut doc = HtmlDoc::new_in(32 * 1024, alloc);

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
        .meta("twitter:title", page_title)
        .meta("twitter:description", desc)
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
    doc.raw("<script type=\"module\" src=\"");
    write_href(&mut doc.buf, served, "/first-fire.js");
    doc.raw("\"></script>\n</head>\n<body class=\"home\">\n");
    write_defs(&mut doc.buf);

    doc.raw("<main class=\"page-home\" data-events=\"");
    write_href(&mut doc.buf, served, "/e");
    doc.raw("\">\n");

    // Hero
    doc.raw("<section class=\"hero machine\" id=\"top\">\n");
    write_bar(&mut doc.buf, served, false);
    doc.raw("<figure class=\"print\"><picture class=\"print-still\"><source media=\"(max-width: 700px)\" srcset=\"");
    write_href(&mut doc.buf, served, "/brand/first-fire-phone.webp");
    doc.raw("\" width=\"400\" height=\"500\" /><img src=\"");
    write_href(&mut doc.buf, served, "/brand/first-fire.webp");
    doc.raw("\" width=\"1200\" height=\"675\" fetchpriority=\"high\" alt=\"An isometric pixel-art clearing with a robot at a terminal wired to a furnace-engine and a flame-tailed fox.\" /></picture><canvas class=\"print-live\" aria-hidden=\"true\"></canvas><span class=\"print-shade\" aria-hidden=\"true\"></span></figure>\n");
    doc.raw(r#"<button type="button" class="print-sound" aria-pressed="false" aria-label="Scene sound"><svg width="18" height="18" viewBox="0 0 12 12" aria-hidden="true" fill="currentColor" shape-rendering="crispEdges"><path d="M0 4h2V3h1V2h1V1h2v10H4v-1H3V9H2V8H0z"/><path class="muted" d="M7 4h1v1H7zm3 0h1v1h-1zM8 5h2v2H8zM7 7h1v1H7zm3 0h1v1h-1z"/><path class="audible" d="M7 4h1v4H7zM9 2h1v1H9zm1 1h1v1h-1zm1 1h1v4h-1zm-1 4h1v1h-1zM9 9h1v1H9z"/></svg>Sound</button>"#);
    write_dither(&mut doc.buf, "dither-hero", "page");
    doc.raw("<div class=\"hero-words\"><h1 class=\"title\"><span>The Rust compiler built for AI agents.</span></h1><p class=\"hero-sub\">");
    doc.raw("Across six projects, median warm rebuilds were <a href=\"#proof\">");
    write_speedup(&mut doc.buf, min_speedup);
    doc.raw(" to ");
    write_speedup(&mut doc.buf, max_speedup);
    doc.raw(" faster</a> with Blaze than with Cargo.</p><div class=\"hero-dock\">");
    write_install_block(&mut doc.buf, served, "top");
    doc.raw("<nav class=\"paths\" aria-label=\"Start here\"><a class=\"path\" href=\"#instant\">");
    write_px(&mut doc.buf, "px-play", 10, 18, "path-cur");
    doc.raw("I write Rust</a><a class=\"path\" href=\"#why\">");
    write_px(&mut doc.buf, "px-play", 10, 18, "path-cur");
    doc.raw("I write Python, Go or TypeScript</a></nav></div></div></section>\n");

    doc.raw("<div class=\"page\">\n");

    one_edit::write(&mut doc.buf);

    // Scoreboard
    doc.raw("<section class=\"score\" id=\"proof\" aria-labelledby=\"proof-heading\"><header class=\"score-head\"><h2 class=\"view-title score-claim\" id=\"proof-heading\">How fast is a <span>one-function</span> edit?</h2><p class=\"score-example\">We added an unused local variable to one function in each of six projects. With warm caches, Blaze’s median speedup over Cargo was <strong>");
    write_speedup(&mut doc.buf, min_speedup);
    doc.raw(" to ");
    write_speedup(&mut doc.buf, max_speedup);
    doc.raw("</strong>.</p></header>");
    doc.raw("<div class=\"board machine\" data-score data-first=\"");
    doc.raw(HELIX.label);
    doc.raw("\"><p class=\"pick-head\" aria-hidden=\"true\"><span>Project</span><span class=\"ph-r\">Cargo</span><span class=\"ph-r\">Blaze</span><span class=\"board-title\">Speedup over Cargo</span></p><div class=\"picks\" role=\"group\" aria-label=\"Projects\">");
    for row in SPEED_ROWS {
        let ratio = speedup(row);
        format_into(&mut doc.buf, format_args!("<button type=\"button\" class=\"pick\" disabled data-pick=\"{}\" data-cargo-ms=\"{}\" data-blaze-ms=\"{}\" aria-pressed=\"{}\" aria-label=\"Replay {}. Cargo ",
            row.label, row.cargo_ms, row.blaze_ms, row.label == HELIX.label, row.label
        ));
        // Keep the accessible name stable while the visible counters update each frame.
        write_fmt_ms(&mut doc.buf, row.cargo_ms);
        doc.raw(". Blaze ");
        write_fmt_ms(&mut doc.buf, row.blaze_ms);
        doc.raw(". ");
        write_speedup(&mut doc.buf, ratio);
        doc.raw(" faster.\">");
        write_px(&mut doc.buf, "px-play", 10, 18, "pick-cur");
        format_into(&mut doc.buf, format_args!("<span class=\"pick-name\" title=\"{}\">{}</span><span class=\"pick-bars\"><svg class=\"pick-speed\" aria-hidden=\"true\"><rect fill=\"url(#fire-bar)\" width=\"",
            row.note, row.label
        ));
        write_bar_pct(&mut doc.buf, ratio, max_speedup);
        doc.raw("%\" height=\"100%\"/></svg>");
        write_bar_svg(&mut doc.buf, "sp-cargo", row.cargo_ms, max_ms, "cargo");
        write_bar_svg(&mut doc.buf, "sp-blaze", row.blaze_ms, max_ms, "blaze");
        // Keep measured values intact when the user interrupts a replay by switching projects.
        doc.raw("</span><span class=\"pick-c\"><span class=\"sr\">Cargo </span><span class=\"pick-final\">");
        write_fmt_ms(&mut doc.buf, row.cargo_ms);
        doc.raw("</span><span data-v=\"cargo\"></span></span><span class=\"pick-b\"><span class=\"sr\">Blaze </span><span class=\"pick-final\">");
        write_fmt_ms(&mut doc.buf, row.blaze_ms);
        doc.raw("</span><span data-v=\"blaze\"></span></span><span class=\"pick-x\">");
        write_speedup(&mut doc.buf, ratio);
        doc.raw("</span></button>");
    }
    doc.raw("</div><div class=\"board-run\" hidden><button type=\"button\" class=\"run-btn\" data-run aria-describedby=\"replay-hint\">");
    write_px(&mut doc.buf, "px-play", 10, 18, "run-ico");
    doc.raw("<span data-run-label>Replay</span></button><span id=\"replay-hint\">Pick a project to replay its measured times.</span></div></div>");
    doc.raw("<p class=\"score-method\" id=\"note-1\">We compared Blaze v1 and Cargo on Linux ARM64 with 16 cores and the same linker in October 2026. We report medians of five edits per project, except for Bun, measured separately with three. <a href=\"https://github.com/indexable-inc/blaze/blob/fed1eb428d8848429721ba69e6be6044a98afc0b/docs/benchmarks.md#L36-L57\">Benchmark record</a> · <a href=\"");
    write_href(&mut doc.buf, served, "/paper.pdf");
    doc.raw("\">Read the paper (PDF)</a></p>");
    doc.raw("<details class=\"score-details\"><summary>What changed and how much the timings varied</summary><p>We added <code>let _bench_edit = 1u32;</code> inside each function. The edit left program behavior unchanged. Bevy used the Breakout example. Bun used the Rust executable with its C and C++ dependencies already built.</p><p>In Helix 25.07.1, we edited <code>main</code> in <code>helix-term/src/main.rs</code>. Blaze’s first rebuild needed a full link and took 57.535 s. The next four took 82, 82, 82 and 81 ms. Cargo took 6.798 to 6.845 s. <a href=\"https://github.com/indexable-inc/blaze/blob/fed1eb428d8848429721ba69e6be6044a98afc0b/docs/benchmarks/linux-aarch64.json#L7491-L7546\">Helix samples</a></p></details></section>\n");

    super::guide::write_guide(&mut doc.buf, served);
    super::guide::write_why(&mut doc.buf, served);
    super::guide::write_setup(&mut doc.buf, served);
    doc.raw("</div>\n");

    // Ending & founder note
    doc.raw("<section class=\"ending machine\" id=\"install\" aria-labelledby=\"install-heading\">");
    write_dither(&mut doc.buf, "dither-end", "page");
    doc.raw("<picture class=\"ending-still\"><source media=\"(max-width: 700px)\" srcset=\"");
    write_href(&mut doc.buf, served, "/brand/first-fire-night-phone.webp");
    doc.raw("\" width=\"400\" height=\"500\" /><img src=\"");
    write_href(&mut doc.buf, served, "/brand/first-fire-night.webp");
    doc.raw("\" width=\"1200\" height=\"675\" loading=\"lazy\" decoding=\"async\" alt=\"The clearing at night, fire lit.\" /></picture><span class=\"ending-shade\" aria-hidden=\"true\"></span><div class=\"ending-words\"><h2 class=\"title ending-title\" id=\"install-heading\">Try Blaze in your workspace.</h2>");
    write_install_block(&mut doc.buf, served, "end");
    doc.raw("<p class=\"mission\">We’re building Blaze so you can turn an idea into a working tool and put it to use on your agent’s next task.</p>");
    doc.raw("<div class=\"sign\" id=\"sign\"><div class=\"letter\" id=\"community-heading\"><p class=\"closing\">I hope you enjoy using blaze. If you have any thoughts, please reach out. I would love to work with your team.</p><div class=\"sig-row\"><div class=\"sig-svg\" aria-hidden=\"true\">");
    write_artwork(&mut doc.buf, inputs.signature_svg, include_str!("../../../blaze-site/assets/signature.svg"));
    doc.raw("</div>");
    write_px(&mut doc.buf, "px-flame", 48, 48, "flame flame-l");
    doc.raw("</div><p class=\"sign-line\">Andrew Gazelka, CEO of Indexable</p><p class=\"sign-contact\"><a class=\"lnk\" href=\"mailto:andrew@ix.dev\">andrew@ix.dev</a><a class=\"lnk\" href=\"https://x.com/andrewgazelka\" target=\"_blank\" rel=\"noopener noreferrer\">@andrewgazelka on X</a></p></div></div></div></section>\n");

    // Night footer
    doc.raw("<footer class=\"footer footer-night machine\"><div class=\"footer-in\"><a class=\"logo foot-logo lnk\" href=\"#top\" aria-label=\"blaze: back to top\">");
    write_wordmark(&mut doc.buf, served, false);
    doc.raw("</a><span class=\"footer-links\" id=\"next\"><a class=\"lnk\" href=\"https://ix.dev\">Indexable</a><a class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/paper.pdf");
    doc.raw("\">Paper</a><a class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/charter");
    doc.raw("\">Charter</a><a class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/install");
    doc.raw("\">Install guide</a><a id=\"opt-in\" class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/rfcs");
    doc.raw("\">RFCs</a><a id=\"verified\" class=\"lnk\" href=\"");
    write_href(&mut doc.buf, served, "/rfcs/lean");
    doc.raw("\">Proofs RFC</a><a id=\"gpu\" class=\"lnk\" href=\"https://github.com/indexable-inc/blaze/tree/main/docs/future/gpu\">GPU roadmap</a><a class=\"lnk\" href=\"https://github.com/indexable-inc/blaze\" target=\"_blank\" rel=\"noopener noreferrer\">GitHub</a></span><span class=\"footer-copy\">&copy; 2026 Indexable, Inc.</span></div></footer>\n</main>\n");

    doc.raw("<script type=\"application/json\" id=\"film-script\">");
    write_film_json(sw, &mut doc.buf)?;
    doc.raw("</script>\n</body>\n</html>\n");
    Ok(doc.finish()?)
}

/// Render `/charter` (`dist/charter.html`) directly from the `blaze-ecs` `page_charter` entity.
pub(crate) fn render_charter<'a>(
    sw: &SiteWorld<'a>,
    served: Served,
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
    write_bar(&mut doc.buf, served, true);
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
