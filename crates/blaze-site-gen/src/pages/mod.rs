//! Page & artifact orchestrator over `blaze-ecs` (`SiteWorld`).

#![expect(blaze::std_use, reason = "truncate_utf8 is a pure string operation from Blaze's std::safety")]

mod docs;
mod guide;
mod home;

use blaze_own::cap::Vec;
use blaze_own::text::format_into;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_sha256::Sha256;
use std::safety::truncate_utf8;

use crate::css;
use crate::html::{HtmlDoc, write_xml_escaped};
use crate::schema::{PageRoute, Served, Title};
use crate::world::SiteWorld;
use crate::{BuildInputs, GeneratedFile, RenderBuffer, SiteGenError};

/// The three illustrated guides share a navigation bar and their own styles.
/// Keep each page's file, canonical route and search title together.
const GUIDES: &[(&str, &str, &str, &str)] = &[
    ("/docs/", "docs/index.html", "Why we made Blaze", include_str!("docs/index.html")),
    ("/docs/language/", "docs/language/index.html", "Language features", include_str!("docs/language/index.html")),
    ("/docs/how-it-works/", "docs/how-it-works/index.html", "How it works", include_str!("docs/how-it-works/index.html")),
];
const PAGE_STYLES: &[(&str, &str)] = &[
    ("install-help.css", include_str!("install-help.css")),
    ("docs/docs.css", include_str!("docs/docs.css")),
    ("docs/syntax.css", include_str!("docs/syntax.css")),
    ("docs/how-it-works/diagrams.css", include_str!("docs/how-it-works/diagrams.css")),
];

/// Format the first `hex_len` lowercase hex characters of a SHA-256 digest.
pub(crate) fn sha256_hex_prefix<'a>(bytes: &[u8], hex_len: usize, alloc: Alloc<'a>) -> RenderBuffer<'a> {
    let digest = blaze_sha256::digest(bytes);
    let len = hex_len.min(64);
    let mut out = RenderBuffer::new_in(len, alloc);
    for (index, &b) in digest.iter().take(len / 2 + len % 2).enumerate() {
        for (half, digit) in [b >> 4, b & 0x0f].into_iter().enumerate() {
            if index * 2 + half == len {
                break;
            }
            out.push(char::from(if digit < 10 { b'0' + digit } else { b'a' + (digit - 10) }));
        }
    }
    out
}

fn push_text_file<'a>(
    files: &mut Vec<GeneratedFile>,
    rel_path: &'static str,
    content: RenderBuffer<'a>,
    is_gen_meta: bool,
    alloc: Alloc<'a>,
) -> Result<(), SiteGenError> {
    let file = GeneratedFile { rel_path, bytes: content.into_bytes()?, is_gen_meta };
    let pushed = with alloc = alloc { files.try_push(file) };
    if let Err(refused) = pushed {
        refused.value.drop_with(alloc);
        return Err(SiteGenError::Alloc(refused.why));
    }
    Ok(())
}

/// Render every HTML page, typed CSS stylesheet, JSON search index, sitemap, and `.gen/` metadata.
/// Release the result with `files.drop_with_alloc_elems(alloc)`.
pub fn render_all<'a>(
    sw: &SiteWorld<'a>,
    inputs: &BuildInputs<'_>,
    alloc: Alloc<'a>,
) -> Result<Vec<GeneratedFile>, SiteGenError> {
    let mut served = sw
        .world
        .get::<Served>(sw.site_root)?
        .copied()
        .unwrap_or(Served { origin: "https://ix.dev", base: "/blaze" });
    // Canonical, Open Graph and sitemap URLs concatenate these components.
    // Require an absolute web origin and a local mount path before joining.
    if !served.origin.is_empty() {
        let Some((scheme, host)) = served.origin.split_once("://") else {
            return Err(SiteGenError::InvalidData { what: "site origin" });
        };
        let host = host.trim_end_matches('/');
        if crate::href::safe_href(served.origin) != served.origin
            || !(scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https"))
            || host.is_empty() || host.contains(['/', '?', '#', '@', ' '])
        {
            return Err(SiteGenError::InvalidData { what: "site origin" });
        }
        served.origin = served.origin.trim_end_matches('/');
    }
    served.base = crate::html::mount_path(served.base)
        .ok_or(SiteGenError::InvalidData { what: "site base" })?;

    let storage = with alloc = alloc { Vec::try_with_capacity(24) }?;
    let mut files = LinearGuard::new(storage, move |v: Vec<GeneratedFile>| {
        v.drop_with_alloc_elems(alloc)
    });

    // 1. Generate styles and fingerprint the assets.
    let site_css = css::emit_site_css(alloc)?;
    let home_css = css::emit_home_css(alloc)?;
    let explore_css = css::emit_explore_css(alloc)?;
    let graph_css = css::emit_graph_css(alloc)?;

    // Compute deterministic build assets hash over generated CSS + WASM + JS shim
    let mut assets_hasher = Sha256::new();
    assets_hasher.update(site_css.as_str()?.as_bytes());
    assets_hasher.update(home_css.as_str()?.as_bytes());
    for &(_, style) in PAGE_STYLES {
        assets_hasher.update(style.as_bytes());
    }
    assets_hasher.update(inputs.shim_js_bytes);
    assets_hasher.update(inputs.wasm_bytes);
    let assets_digest = assets_hasher.finish();
    let assets_hex = sha256_hex_prefix(&assets_digest, 16, alloc);

    push_text_file(&mut files, "site.css", site_css, false, alloc)?;
    push_text_file(&mut files, "blaze-home.css", home_css, false, alloc)?;
    push_text_file(&mut files, "explore/explore.css", explore_css, false, alloc)?;
    push_text_file(&mut files, "graph/graph.css", graph_css, false, alloc)?;

    // 2. Render all pages from `blaze-ecs` entities + accumulate search index entries
    let mut search_json = RenderBuffer::new_in(16 * 1024, alloc);
    search_json.push('[');
    let mut search_count = 0usize;

    for page_ent in sw.all_pages() {
        let route = sw
            .world
            .get::<PageRoute>(page_ent)?
            .copied()
            .ok_or(SiteGenError::MissingEntity { path: "PageRoute" })?;
        if !route.url.starts_with('/') || crate::html::mount_path(route.url).is_none() {
            return Err(SiteGenError::InvalidData { what: "page route" });
        }
        if !crate::html::site_file(route.file) {
            return Err(SiteGenError::InvalidData { what: "page output file" });
        }
        let title = sw
            .world
            .get::<Title>(page_ent)?
            .copied()
            .map(|t| t.text)
            .unwrap_or(route.url);

        let html = if page_ent == sw.page_index {
            home::render_home(sw, served, inputs, alloc)?
        } else {
            docs::render_doc_page(sw, page_ent, served, assets_hex.as_str()?, alloc)?
        };

        if route.url != "/404" {
            append_search_entries(
                &mut search_json,
                &mut search_count,
                served.base,
                route.url,
                title,
                html.as_str()?,
                alloc,
            )?;
        }

        push_text_file(&mut files, route.file, html, false, alloc)?;
    }
    for &(url, file, title, html) in GUIDES {
        // Include every topic, even when a long first example fills the search snippet.
        let mut topics = RenderBuffer::new_in(512, alloc);
        topics.push_str(title);
        let description = html.split_once("<meta name=\"description\" content=\"")
            .and_then(|(_, tail)| tail.split_once('"'))
            .ok_or(SiteGenError::InvalidData { what: "missing guide description" })?.0;
        topics.push(' ');
        topics.push_str(description);
        for heading in html.split("<h2").skip(1) {
            let (_, body) = heading.split_once('>')
                .ok_or(SiteGenError::InvalidData { what: "missing guide heading" })?;
            let (label, _) = body.split_once("</h2>")
                .ok_or(SiteGenError::InvalidData { what: "unclosed guide heading" })?;
            topics.push(' ');
            topics.push_str(label);
        }
        append_search_entries(&mut search_json, &mut search_count, served.base, url, title, topics.as_str()?, alloc)?;
        let mut page = RenderBuffer::new_in(html.len(), alloc);
        page.push_str(html);
        push_text_file(&mut files, file, page, false, alloc)?;
    }
    for &(file, style) in PAGE_STYLES {
        let mut sheet = RenderBuffer::new_in(style.len(), alloc);
        sheet.push_str(style);
        push_text_file(&mut files, file, sheet, false, alloc)?;
    }
    search_json.push(']');
    push_text_file(&mut files, "search.json", search_json, false, alloc)?;

    // 3. Render standalone WebGPU pages (replaces hand-written explore.html, graph.html, v0.2/index.html)
    push_text_file(&mut files, "explore.html", render_explore_html(served, alloc)?, false, alloc)?;
    push_text_file(&mut files, "graph.html", render_graph_html(served, alloc)?, false, alloc)?;
    push_text_file(&mut files, "v0.2/index.html", render_v02_html(served, alloc)?, false, alloc)?;

    // 4. Emit sitemap.xml
    if !served.origin.is_empty() {
        let mut sm = RenderBuffer::new_in(2048, alloc);
        sm.push_str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<urlset xmlns=\"http://www.sitemaps.org/schemas/sitemap/0.9\">\n");
        for page_ent in sw.all_pages() {
            if let Some(route) = sw.world.get::<PageRoute>(page_ent)? {
                if route.url == "/404" {
                    continue;
                }
                sm.push_str("<url><loc>");
                write_xml_escaped(&mut sm, served.origin);
                write_xml_escaped(&mut sm, served.base);
                write_xml_escaped(&mut sm, route.url);
                sm.push_str("</loc></url>\n");
            }
        }
        for &(url, _, _, _) in GUIDES {
            sm.push_str("<url><loc>");
            write_xml_escaped(&mut sm, served.origin);
            write_xml_escaped(&mut sm, served.base);
            write_xml_escaped(&mut sm, url);
            sm.push_str("</loc></url>\n");
        }
        sm.push_str("</urlset>\n");
        push_text_file(&mut files, "sitemap.xml", sm, false, alloc)?;
    }

    // 5. Emit `.gen/site.json` and `.gen/build.json`
    let mut site_json = RenderBuffer::new_in(128, alloc);
    site_json.push_str("{\n\t\"origin\": ");
    push_json_str(&mut site_json, served.origin);
    site_json.push_str(",\n\t\"base\": ");
    push_json_str(&mut site_json, served.base);
    site_json.push_str("\n}\n");
    push_text_file(&mut files, "site.json", site_json, true, alloc)?;

    let mut build_json = RenderBuffer::new_in(64, alloc);
    format_into(&mut build_json, format_args!("{{\"assets\":\"{}\"}}\n", assets_hex.as_str()?));
    push_text_file(&mut files, "build.json", build_json, true, alloc)?;

    Ok(LinearGuard::dismiss(files))
}

fn push_json_str<'a>(out: &mut RenderBuffer<'a>, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '<' => out.push_str("\\u003c"),
            '>' => out.push_str("\\u003e"),
            '&' => out.push_str("\\u0026"),
            '\u{2028}' => out.push_str("\\u2028"),
            '\u{2029}' => out.push_str("\\u2029"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if u32::from(c) < 0x20 => {
                format_into(out, format_args!("\\u{:04x}", u32::from(c)));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Strip HTML tags and collapse whitespace into a concise plain-text snippet for `search.json`.
fn strip_html_snippet<'a>(html: &str, max_bytes: usize, out: &mut RenderBuffer<'a>) -> Result<(), SiteGenError> {
    let mut in_tag = false;
    let mut prev_space = true;
    for ch in html.chars() {
        if out.as_str()?.len() >= max_bytes {
            break;
        }
        match ch {
            '<' => in_tag = true,
            '>' => {
                in_tag = false;
                if !prev_space {
                    out.push(' ');
                    prev_space = true;
                }
            }
            _ if in_tag => {}
            c if c.is_whitespace() => {
                if !prev_space {
                    out.push(' ');
                    prev_space = true;
                }
            }
            c => {
                out.push(c);
                prev_space = false;
            }
        }
    }
    Ok(())
}

fn append_search_entries<'a>(
    out: &mut RenderBuffer<'a>,
    count: &mut usize,
    base: &str,
    url: &str,
    title: &str,
    html: &str,
    alloc: Alloc<'a>,
) -> Result<(), SiteGenError> {
    if *count > 0 {
        out.push(',');
    }
    *count += 1;
    out.push_str("{\"u\":");
    let capacity = base.len().saturating_add(url.len()).min(crate::MAX_INITIAL_BYTES);
    let mut full_url = RenderBuffer::new_in(capacity, alloc);
    full_url.push_str(base);
    full_url.push_str(url);
    push_json_str(out, crate::href::safe_href(full_url.as_str()?));
    out.push_str(",\"t\":");
    push_json_str(out, title);
    out.push_str(",\"h\":\"\",\"x\":");
    let body = html
        .split_once("<main")
        .and_then(|(_, main)| main.split_once('>'))
        .map(|(_, body)| body)
        .unwrap_or(html);
    const MAX_SNIPPET_BYTES: usize = 600;
    let mut snippet = RenderBuffer::new_in(MAX_SNIPPET_BYTES + 3, alloc);
    strip_html_snippet(body, MAX_SNIPPET_BYTES, &mut snippet)?;
    push_json_str(out, truncate_utf8(snippet.as_str()?, MAX_SNIPPET_BYTES));
    out.push('}');
    Ok(())
}

fn render_explore_html<'a>(served: Served, alloc: Alloc<'a>) -> Result<RenderBuffer<'a>, SiteGenError> {
    let mut d = HtmlDoc::new_in(1024, alloc);
    d.raw("<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\" />\n")
        .meta("viewport", "width=device-width, initial-scale=1")
        .raw("<title>explore &middot; blaze</title>\n")
        .link_stylesheet(served, "/explore/explore.css")
        .raw("</head>\n<body>\n<canvas id=\"gpu\"></canvas>\n")
        .script_module_shim(served, "/blaze_shim.js", "/blaze_site.wasm")
        .raw("</body>\n</html>\n");
    Ok(d.finish()?)
}

fn render_graph_html<'a>(served: Served, alloc: Alloc<'a>) -> Result<RenderBuffer<'a>, SiteGenError> {
    let mut d = HtmlDoc::new_in(2048, alloc);
    d.raw("<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\" />\n")
        .meta("viewport", "width=device-width, initial-scale=1")
        .raw("<title>Code graph &middot; blaze</title>\n")
        .meta("description", "blaze's symbols and how they relate, as a live force-directed graph.")
        .link_stylesheet(served, "/graph/graph.css")
        .script_module_shim(served, "/blaze_shim.js", "/blaze_site.wasm")
        .raw("</head>\n<body>\n")
        .raw("<div id=\"stage\"><canvas id=\"gpu\"></canvas><canvas id=\"labels\"></canvas></div>\n")
        .raw("<header id=\"bar\"><a class=\"home\" href=\"./\">blaze</a><span class=\"title\">code graph</span>")
        .raw("<div class=\"search\"><input id=\"q\" type=\"search\" placeholder=\"Search symbols\" aria-label=\"Search symbols\" autocomplete=\"off\" spellcheck=\"false\" /><kbd>/</kbd><ul id=\"results\" hidden></ul></div>")
        .raw("<span id=\"stats\"></span></header>\n")
        .raw("<aside id=\"controls\"><label class=\"line\">Colour by <select id=\"colour-by\"><option value=\"kind\">kind</option><option value=\"crate\">crate</option></select></label>")
        .raw("<ul id=\"legend\"></ul><label class=\"line\"><input id=\"labels-on\" type=\"checkbox\" checked /> Labels</label>")
        .raw("<button id=\"fit\" type=\"button\">Fit <kbd>F</kbd></button></aside>\n")
        .raw("<aside id=\"details\" hidden></aside>\n<div id=\"message\" hidden></div>\n")
        .raw("</body>\n</html>\n");
    Ok(d.finish()?)
}

fn render_v02_html<'a>(served: Served, alloc: Alloc<'a>) -> Result<RenderBuffer<'a>, SiteGenError> {
    let mut d = HtmlDoc::new_in(2048, alloc);
    d.raw("<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\" />\n")
        .meta("viewport", "width=device-width, initial-scale=1")
        .raw("<title>Blaze v0.2 &mdash; A faster compiler for Rust</title>\n")
        .link_stylesheet(served, "/blaze-home.css")
        .script_module_shim(served, "/blaze_shim.js", "/blaze_site.wasm")
        .raw("</head>\n<body class=\"home\">\n<canvas id=\"gpu-canvas\"></canvas>\n")
        .raw("<div id=\"stage-labels\"></div>\n<main class=\"page\" data-v02-walkthrough>\n")
        .raw("<header class=\"bar\"><a class=\"logo lnk\" href=\"../\">Blaze v0.2</a><span class=\"hud\" id=\"step-num\">1 / 7</span></header>\n")
        .raw("<section class=\"score\"><h1 class=\"title\">Blaze v0.2</h1><p class=\"hero-sub\">A faster compiler for Rust.</p></section>\n")
        .raw("</main>\n</body>\n</html>\n");
    Ok(d.finish()?)
}
