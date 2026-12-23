//! Pure Blaze HTML renderer for docs & RFC pages (`/install`, `/rfcs`, `/rfcs/*`, `/404`).
//!
//! Queries `SiteWorld` (`blaze-ecs` `Parent` hierarchy, `DependsOn`, `Cites`, `Status`, `NavGroup`)
//! directly — zero external Flecs WASM runtime!

use blaze_ecs::Entity;
use blaze_own::cap::Vec;
use blaze_own::text::format_into;
use blaze_own::{Alloc, DropWith as _, LinearGuard};
use crate::RenderBuffer;

use crate::highlight::highlight_into;
use crate::html::{Citations, HtmlDoc, render_inline, write_escaped, write_href};
use crate::schema::{
    Block, Cites, CodeLang, DependsOn, Description, NavGroup, NavItem, NavLink, PageRoute,
    RefEntry, RfcNumber, Served, Status, StatusKind, TabTitle, Title,
};
use crate::world::{ALL_REFS, SiteWorld};
use crate::SiteGenError;

/// Render one documentation or RFC page from its `blaze-ecs` entity.
pub(crate) fn render_doc_page<'a>(
    sw: &SiteWorld<'a>,
    page_ent: Entity,
    served: Served,
    assets_hash: &str,
    alloc: Alloc<'a>,
) -> Result<RenderBuffer<'a>, SiteGenError> {
    let route = sw
        .world
        .get::<PageRoute>(page_ent)?
        .copied()
        .ok_or(SiteGenError::MissingEntity { path: "PageRoute" })?;
    let title = sw.world.get::<Title>(page_ent)?.map(|t| t.text).unwrap_or("blaze");
    let tab_title = sw.world.get::<TabTitle>(page_ent)?.map(|t| t.text);
    let desc = sw.world.get::<Description>(page_ent)?.map(|d| d.text).unwrap_or("");
    let rfc_num = sw.world.get::<RfcNumber>(page_ent)?.map(|n| n.value);

    let mut doc = HtmlDoc::new_in(24 * 1024, alloc);
    doc.raw("<html lang=\"en\" data-assets=\"");
    write_escaped(&mut doc.buf, assets_hash);
    doc.raw("\">\n<head>\n<meta charset=\"utf-8\" />\n")
        .meta("viewport", "width=device-width, initial-scale=1")
        .meta("color-scheme", "dark light")
        .raw("<title>");
    if let Some(tab) = tab_title {
        doc.text(tab);
    } else {
        doc.text(title).raw(" &middot; blaze");
    }
    doc.raw("</title>\n");
    if !desc.is_empty() {
        doc.meta("description", desc);
    }
    doc.raw("<link rel=\"icon\" href=\"");
    write_href(&mut doc.buf, served, "/brand/favicon.ico");
    doc.raw("\" />\n");
    doc.link_stylesheet(served, "/site.css");
    doc.script_module_shim(served, "/blaze_shim.js", "/blaze_site.wasm");
    doc.raw("</head>\n<body>\n<div class=\"frame\">\n");

    // Sidebar navigation queried from `SiteWorld`
    render_sidebar(sw, page_ent, served, &mut doc.buf, alloc)?;

    // Mobile bar + scrim
    doc.raw("<div class=\"scrim\" data-drawer-close></div>\n<div class=\"pane\">\n");
    doc.raw("<div class=\"mbar\"><a class=\"menubtn\" href=\"#menu\" data-drawer-open>Menu</a><a class=\"mbrand\" href=\"");
    write_href(&mut doc.buf, served, "/");
    doc.raw("\"><span class=\"logo\"><img src=\"");
    write_href(&mut doc.buf, served, "/brand/lockup-dark.png");
    doc.raw("\" width=\"112\" height=\"32\" alt=\"blaze\" /></span></a><button type=\"button\" class=\"menubtn\" data-search-open>Search</button></div>\n");

    // Desktop topline
    doc.raw("<div class=\"topline\"><button type=\"button\" class=\"tl-btn tl-side\" data-side-toggle aria-label=\"Toggle sidebar\" aria-pressed=\"false\">&#9776;</button></div>\n");

    // Main reading grid + right-hand ToC
    doc.raw("<div class=\"grid\">\n<main class=\"doc\" data-page=\"");
    write_escaped(&mut doc.buf, route.url);
    doc.raw("\">\n<header class=\"head\">\n<div class=\"crumb\"><a href=\"");
    write_href(&mut doc.buf, served, "/");
    doc.raw("\">blaze</a><span>/</span><span>");
    write_escaped(&mut doc.buf, title);
    doc.raw("</span></div>\n<h1>");
    if let Some(num) = rfc_num {
        format_into(&mut doc.buf, format_args!("RFC {num:04}: "));
    }
    write_escaped(&mut doc.buf, title);
    doc.raw("</h1>\n");

    // Status + DependsOn metadata line (for RFCs)
    render_page_meta(sw, page_ent, served, &mut doc.buf, alloc)?;
    doc.raw("</header>\n");

    // Render all child content blocks under `page_ent`
    let mut cites = Citations::new(ALL_REFS, alloc);
    let mut picker_seq = 0usize;
    for &child in sw.world.parent_children_slice(page_ent) {
        render_block(sw, child, served, &mut cites, &mut picker_seq, &mut doc.buf, alloc, 0)?;
    }

    doc.raw("</main>\n");

    // Right-hand "On this page" outline
    render_toc(sw, page_ent, &mut doc.buf)?;

    doc.raw("</div>\n</div>\n</div>\n");

    // Search dialog (driven by `packages/site-wasm` over `search.json`)
    doc.raw("<dialog class=\"search\" id=\"search-dialog\" data-search-url=\"");
    write_href(&mut doc.buf, served, "/search.json");
    doc.raw("\"><form method=\"dialog\"><input type=\"search\" id=\"search-input\" placeholder=\"Search docs and RFCs...\" autocomplete=\"off\" spellcheck=\"false\" /></form><ul id=\"search-results\"></ul></dialog>\n");
    doc.raw("</body>\n</html>\n");
    Ok(doc.finish()?)
}

fn render_sidebar<'a>(
    sw: &SiteWorld<'a>,
    current: Entity,
    served: Served,
    out: &mut RenderBuffer<'a>,
    alloc: Alloc<'a>,
) -> Result<(), SiteGenError> {
    out.push_str("<aside class=\"side\" id=\"menu\">\n<div class=\"sidetop\"><a class=\"brand\" href=\"");
    write_href(out, served, "/");
    out.push_str("\"><span class=\"logo\"><img src=\"");
    write_href(out, served, "/brand/lockup-dark.png");
    out.push_str("\" width=\"112\" height=\"32\" alt=\"blaze\" /></span></a><a class=\"closebtn\" href=\"#\" data-drawer-close aria-label=\"Close menu\">&times;</a></div>\n");
    out.push_str("<button type=\"button\" class=\"searchbtn\" data-search-open><span>Search</span><kbd>&#8984;K</kbd></button>\n<div class=\"scrollbox\"><nav class=\"navlist\" aria-label=\"Sidebar\">\n");

    // Render each `NavGroup` child under `nav_root`
    for &group_ent in sw.world.parent_children_slice(sw.nav_root) {
        let Some(group) = sw.world.get::<NavGroup>(group_ent)? else { continue };
        out.push_str("<details class=\"sec\" open data-sec=\"");
        write_escaped(out, group.title);
        out.push_str("\"><summary class=\"sechead\"><span>");
        write_escaped(out, group.title);
        out.push_str("</span></summary><div>\n");

        // Collect pages in this group (`InGroup` relation) sorted by `NavItem.order`
        let mut items = LinearGuard::new(Vec::new(), move |v: Vec<(u32, Entity, &'static str)>| {
            v.drop_with(alloc)
        });
        for page_ent in sw.all_pages() {
            if sw.world.has_relation::<crate::schema::InGroup>(page_ent, group_ent)? {
                if let Some(nav) = sw.world.get::<NavItem>(page_ent)? {
                    with alloc = alloc {
                        items.try_push((nav.order, page_ent, nav.label)).map_err(|r| r.why)?;
                    }
                }
            }
        }
        items.as_mut_slice().sort_unstable_by_key(|x| x.0);

        for &(_, page_ent, label) in items.as_slice() {
            let route = sw
                .world
                .get::<PageRoute>(page_ent)?
                .map(|r| r.url)
                .unwrap_or("/");
            out.push_str("<div class=\"rowwrap\"><a class=\"row\" href=\"");
            write_href(out, served, route);
            out.push('"');
            if page_ent == current {
                out.push_str(" aria-current=\"page\"");
            }
            out.push_str("><span class=\"label\">");
            write_escaped(out, label);
            out.push_str("</span></a>");

            // If this page is `/rfcs`, nest its sorted RFC children underneath
            if page_ent == sw.page_rfcs {
                let rfcs = collect_sorted_rfcs(sw, alloc)?;
                if !rfcs.is_empty() {
                    out.push_str("<div class=\"kids\">");
                    for &(num, rfc_ent, rfc_title, rfc_url) in rfcs.as_slice() {
                        out.push_str("<a class=\"row\" href=\"");
                        write_href(out, served, rfc_url);
                        out.push('"');
                        if rfc_ent == current {
                            out.push_str(" aria-current=\"page\"");
                        }
                        format_into(out, format_args!("><span class=\"num\">{num:04}</span><span class=\"label\">"));
                        write_escaped(out, rfc_title);
                        out.push_str("</span></a>");
                    }
                    out.push_str("</div>");
                }
            }
            out.push_str("</div>\n");
        }

        // External `NavLink` children of the group
        for &link_ent in sw.world.parent_children_slice(group_ent) {
            if let Some(link) = sw.world.get::<NavLink>(link_ent)? {
                out.push_str("<div class=\"rowwrap\"><a class=\"row\" href=\"");
                write_href(out, served, link.href);
                out.push_str("\" target=\"_blank\" rel=\"noopener noreferrer\"><span class=\"label\">");
                write_escaped(out, link.label);
                out.push_str("</span></a></div>\n");
            }
        }
        out.push_str("</div></details>\n");
    }

    out.push_str("</nav></div>\n<div class=\"foot\"><a href=\"");
    write_href(out, served, "/");
    out.push_str("\">Home</a><a href=\"");
    write_href(out, served, "/paper.pdf");
    out.push_str("\">Paper</a></div>\n</aside>\n");
    Ok(())
}

type RfcRow = (u32, Entity, &'static str, &'static str);

fn collect_sorted_rfcs<'a>(
    sw: &SiteWorld<'a>,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<RfcRow>, impl FnOnce(Vec<RfcRow>) + 'a>, SiteGenError> {
    let mut out = LinearGuard::new(Vec::new(), move |v: Vec<RfcRow>| v.drop_with(alloc));
    for &rfc_ent in sw.world.parent_children_slice(sw.page_rfcs) {
        if let (Some(num), Some(title), Some(route)) = (
            sw.world.get::<RfcNumber>(rfc_ent)?,
            sw.world.get::<Title>(rfc_ent)?,
            sw.world.get::<PageRoute>(rfc_ent)?,
        ) {
            with alloc = alloc {
                out.try_push((num.value, rfc_ent, title.text, route.url)).map_err(|r| r.why)?;
            }
        }
    }
    out.as_mut_slice().sort_unstable_by_key(|r| r.0);
    Ok(out)
}

fn render_page_meta<'a>(
    sw: &SiteWorld<'a>,
    page_ent: Entity,
    served: Served,
    out: &mut RenderBuffer<'a>,
    alloc: Alloc<'a>,
) -> Result<(), SiteGenError> {
    let status_rel = sw.world.relation_entity_id::<Status>();
    let dep_rel = sw.world.relation_entity_id::<DependsOn>();

    let mut status_kind: Option<StatusKind> = None;
    if let Some(rel) = status_rel {
        with alloc = alloc {
            let targets = sw.world.targets_of(page_ent, rel)?;
            let first = targets.as_slice().first().copied();
            targets.drop_with(alloc);
            if let Some(t) = first {
                status_kind = sw.world.get::<StatusKind>(t)?.copied();
            }
        }
    }

    if let Some(st) = status_kind {
        out.push_str("<p class=\"meta\"><span class=\"status ");
        write_escaped(out, st.css_class);
        out.push_str("\">");
        write_escaped(out, st.label);
        out.push_str("</span>");
    }
    let mut has_deps = false;
    if let Some(rel) = dep_rel {
        with alloc = alloc {
            let targets = LinearGuard::new(sw.world.targets_of(page_ent, rel)?, |v| v.drop_with(alloc));
            for &t in targets.as_slice() {
                if let (Some(route), Some(title)) = (sw.world.get::<PageRoute>(t)?, sw.world.get::<Title>(t)?) {
                    if has_deps {
                        out.push_str(", ");
                    } else {
                        out.push_str(if status_kind.is_some() { " &middot; " } else { "<p class=\"meta\">" });
                        out.push_str("<span>Depends on </span>");
                        has_deps = true;
                    }
                    out.push_str("<a href=\"");
                    write_href(out, served, route.url);
                    out.push_str("\">");
                    write_escaped(out, title.text);
                    out.push_str("</a>");
                }
            }
        }
    }
    if status_kind.is_some() || has_deps {
        out.push_str("</p>\n");
    }
    Ok(())
}

fn section_id(out: &mut RenderBuffer<'_>, id: &str) {
    for ch in id.chars() {
        if ch == ' ' {
            out.push('-');
        } else if ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' || ch == '.' {
            out.push(ch.to_ascii_lowercase());
        }
    }
}

fn render_toc<'a>(
    sw: &SiteWorld<'a>,
    page_ent: Entity,
    out: &mut RenderBuffer<'a>,
) -> Result<(), SiteGenError> {
    let mut has_sections = false;
    for &child in sw.world.parent_children_slice(page_ent) {
        if matches!(sw.world.get::<Block>(child)?, Some(Block::Section { .. })) {
            has_sections = true;
            break;
        }
    }
    if !has_sections {
        return Ok(());
    }
    out.push_str("<aside class=\"toc\" aria-label=\"On this page\"><p>On this page</p><ul>\n");
    for &child in sw.world.parent_children_slice(page_ent) {
        if let Some(Block::Section { id, title }) = sw.world.get::<Block>(child)? {
            out.push_str("<li><a href=\"#");
            section_id(out, id);
            out.push_str("\">");
            write_escaped(out, title);
            out.push_str("</a></li>\n");
        }
    }
    out.push_str("</ul></aside>\n");
    Ok(())
}

fn append_block_citations<'a>(
    sw: &SiteWorld<'a>,
    ent: Entity,
    cites: &mut Citations<'a>,
    out: &mut RenderBuffer<'a>,
    alloc: Alloc<'a>,
) -> Result<(), SiteGenError> {
    let Some(cites_rel) = sw.world.relation_entity_id::<Cites>() else {
        return Ok(());
    };
    with alloc = alloc {
        let targets = LinearGuard::new(sw.world.targets_of(ent, cites_rel)?, |v| v.drop_with(alloc));
        for &t in targets.as_slice() {
            if let Some(entry) = sw.world.get::<RefEntry>(t)? {
                if let Some((num, _)) = cites.cite(entry.key)? {
                    out.push_str("<sup class=\"cite\"><a href=\"#ref-");
                    write_escaped(out, entry.key);
                    format_into(out, format_args!("\">[{num}]</a></sup>"));
                }
            }
        }
    }
    Ok(())
}

const MAX_BLOCK_DEPTH: usize = 32;

fn render_block<'a>(
    sw: &SiteWorld<'a>,
    ent: Entity,
    served: Served,
    cites: &mut Citations<'a>,
    picker_seq: &mut usize,
    out: &mut RenderBuffer<'a>,
    alloc: Alloc<'a>,
    depth: usize,
) -> Result<(), SiteGenError> {
    if depth >= MAX_BLOCK_DEPTH {
        return Err(SiteGenError::InvalidData { what: "document block nesting exceeds 32 levels" });
    }
    let Some(&block) = sw.world.get::<Block>(ent)? else {
        return Ok(());
    };
    match block {
        Block::Lede(text) => {
            out.push_str("<p class=\"lede\">");
            render_inline(text, served, cites, out)?;
            append_block_citations(sw, ent, cites, out, alloc)?;
            out.push_str("</p>\n");
        }
        Block::Paragraph(text) => {
            out.push_str("<p>");
            render_inline(text, served, cites, out)?;
            append_block_citations(sw, ent, cites, out, alloc)?;
            out.push_str("</p>\n");
        }
        Block::Dim(text) => {
            out.push_str("<p class=\"dim\">");
            render_inline(text, served, cites, out)?;
            out.push_str("</p>\n");
        }
        Block::H3 { id, text } => {
            out.push_str("<h3 id=\"");
            section_id(out, id);
            out.push_str("\">");
            write_escaped(out, text);
            out.push_str("</h3>\n");
        }
        Block::Li(text) => {
            out.push_str("<li>");
            render_inline(text, served, cites, out)?;
            append_block_citations(sw, ent, cites, out, alloc)?;
            out.push_str("</li>\n");
        }
        Block::Code { lang, text } => {
            out.push_str("<div class=\"codeblock code-roles\"><pre><code class=\"hljs");
            if !lang.class_name().is_empty() {
                out.push(' ');
                out.push_str(lang.class_name());
            }
            out.push_str("\">");
            highlight_into(text, lang, out);
            out.push_str("</code></pre></div>\n");
        }
        Block::Command(text) => {
            out.push_str("<div class=\"cmd code-roles\"><pre><code class=\"hljs language-bash\">");
            highlight_into(text, CodeLang::Bash, out);
            out.push_str("</code></pre><button type=\"button\" data-copy=\"");
            write_escaped(out, text);
            out.push_str("\">Copy</button></div>\n");
        }
        Block::Section { id, title } => {
            out.push_str("<section id=\"");
            section_id(out, id);
            out.push_str("\"><h2><a class=\"hash\" href=\"#");
            section_id(out, id);
            out.push_str("\">");
            write_escaped(out, title);
            out.push_str("</a></h2>\n");
            for &kid in sw.world.parent_children_slice(ent) {
                render_block(sw, kid, served, cites, picker_seq, out, alloc, depth + 1)?;
            }
            out.push_str("</section>\n");
        }
        Block::Issue { id, title } => {
            out.push_str("<div class=\"issue\" id=\"");
            write_escaped(out, id);
            out.push_str("\"><h3>");
            write_escaped(out, title);
            out.push_str(" <span class=\"status status-open\">Open</span></h3>\n");
            for &kid in sw.world.parent_children_slice(ent) {
                render_block(sw, kid, served, cites, picker_seq, out, alloc, depth + 1)?;
            }
            out.push_str("</div>\n");
        }
        Block::Table(rows) => {
            out.push_str("<table>");
            for (i, row) in rows.lines().enumerate() {
                if i == 1 {
                    continue;
                }
                out.push_str("<tr>");
                for cell in row.trim_matches('|').split('|') {
                    out.push_str(if i == 0 { "<th>" } else { "<td>" });
                    render_inline(cell.trim(), served, cites, out)?;
                    out.push_str(if i == 0 { "</th>" } else { "</td>" });
                }
                out.push_str("</tr>");
            }
            out.push_str("</table>\n");
        }
        Block::Ul => {
            out.push_str("<ul>\n");
            for &kid in sw.world.parent_children_slice(ent) {
                render_block(sw, kid, served, cites, picker_seq, out, alloc, depth + 1)?;
            }
            out.push_str("</ul>\n");
        }
        Block::Ol => {
            out.push_str("<ol>\n");
            for &kid in sw.world.parent_children_slice(ent) {
                render_block(sw, kid, served, cites, picker_seq, out, alloc, depth + 1)?;
            }
            out.push_str("</ol>\n");
        }
        Block::Picker { label } => {
            *picker_seq += 1;
            let group_id = *picker_seq;
            out.push_str("<div class=\"picker\"><fieldset class=\"picks\"><span class=\"what\">");
            write_escaped(out, label);
            out.push_str("</span>");
            let kids = sw.world.parent_children_slice(ent);
            let mut has_selection = false;
            for &kid in kids {
                if matches!(sw.world.get::<Block>(kid)?, Some(Block::Pick { picked: true, .. })) {
                    has_selection = true;
                    break;
                }
            }
            for (idx, &kid) in kids.iter().enumerate() {
                if let Some(Block::Pick { label: p_label, picked }) = sw.world.get::<Block>(kid)? {
                    let checked = *picked || (idx == 0 && !has_selection);
                    format_into(out, format_args!("<label><input type=\"radio\" name=\"pick-{group_id}\"{} /><span>", if checked { " checked" } else { "" }));
                    write_escaped(out, p_label);
                    out.push_str("</span></label>");
                }
            }
            out.push_str("</fieldset>\n");
            for &kid in kids {
                out.push_str("<div class=\"panel\">");
                for &grand in sw.world.parent_children_slice(kid) {
                    render_block(sw, grand, served, cites, picker_seq, out, alloc, depth + 1)?;
                }
                out.push_str("</div>\n");
            }
            out.push_str("</div>\n");
        }
        Block::Pick { .. } => {}
        Block::RfcIndex => {
            let rfcs = collect_sorted_rfcs(sw, alloc)?;
            out.push_str("<ul class=\"rfc-index\">\n");
            for &(num, rfc_ent, rfc_title, rfc_url) in rfcs.as_slice() {
                let rfc_desc = sw.world.get::<Description>(rfc_ent)?.map(|d| d.text).unwrap_or("");
                format_into(out, format_args!("<li><span class=\"num\">{num:04}</span><a href=\""));
                write_href(out, served, rfc_url);
                out.push_str("\"><strong>");
                write_escaped(out, rfc_title);
                out.push_str("</strong></a>");
                if !rfc_desc.is_empty() {
                    out.push_str("<br /><span class=\"dim\">");
                    write_escaped(out, rfc_desc);
                    out.push_str("</span>");
                }
                out.push_str("</li>\n");
            }
            out.push_str("</ul>\n");
        }
        Block::References => {
            if !cites.order.is_empty() {
                out.push_str("<section id=\"references\"><h2>References</h2><ol class=\"references\">\n");
                for &entry in cites.order.as_slice() {
                    out.push_str("<li id=\"ref-");
                    write_escaped(out, entry.key);
                    out.push_str("\"><a href=\"");
                    write_href(out, served, entry.href);
                    out.push_str("\" target=\"_blank\" rel=\"noopener noreferrer\">");
                    write_escaped(out, entry.label);
                    out.push_str("</a>");
                    if !entry.note.is_empty() {
                        out.push_str(" &mdash; ");
                        write_escaped(out, entry.note);
                    }
                    out.push_str("</li>\n");
                }
                out.push_str("</ol></section>\n");
            }
        }
    }
    Ok(())
}
