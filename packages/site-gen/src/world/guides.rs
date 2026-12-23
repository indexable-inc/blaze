//! Turn the Markdown people read in the checkout into the same page blocks as RFCs.

use blaze_ecs::{Entity, World};
use blaze_own::Alloc;
use super::add_block;
use crate::SiteGenError;
use crate::schema::{Block, CodeLang, Description, Icon, InGroup, NavItem, PageRoute, Title};

pub(super) const GUIDES: &[(&str, &str, &str, &str)] = &[
    ("Install", "/install", "install.html", include_str!("../../../site-web/guides/install.md")),
    ("Usage", "/usage", "usage.html", include_str!("../../../site-web/guides/usage.md")),
    ("REPL", "/repl", "repl.html", include_str!("../../../site-web/guides/repl.md")),
    ("Blazepkgs", "/blazepkgs", "blazepkgs.html", include_str!("../../../site-web/guides/blazepkgs.md")),
    ("Ownership", "/ownership", "ownership.html", include_str!("../../../site-web/guides/ownership.md")),
    ("Docker", "/docker", "docker.html", include_str!("../../../site-web/guides/docker.md")),
    ("Disk space", "/gc", "gc.html", include_str!("../../../site-web/guides/gc.md")),
    ("Toolchain", "/toolchain", "toolchain.html", include_str!("../../../site-web/guides/toolchain.md")),
    ("Release", "/release", "release.html", include_str!("../../../site-web/guides/release.md")),
];

pub(super) fn populate<'a>(
    w: &mut World<'a>,
    prefab: Entity,
    root: Entity,
    nav: Entity,
) -> Result<[Entity; GUIDES.len()], SiteGenError>
using alloc: Alloc<'a> {
    let mut pages = [prefab; GUIDES.len()];

    for (i, (label, url, file, source)) in GUIDES.iter().copied().enumerate() {
        let (heading, body) = source.split_once('\n').ok_or(SiteGenError::InvalidData { what: file })?;
        let title = heading.strip_prefix("# ").ok_or(SiteGenError::InvalidData { what: file })?;
        let text = if title.contains('`') { label } else { title };
        let page = w.instantiate(prefab)?;
        w.set_parent(page, root)?;
        w.set(page, PageRoute { url, file })?;
        w.set(page, Title { text })?;
        w.set(page, Description { text })?;
        w.set(page, NavItem { label, order: u32::try_from(i).map_err(|_| SiteGenError::InvalidData { what: file })? })?;
        w.set(page, Icon { name: if url == "/install" { "download" } else { "books" } })?;
        w.relate::<InGroup>(page, nav)?;
        let body = if url == "/install" {
            w.set_name(page, "site.install")?;
            // The first command and the Windows example also drive the platform picker.
            let (unix, rest) = body.trim_start().strip_prefix("```sh\n")
                .and_then(|s| s.split_once("\n```")).ok_or(SiteGenError::InvalidData { what: file })?;
            let (windows, _) = rest.split_once("```powershell\n")
                .and_then(|(_, s)| s.split_once("\n```")).ok_or(SiteGenError::InvalidData { what: file })?;
            let picker = add_block(w, page, Block::Picker { label: "Platform" })?;
            for (label, picked, cmd) in [("macOS / Linux", true, unix), ("Windows", false, windows)] {
                let pick = add_block(w, picker, Block::Pick { label, picked })?;
                add_block(w, pick, Block::Command(cmd))?;
            }
            rest
        } else {
            body
        };
        blocks(w, page, body, file)?;

        pages[i] = page;
    }
    Ok(pages)
}

fn blocks<'a>(
    w: &mut World<'a>,
    page: Entity,
    mut body: &'static str,
    file: &'static str,
) -> Result<(), SiteGenError>
using alloc: Alloc<'a> {
    let mut parent = page;
    while !body.trim_start().is_empty() {
        body = body.trim_start();
        // Fences may contain blank lines, including lines that look like headings.
        if let Some(code) = body.strip_prefix("```") {
            let (tag, rest) = code.split_once('\n').ok_or(SiteGenError::InvalidData { what: file })?;
            let (text, tail) = rest.split_once("\n```").ok_or(SiteGenError::InvalidData { what: file })?;
            let lang = match tag {
                "sh" => CodeLang::Bash,
                "blaze" | "rust" => CodeLang::Rust,
                "text" | "powershell" | "js" | "yaml" | "json" => CodeLang::Plain,
                _ => return Err(SiteGenError::InvalidData { what: file }),
            };
            add_block(w, parent, Block::Code { lang, text })?;
            body = tail;
            continue;
        }
        let (part, tail) = body.split_once("\n\n").unwrap_or((body.trim_end(), ""));
        body = tail;
        if let Some(title) = part.strip_prefix("## ") {
            parent = add_block(w, page, Block::Section { id: title, title })?;
        } else if let Some(text) = part.strip_prefix("### ") {
            add_block(w, parent, Block::H3 { id: text, text })?;
        } else if let Some(items) = part.strip_prefix("- ") {
            let list = add_block(w, parent, Block::Ul)?;
            for item in items.split("\n- ") {
                add_block(w, list, Block::Li(item))?;
            }
        } else if part.starts_with("1. ") {
            let list = add_block(w, parent, Block::Ol)?;
            for line in part.lines() {
                let (_, item) = line.split_once(". ").ok_or(SiteGenError::InvalidData { what: file })?;
                add_block(w, list, Block::Li(item))?;
            }
        } else if part.starts_with('|') {
            add_block(w, parent, Block::Table(part))?;
        } else {
            add_block(w, parent, Block::Paragraph(part))?;
        }
    }
    Ok(())
}
