//! Typed Blaze CSS definitions for docs (`site.css`), `/explore` (`explore.css`), and `/graph`
//! (`graph.css`) — replaces `site/styles/{fonts,tokens,doc-code,base,site,shell}.css`,
//! `site/explore/explore.css`, and `site/graph/graph.css`.

use blaze_own::{Alloc, AllocFailure};
use crate::RenderBuffer;

use super::{CssSheet, FontFace, write_fonts};

pub(crate) fn emit_site_css<'a>(alloc: Alloc<'a>) -> Result<RenderBuffer<'a>, AllocFailure> {
    let mut s = CssSheet::new_in(20 * 1024, alloc);
    write_fonts(&mut s);

    // Tokens (dark default, light override)
    s.rule(":root", &[
        ("color-scheme", "dark light"),
        ("--g-0", "#0c0c0d"),
        ("--g-1", "#101011"),
        ("--g-2", "#141415"),
        ("--g-3", "#19191a"),
        ("--g-4", "#1f1f20"),
        ("--g-5", "#28282a"),
        ("--g-6", "#333335"),
        ("--g-7", "#414143"),
        ("--g-8", "#57575a"),
        ("--g-9", "#727274"),
        ("--g-10", "#929190"),
        ("--g-11", "#b3b2af"),
        ("--g-12", "#d4d3cf"),
        ("--g-13", "#ebeae6"),
        ("--bg", "var(--g-1)"),
        ("--bg-2", "var(--g-2)"),
        ("--bg-3", "var(--g-3)"),
        ("--bg-4", "var(--g-4)"),
        ("--line", "var(--g-5)"),
        ("--line-2", "var(--g-6)"),
        ("--ink-1", "var(--g-13)"),
        ("--ink-2", "var(--g-11)"),
        ("--ink-3", "#878684"),
        ("--ink-4", "var(--g-8)"),
        ("--code-bg", "color-mix(in srgb,var(--g-2) 70%,var(--g-1))"),
        ("--s-tint", "color-mix(in srgb,var(--ink-1) 6%,transparent)"),
        ("--danger", "#ff7168"),
        ("--ok", "#4cc27a"),
        ("--fire", "#e0461a"),
        ("--series-1", "#d95926"),
        ("--series-2", "#3987e5"),
        ("--series-3", "#199e70"),
        ("--series-4", "#7f7e82"),
        ("--doc-code-ink", "#ff7369"),
        ("--code-ink", "var(--g-12)"),
        ("--font-sans", "'Inter',-apple-system,BlinkMacSystemFont,'SF Pro Text','Helvetica Neue','Segoe UI',system-ui,sans-serif"),
        ("--font-mono", "'Berkeley Mono',ui-monospace,SFMono-Regular,Menlo,Monaco,Consolas,monospace"),
        ("--side-w", "268px"),
        ("--pop-bg", "var(--bg-4)"),
        ("--pop-ring", "inset 0 0 0 1px var(--line-2)"),
    ]);
    s.media("(prefers-color-scheme: light)", |m| {
        m.rule(":root", &[
            ("--g-12", "#2a2a2c"),
            ("--bg", "#f2f1ee"),
            ("--bg-2", "#eae9e4"),
            ("--bg-3", "#f6f5f2"),
            ("--bg-4", "#e2e1dc"),
            ("--line", "#dcdbd5"),
            ("--line-2", "#cdccc6"),
            ("--ink-1", "#161617"),
            ("--ink-2", "#46464a"),
            ("--ink-3", "#6b6a6e"),
            ("--ink-4", "#a2a19d"),
            ("--code-bg", "#ebeae5"),
            ("--code-ink", "#4d4d51"),
            ("--danger", "#c4332a"),
            ("--ok", "#2b8a4f"),
            ("--fire", "#d63c12"),
            ("--doc-code-ink", "#eb5757"),
            ("--series-1", "#d4561f"),
            ("--series-2", "#2a78d6"),
            ("--series-3", "#138f63"),
            ("--series-4", "#82817d"),
        ]);
    });

    // Syntax highlight roles (doc-code)
    s.rule(".code-roles", &[
        ("--syn-keyword", "#ff7b72"),
        ("--syn-string", "#7ee2a8"),
        ("--syn-title", "#d2a8ff"),
        ("--syn-attr", "#79c0ff"),
        ("--syn-number", "#ffb86b"),
        ("--syn-comment", "#7d8590"),
    ]);
    s.media("(prefers-color-scheme: light)", |m| {
        m.rule(".code-roles", &[
            ("--syn-keyword", "#cf222e"),
            ("--syn-string", "#0a7d4f"),
            ("--syn-title", "#6639ba"),
            ("--syn-attr", "#0b5fc4"),
            ("--syn-number", "#b35900"),
            ("--syn-comment", "#8a8a85"),
        ]);
    });
    s.rule(".hljs", &[("color", "var(--code-ink)"), ("background", "transparent")]);
    s.rule(".code-roles .hljs-keyword,.code-roles .hljs-literal,.code-roles .hljs-selector-tag", &[("color", "var(--syn-keyword)"), ("font-weight", "600")]);
    s.rule(".code-roles .hljs-string,.code-roles .hljs-regexp", &[("color", "var(--syn-string)")]);
    s.rule(".code-roles .hljs-title,.code-roles .hljs-title.function_,.code-roles .hljs-section,.code-roles .hljs-name", &[("color", "var(--syn-title)"), ("font-weight", "500")]);
    s.rule(".code-roles .hljs-attr,.code-roles .hljs-attribute,.code-roles .hljs-property,.code-roles .hljs-variable,.code-roles .hljs-built_in,.code-roles .hljs-title.class_,.code-roles .hljs-type", &[("color", "var(--syn-attr)"), ("font-weight", "400"), ("font-style", "normal")]);
    s.rule(".code-roles .hljs-number,.code-roles .hljs-symbol,.code-roles .hljs-meta", &[("color", "var(--syn-number)"), ("font-style", "normal")]);
    s.rule(".code-roles .hljs-comment", &[("color", "var(--syn-comment)")]);
    s.rule(".code-roles .hljs-punctuation,.code-roles .hljs-operator", &[("color", "var(--ink-3)")]);
    s.rule(".code-roles .inlay", &[("margin", "0 1px"), ("padding", "0 4px"), ("border-radius", "4px"), ("background", "color-mix(in srgb,var(--ink-4) 18%,transparent)"), ("color", "var(--ink-3)"), ("font-size", "0.94em"), ("user-select", "none")]);

    // Base & docs prose
    s.rule("*", &[("box-sizing", "border-box")]);
    s.rule("html", &[("background", "var(--bg)"), ("-webkit-text-size-adjust", "100%"), ("text-size-adjust", "100%"), ("-webkit-font-smoothing", "antialiased"), ("-moz-osx-font-smoothing", "grayscale"), ("font-synthesis", "none")]);
    s.media("(pointer: fine)", |m| { m.rule("html", &[("overscroll-behavior-y", "none")]); });
    s.rule("body", &[("margin", "0"), ("font-family", "var(--font-sans)"), ("font-size", "16px"), ("line-height", "1.6"), ("letter-spacing", "-0.011em"), ("color", "var(--ink-2)"), ("background", "var(--bg)"), ("overflow-wrap", "break-word"), ("text-rendering", "optimizeLegibility")]);
    s.rule("::selection", &[("background", "color-mix(in srgb,var(--ink-1) 22%,transparent)"), ("color", "var(--ink-1)")]);
    s.rule(":focus-visible", &[("outline", "1.5px solid var(--ink-1)"), ("outline-offset", "2px"), ("border-radius", "4px")]);
    s.rule("code,pre,.mono", &[("font-family", "var(--font-mono)"), ("letter-spacing", "0")]);
    s.rule(".doc", &[("font-size", "16px"), ("line-height", "1.7"), ("color", "var(--ink-2)")]);
    s.rule(".doc h2,.doc h3", &[("color", "var(--ink-1)"), ("line-height", "1.25"), ("font-weight", "600"), ("letter-spacing", "-0.02em"), ("scroll-margin-top", "24px")]);
    s.rule(".doc h2", &[("margin", "2.4em 0 0.6em"), ("font-size", "24px")]);
    s.rule(".doc h3", &[("margin", "1.7em 0 0.45em"), ("font-size", "18px")]);
    s.rule(".doc p,.doc ul,.doc ol", &[("margin", "0 0 1.1em")]);
    s.rule(".doc strong", &[("color", "var(--ink-1)"), ("font-weight", "600")]);
    s.rule(".doc ul,.doc ol", &[("padding-left", "1.4em")]);
    s.rule(".doc li", &[("margin", "0 0 0.45em")]);
    s.rule(".doc li::marker", &[("color", "var(--ink-4)")]);
    s.rule(".doc :not(pre) > code", &[("padding", "0.12em 0.4em"), ("border-radius", "6px"), ("background", "var(--s-tint)"), ("color", "var(--doc-code-ink)"), ("font-size", "0.88em"), ("overflow-wrap", "break-word")]);
    s.rule(".doc a", &[("color", "var(--ink-1)"), ("text-decoration", "underline"), ("text-decoration-color", "var(--line-2)"), ("text-decoration-thickness", "1px"), ("text-underline-offset", "3px"), ("transition", "text-decoration-color 0.15s")]);
    s.rule(".doc a:hover", &[("text-decoration-color", "currentColor")]);
    s.rule(".doc .dim", &[("color", "var(--ink-3)")]);
    s.rule(".doc em", &[("font-style", "italic")]);
    s.rule("[hidden]", &[("display", "none !important")]);

    // Blocks (site.css)
    s.rule(".doc .lede", &[("max-width", "62ch"), ("font-size", "17px"), ("line-height", "1.55"), ("color", "var(--ink-3)")]);
    s.rule(".meta", &[("margin", "14px 0 0"), ("font-size", "14px"), ("color", "var(--ink-3)")]);
    s.rule(".meta span", &[("color", "var(--ink-4)")]);
    s.rule(".doc h2 a.hash", &[("color", "inherit"), ("text-decoration", "none")]);
    s.rule(".status", &[("display", "inline-block"), ("padding", "0.05em 0.55em"), ("border-radius", "999px"), ("background", "var(--s-tint)"), ("color", "var(--ink-2)"), ("font-size", "12px"), ("font-weight", "500"), ("letter-spacing", "0.02em"), ("vertical-align", "0.12em")]);
    s.rule(".status::before", &[("content", "\"\""), ("display", "inline-block"), ("width", "6px"), ("height", "6px"), ("margin-right", "6px"), ("border-radius", "50%"), ("background", "currentColor"), ("vertical-align", "0.1em")]);
    s.rule(".status-accepted,.status-resolved", &[("color", "var(--ok)")]);
    s.rule(".status-rejected", &[("color", "var(--danger)")]);
    s.rule(".issue", &[("margin", "0 0 1.4em"), ("padding", "2px 18px 4px"), ("border-radius", "12px"), ("box-shadow", "inset 0 0 0 1px var(--line)")]);
    s.rule(".issue h3", &[("margin-top", "0.9em")]);
    s.rule(".rfc-index", &[("list-style", "none"), ("padding", "0")]);
    s.rule(".rfc-index li", &[("margin", "0 0 1em")]);
    s.rule(".rfc-index .num", &[("color", "var(--ink-3)"), ("margin-right", "0.3em")]);
    s.rule(".references", &[("font-size", "14px")]);
    s.rule(".references li", &[("margin", "0 0 0.5em")]);
    s.rule("sup.cite", &[("font-size", "0.7em"), ("margin-left", "0.15em")]);
    s.rule(".doc sup.cite a", &[("text-decoration", "none"), ("color", "var(--ink-3)")]);
    s.rule(".codeblock", &[("position", "relative"), ("min-width", "0"), ("margin", "0 0 1.3em"), ("border-radius", "12px"), ("background", "var(--code-bg)"), ("box-shadow", "inset 0 0 0 1px var(--line)"), ("overflow", "hidden")]);
    s.rule(".codeblock pre", &[("margin", "0"), ("padding", "14px 16px"), ("overflow-x", "auto"), ("font-size", "13.5px"), ("line-height", "1.6"), ("tab-size", "4")]);
    s.rule(".codeblock code,.cmd code", &[("font-family", "var(--font-mono)"), ("font-size", "inherit"), ("background", "none"), ("padding", "0")]);
    s.rule(".cmd", &[("display", "flex"), ("align-items", "center"), ("justify-content", "space-between"), ("gap", "12px"), ("margin", "0 0 1.3em"), ("padding", "0 6px 0 14px"), ("border-radius", "12px"), ("background", "var(--code-bg)"), ("box-shadow", "inset 0 0 0 1px var(--line)")]);
    s.rule(".cmd pre", &[("margin", "0"), ("padding", "11px 0"), ("overflow-x", "auto"), ("font-size", "14px"), ("background", "none")]);
    s.rule(".cmd pre::before", &[("content", "'$ '"), ("color", "var(--ink-4)"), ("user-select", "none")]);
    s.rule(".cmd button", &[("flex", "none"), ("padding", "5px 10px"), ("border", "0"), ("border-radius", "8px"), ("background", "var(--s-tint)"), ("color", "var(--ink-1)"), ("font", "inherit"), ("font-size", "13px"), ("cursor", "pointer")]);
    s.rule(".cmd button:hover", &[("background", "var(--bg-4)")]);
    s.rule(".picks", &[("display", "flex"), ("flex-wrap", "wrap"), ("align-items", "center"), ("gap", "6px"), ("margin", "0 0 14px"), ("padding", "0"), ("border", "0"), ("min-width", "0")]);
    s.rule(".picks .what", &[("min-width", "4.6rem"), ("margin-right", "4px"), ("color", "var(--ink-3)"), ("font-size", "12.5px")]);
    s.rule(".picks label", &[("position", "relative"), ("display", "inline-flex")]);
    s.rule(".picks input", &[("position", "absolute"), ("inset", "0"), ("opacity", "0"), ("margin", "0"), ("cursor", "pointer")]);
    s.rule(".picks label span", &[("padding", "5px 12px"), ("border-radius", "999px"), ("box-shadow", "inset 0 0 0 1px var(--line)"), ("color", "var(--ink-2)"), ("font-size", "14px"), ("line-height", "1.4"), ("transition", "background 0.15s,color 0.15s,box-shadow 0.15s")]);
    s.rule(".picks label:hover span", &[("box-shadow", "inset 0 0 0 1px var(--line-2)"), ("color", "var(--ink-1)")]);
    s.rule(".picks input:checked + span", &[("background", "var(--ink-1)"), ("box-shadow", "none"), ("color", "var(--bg)"), ("font-weight", "500")]);
    s.rule(".picker > .panel", &[("display", "none")]);
    s.rule(".picker:has(> .picks > label:nth-of-type(1) > input:checked) > .panel:nth-of-type(1)", &[("display", "block")]);
    s.rule(".picker:has(> .picks > label:nth-of-type(2) > input:checked) > .panel:nth-of-type(2)", &[("display", "block")]);
    s.rule(".picker:has(> .picks > label:nth-of-type(3) > input:checked) > .panel:nth-of-type(3)", &[("display", "block")]);
    s.rule(".picker:has(> .picks > label:nth-of-type(4) > input:checked) > .panel:nth-of-type(4)", &[("display", "block")]);

    // Shell (sidebar, pane, header, toc, pager, search modal, view transitions)
    s.rule(".icon", &[("width", "16px"), ("height", "16px"), ("flex", "none")]);
    s.rule(".sr", &[("position", "absolute"), ("width", "1px"), ("height", "1px"), ("margin", "-1px"), ("padding", "0"), ("overflow", "hidden"), ("clip", "rect(0 0 0 0)"), ("white-space", "nowrap"), ("border", "0")]);
    s.rule(".frame", &[("display", "grid"), ("grid-template-columns", "var(--side-w) minmax(0,1fr)"), ("gap", "4px"), ("min-height", "100svh"), ("padding", "6px clamp(8px,1vw,14px) 10px 0"), ("transition", "grid-template-columns 0.22s cubic-bezier(0.2,0.7,0.3,1)")]);
    s.rule("html.side-shut .frame", &[("grid-template-columns", "0 minmax(0,1fr)"), ("padding-left", "clamp(8px,1vw,14px)"), ("gap", "0")]);
    s.rule("html.side-shut .frame > .side", &[("visibility", "hidden"), ("overflow", "hidden"), ("padding", "0")]);
    s.rule(".side", &[("position", "sticky"), ("top", "0"), ("display", "flex"), ("flex-direction", "column"), ("height", "100svh"), ("margin-block", "-6px -10px"), ("padding", "14px 0 0 clamp(8px,1vw,14px)"), ("view-transition-name", "side")]);
    s.rule(".sidetop", &[("display", "flex"), ("align-items", "center"), ("justify-content", "space-between"), ("gap", "8px"), ("margin", "0 8px 12px 0")]);
    s.rule(".brand", &[("display", "block"), ("padding", "2px 6px"), ("border-radius", "8px"), ("line-height", "0")]);
    s.rule(".brand:hover", &[("background", "var(--s-tint)")]);
    s.rule(".logo,.logo img", &[("display", "block")]);
    s.rule(".brand .logo img", &[("width", "112px"), ("height", "32px"), ("image-rendering", "pixelated")]);
    s.rule(".closebtn", &[("display", "none")]);
    s.rule(".searchbtn", &[("display", "flex"), ("align-items", "center"), ("gap", "8px"), ("flex", "none"), ("height", "34px"), ("margin", "0 8px 10px 0"), ("padding", "0 8px 0 10px"), ("border", "0"), ("border-radius", "999px"), ("background", "var(--s-tint)"), ("color", "var(--ink-3)"), ("font", "inherit"), ("font-size", "13.5px"), ("cursor", "pointer")]);
    s.rule(".searchbtn:hover", &[("background", "color-mix(in srgb,var(--ink-1) 9%,transparent)"), ("color", "var(--ink-1)")]);
    s.rule(".searchbtn span", &[("flex", "1"), ("text-align", "left")]);
    s.rule(".searchbtn kbd", &[("padding", "1px 6px"), ("border-radius", "6px"), ("box-shadow", "inset 0 0 0 1px var(--line-2)"), ("font-family", "var(--font-mono)"), ("font-size", "11px"), ("color", "var(--ink-3)")]);
    s.rule(".scrollbox", &[("position", "relative"), ("flex", "1"), ("min-height", "0"), ("overflow-y", "auto"), ("overscroll-behavior", "contain"), ("padding-right", "8px"), ("scrollbar-width", "none")]);
    s.rule(".navlist", &[("position", "relative"), ("padding-bottom", "28px")]);
    s.rule(".sec + .sec", &[("margin-top", "10px")]);
    s.rule(".sec > summary", &[("list-style", "none")]);
    s.rule(".sechead", &[("display", "flex"), ("align-items", "center"), ("gap", "8px"), ("width", "100%"), ("height", "30px"), ("padding", "0 8px"), ("border-radius", "8px"), ("font-size", "12px"), ("font-weight", "500"), ("color", "var(--ink-3)"), ("cursor", "pointer"), ("user-select", "none")]);
    s.rule(".sechead:hover", &[("color", "var(--ink-1)")]);
    s.rule(".row", &[("position", "relative"), ("z-index", "1"), ("display", "flex"), ("align-items", "center"), ("gap", "9px"), ("height", "32px"), ("padding", "0 30px 0 10px"), ("border-radius", "8px"), ("color", "var(--ink-2)"), ("font-size", "14px"), ("text-decoration", "none")]);
    s.rule(".row:hover", &[("color", "var(--ink-1)"), ("background", "color-mix(in srgb,var(--ink-1) 3.5%,transparent)")]);
    s.rule(".row[aria-current='page']", &[("color", "var(--ink-1)"), ("font-weight", "500"), ("background", "var(--s-tint)")]);
    s.rule(".kids", &[("margin", "2px 0 4px 17px"), ("border-left", "1px solid var(--line-2)")]);
    s.rule(".foot", &[("display", "flex"), ("align-items", "center"), ("gap", "4px"), ("flex", "none"), ("padding", "8px 8px 8px 0"), ("border-top", "1px solid var(--line)")]);
    s.rule(".foot a", &[("display", "inline-flex"), ("align-items", "center"), ("height", "28px"), ("padding", "0 8px"), ("border-radius", "8px"), ("color", "var(--ink-3)"), ("font-family", "var(--font-mono)"), ("font-size", "12px"), ("text-decoration", "none")]);
    s.rule(".pane", &[("min-width", "0"), ("border-radius", "16px"), ("box-shadow", "inset 0 0 0 1px var(--line-2)")]);
    s.rule(".mbar,.scrim", &[("display", "none")]);
    s.rule(".topline", &[("position", "sticky"), ("top", "0"), ("z-index", "15"), ("display", "flex"), ("align-items", "center"), ("gap", "8px"), ("min-height", "48px"), ("margin", "1px 1px 0"), ("padding", "8px clamp(12px,2vw,20px)"), ("border-radius", "15px 15px 0 0"), ("background", "color-mix(in srgb,var(--bg) 82%,transparent)"), ("backdrop-filter", "blur(12px)")]);
    s.rule(".tl-btn", &[("display", "inline-flex"), ("align-items", "center"), ("justify-content", "center"), ("width", "30px"), ("height", "30px"), ("padding", "0"), ("border", "0"), ("border-radius", "8px"), ("box-shadow", "inset 0 0 0 1px var(--line-2)"), ("background", "none"), ("color", "var(--ink-2)"), ("cursor", "pointer")]);
    s.rule(".tl-btn:hover", &[("color", "var(--ink-1)"), ("background", "var(--s-tint)")]);
    s.rule(".grid", &[("display", "grid"), ("grid-template-columns", "minmax(0,1fr) 216px"), ("gap", "clamp(24px,3vw,56px)"), ("max-width", "1240px"), ("margin-inline", "auto"), ("padding", "0 clamp(20px,3.5vw,48px)")]);
    s.rule("main", &[("min-width", "0"), ("width", "100%"), ("max-width", "820px"), ("margin-inline", "auto"), ("padding-bottom", "72px")]);
    s.rule(".head", &[("padding", "40px 0 28px")]);
    s.rule(".crumb", &[("display", "flex"), ("align-items", "center"), ("gap", "7px"), ("min-height", "30px"), ("margin", "0 0 14px"), ("font-size", "13px"), ("color", "var(--ink-3)")]);
    s.rule(".crumb a", &[("color", "inherit"), ("text-decoration", "none")]);
    s.rule(".head h1", &[("margin", "0"), ("font-size", "clamp(30px,3.4vw,38px)"), ("line-height", "1.12"), ("font-weight", "600"), ("letter-spacing", "-0.03em"), ("color", "var(--ink-1)")]);
    s.rule(".toc", &[("position", "sticky"), ("top", "28px"), ("align-self", "start"), ("max-height", "calc(100svh - 56px)"), ("overflow-y", "auto"), ("padding", "108px 0 24px"), ("font-size", "13px")]);
    s.rule(".toc p", &[("margin", "0 0 8px"), ("font-size", "12px"), ("font-weight", "500"), ("color", "var(--ink-3)")]);
    s.rule(".toc ul", &[("margin", "0"), ("padding", "0"), ("list-style", "none"), ("border-left", "1px solid var(--line)")]);
    s.rule(".toc a", &[("display", "block"), ("margin-left", "-1px"), ("padding", "4px 12px"), ("border-left", "1px solid transparent"), ("color", "var(--ink-3)"), ("line-height", "1.35"), ("text-decoration", "none")]);
    s.rule(".toc a:hover,.toc a.cur", &[("color", "var(--ink-1)")]);
    s.rule(".toc a.cur", &[("border-left-color", "var(--ink-1)")]);
    s.rule(".search", &[("width", "min(640px,calc(100vw - 24px))"), ("max-height", "min(70vh,560px)"), ("margin", "12vh auto auto"), ("padding", "0"), ("border", "0"), ("border-radius", "14px"), ("background", "var(--bg-3)"), ("color", "var(--ink-2)"), ("box-shadow", "0 0 0 1px var(--line-2),0 30px 70px -20px rgb(0 0 0 / 0.5)"), ("overflow", "hidden")]);
    s.rule(".search::backdrop", &[("background", "rgb(0 0 0 / 0.4)")]);
    s.rule(".search form", &[("display", "flex"), ("align-items", "center"), ("gap", "10px"), ("padding", "0 14px"), ("border-bottom", "1px solid var(--line)")]);
    s.rule(".search input", &[("flex", "1"), ("width", "100%"), ("padding", "14px 0"), ("border", "0"), ("background", "none"), ("color", "var(--ink-1)"), ("font", "inherit"), ("font-size", "16px"), ("outline", "none")]);
    s.rule(".search ul", &[("max-height", "calc(min(70vh,560px) - 56px)"), ("margin", "0"), ("padding", "6px"), ("overflow-y", "auto"), ("list-style", "none")]);
    s.rule(".search li a", &[("display", "block"), ("padding", "8px 10px"), ("border-radius", "8px"), ("color", "var(--ink-2)"), ("text-decoration", "none")]);
    s.rule(".search li a .t", &[("display", "block"), ("color", "var(--ink-1)"), ("font-size", "14px"), ("font-weight", "500")]);
    s.rule(".search li a .p", &[("display", "block"), ("font-size", "13px"), ("color", "var(--ink-3)"), ("overflow", "hidden"), ("text-overflow", "ellipsis"), ("white-space", "nowrap")]);
    s.rule(".search li a:hover,.search li a[aria-selected='true']", &[("background", "var(--s-tint)")]);
    s.rule(".search .none", &[("padding", "14px"), ("font-size", "14px"), ("color", "var(--ink-3)")]);

    s.media("(max-width: 1200px)", |m| {
        m.rule(".grid", &[("grid-template-columns", "minmax(0,1fr)")]);
        m.rule(".toc", &[("display", "none")]);
    });
    s.media("(max-width: 800px)", |m| {
        m.rule(".frame", &[("grid-template-columns", "minmax(0,1fr)"), ("padding", "0 8px 8px")]);
        m.rule(".side", &[("position", "fixed"), ("z-index", "40"), ("top", "0"), ("bottom", "0"), ("left", "0"), ("width", "min(86vw,320px)"), ("height", "auto"), ("margin", "0"), ("padding", "12px 4px 0 12px"), ("background", "var(--bg)"), ("box-shadow", "0 0 0 1px var(--line-2),0 20px 60px rgb(0 0 0 / 0.3)"), ("transform", "translateX(-102%)"), ("visibility", "hidden")]);
        m.rule(".side:target,.side.open", &[("transform", "none"), ("visibility", "visible")]);
        m.rule(".side:target ~ .scrim,.side.open ~ .scrim", &[("display", "block"), ("position", "fixed"), ("z-index", "30"), ("inset", "0"), ("background", "rgb(0 0 0 / 0.4)")]);
        m.rule(".closebtn", &[("display", "grid"), ("place-items", "center"), ("width", "32px"), ("height", "32px"), ("border-radius", "8px"), ("color", "var(--ink-3)"), ("text-decoration", "none")]);
        m.rule(".pane", &[("box-shadow", "none")]);
        m.rule(".topline", &[("display", "none")]);
        m.rule(".mbar", &[("position", "sticky"), ("top", "0"), ("z-index", "20"), ("display", "flex"), ("align-items", "center"), ("gap", "10px"), ("margin", "0 -8px"), ("padding", "8px 12px"), ("background", "color-mix(in srgb,var(--bg) 88%,transparent)"), ("backdrop-filter", "blur(12px)"), ("border-bottom", "1px solid var(--line)")]);
        m.rule(".menubtn", &[("display", "inline-flex"), ("align-items", "center"), ("gap", "6px"), ("height", "32px"), ("padding", "0 10px"), ("border", "0"), ("border-radius", "8px"), ("box-shadow", "inset 0 0 0 1px var(--line-2)"), ("background", "none"), ("color", "var(--ink-1)"), ("font", "inherit"), ("font-size", "13.5px"), ("text-decoration", "none"), ("cursor", "pointer")]);
        m.rule(".mbrand", &[("flex", "1"), ("line-height", "0")]);
        m.rule(".mbrand .logo img", &[("width", "112px"), ("height", "32px"), ("image-rendering", "pixelated")]);
    });

    s.finish()
}

pub(crate) fn emit_explore_css<'a>(alloc: Alloc<'a>) -> Result<RenderBuffer<'a>, AllocFailure> {
    let mut s = CssSheet::new_in(1024, alloc);
    s.font_face(FontFace {
        family: "Berkeley Mono",
        src_woff2: "../fonts/BerkeleyMono-Variable.woff2",
        weight: "100 700",
        display: "swap",
    });
    s.rule("*", &[("box-sizing", "border-box")]);
    s.rule("html,body", &[
        ("margin", "0"),
        ("padding", "0"),
        ("width", "100%"),
        ("height", "100%"),
        ("overflow", "hidden"),
        ("background", "#101011"),
        ("font-family", "'Berkeley Mono',ui-monospace,SFMono-Regular,Menlo,monospace"),
        ("font-feature-settings", "\"liga\" 1,\"calt\" 1"),
        ("font-variant-ligatures", "contextual common-ligatures"),
    ]);
    s.rule("#gpu", &[
        ("position", "fixed"),
        ("inset", "0"),
        ("width", "100%"),
        ("height", "100%"),
        ("display", "block"),
        ("touch-action", "none"),
    ]);
    s.finish()
}

pub(crate) fn emit_graph_css<'a>(alloc: Alloc<'a>) -> Result<RenderBuffer<'a>, AllocFailure> {
    let mut s = CssSheet::new_in(6 * 1024, alloc);
    s.rule(":root", &[
        ("--bg", "#16161e"),
        ("--panel", "rgba(26,27,38,0.92)"),
        ("--line", "#2f3549"),
        ("--text", "#c0caf5"),
        ("--muted", "#7a82a8"),
        ("--accent", "#7aa2f7"),
        ("font", "13px/1.45 ui-sans-serif,system-ui,-apple-system,\"Segoe UI\",sans-serif"),
        ("color", "var(--text)"),
        ("background", "var(--bg)"),
        ("color-scheme", "dark"),
    ]);
    s.rule("*", &[("box-sizing", "border-box")]);
    s.rule("html,body", &[("margin", "0"), ("height", "100%"), ("overflow", "hidden")]);
    s.rule("#stage", &[("position", "fixed"), ("inset", "0"), ("cursor", "grab"), ("touch-action", "none")]);
    s.rule("#stage.over-node", &[("cursor", "pointer")]);
    s.rule("#stage.panning", &[("cursor", "grabbing")]);
    s.rule("#stage canvas", &[("position", "absolute"), ("inset", "0"), ("width", "100%"), ("height", "100%"), ("display", "block")]);
    s.rule("#labels", &[("pointer-events", "none")]);
    s.rule("#bar", &[("position", "fixed"), ("top", "12px"), ("left", "12px"), ("right", "12px"), ("display", "flex"), ("align-items", "center"), ("gap", "12px"), ("pointer-events", "none")]);
    s.rule("#bar > *", &[("pointer-events", "auto")]);
    s.rule(".home", &[("color", "var(--text)"), ("font-weight", "600"), ("text-decoration", "none")]);
    s.rule(".home:hover", &[("color", "var(--accent)")]);
    s.rule(".title", &[("color", "var(--muted)")]);
    s.rule("#stats", &[("margin-left", "auto"), ("color", "var(--muted)"), ("font-size", "12px"), ("background", "var(--panel)"), ("padding", "4px 8px"), ("border-radius", "6px")]);
    s.rule(".search", &[("position", "relative"), ("width", "min(360px,40vw)")]);
    s.rule(".search input", &[("width", "100%"), ("padding", "7px 28px 7px 10px"), ("border", "1px solid var(--line)"), ("border-radius", "8px"), ("background", "var(--panel)"), ("color", "var(--text)"), ("font", "inherit"), ("outline", "none")]);
    s.rule(".search input:focus", &[("border-color", "var(--accent)")]);
    s.rule(".search kbd", &[("position", "absolute"), ("right", "8px"), ("top", "7px")]);
    s.rule("kbd", &[("font", "11px ui-monospace,monospace"), ("color", "var(--muted)"), ("border", "1px solid var(--line)"), ("border-radius", "4px"), ("padding", "0 4px")]);
    s.rule("#results", &[("position", "absolute"), ("top", "calc(100% + 4px)"), ("left", "0"), ("right", "0"), ("margin", "0"), ("padding", "4px"), ("list-style", "none"), ("background", "var(--panel)"), ("border", "1px solid var(--line)"), ("border-radius", "8px"), ("max-height", "60vh"), ("overflow", "auto")]);
    s.rule("aside", &[("position", "fixed"), ("background", "var(--panel)"), ("border", "1px solid var(--line)"), ("border-radius", "10px"), ("padding", "10px 12px"), ("backdrop-filter", "blur(6px)")]);
    s.rule("#controls", &[("left", "12px"), ("bottom", "12px"), ("width", "200px"), ("max-height", "calc(100vh - 80px)"), ("overflow", "auto")]);
    s.rule("#controls .line", &[("display", "flex"), ("align-items", "center"), ("gap", "8px"), ("margin", "4px 0")]);
    s.rule("#controls select", &[("background", "var(--bg)"), ("color", "var(--text)"), ("border", "1px solid var(--line)"), ("border-radius", "5px"), ("font", "inherit")]);
    s.rule("#controls button", &[("background", "var(--bg)"), ("color", "var(--text)"), ("border", "1px solid var(--line)"), ("border-radius", "6px"), ("padding", "3px 10px"), ("font", "inherit"), ("cursor", "pointer")]);
    s.rule("#controls .hint", &[("color", "var(--muted)"), ("font-size", "11px"), ("margin", "8px 0 0")]);
    s.rule("#details", &[("right", "12px"), ("top", "56px"), ("bottom", "12px"), ("width", "min(360px,42vw)"), ("overflow", "auto")]);
    s.rule("#message", &[("position", "fixed"), ("inset", "0"), ("display", "flex"), ("flex-direction", "column"), ("align-items", "center"), ("justify-content", "center"), ("padding", "24px"), ("text-align", "center"), ("background", "var(--bg)")]);
    s.rule("#message[hidden]", &[("display", "none")]);
    s.finish()
}
