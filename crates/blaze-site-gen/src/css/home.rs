//! Typed Blaze CSS definitions for `/` and `/charter` (`blaze-home.css`) — replaces
//! `site/styles/home.css`.

use blaze_own::{Alloc, String as OwnString};

use super::{CssSheet, write_fonts};

pub(crate) fn emit_home_css<'a>(alloc: Alloc<'a>) -> OwnString<Alloc<'a>> {
    let mut s = CssSheet::new_in(36 * 1024, alloc);
    write_fonts(&mut s);

    // Core tokens & light/machine palette
    s.rule(":root", &[
        ("color-scheme", "light dark"),
        ("--forest-ink", "#101813"),
        ("--forest-panel", "#18231d"),
        ("--forest-edge", "#39483a"),
        ("--cream", "#f3e6c7"),
        ("--secondary", "#b4bca5"),
        ("--amber", "#ffc566"),
        ("--copper", "#ed783c"),
        ("--display", "'Jersey 10',var(--pixel)"),
        ("--pixel", "\"Departure Mono\",\"Berkeley Mono\",ui-monospace,Menlo,monospace"),
        ("--sans", "\"Inter\",-apple-system,BlinkMacSystemFont,\"Segoe UI\",system-ui,sans-serif"),
        ("--mono", "\"Berkeley Mono\",ui-monospace,SFMono-Regular,Menlo,monospace"),
        ("--fs-body", "18px"),
        ("--fs-small", "14px"),
        ("--gutter", "clamp(20px,5vw,72px)"),
        ("--bar-h", "64px"),
        ("--fade", "120ms ease"),
        ("--px", "3px"),
        ("--npx", "calc(-1 * var(--px))"),
        ("--px2", "calc(2 * var(--px))"),
    ]);
    s.rule(":root,.machine", &[
        ("--page", "#f0ebdd"),
        ("--panel", "#faf6ea"),
        ("--panel-hi", "#fffdf6"),
        ("--deep", "#e3dbc6"),
        ("--shade", "#c5baa0"),
        ("--hair", "#d3cab3"),
        ("--ink", "#20241f"),
        ("--ink-soft", "#444a42"),
        ("--ink-quiet", "#595f55"),
        ("--line", "#20241f"),
        ("--chip", "#20241f"),
        ("--on-chip", "#faf6ea"),
        ("--chip-dim", "#d6cfbc"),
        ("--bevel-hi", "#fffdf6"),
        ("--focus", "#4d5d70"),
        ("--moss", "#4d6a3a"),
        ("--moss-deep", "#3b5329"),
        ("--moss-pale", "#a8bd8a"),
        ("--rust", "#9a4a26"),
        ("--fire", "#d6401c"),
        ("--fire-deep", "#c4381a"),
        ("--fire-shade", "#b0300e"),
        ("--fire-ink", "#b0300e"),
        ("--fire-text", "#c03616"),
        ("--ember", "#ee7a2b"),
        ("--flame", "#f6c55a"),
        ("--slate", "#4d5d70"),
        ("--slate-deep", "#3a4756"),
        ("--slate-pale", "#9db4cc"),
        ("--slate-ink", "#4d5d70"),
        ("--on-fire", "#fff8ea"),
        ("--on-slate", "#faf6ea"),
        ("--on-flame", "#20241f"),
        ("--win", "#fdeebd"),
        ("--mark", "rgba(246,197,90,0.5)"),
        ("--mark-strong", "rgba(246,197,90,0.7)"),
        ("--crt", "#161b17"),
        ("--crt-ink", "#ebe6d5"),
        ("--crt-dim", "#98a391"),
        ("--crt-fire", "#ff9d5c"),
        ("--night", "#121713"),
        ("--hud-ink", "#f3eedd"),
        ("--box", "0 var(--npx) 0 var(--line),0 var(--px) 0 var(--line),var(--npx) 0 0 var(--line),var(--px) 0 0 var(--line)"),
        ("--drop", "var(--px) var(--px2) 0 var(--shade),var(--px2) var(--px) 0 var(--shade),var(--px) var(--px) 0 var(--shade)"),
        ("--bevel", "inset var(--npx) var(--npx) 0 var(--shade),inset var(--px) var(--px) 0 var(--bevel-hi)"),
    ]);
    s.media("(prefers-color-scheme: dark)", |m| {
        m.rule(":root", &[
            ("--page", "#121713"),
            ("--panel", "#1e251d"),
            ("--panel-hi", "#262f24"),
            ("--deep", "#2c3529"),
            ("--shade", "#070a08"),
            ("--hair", "#333d30"),
            ("--ink", "#f3eedd"),
            ("--ink-soft", "#d3cdba"),
            ("--ink-quiet", "#a5ac99"),
            ("--line", "#b8b196"),
            ("--chip", "#34402f"),
            ("--on-chip", "#f3eedd"),
            ("--chip-dim", "#b9c0ad"),
            ("--bevel-hi", "rgba(243,238,221,0.14)"),
            ("--focus", "#f6c55a"),
            ("--moss", "#84a664"),
            ("--moss-deep", "#b3c896"),
            ("--rust", "#e08a5c"),
            ("--fire", "#f06030"),
            ("--fire-shade", "#c4381a"),
            ("--fire-ink", "#ff9d5c"),
            ("--fire-text", "#f06030"),
            ("--ember", "#f58a3c"),
            ("--slate", "#7189a3"),
            ("--slate-deep", "#55697f"),
            ("--slate-ink", "#9db4cc"),
            ("--on-slate", "#0e120f"),
            ("--win", "#3d2d15"),
            ("--mark", "rgba(246,197,90,0.26)"),
            ("--mark-strong", "rgba(246,197,90,0.4)"),
            ("--crt", "#0b0f0c"),
        ]);
    });

    // Document base
    s.rule("html", &[("background", "var(--page)")]);
    s.rule("html:has(.hero .print)", &[("background", "var(--forest-ink)")]);
    s.rule(".home,.home .machine", &[
        ("color-scheme", "dark"), ("--page", "var(--forest-ink)"), ("--night", "var(--forest-ink)"),
        ("--panel", "var(--forest-panel)"), ("--panel-hi", "var(--forest-edge)"),
        ("--deep", "var(--forest-edge)"), ("--shade", "#0a0f0c"), ("--hair", "var(--forest-edge)"),
        ("--line", "var(--forest-edge)"), ("--ink", "var(--cream)"), ("--hud-ink", "var(--cream)"),
        ("--ink-soft", "var(--secondary)"), ("--ink-quiet", "var(--secondary)"),
        ("--chip", "var(--forest-panel)"), ("--on-chip", "var(--amber)"), ("--focus", "var(--amber)"),
        ("--moss", "var(--forest-edge)"), ("--moss-deep", "var(--secondary)"),
        ("--fire", "var(--copper)"), ("--fire-ink", "var(--amber)"), ("--fire-text", "var(--copper)"),
        ("--ember", "var(--copper)"), ("--flame", "var(--amber)"), ("--on-flame", "var(--forest-ink)"),
        ("--crt", "var(--forest-ink)"), ("--crt-ink", "var(--cream)"), ("--crt-dim", "var(--secondary)"),
        ("--crt-fire", "var(--amber)"), ("--box", "0 0 0 1px var(--forest-edge)"),
        ("--drop", "0 3px var(--shade)"), ("--bevel", "inset 0 0 0 1px var(--forest-edge)"),
    ]);
    s.rule("html:has(.hero .print) body", &[("background", "var(--page)")]);
    s.rule("html,body", &[("margin", "0"), ("padding", "0"), ("min-height", "100%"), ("overflow-x", "clip")]);
    s.rule("body", &[("position", "relative"), ("color", "var(--ink)"), ("font", "400 var(--fs-body)/1.65 var(--sans)"), ("-webkit-font-smoothing", "antialiased"), ("text-rendering", "optimizeLegibility")]);
    s.rule("::selection", &[("background", "var(--mark-strong)")]);
    s.rule(".defs", &[("position", "absolute"), ("width", "0"), ("height", "0"), ("overflow", "hidden")]);
    s.rule(".sr", &[("position", "absolute"), ("width", "1px"), ("height", "1px"), ("overflow", "hidden"), ("clip", "rect(0 0 0 0)"), ("white-space", "nowrap")]);
    s.rule(".lnk", &[("color", "inherit"), ("text-decoration", "none")]);
    s.rule(".lnk-u", &[("color", "var(--ink)"), ("text-decoration", "underline"), ("text-decoration-color", "var(--fire)"), ("text-decoration-thickness", "2px"), ("text-underline-offset", "4px")]);
    s.rule(".lnk-u:hover", &[("color", "var(--fire-ink)")]);
    s.rule("a:focus-visible,button:focus-visible,[tabindex]:focus-visible", &[("outline", "3px solid var(--focus)"), ("outline-offset", "3px")]);
    s.rule(".page", &[("max-width", "1440px"), ("margin", "0 auto"), ("padding", "0 var(--gutter) 56px"), ("box-sizing", "border-box")]);
    s.rule(".page-doc", &[("max-width", "calc(720px + 2 * var(--gutter))")]);

    // Pixel details & animations
    s.rule(".px", &[("display", "inline-block"), ("flex", "none"), ("shape-rendering", "crispEdges")]);
    s.rule(".pf-k", &[("fill", "#1d1a16")]);
    s.rule(".pf-a", &[("fill", "var(--fire)")]);
    s.rule(".pf-b", &[("fill", "var(--ember)")]);
    s.rule(".pf-c", &[("fill", "var(--flame)")]);
    s.rule(".pf-w", &[("fill", "#fff6d8")]);
    s.rule(".pm", &[("fill", "currentColor")]);
    s.rule(".ps-a", &[("fill", "var(--moss)")]);
    s.rule(".ps-b", &[("fill", "var(--moss-pale)")]);
    s.rule(".ps-c", &[("fill", "var(--rust)")]);
    s.keyframes("burn-b", &[
        ("0%,100%", &[("fill", "var(--ember)")]),
        ("40%", &[("fill", "#f39a3d")]),
        ("70%", &[("fill", "#e7631f")]),
    ]);
    s.keyframes("burn-c", &[
        ("0%,100%", &[("fill", "var(--flame)")]),
        ("30%", &[("fill", "#fde49a")]),
        ("60%", &[("fill", "#f4ad42")]),
    ]);
    s.keyframes("nudge", &[
        ("0%,100%", &[("translate", "0 0")]),
        ("50%", &[("translate", "3px 0")]),
    ]);
    s.rule(".hud,.tag,.chart-head,.hud-chip,.ctoc-num", &[("font-family", "var(--pixel)"), ("font-weight", "400"), ("font-variant-ligatures", "none")]);
    s.rule(".hud", &[("margin", "0"), ("font-size", "11px"), ("line-height", "1"), ("letter-spacing", "0.1em"), ("text-transform", "uppercase"), ("color", "var(--moss-deep)")]);
    s.rule(".dither", &[("display", "block"), ("width", "100%"), ("height", "16px"), ("border-top", "var(--px) solid var(--moss)"), ("shape-rendering", "crispEdges")]);
    s.rule(".dz-moss", &[("fill", "var(--moss)")]);
    s.rule(".dz-page", &[("fill", "var(--page)")]);
    s.rule(".dz-night", &[("fill", "var(--night)")]);
    s.rule(".fox", &[("display", "block"), ("height", "auto"), ("image-rendering", "pixelated")]);

    // Side rail (desktop)
    s.rule(".rail-toc", &[("display", "none")]);
    s.media("(min-width: 1180px)", |m| {
        m.rule(".rail-toc", &[("position", "fixed"), ("top", "50%"), ("right", "12px"), ("translate", "0 -50%"), ("z-index", "20"), ("display", "flex"), ("flex-direction", "column"), ("align-items", "center")]);
        m.rule(".rail-link", &[("position", "relative"), ("display", "grid"), ("place-items", "center"), ("width", "40px"), ("height", "34px"), ("text-decoration", "none")]);
        m.rule(".rail-no", &[("display", "grid"), ("place-items", "center"), ("width", "24px"), ("height", "24px"), ("box-sizing", "border-box"), ("padding-top", "1px"), ("background", "var(--panel)"), ("box-shadow", "0 0 0 2px var(--line)"), ("font", "400 11px/1 var(--pixel)"), ("color", "var(--ink)")]);
        m.rule(".rail-link:hover .rail-no", &[("background", "var(--flame)"), ("color", "var(--on-flame)")]);
        m.rule(".rail-here .rail-no,.rail-here:hover .rail-no", &[("background", "var(--chip)"), ("box-shadow", "0 0 0 2px var(--chip)"), ("color", "var(--flame)")]);
        m.rule(".rail-next .rail-no", &[("background", "var(--page)"), ("box-shadow", "none"), ("outline", "2px dashed var(--ink-quiet)"), ("color", "var(--ink-quiet)")]);
        m.rule(".rail-dot::after", &[("content", "\"\""), ("width", "8px"), ("height", "8px"), ("background", "currentColor")]);
        m.rule(".rail-sep", &[("height", "12px")]);
        m.rule(".rail-label", &[("position", "absolute"), ("right", "100%"), ("top", "50%"), ("translate", "0 -50%"), ("margin-right", "6px"), ("padding", "8px 10px 7px"), ("background", "var(--chip)"), ("font", "400 11px/1 var(--pixel)"), ("letter-spacing", "0.06em"), ("text-transform", "uppercase"), ("color", "var(--on-chip)"), ("white-space", "nowrap"), ("opacity", "0"), ("pointer-events", "none")]);
        m.rule(".rail-link:hover .rail-label,.rail-link:focus-visible .rail-label", &[("opacity", "1")]);
    });

    // Align the navigation with the letterforms below the flame tips.
    s.rule(".bar", &[("height", "var(--bar-h)"), ("display", "flex"), ("align-items", "center"), ("justify-content", "space-between"), ("gap", "24px"), ("font-size", "13px"), ("color", "var(--ink)")]);
    s.rule(".bar-left,.bar-by,.bar-links,.bar .lnk", &[("display", "flex"), ("align-items", "center")]);
    s.rule(".bar-left", &[("gap", "24px")]);
    s.rule(".logo", &[("display", "inline-flex"), ("align-items", "center"), ("min-height", "44px")]);
    super::write_wordmark(&mut s);
    s.rule(".bar-by", &[("gap", "18px"), ("white-space", "nowrap"), ("color", "var(--ink-soft)")]);
    s.rule(".bar-by::before", &[("content", "\"\""), ("width", "1px"), ("height", "24px"), ("background", "currentColor"), ("opacity", ".38")]);
    s.rule(".bar-by .lnk", &[("gap", "9px"), ("font", "400 12px/1 var(--pixel)")]);
    s.rule(".bar .lnk", &[("min-height", "44px")]);
    s.rule(".bar-links .lnk", &[("min-width", "44px"), ("justify-content", "center")]);
    s.rule(".bar-links", &[("gap", "clamp(20px,2.4vw,38px)")]);
    s.rule(".bar .hud-chip", &[("gap", "8px"), ("font", "400 14px/1 var(--pixel)"), ("text-decoration", "none")]);
    s.rule(".bar .lnk:is(:hover,:focus-visible),.bar .lnk-here", &[("color", "var(--nav-accent,var(--fire-ink))")]);
    s.rule(".bar .hud-chip:not(:last-child):is(:hover,:focus-visible),.bar .lnk-here", &[("text-decoration", "underline"), ("text-underline-offset", "6px"), ("text-decoration-thickness", "2px")]);
    s.rule(".bar .hud-chip:last-child", &[("padding-inline", "16px"), ("min-height", "38px"), ("background", "var(--forest-ink)"), ("color", "var(--amber)"), ("box-shadow", "2px 0 var(--forest-edge),-2px 0 var(--forest-edge),0 2px var(--forest-edge),0 -2px var(--forest-edge)")]);
    s.rule(".bar .hud-chip:last-child:is(:hover,:focus-visible)", &[("background", "var(--forest-panel)"), ("box-shadow", "2px 0 var(--amber),-2px 0 var(--amber),0 2px var(--amber),0 -2px var(--amber)")]);
    s.rule(".page-doc .bar", &[("--bar-h", "82px"), ("box-sizing", "border-box"), ("padding-bottom", "3px"), ("background", "repeating-linear-gradient(90deg,var(--shade) 0 6px,transparent 6px 12px) left bottom / 100% 3px no-repeat")]);
    s.rule(".page-doc .bar-links", &[("gap", "18px")]);

    // Hero & ending title screen
    s.rule(".hero,.ending", &[
        ("--art", "2px"),
        ("--k", "2"),
        ("--title-px", "calc(var(--art) * var(--k))"),
        ("--text-face", "'Jersey 15'"),
        ("--text-size", "27px"),
        ("--text-o", "1px"),
        ("--scene-warm", "0"),
        ("--title-ink", "var(--cream)"),
        ("--title-shade", "color-mix(in oklab,#1f1308 calc(var(--scene-warm) * 100%),#0b100e)"),
        ("--o", "var(--art)"),
        ("--d", "var(--title-px)"),
        ("--title-cast", "var(--o) 0 0 var(--title-shade),calc(var(--o) * -1) 0 0 var(--title-shade),0 var(--o) 0 var(--title-shade),0 calc(var(--o) * -1) 0 var(--title-shade),var(--d) var(--d) 0 var(--title-shade)"),
        ("--text-cast", "var(--text-o) 0 0 var(--title-shade),calc(var(--text-o) * -1) 0 0 var(--title-shade),0 var(--text-o) 0 var(--title-shade),0 calc(var(--text-o) * -1) 0 var(--title-shade),var(--text-o) var(--text-o) 0 var(--title-shade)"),
        ("--cmd-size", "16.5px"),
        ("--cmd-pad", "18px"),
    ]);
    s.media("(min-resolution: 1.25dppx)", |m| {
        m.rule(".hero,.ending", &[("--art", "1.6px"), ("--k", "3"), ("--text-face", "'Jersey 10'"), ("--text-size", "calc(var(--art) * 56 / 3)"), ("--text-o", "var(--art)"), ("--cmd-size", "calc(var(--art) * 11)")]);
    });
    s.rule(".ending", &[("--scene-warm", "0.7"), ("--col", "max(548px,calc(var(--cmd-size) * 32 + 76px))"), ("position", "relative"), ("isolation", "isolate"), ("display", "grid"), ("min-height", "min(100svh,940px)"), ("margin-top", "clamp(72px,8vw,120px)"), ("background", "var(--night)"), ("color", "var(--hud-ink)")]);
    s.rule(".hero", &[("--bar-h", "96px"), ("--col", "max(548px,calc(var(--title-px) * 124),calc(var(--cmd-size) * 32 + 76px))"), ("--foot", "clamp(36px,6.5vh,64px)"), ("position", "relative"), ("isolation", "isolate"), ("display", "grid"), ("grid-template-rows", "auto minmax(0,1fr)"), ("min-height", "max(31vw,min(100svh,65vw,900px))"), ("background", "var(--night)"), ("color", "var(--hud-ink)")]);
    s.rule(".hero .bar", &[("--nav-accent", "var(--amber)"), ("position", "relative"), ("z-index", "3"), ("box-sizing", "border-box"), ("padding", "0 var(--gutter)"), ("color", "var(--cream)"), ("text-shadow", "1px 2px 0 var(--forest-ink)")]);
    s.rule(".hero .bar::before", &[("content", "\"\""), ("position", "absolute"), ("inset", "0 0 -50px"), ("z-index", "-1"), ("background", "linear-gradient(#0c0e13ad,#0c0e1366 55%,transparent)"), ("pointer-events", "none")]);
    s.rule(".hero .logo-mark img", &[("width", "129px")]);
    s.rule(".hero .logo-mark,.footer-night .logo-mark", &[("filter", "drop-shadow(2px 3px 0 #1c130e)")]);
    s.rule(".hero .bar-by,.hero .bar-links", &[("translate", "0 12px")]);
    s.rule(".hero .bar-by", &[("color", "var(--cream)")]);
    s.rule(".hero :focus-visible,.install :focus-visible", &[("outline-color", "var(--flame)")]);
    s.rule(".print", &[("position", "absolute"), ("inset", "0"), ("z-index", "0"), ("margin", "0"), ("overflow", "hidden")]);
    s.rule(".print-still,.print-still img,.print-live,.ending-still,.ending-still img", &[("position", "absolute"), ("inset", "0"), ("display", "block"), ("width", "100%"), ("height", "100%")]);
    s.rule(".print-still img,.ending-still img", &[("object-fit", "cover"), ("image-rendering", "crisp-edges"), ("image-rendering", "pixelated")]);
    s.rule(".print-live", &[("object-fit", "cover"), ("image-rendering", "crisp-edges"), ("image-rendering", "pixelated"), ("opacity", "0"), ("transition", "opacity 0.3s ease")]);
    s.rule(".print[data-live] .print-live", &[("opacity", "1")]);
    s.rule(".print[data-live] .print-still", &[("visibility", "hidden"), ("transition", "visibility 0s 0.3s")]);
    super::fire::write_fire(&mut s);
    s.rule(".print-sound", &[("display", "none"), ("position", "absolute"), ("z-index", "2"), ("left", "var(--gutter)"), ("bottom", "32px"), ("align-items", "center"), ("gap", "8px"), ("min-height", "44px"), ("padding", "0 12px"), ("border", "1px solid var(--forest-edge)"), ("background", "var(--forest-ink)"), ("color", "var(--cream)"), ("font", "400 12px/1 var(--pixel)"), ("cursor", "pointer")]);
    s.rule(".print[data-live] .print-shade", &[("display", "none")]);
    s.rule(".print[data-live] + .print-sound", &[("display", "inline-flex")]);
    s.rule(".print-sound:is(:hover,[aria-pressed=\"true\"])", &[("color", "var(--amber)"), ("border-color", "currentColor")]);
    s.rule(".print-sound[aria-pressed=\"false\"] .audible,.print-sound[aria-pressed=\"true\"] .muted", &[("display", "none")]);
    s.rule(".dither-hero", &[("position", "absolute"), ("left", "0"), ("bottom", "0"), ("z-index", "1"), ("border", "0"), ("scale", "1 -1"), ("pointer-events", "none")]);
    s.rule(".hero-words", &[("position", "relative"), ("z-index", "2"), ("grid-row", "2"), ("justify-self", "end"), ("align-self", "center"), ("display", "flex"), ("flex-direction", "column"), ("box-sizing", "border-box"), ("width", "min(var(--col),calc(100% - 2 * var(--gutter)))"), ("margin", "clamp(6px,2.6vh,30px) var(--gutter) var(--foot) 0")]);
    s.rule(".hero-dock", &[("margin-top", "clamp(24px,4.8vh,44px)")]);
    s.rule(".title", &[("position", "relative"), ("margin", "0"), ("font", "400 calc(var(--title-px) * 56 / 3) / calc(var(--title-px) * 16) var(--display)"), ("text-wrap", "balance"), ("color", "var(--title-ink)"), ("text-shadow", "var(--title-cast)"), ("-webkit-font-smoothing", "none")]);
    s.rule(".hero-sub", &[("position", "relative"), ("margin", "calc(var(--title-px) * 3) 0 0"), ("font", "400 var(--text-size)/1.18 var(--text-face),var(--pixel)"), ("letter-spacing", "0.015em"), ("word-spacing", "0.08em"), ("color", "var(--title-ink)"), ("text-shadow", "var(--text-cast)"), ("-webkit-font-smoothing", "none")]);

    // A single terminal with OS tabs, a copyable command and the repository link below.
    s.rule(".install", &[("position", "relative")]);
    s.rule(".install-os,.cmd", &[("display", "flex"), ("box-sizing", "border-box"), ("border", "1px solid var(--forest-edge)")]);
    s.rule(".install-os", &[("background", "var(--forest-panel)"), ("border-bottom", "0")]);
    s.rule(".os-tab", &[("appearance", "none"), ("display", "inline-flex"), ("align-items", "center"), ("justify-content", "center"), ("gap", "7px"), ("min-height", "40px"), ("padding", "0 var(--cmd-pad)"), ("border", "0"), ("background", "transparent"), ("font", "400 12px/1.3 var(--pixel)"), ("color", "var(--secondary)"), ("cursor", "pointer")]);
    s.rule(".os-tab:hover", &[("color", "var(--cream)")]);
    s.rule(".os-tab[aria-selected=\"true\"]", &[("box-shadow", "inset 0 -2px var(--amber)"), ("color", "var(--amber)")]);
    s.rule(".os-note", &[("font-size", ".9em")]);
    s.rule(".cmd", &[("position", "relative"), ("align-items", "center"), ("gap", "12px"), ("min-height", "64px"), ("padding", "10px 12px 10px var(--cmd-pad)"), ("background", "var(--forest-ink)"), ("font", "400 var(--cmd-size)/1.5 var(--pixel)"), ("color", "var(--cream)"), ("cursor", "pointer")]);
    s.rule(".cmd-text", &[("flex", "1"), ("min-width", "0"), ("text-wrap", "balance"), ("overflow-wrap", "anywhere")]);
    s.rule(".cmd-line::selection", &[("background", "var(--amber)"), ("color", "var(--forest-ink)")]);
    s.rule(".cmd-prompt", &[("color", "var(--amber)"), ("user-select", "none")]);
    s.rule(".cmd-hint", &[("display", "inline-flex"), ("align-items", "center"), ("justify-content", "center"), ("gap", "8px"), ("flex", "none"), ("min-height", "36px"), ("min-width", "36px"), ("padding", "0 10px"), ("border", "1px solid var(--forest-edge)"), ("background", "var(--forest-panel)"), ("font", "400 12px/1 var(--pixel)"), ("color", "var(--cream)"), ("cursor", "pointer")]);
    s.rule(".cmd:hover .cmd-hint,.cmd-hint:focus-visible", &[("color", "var(--amber)"), ("border-color", "currentColor")]);
    s.rule(".cmd-done", &[("position", "absolute"), ("right", "12px"), ("color", "var(--amber)"), ("font", "400 12px/1 var(--pixel)"), ("visibility", "hidden")]);
    s.rule(".cmd[data-state=\"copied\"] .cmd-hint > *", &[("visibility", "hidden")]);
    s.rule(".cmd[data-state=\"copied\"] .cmd-done", &[("visibility", "visible"), ("pointer-events", "none"), ("right", "24px")]);
    s.rule(".cmd[data-state=\"failed\"] + [data-cmd-said]", &[("position", "static"), ("display", "block"), ("width", "auto"), ("height", "auto"), ("clip", "auto"), ("white-space", "normal"), ("padding", "10px 14px"), ("background", "var(--forest-ink)"), ("color", "var(--amber)"), ("font", "400 13px/1.5 var(--mono)")]);
    s.rule(".repo,.paths", &[("display", "flex"), ("align-items", "center"), ("text-shadow", "1px 2px 0 var(--forest-ink)")]);
    s.rule(".repo", &[("gap", "14px"), ("width", "fit-content"), ("min-height", "42px"), ("margin-top", "6px"), ("font", "400 12px/1.4 var(--pixel)"), ("color", "var(--secondary)"), ("text-decoration", "none")]);
    s.rule(".repo-stars", &[("display", "inline-flex"), ("align-items", "center"), ("gap", "6px"), ("color", "var(--amber)")]);
    s.rule(".repo-star", &[("width", "14px"), ("height", "14px")]);
    s.rule(".paths", &[("gap", "0 26px"), ("flex-wrap", "wrap"), ("margin-top", "12px")]);
    s.rule(".path", &[("display", "inline-flex"), ("align-items", "center"), ("gap", "9px"), ("min-height", "40px"), ("font", "400 22px/1.1 'Jersey 15',var(--pixel)"), ("color", "var(--cream)"), ("text-decoration", "none")]);
    s.rule(".path-cur", &[("color", "var(--copper)"), ("width", "7px"), ("height", "13px")]);
    s.rule(".path:hover,.repo:hover", &[("color", "var(--amber)"), ("text-decoration", "underline"), ("text-underline-offset", "4px")]);

    // Scoreboard
    s.rule(".score", &[("padding-top", "clamp(44px,5vw,72px)")]);
    s.rule(".score-head .score-claim", &[("margin", "0"), ("font", "400 clamp(36px,5vw,66px)/1 var(--display)"), ("letter-spacing", "normal"), ("color", "var(--cream)"), ("text-wrap", "balance")]);
    s.rule(".claim-x", &[("color", "var(--amber)")]);
    s.rule(".score-claim .sup", &[("vertical-align", "top"), ("display", "inline-block"), ("padding", "0.5em")]);
    s.rule(".board", &[("margin-top", "30px"), ("padding", "8px 0"), ("border", "1px solid var(--forest-edge)"), ("background", "var(--forest-panel)"), ("color", "var(--cream)"), ("font", "400 clamp(15px,1.8vw,21px)/1.3 var(--pixel)"), ("font-variant-numeric", "tabular-nums")]);
    s.rule(".pick-head,.pick", &[("display", "grid"), ("grid-template-columns", "15% 13% 13% minmax(0,1fr) 9%"), ("grid-template-areas", "\"name cargo blaze bars ratio\""), ("align-items", "center"), ("column-gap", "3%"), ("box-sizing", "border-box"), ("padding", "0 clamp(20px,3vw,34px)")]);
    s.rule(".pick-head", &[("margin", "0"), ("min-height", "54px"), ("font-size", "clamp(14px,1.6vw,18px)"), ("color", "var(--secondary)"), ("border-bottom", "1px solid var(--forest-edge)")]);
    s.rule(".ph-r", &[("text-align", "right")]);
    s.rule(".board-title", &[("grid-column", "4 / -1"), ("display", "flex"), ("align-items", "center"), ("justify-content", "space-between")]);
    s.rule(".board-title::after", &[("content", "\"\""), ("width", "36px"), ("height", "36px"), ("filter", "sepia(.45) saturate(1.4)"), ("background", "url('brand/fire/speed.svg') center / contain no-repeat")]);
    s.rule(".pick", &[("position", "relative"), ("width", "100%"), ("min-height", "clamp(46px,5vw,58px)"), ("margin", "0"), ("border", "0"), ("background", "none"), ("color", "inherit"), ("font", "inherit"), ("text-align", "left"), ("cursor", "pointer")]);
    s.rule(".pick:is(:hover,:focus-visible,[data-running])", &[("background", "var(--forest-ink)")]);
    s.rule(".pick:focus-visible", &[("outline", "2px solid var(--amber)"), ("outline-offset", "-2px")]);
    s.rule(".pick-cur", &[("position", "absolute"), ("left", "0.6%"), ("width", "1%"), ("color", "var(--secondary)"), ("opacity", "0.5")]);
    s.rule(".pick:is(:hover,:focus-visible,[aria-pressed=\"true\"]) :is(.pick-cur,.pick-name)", &[("color", "var(--amber)"), ("opacity", "1")]);
    s.rule(".pick-name", &[("grid-area", "name")]);
    s.rule(".pick-c,.pick-b,.pick-x", &[("text-align", "right"), ("white-space", "nowrap")]);
    s.rule(".pick-c", &[("grid-area", "cargo"), ("color", "var(--secondary)")]);
    s.rule(".pick-b", &[("grid-area", "blaze")]);
    s.rule(".pick-x", &[("grid-area", "ratio"), ("color", "var(--amber)")]);
    s.rule(".pick-bars", &[("grid-area", "bars"), ("display", "grid"), ("gap", "4px"), ("min-width", "0"), ("align-content", "center"), ("min-height", "20px")]);
    s.rule(".pick-bars svg", &[("display", "block"), ("width", "100%"), ("height", "18px"), ("background", "var(--forest-edge)"), ("shape-rendering", "crispEdges")]);
    s.rule(".pick-speed", &[("mask-image", "repeating-linear-gradient(90deg,#000 0 10px,transparent 10px 12px)")]);
    s.rule(".pick[data-running] .pick-x", &[("visibility", "hidden")]);
    s.rule(".pick:not([data-running]) .sp-svg,.pick:not([data-running]) [data-v],.pick[data-running] .pick-speed,.pick[data-running] .pick-final", &[("display", "none")]);
    s.rule(".pick-bars .sp-svg", &[("height", "8px")]);
    s.rule(".sp-cargo", &[("fill", "var(--secondary)")]);
    s.rule(".sp-blaze", &[("fill", "url(#fire-bar)")]);
    s.rule(".sp-shade", &[("fill", "#000"), ("opacity", "0.2")]);
    s.rule(".board-run", &[("display", "flex"), ("align-items", "center"), ("gap", "16px"), ("padding", "16px clamp(20px,3vw,34px) 8px"), ("border-top", "1px solid var(--forest-edge)"), ("font", "400 14px/1.5 var(--pixel)"), ("color", "var(--secondary)")]);
    s.rule(".board-run[hidden],.run-btn[hidden]", &[("display", "none")]);
    s.rule(".run-btn:is(:hover,:focus-visible)", &[("background", "var(--cream)")]);
    s.rule(".board:has(.pick[data-running]) .run-ico", &[("height", "10px"), ("background", "currentColor")]);
    s.rule(".run-btn", &[("display", "inline-flex"), ("align-items", "center"), ("gap", "10px"), ("height", "44px"), ("padding", "2px 16px 0 14px"), ("border", "0"), ("background", "var(--amber)"), ("box-shadow", "inset 0 -3px var(--copper)"), ("color", "var(--forest-ink)"), ("font", "400 13px/1 var(--pixel)"), ("letter-spacing", "0.1em"), ("text-transform", "uppercase"), ("cursor", "pointer")]);
    s.rule(".note", &[("margin", "16px 0 0 -6px"), ("padding", "4px 6px"), ("font-size", "var(--fs-small)"), ("line-height", "1.6"), ("color", "var(--secondary)")]);
    s.rule(".sup", &[("font", "400 13px/1 var(--pixel)"), ("vertical-align", "super"), ("color", "var(--amber)")]);

    // Community marquee
    s.rule(".community", &[("margin-top", "clamp(40px,4.6vw,68px)")]);
    s.rule(".community-head", &[("display", "flex"), ("align-items", "center"), ("justify-content", "space-between"), ("gap", "12px 16px"), ("margin-bottom", "16px")]);
    s.rule(".row-title", &[("margin", "0"), ("font", "400 clamp(31px,3.2vw,42px)/1 var(--display)"), ("color", "var(--ink)")]);
    s.rule(".community-acts", &[("display", "flex"), ("align-items", "center"), ("gap", "12px")]);
    s.rule(".marquee-bleed", &[("position", "relative"), ("width", "100vw"), ("margin-left", "calc(50% - 50vw)"), ("overflow", "hidden")]);
    s.rule(".marquee-row", &[("display", "flex"), ("overflow-x", "auto"), ("scrollbar-width", "none"), ("padding", "6px 0 12px")]);
    s.rule(".marquee-track", &[("display", "flex"), ("width", "max-content")]);
    s.rule(".marquee-group", &[("display", "flex"), ("align-items", "stretch"), ("gap", "18px"), ("padding-right", "18px")]);
    s.rule(".qcard", &[("display", "flex"), ("flex-direction", "column"), ("gap", "8px"), ("flex", "none"), ("width", "284px"), ("padding", "14px 16px 15px"), ("box-sizing", "border-box"), ("background", "var(--panel)"), ("box-shadow", "var(--box),var(--drop)"), ("font-size", "var(--fs-small)"), ("line-height", "1.5"), ("color", "var(--ink-soft)"), ("text-decoration", "none")]);
    s.rule(".qcard-head", &[("display", "flex"), ("align-items", "center"), ("gap", "7px"), ("min-width", "0")]);
    s.rule(".qcard-av", &[("flex", "none"), ("width", "24px"), ("height", "24px"), ("object-fit", "cover"), ("background", "var(--deep)")]);
    s.rule(".qcard-name", &[("font-weight", "600"), ("color", "var(--ink)"), ("overflow", "hidden"), ("text-overflow", "ellipsis"), ("white-space", "nowrap")]);
    s.rule(".qcard-handle", &[("color", "var(--ink-quiet)"), ("overflow", "hidden"), ("text-overflow", "ellipsis"), ("white-space", "nowrap")]);
    s.rule(".qcard-at", &[("color", "var(--ember)"), ("font-weight", "500")]);
    s.rule(".qcard-text", &[("display", "-webkit-box"), ("-webkit-line-clamp", "3"), ("-webkit-box-orient", "vertical"), ("overflow", "hidden")]);

    // Manual contents, entries, plates, coming next
    s.rule(".series", &[("padding-top", "clamp(56px,6.4vw,96px)")]);
    s.rule(".series-head", &[("display", "flex"), ("align-items", "flex-end"), ("justify-content", "space-between"), ("gap", "24px")]);
    s.rule(".series .hud", &[("display", "inline-block"), ("padding", "9px 11px 8px"), ("background", "var(--forest-panel)"), ("color", "var(--on-chip)")]);
    s.rule(".series-title", &[("margin", "14px 0 0"), ("font", "400 clamp(42px,5vw,72px)/.95 var(--display)"), ("color", "var(--ink)")]);
    s.rule(".fox-sit", &[("flex", "none"), ("width", "96px"), ("margin", "0 27px -27px 0")]);
    s.rule(".contents", &[("display", "grid"), ("grid-template-columns", "repeat(7,minmax(0,1fr))"), ("gap", "9px"), ("margin", "24px var(--px) 0"), ("padding", "12px"), ("background", "var(--crt)"), ("box-shadow", "var(--box),var(--drop)")]);
    s.rule(".ci", &[("position", "relative"), ("display", "flex"), ("flex-direction", "column"), ("justify-content", "space-between"), ("gap", "12px"), ("min-height", "84px"), ("padding", "13px 14px 12px"), ("box-sizing", "border-box"), ("background", "var(--panel)"), ("box-shadow", "var(--bevel)"), ("color", "var(--ink)"), ("text-decoration", "none")]);
    s.rule(".ci-no", &[("font", "400 22px/1 var(--pixel)"), ("color", "var(--fire-ink)")]);
    s.rule(".ci-label", &[("font", "400 12px/1.4 var(--pixel)"), ("overflow-wrap", "anywhere")]);
    s.rule(".ci-go", &[("position", "absolute"), ("top", "15px"), ("right", "14px"), ("opacity", "0")]);
    s.rule(".ci:hover", &[("background", "var(--flame)"), ("color", "var(--on-flame)")]);
    s.rule(".ci:hover .ci-go", &[("opacity", "1")]);
    s.rule(".ci-next", &[("background", "none"), ("box-shadow", "none"), ("outline", "2px dashed var(--crt-dim)"), ("outline-offset", "-2px"), ("color", "var(--crt-ink)")]);
    s.rule(".view", &[("position", "relative"), ("display", "grid"), ("grid-template-columns", "repeat(12,minmax(0,1fr))"), ("column-gap", "24px"), ("align-items", "start"), ("margin-top", "clamp(64px,7.6vw,112px)"), ("scroll-margin-top", "32px")]);
    s.rule(".view-text", &[("position", "relative"), ("grid-column", "1 / span 5")]);
    s.rule(".view-fig", &[("grid-column", "6 / span 7"), ("min-width", "0"), ("margin-left", "clamp(0px,1.6vw,24px)")]);
    s.rule(".view-head", &[("display", "flex"), ("align-items", "flex-end"), ("gap", "16px"), ("margin", "0 0 20px")]);
    s.rule(".view-no", &[("display", "block"), ("font", "400 66px/0.8 var(--pixel)"), ("color", "var(--fire-text)"), ("user-select", "none")]);
    s.rule(".tag", &[("display", "inline-flex"), ("align-items", "center"), ("gap", "8px"), ("padding", "9px 11px 8px"), ("background", "var(--chip)"), ("font-size", "11px"), ("line-height", "1"), ("letter-spacing", "0.1em"), ("text-transform", "uppercase"), ("color", "var(--on-chip)")]);
    s.rule(".view-title", &[("margin", "0"), ("font", "400 clamp(36px,3.8vw,56px)/1 var(--display)"), ("color", "var(--ink)")]);
    s.rule(".view-lede", &[("margin", "18px 0 0"), ("font-size", "clamp(17px,1.3vw,19px)"), ("line-height", "1.6"), ("color", "var(--ink-soft)")]);
    s.rule(".view-points", &[("list-style", "none"), ("margin", "18px 0 0"), ("padding", "0"), ("display", "flex"), ("flex-direction", "column"), ("gap", "10px")]);
    s.rule(".view-points li", &[("position", "relative"), ("padding-left", "24px"), ("font-size", "16px"), ("line-height", "1.55"), ("color", "var(--ink-soft)")]);
    s.rule(".view-points li::before", &[("content", "\"\""), ("position", "absolute"), ("left", "2px"), ("top", "0.6em"), ("width", "6px"), ("height", "6px"), ("background", "var(--fire)"), ("box-shadow", "3px 3px 0 var(--shade)")]);
    s.rule(".art", &[("display", "block"), ("margin", "0 var(--px2) 0 var(--px)"), ("aspect-ratio", "1480 / 520"), ("overflow", "hidden"), ("background", "var(--deep)"), ("box-shadow", "var(--box),var(--drop)")]);
    s.rule(".art img", &[("display", "block"), ("width", "100%"), ("height", "100%"), ("object-fit", "cover")]);
    s.rule(".view-fig > .art + .plate", &[("margin", "-54px 30px 0 27px")]);
    s.rule(".chip", &[("padding", "1px 6px 2px"), ("background", "var(--deep)"), ("font-family", "var(--mono)"), ("font-size", "0.86em"), ("color", "var(--ink)"), ("white-space", "nowrap")]);
    s.rule(".plate", &[("position", "relative"), ("container-type", "inline-size"), ("margin", "0 var(--px2) 0 var(--px)"), ("padding", "22px 24px 20px"), ("box-sizing", "border-box"), ("background", "var(--panel)"), ("box-shadow", "var(--box),var(--drop)"), ("font-size", "var(--fs-small)"), ("line-height", "1.5")]);
    s.rule(".chart-head", &[("display", "flex"), ("align-items", "center"), ("justify-content", "space-between"), ("gap", "8px 16px"), ("flex-wrap", "wrap"), ("margin", "-22px -24px 6px"), ("padding", "12px 24px 10px"), ("background", "var(--chip)"), ("font-size", "11px"), ("line-height", "1.3"), ("letter-spacing", "0.08em"), ("text-transform", "uppercase"), ("color", "var(--on-chip)")]);
    s.rule(".chart-key", &[("display", "inline-flex"), ("align-items", "center"), ("gap", "7px"), ("color", "var(--chip-dim)")]);
    s.rule(".key", &[("display", "inline-block"), ("width", "11px"), ("height", "11px"), ("border", "1px solid var(--on-chip)")]);
    s.rule(".key-c", &[("background", "var(--slate)")]);
    s.rule(".key-b", &[("background", "var(--fire)"), ("margin-left", "10px")]);
    s.rule(".chart-note", &[("margin", "14px 0 0"), ("padding-top", "15px"), ("background", "repeating-linear-gradient(90deg,var(--shade) 0 6px,transparent 6px 12px) 0 0 / 100% 3px no-repeat"), ("font-size", "13px"), ("color", "var(--ink-quiet)")]);
    s.rule(".screen", &[("padding", "32px 34px 30px"), ("background", "var(--crt) repeating-linear-gradient(0deg,rgba(255,255,255,0.035) 0 1px,transparent 1px 3px)"), ("box-shadow", "inset 0 0 0 6px var(--deep),inset 0 0 0 9px var(--night),var(--box),var(--drop)"), ("color", "var(--crt-ink)")]);
    s.rule(".screen .chart-head", &[("margin", "0 0 16px"), ("padding", "0 0 14px"), ("background", "repeating-linear-gradient(90deg,#4b554a 0 6px,transparent 6px 12px) left bottom / 100% 3px no-repeat"), ("color", "var(--crt-dim)")]);
    s.rule(".code-card pre", &[("margin", "0"), ("overflow-x", "auto"), ("font-family", "var(--mono)"), ("font-size", "15px"), ("line-height", "1.8"), ("color", "var(--crt-ink)")]);
    s.rule(".c-kw", &[("color", "var(--crt-fire)"), ("font-weight", "600")]);
    s.rule(".c-ty", &[("color", "var(--slate-pale)"), ("font-weight", "600")]);
    s.rule(".c-cm", &[("color", "var(--crt-dim)")]);
    s.rule(".cmds", &[("display", "grid"), ("grid-template-columns", "auto auto auto"), ("justify-content", "space-between")]);
    s.rule(".cmds-col,.cmds-eq", &[("display", "flex"), ("flex-direction", "column"), ("gap", "10px")]);
    s.rule(".cmds code", &[("font-family", "var(--mono)"), ("font-size", "15px"), ("color", "var(--crt-ink)")]);
    s.rule(".cmds-c .cmds-tool", &[("color", "var(--slate-pale)"), ("font-weight", "600")]);
    s.rule(".cmds-b .cmds-tool", &[("color", "var(--crt-fire)"), ("font-weight", "600")]);
    s.rule(".rb-row", &[("display", "grid"), ("grid-template-columns", "78px minmax(0,1fr)"), ("align-items", "start"), ("gap", "16px"), ("padding", "15px 0"), ("border-top", "1px solid var(--hair)")]);
    s.rule(".rb-grid", &[("display", "grid"), ("grid-template-columns", "repeat(20,minmax(0,1fr))"), ("gap", "4px")]);
    s.rule(".rb", &[("display", "block"), ("aspect-ratio", "1"), ("background", "var(--deep)"), ("box-shadow", "inset 0 -3px 0 var(--shade)")]);
    s.rule(".rb-run", &[("background", "var(--fire)"), ("box-shadow", "inset 0 -3px 0 var(--fire-shade)")]);
    s.rule(".rb-edit", &[("background", "var(--flame)"), ("box-shadow", "inset 0 -3px 0 #d99b2b,0 0 0 2px var(--line)")]);
    s.rule(".dk-row", &[("display", "grid"), ("grid-template-columns", "64px minmax(0,1fr) 62px"), ("align-items", "center"), ("gap", "16px"), ("padding", "14px 0"), ("border-top", "1px solid var(--hair)")]);
    s.rule(".dk-bar", &[("display", "flex"), ("gap", "6px"), ("min-width", "0"), ("height", "36px")]);
    s.rule(".dk-seg", &[("display", "flex"), ("align-items", "center"), ("justify-content", "center"), ("flex", "1"), ("font-size", "13px")]);
    s.rule(".dk-c", &[("background", "var(--slate)"), ("box-shadow", "inset 0 -6px 0 var(--slate-deep)"), ("color", "var(--on-slate)")]);
    s.rule(".dk-b", &[("flex", "0 0 calc(25% - 4px)"), ("background", "var(--fire-deep)"), ("box-shadow", "inset 0 -6px 0 #a02a0c"), ("color", "var(--on-fire)"), ("font-weight", "600")]);
    s.rule(".dk-sliver", &[("flex", "0 0 6px"), ("background", "var(--slate-pale)")]);
    s.rule(".cmp-grid", &[("display", "flex"), ("flex-direction", "column")]);
    s.rule(".cmp-row", &[("display", "grid"), ("grid-template-columns", "1.15fr 1fr 1.15fr 1.5fr"), ("align-items", "baseline"), ("gap", "14px"), ("padding", "13px 0"), ("border-top", "1px solid var(--hair)")]);
    s.rule(".cmp-head", &[("margin", "-22px -24px 0"), ("padding", "12px 24px 10px"), ("border-top", "0"), ("background", "var(--chip)"), ("font", "400 11px/1.3 var(--pixel)"), ("letter-spacing", "0.08em"), ("text-transform", "uppercase"), ("color", "var(--on-chip)")]);
    s.rule(".cmp-win", &[("margin", "0 -24px -20px"), ("padding", "15px 24px 17px"), ("border-top", "var(--px) solid var(--line)"), ("background", "var(--win)")]);
    s.rule(".cmp-hi", &[("color", "var(--fire-ink)"), ("font-weight", "700")]);
    s.rule(".next", &[("margin-top", "clamp(64px,7.6vw,112px)")]);
    s.rule(".next-head", &[("display", "flex"), ("align-items", "flex-end"), ("justify-content", "space-between"), ("gap", "12px 32px"), ("flex-wrap", "wrap"), ("padding-top", "30px"), ("background", "repeating-linear-gradient(90deg,var(--moss) 0 6px,transparent 6px 12px) 0 0 / 100% 3px no-repeat")]);
    s.rule(".group-title", &[("display", "flex"), ("align-items", "flex-end"), ("gap", "16px"), ("margin", "0"), ("font", "400 clamp(38px,4vw,58px)/1 var(--display)"), ("color", "var(--ink)")]);
    s.rule(".next-cards", &[("display", "grid"), ("grid-template-columns", "repeat(2,minmax(0,1fr))"), ("gap", "27px"), ("margin", "28px var(--px) 0")]);
    s.rule(".ncard", &[("position", "relative"), ("display", "flex"), ("flex-direction", "column"), ("outline", "var(--px) dashed var(--ink-quiet)")]);
    s.rule(".ncard-in", &[("display", "flex"), ("flex-direction", "column"), ("flex", "1"), ("padding", "22px 24px")]);
    s.rule(".imp-list", &[("list-style", "none"), ("display", "flex"), ("flex-wrap", "wrap"), ("gap", "9px 20px"), ("margin", "12px 0 0"), ("padding", "0")]);
    s.rule(".imp-item", &[("display", "inline-flex"), ("align-items", "center"), ("gap", "8px")]);
    s.rule(".imp", &[("display", "inline-block"), ("width", "13px"), ("height", "13px"), ("box-sizing", "border-box")]);
    s.rule(".imp-on", &[("border", "2px solid var(--ink)"), ("background", "var(--fire)")]);
    s.rule(".imp-off", &[("border", "2px dashed var(--ink-quiet)")]);

    // Ending, Charter, Footer, Tooltip
    s.rule(".dither-end", &[("position", "absolute"), ("top", "0"), ("left", "0"), ("height", "16px"), ("pointer-events", "none")]);
    s.rule(".ending-still", &[("z-index", "-2")]);
    s.rule(".ending-title", &[("margin-bottom", "28px")]);
    s.rule(".ending-shade", &[("position", "absolute"), ("inset", "0"), ("z-index", "-1"), ("pointer-events", "none"), ("background", "linear-gradient(0deg,var(--night) 0,rgba(18,23,19,0) 120px),linear-gradient(90deg,rgba(12,16,13,0) 40%,rgba(12,16,13,0.66) 66%)")]);
    s.rule(".ending-words", &[("align-self", "center"), ("justify-self", "end"), ("box-sizing", "border-box"), ("width", "min(var(--col),calc(100% - 2 * var(--gutter)))"), ("margin", "88px var(--gutter) 88px 0")]);
    s.rule(".letter", &[("position", "relative"), ("margin", "30px var(--px) 0"), ("padding", "24px 26px 18px"), ("background", "rgba(18,23,19,0.9)"), ("box-shadow", "0 var(--npx) 0 #d9d2bc,0 var(--px) 0 #d9d2bc,var(--npx) 0 0 #d9d2bc,var(--px) 0 0 #d9d2bc")]);
    s.rule(".closing", &[("margin", "0 0 18px"), ("font", "500 19px/1.5 var(--sans)"), ("color", "var(--hud-ink)")]);
    s.rule(".sig-row", &[("display", "flex"), ("align-items", "center"), ("gap", "20px"), ("margin-bottom", "10px")]);
    s.rule(".sig-svg", &[("width", "150px"), ("color", "var(--hud-ink)")]);
    s.rule(".sig-svg svg", &[("width", "100%"), ("height", "auto"), ("display", "block"), ("fill", "currentColor")]);
    s.rule(".sign-line,.sign-contact", &[("margin", "0"), ("font-size", "var(--fs-small)"), ("line-height", "1.6"), ("color", "var(--crt-dim)")]);
    s.rule(".sign-contact", &[("display", "flex"), ("gap", "0 24px"), ("flex-wrap", "wrap")]);
    s.rule(".sign-contact .lnk", &[("color", "var(--hud-ink)"), ("text-decoration", "underline"), ("text-decoration-color", "var(--crt-fire)")]);
    s.rule(".hero-charter", &[("padding", "clamp(40px,7vw,80px) 0 0")]);
    s.rule(".charter-head", &[("padding-bottom", "28px"), ("border-bottom", "var(--px) solid var(--line)")]);
    s.rule(".charter-head .title", &[("font-size", "60px"), ("line-height", "0.9"), ("color", "var(--ink)"), ("text-shadow", "none")]);
    s.rule(".charter-toc", &[("margin-top", "32px"), ("display", "grid"), ("grid-template-columns", "repeat(2,minmax(0,1fr))"), ("gap", "2px 24px")]);
    s.rule(".ctoc-item", &[("display", "flex"), ("align-items", "baseline"), ("gap", "12px"), ("padding-block", "10px"), ("color", "var(--ink-soft)"), ("text-decoration", "none")]);
    s.rule(".ctoc-num", &[("flex", "none"), ("width", "16px"), ("font-size", "11px"), ("color", "var(--fire-ink)")]);
    s.rule(".sec-prose", &[("margin-top", "56px"), ("padding-top", "44px"), ("background", "repeating-linear-gradient(90deg,var(--shade) 0 6px,transparent 6px 12px) 0 0 / 100% 3px no-repeat")]);
    s.rule(".sec-title", &[("margin", "0"), ("font", "400 clamp(32px,3vw,44px)/1.08 var(--display)"), ("color", "var(--ink)")]);
    s.rule(".charter-body", &[("margin", "16px 0 0"), ("line-height", "1.7"), ("color", "var(--ink-soft)")]);
    s.rule(".charter-body code", &[("padding", "1px 6px 2px"), ("background", "var(--deep)"), ("font-family", "var(--mono)"), ("font-size", "0.86em")]);
    s.rule(".footer", &[("margin-top", "clamp(72px,9vw,128px)"), ("display", "flex"), ("align-items", "center"), ("justify-content", "space-between"), ("gap", "8px 24px"), ("flex-wrap", "wrap"), ("font-size", "var(--fs-small)")]);
    s.rule(".footer-night", &[("font", "400 12px/1.5 var(--pixel)"), ("display", "block"), ("margin-top", "0"), ("padding", "22px 0 28px"), ("background", "var(--night) repeating-linear-gradient(90deg,var(--forest-edge) 0 6px,transparent 6px 12px) 0 0 / 100% 3px no-repeat"), ("color", "var(--hud-ink)")]);
    s.rule(".footer-in", &[("display", "flex"), ("align-items", "center"), ("justify-content", "space-between"), ("gap", "8px 24px"), ("flex-wrap", "wrap"), ("max-width", "1440px"), ("margin", "0 auto"), ("padding", "0 var(--gutter)")]);
    s.rule(".footer-links", &[("display", "inline-flex"), ("gap", "28px"), ("flex-wrap", "wrap")]);
    s.rule(".tip-pop", &[("position", "fixed"), ("z-index", "999"), ("max-width", "300px"), ("padding", "11px 15px"), ("border", "var(--px) solid var(--line)"), ("background", "var(--panel)"), ("color", "var(--ink-soft)"), ("font-size", "var(--fs-small)"), ("pointer-events", "none")]);
    s.rule(".tip-pop[hidden],.film-entry[hidden]", &[("display", "none")]);

    // Responsive breakpoints
    s.media("(prefers-reduced-motion: no-preference)", |m| {
        m.rule(".pf-b", &[("animation", "burn-b 0.9s steps(1) infinite")]);
        m.rule(".pf-c", &[("animation", "burn-c 0.7s steps(1) infinite")]);
        m.rule(".path-on .path-cur", &[("animation", "nudge 0.7s steps(1) infinite")]);
    });
    s.media("(max-width: 1100px)", |m| {
        m.rule(".bar-left,.bar-links,.bar-by", &[("gap", "14px")]);
        m.rule(".bar .hud-chip", &[("font-size", "14px")]);
        m.rule(".hero,.ending", &[("--col", "49vw"), ("--title-px", "0.35vw"), ("--text-size", "clamp(22px,2.45vw,27px)"), ("--cmd-size", "14px")]);
    });
    s.media("(max-width: 900px)", |m| {
        m.rule(".bar,.hero .bar,.page-doc .bar", &[("height", "auto"), ("flex-direction", "column"), ("gap", "8px"), ("padding-block", "12px 14px")]);
        m.rule(".bar-left,.bar-links", &[("width", "100%"), ("justify-content", "center")]);
        m.rule(".bar .logo-mark img", &[("width", "86px")]);
        m.rule(".bar .bar-by", &[("font-size", "12px"), ("translate", "0 7px")]);
        m.rule(".hero .bar-links,.page-doc .bar-links", &[("gap", "clamp(14px,5vw,30px)"), ("translate", "none")]);
        m.rule(".bar .hud-chip:last-child", &[("padding-inline", "12px"), ("min-height", "32px")]);
    });
    s.media("(max-width: 820px)", |m| {
        m.rule(".hero,.ending", &[("display", "block"), ("min-height", "0"), ("--title-px", "clamp(2px,0.68vw,3.5px)"), ("--text-size", "clamp(22px,4.5vw,27px)")]);
        m.rule(".print-sound", &[("left", "auto"), ("right", "var(--gutter)"), ("bottom", "auto"), ("translate", "0 calc(-100% - 12px)")]);
        m.rule(".print,.ending-still", &[("position", "relative"), ("inset", "auto"), ("height", "auto"), ("aspect-ratio", "16 / 10")]);
        m.rule(".ending-shade", &[("bottom", "auto"), ("width", "100%"), ("aspect-ratio", "16 / 10"), ("background", "linear-gradient(0deg,var(--night),transparent 20%)")]);
        m.rule(".hero-words,.ending-words", &[("position", "static"), ("justify-self", "center"), ("width", "min(620px,calc(100% - 2 * var(--gutter)))"), ("margin", "0 auto"), ("padding", "16px 0 48px")]);
        m.rule(".view", &[("display", "block"), ("margin-top", "76px")]);
        m.rule(".view-fig", &[("margin", "30px 0 0")]);
        m.rule(".next-cards", &[("grid-template-columns", "minmax(0,1fr)")]);
        m.rule(".contents", &[("grid-template-columns", "repeat(2,minmax(0,1fr))")]);
    });
    s.media("(max-width: 700px)", |m| {
        m.rule(".print,.ending-still,.ending-shade", &[("aspect-ratio", "1 / 1.06")]);
        m.rule(".print-still img,.print-live", &[("object-position", "50% 72%")]);
        m.rule(".ending-still img", &[("object-position", "50% 60%")]);
        m.rule(".pick-head", &[("display", "none")]);
        m.rule(".pick", &[("grid-template-columns", "1fr 1fr"), ("grid-template-areas", "\"name ratio\" \"bars bars\" \"cargo blaze\""), ("gap", "8px"), ("padding", "14px 16px")]);
        m.rule(".pick+.pick", &[("border-top", "1px solid var(--forest-edge)")]);
        m.rule(".pick-cur", &[("left", "4px"), ("top", "15px"), ("width", "7px")]);
        m.rule(".pick-c,.pick-b", &[("font-size", "clamp(12px,3.3vw,15px)")]);
        m.rule(".pick-c", &[("text-align", "left")]);
        m.rule(".pick .sr", &[("position", "static"), ("width", "auto"), ("height", "auto"), ("clip", "auto")]);
        m.rule(".board-run", &[("font-size", "12px"), ("padding-inline", "16px")]);
        m.rule(".run-btn", &[("flex-shrink", "0")]);
        m.rule(".charter-toc", &[("grid-template-columns", "1fr")]);
    });
    s.media("(max-width: 700px)", |m| {
        m.rule(".hero .bar", &[("padding-block", "6px"), ("gap", "4px")]);
        m.rule(".hero .print", &[("aspect-ratio", "1 / .85")]);
        m.rule(".hero-words", &[("padding-top", "12px")]);
        m.rule(".hero-sub", &[("font-size", "clamp(20px,4.8vw,25px)"), ("letter-spacing", "normal"), ("word-spacing", "normal")]);
        m.rule(".hero-dock", &[("margin-top", "20px")]);
        m.rule(".os-tab,.cmd-hint,.path,.repo,.bar .hud-chip:last-child", &[("min-height", "44px")]);
        m.rule(".cmd-hint", &[("min-width", "44px")]);
    });
    s.media("(max-width: 480px)", |m| {
        m.rule(".cmd-label", &[("display", "none")]);
        m.rule(".bar .bar-by .lnk", &[("font-size", "clamp(11px,3vw,12px)")]);
        m.rule(".bar-left,.bar .bar-by", &[("gap", "12px")]);
        m.rule(".bar .hud-chip", &[("font-size", "clamp(12px,3.5vw,14px)"), ("gap", "4px")]);
        m.rule(".hero,.ending", &[("--cmd-size", "clamp(12px,3vw,14px)"), ("--cmd-pad", "8px")]);
        m.rule(".os-tab", &[("font-size", "clamp(10px,3vw,13px)"), ("padding-inline", "clamp(6px,2.4vw,12px)")]);
        m.rule(".repo", &[("gap", "8px"), ("font-size", "clamp(11px,3vw,13px)")]);
        m.rule(".cmd-hint", &[("padding", "0")]);
        m.rule(".cmd[data-state=\"copied\"] .cmd-hint", &[("min-width", "56px")]);
        m.rule(".cmd[data-state=\"copied\"] .cmd-done", &[("right", "14px")]);
        m.rule(".paths", &[("align-items", "flex-start"), ("flex-direction", "column"), ("margin-top", "4px")]);
        m.rule(".cmd", &[("gap", "6px"), ("padding-right", "8px")]);
    });

    s.finish()
}
