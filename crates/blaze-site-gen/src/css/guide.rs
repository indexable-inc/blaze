//! Responsive home guide.

use super::CssSheet;

pub(super) fn write_guide(s: &mut CssSheet<'_>) {
    s.rule(".guide", &[("margin-block", "clamp(48px,7vw,100px)"), ("color", "var(--cream)")]);
    s.rule(".guide-step", &[
        ("display", "grid"),
        ("grid-template-columns", "repeat(2,minmax(0,1fr))"),
        ("align-items", "center"),
        ("gap", "clamp(32px,6vw,96px)"),
        ("padding-block", "clamp(42px,5vw,76px)"),
        ("border-top", "1px solid var(--forest-edge)"),
        ("scroll-margin-top", "24px"),
    ]);
    s.rule(".guide-agent", &[("align-items", "start")]);
    s.rule(".guide-replay h3", &[
        ("margin", "0 0 20px"),
        ("font", "400 clamp(30px,3vw,44px)/1.05 var(--display)"),
        ("text-wrap", "balance"),
    ]);
    s.rule(".guide-rules", &[
        ("min-width", "0"),
        ("margin", "0"),
        ("padding-left", "36px"),
        ("list-style", "decimal-leading-zero"),
        ("font", "400 clamp(16px,1.34vw,19px)/1.55 var(--sans)"),
        ("color", "var(--secondary)"),
    ]);
    s.rule(".guide-rules li::marker", &[("color", "var(--amber)"), ("font", "400 15px/1.5 var(--pixel)")]);
    s.rule(".guide-rules li + li", &[
        ("border-top", "1px solid var(--forest-edge)"),
        ("padding-top", "20px"),
        ("margin-top", "12px"),
    ]);
    s.rule(".guide-rules li > strong", &[
        ("color", "var(--cream)"),
        ("font-weight", "600"),
        ("text-wrap", "pretty"),
    ]);
    s.rule(".guide-rules li > p,.fix-config > p", &[
        ("margin", "6px 0"),
        ("text-wrap", "pretty"),
        ("overflow-wrap", "anywhere"),
    ]);
    s.rule(".fix-config summary", &[
        ("width", "fit-content"),
        ("cursor", "pointer"),
        ("color", "var(--amber)"),
        ("padding-block", "12px"),
        ("font", "400 14px/1.5 var(--pixel)"),
    ]);
    s.rule(".fix-config summary:hover", &[("color", "var(--cream)")]);
    s.rule(".fix-config summary:focus-visible", &[("outline", "2px solid var(--amber)"), ("outline-offset", "3px")]);
    s.rule(".guide-copy", &[("max-width", "55ch"), ("min-width", "0")]);
    s.rule(".guide-copy h2", &[
        ("margin", "0 0 22px"),
        ("font", "400 clamp(42px,4.6vw,68px)/.95 var(--display)"),
        ("text-wrap", "balance"),
    ]);
    s.rule(".guide-copy p", &[
        ("margin", "14px 0 0"),
        ("color", "var(--secondary)"),
        ("font", "400 clamp(16px,1.34vw,19px)/1.6 var(--sans)"),
        ("text-wrap", "pretty"),
    ]);
    s.rule(".guide-copy code", &[
        ("color", "var(--cream)"),
        ("font", "400 .93em/1.5 var(--mono)"),
        ("font-variant-ligatures", "none"),
        ("font-feature-settings", "\"calt\" 0,\"liga\" 0"),
        ("white-space", "nowrap"),
    ]);
    s.rule(".guide-link", &[
        ("display", "inline-flex"),
        ("align-items", "center"),
        ("min-height", "44px"),
        ("margin-top", "12px"),
        ("gap", "10px"),
        ("color", "var(--amber)"),
        ("text-underline-offset", "5px"),
        ("font", "400 14px/1.5 var(--pixel)"),
    ]);
    s.rule(".guide-link::before", &[
        ("content", "\"\""),
        ("flex", "none"),
        ("width", "8px"),
        ("height", "12px"),
        ("background", "currentColor"),
        ("clip-path", "polygon(0 0,33% 0,33% 17%,66% 17%,66% 33%,100% 33%,100% 67%,66% 67%,66% 83%,33% 83%,33% 100%,0 100%)"),
    ]);
    s.rule(".guide-link:hover", &[("color", "var(--cream)")]);
    s.rule(".guide-commands", &[
        ("margin", "0"),
        ("padding", "0 clamp(16px,2.2vw,32px) 0 clamp(48px,4.2vw,64px)"),
        ("background", "var(--forest-panel)"),
        ("list-style", "decimal-leading-zero"),
        ("font", "400 clamp(16px,1.3vw,18px)/1.5 var(--sans)"),
        ("color", "var(--secondary)"),
    ]);
    s.rule(".guide-commands li", &[
        ("padding", "clamp(14px,1.5vw,22px) 0 clamp(14px,1.5vw,22px) 6px"),
        ("text-wrap", "pretty"),
    ]);
    s.rule(".guide-commands li::marker", &[("color", "var(--amber)"), ("font", "400 14px/1.5 var(--pixel)")]);
    s.rule(".guide-commands li + li", &[("border-top", "1px solid var(--forest-edge)")]);
    s.rule(".guide-commands code", &[
        ("display", "block"),
        ("margin-top", "6px"),
        ("font", "400 clamp(17px,1.5vw,21px)/1.5 var(--mono)"),
        ("color", "var(--cream)"),
        ("user-select", "all"),
    ]);
    s.rule(".guide-commands code::before", &[
        ("content", "\"$ \""),
        ("color", "var(--amber)"),
        ("user-select", "none"),
    ]);
    s.rule(".store-map", &[("margin", "0"), ("min-width", "0"), ("container-type", "inline-size"), ("padding", "clamp(12px,2vw,28px)"), ("background", "#0c1510"), ("border", "2px solid var(--forest-edge)"), ("box-shadow", "0 5px #080e0a")]);
    s.rule(".store-map figcaption", &[("display", "flex"), ("align-items", "center"), ("justify-content", "space-between"), ("gap", "6px"), ("flex-wrap", "wrap"), ("font", "400 clamp(22px,6.5cqw,34px)/1 var(--display)"), ("color", "var(--cream)")]);
    s.rule(".store-map figcaption span", &[("font", "400 clamp(10px,2.8cqw,13px)/1.4 var(--pixel)"), ("color", "var(--secondary)")]);
    s.rule(".store-grid", &[("display", "grid"), ("grid-template-columns", "46% 46%"), ("grid-template-rows", "auto auto 56px 54px auto"), ("column-gap", "8%"), ("margin-top", "22px"), ("color", "var(--cream)"), ("font", "500 clamp(13px,3.8cqw,16px)/1.25 var(--sans)"), ("text-align", "center"), ("--tile", "#283328")]);
    s.rule(".store-grid svg", &[("shape-rendering", "crispEdges")]);
    s.rule(".store-folder,.store-vault code", &[("display", "flex"), ("align-items", "center"), ("justify-content", "center"), ("gap", "8px"), ("font", "400 clamp(13px,3.7cqw,18px)/1.3 var(--pixel)")]);
    s.rule(".store-folder", &[("padding-bottom", "12px")]);
    s.rule(".store-folder svg", &[("color", "#eaa14e"), ("flex", "none")]);
    s.rule(".store-grid .store-same", &[("color", "#9ddbaf"), ("--tile", "#163927")]);
    s.rule(".store-grid .store-new", &[("color", "var(--amber)"), ("--tile", "#432b17")]);
    s.rule(".store-tile,.store-vault span", &[("background", "var(--tile)"), ("border", "2px solid currentColor"), ("box-shadow", "inset 0 -4px #0004"), ("display", "grid"), ("place-content", "center"), ("padding", "10px 0 12px"), ("clip-path", "polygon(0 5px,5px 5px,5px 0,calc(100% - 5px) 0,calc(100% - 5px) 5px,100% 5px,100% calc(100% - 5px),calc(100% - 5px) calc(100% - 5px),calc(100% - 5px) 100%,5px 100%,5px calc(100% - 5px),0 calc(100% - 5px))")]);
    s.rule(".store-tile.store-same", &[("grid-area", "3 / 1"), ("z-index", "1"), ("margin", "12px 0 0 22%")]);
    s.rule(".store-tile.store-same + .store-tile", &[("grid-column", "2"), ("margin-inline", "0 22%")]);
    s.rule(".store-lines", &[("grid-area", "3 / 1 / 5 / -1"), ("width", "100%"), ("height", "100%"), ("stroke", "currentColor"), ("stroke-width", "3px")]);
    s.rule(".store-lines path", &[("vector-effect", "non-scaling-stroke")]);
    s.rule(".store-lines path[class]", &[("stroke", "currentColor")]);
    s.rule(".store-vault", &[("grid-area", "5 / 1 / 6 / -1"), ("display", "grid"), ("grid-template-columns", "repeat(3,1fr)"), ("background", "var(--forest-panel)"), ("border-bottom", "4px solid var(--forest-edge)")]);
    s.rule(".store-vault span", &[("margin", "0 3%")]);
    s.rule(".store-vault code", &[("grid-column", "1 / -1"), ("padding", "14px 0"), ("color", "var(--cream)")]);
    s.rule(".store-vault svg", &[("color", "#97bba0")]);
    s.rule(".guide-step.guide-why", &[("display", "block")]);
    s.rule(".guide-why .guide-copy", &[
        ("display", "grid"),
        ("grid-template-columns", "1fr 1.3fr"),
        ("align-items", "center"),
        ("gap", "clamp(28px,5vw,72px)"),
        ("max-width", "none"),
    ]);
    s.rule(".guide-why .guide-copy :is(h2,p)", &[("margin", "0")]);
    s.rule(".guide-why .rust-or-go", &[
        ("align-items", "start"),
        ("margin-top", "clamp(24px,3vw,40px)"),
        ("padding-top", "clamp(20px,2.5vw,32px)"),
        ("border-top", "1px solid var(--forest-edge)"),
    ]);
    s.rule(".rust-or-go strong", &[("color", "var(--cream)"), ("font-size", "1.1em"), ("line-height", "1.4")]);
    s.rule(".rust-or-go > div", &[("display", "grid"), ("gap", "14px")]);
    s.rule(".toolchains", &[
        ("width", "100%"),
        ("margin-top", "clamp(22px,3vw,38px)"),
        ("border-collapse", "collapse"),
        ("text-align", "left"),
        ("color", "var(--secondary)"),
        ("font", "400 clamp(15px,1.3vw,18px)/1.45 var(--sans)"),
        ("--cell", "clamp(12px,1.45vw,22px)"),
    ]);
    s.rule(".toolchains :is(th,td)", &[
        ("text-align", "left"),
        ("padding", "var(--cell)"),
        ("border-bottom", "1px solid var(--forest-edge)"),
        ("text-wrap", "pretty"),
    ]);
    s.rule(".toolchains th", &[("color", "var(--cream)"), ("font-weight", "600"), ("white-space", "nowrap")]);
    s.rule(".toolchains thead th", &[
        ("background", "var(--forest-panel)"),
        ("color", "var(--secondary)"),
        ("font", "400 clamp(12px,1.15vw,15px)/1.5 var(--pixel)"),
    ]);
    s.rule(".toolchains td > span", &[("display", "none")]);
    s.rule(".toolchains td strong", &[
        ("font", "500 1em/1.4 var(--mono)"),
        ("color", "var(--cream)"),
        ("white-space", "nowrap"),
    ]);
    s.rule(".toolchains .toolchain-blaze", &[
        ("background", "var(--forest-panel)"),
        ("box-shadow", "inset 4px 0 var(--amber)"),
        ("color", "var(--cream)"),
    ]);
    s.rule(".toolchains .toolchain-blaze :is(th,strong)", &[("color", "var(--amber)")]);
    s.rule(".toolchain-blaze svg", &[("vertical-align", "middle"), ("margin", "-4px 0 0 4px")]);
    s.rule(".toolchains caption", &[
        ("caption-side", "bottom"),
        ("padding-top", "18px"),
        ("text-align", "left"),
        ("text-wrap", "pretty"),
        ("font-size", "clamp(15px,1.24vw,17px)"),
    ]);
    s.rule(".toolchains caption strong", &[("color", "var(--cream)"), ("white-space", "nowrap")]);
    s.rule(".toolchains caption a", &[
        ("display", "inline-block"),
        ("color", "var(--amber)"),
        ("text-underline-offset", "4px"),
    ]);
    s.rule(".toolchains caption a:hover", &[("color", "var(--cream)")]);
    s.media("(max-width: 860px)", |m| {
        m.rule(".guide-why .guide-copy", &[("grid-template-columns", "minmax(0,1fr)"), ("gap", "14px")]);
        m.rule(".toolchains", &[("display", "flex"), ("flex-direction", "column")]);
        m.rule(".toolchains tbody,.toolchains tbody th", &[("display", "block")]);
        m.rule(".toolchains caption", &[("display", "block"), ("order", "1")]);
        m.rule(".toolchains thead", &[
            ("position", "absolute"),
            ("width", "1px"),
            ("height", "1px"),
            ("overflow", "hidden"),
            ("clip-path", "inset(50%)"),
            ("white-space", "nowrap"),
        ]);
        m.rule(".toolchains tbody tr", &[
            ("display", "grid"),
            ("padding", "16px var(--cell)"),
            ("gap", "6px"),
            ("border-top", "1px solid var(--forest-edge)"),
        ]);
        m.rule(".toolchains tbody :is(th,td)", &[("border", "none"), ("padding", "0")]);
        m.rule(".toolchains tbody th", &[("font-size", "18px"), ("margin-bottom", "4px")]);
        m.rule(".toolchains td", &[
            ("display", "grid"),
            ("grid-template-columns", "clamp(108px,32%,154px) minmax(0,1fr)"),
            ("gap", "10px"),
        ]);
        m.rule(".toolchains td > span", &[
            ("display", "block"),
            ("font", "400 12px/1.5 var(--pixel)"),
            ("padding-top", "2px"),
            ("color", "var(--secondary)"),
        ]);
        m.rule(".guide", &[("margin-block", "32px")]);
        m.rule(".guide-step", &[
            ("grid-template-columns", "minmax(0,1fr)"),
            ("gap", "24px"),
            ("padding-block", "38px"),
        ]);
        m.rule(".guide-copy", &[("max-width", "none")]);
        m.rule(".guide-copy h2", &[("margin-bottom", "16px"), ("font-size", "clamp(38px,8vw,52px)")]);
    });

}
