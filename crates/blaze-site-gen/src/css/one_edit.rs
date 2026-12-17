//! Responsive layout and selection states for the test dependency graph.

use super::CssSheet;

pub(super) fn write(s: &mut CssSheet<'_>) {
    s.rule(".one-edit", &[("display", "grid"), ("grid-template-columns", "minmax(0,4fr) minmax(0,6fr)"), ("align-items", "center"), ("gap", "clamp(32px,5vw,84px)"), ("padding", "clamp(56px,7vw,104px) 0"), ("scroll-margin-top", "48px"), ("color", "var(--cream)")]);
    s.rule(".oe-copy h2", &[("margin", "0"), ("font", "400 clamp(50px,5.6vw,84px)/.9 var(--display)"), ("text-wrap", "balance")]);
    s.rule(".oe-why", &[("display", "block"), ("margin-bottom", "14px"), ("font", "400 14px/1.4 var(--pixel)"), ("color", "var(--amber)")]);
    s.rule(".oe-try", &[("display", "inline-flex"), ("align-items", "center"), ("min-height", "44px"), ("margin-top", "8px"), ("color", "var(--amber)"), ("font", "500 16px/1.4 var(--sans)"), ("text-decoration", "underline"), ("text-underline-offset", "4px")]);
    s.rule(".oe-try:is(:hover,:focus-visible)", &[("color", "var(--cream)")]);
    s.rule(".oe-copy p", &[("margin", "20px 0 0"), ("font", "400 16px/1.6 var(--sans)"), ("color", "var(--secondary)"), ("max-width", "58ch")]);
    s.rule(".oe-copy .oe-lead", &[("font", "400 clamp(25px,2.4vw,34px)/1.06 'Jersey 15',var(--display)"), ("color", "var(--cream)"), ("text-wrap", "pretty")]);
    s.rule(".oe-board", &[("position", "relative"), ("min-inline-size", "0"), ("margin", "0"), ("padding", "16px clamp(14px,2.5vw,36px) 24px"), ("border", "2px solid var(--forest-edge)"), ("background", "#0c1510"), ("box-shadow", "0 5px #080e0a"), ("container-type", "inline-size")]);
    s.rule(".oe-board legend", &[("padding", "0 10px"), ("font", "400 clamp(24px,2.4vw,34px)/1 var(--display)"), ("color", "var(--cream)"), ("background", "var(--forest-ink)")]);
    s.rule(".oe-copy code", &[("color", "var(--cream)"), ("font", "400 .9em/1 var(--mono)")]);
    s.rule(".oe-board code", &[("color", "var(--amber)"), ("font", "400 .6em/1 var(--mono)")]);
    s.rule(".oe-board input", &[("position", "absolute"), ("left", "50%"), ("top", "50%"), ("width", "1px"), ("height", "1px"), ("clip-path", "inset(50%)")]);
    s.rule(".oe-cols,.oe-track", &[("display", "grid"), ("grid-template-columns", "35% 23% 31%"), ("column-gap", "5.5%"), ("text-align", "center"), ("align-items", "center")]);
    s.rule(".oe-cols", &[("color", "var(--secondary)"), ("font", "400 clamp(11px,3.8cqw,14px)/1.5 var(--pixel)")]);
    s.rule(".oe-track", &[("position", "relative"), ("grid-template-rows", "repeat(3,clamp(62px,14cqw,82px))"), ("font", "400 clamp(11px,4.2cqw,16px)/1.15 var(--mono)")]);
    s.rule(".oe-track svg", &[("position", "absolute"), ("inset", "0"), ("width", "100%"), ("height", "100%"), ("fill", "none"), ("stroke", "var(--forest-edge)"), ("shape-rendering", "crispEdges"), ("pointer-events", "none")]);
    s.rule(".oe-track path", &[("vector-effect", "non-scaling-stroke"), ("stroke-width", "3px")]);
    s.rule(".oe-track label,.oe-track span", &[("position", "relative"), ("display", "grid"), ("place-items", "center"), ("min-height", "44px"), ("box-sizing", "border-box"), ("background", "var(--forest-ink)"), ("color", "var(--secondary)"), ("border", "2px dashed var(--forest-edge)")]);
    s.rule(".oe-track label", &[("cursor", "pointer"), ("background", "var(--forest-panel)"), ("color", "var(--cream)"), ("border", "2px solid #66745e"), ("box-shadow", "0 3px #050b07")]);
    s.rule(".oe-track label:hover", &[("border-color", "var(--amber)")]);
    s.rule(".oe-results", &[("border-top", "1px solid var(--forest-edge)"), ("padding-top", "14px"), ("margin-top", "10px")]);
    s.rule(".oe-results p", &[("display", "none"), ("color", "var(--amber)"), ("font", "400 clamp(25px,6.4cqw,32px)/1 var(--display)"), ("margin", "0")]);
    s.rule(".oe-results span", &[("display", "block"), ("color", "var(--cream)"), ("font", "400 15px/1.45 var(--sans)"), ("margin-top", "6px"), ("min-height", "3em")]);
    s.rule("#oe-wood:checked ~ .oe-track label[for=oe-wood],#oe-burn:checked ~ .oe-track label[for=oe-burn],#oe-fmt:checked ~ .oe-track label[for=oe-fmt]", &[("background", "var(--amber)"), ("border-color", "var(--amber)"), ("color", "var(--forest-ink)"), ("box-shadow", "0 3px #934513")]);
    s.rule("#oe-wood:focus-visible ~ .oe-track label[for=oe-wood],#oe-burn:focus-visible ~ .oe-track label[for=oe-burn],#oe-fmt:focus-visible ~ .oe-track label[for=oe-fmt]", &[("outline", "3px solid var(--cream)"), ("outline-offset", "4px")]);
    s.rule("#oe-wood:checked ~ .oe-track path.oe-wood,#oe-burn:checked ~ .oe-track path.oe-burn,#oe-fmt:checked ~ .oe-track path.oe-fmt", &[("stroke", "var(--copper)")]);
    s.rule("#oe-wood:checked ~ .oe-track span.oe-wood,#oe-burn:checked ~ .oe-track span.oe-burn,#oe-fmt:checked ~ .oe-track span.oe-fmt", &[("border", "2px solid var(--copper)"), ("background", "#3a2116"), ("color", "var(--cream)")]);
    s.rule("#oe-wood:checked ~ .oe-results #oe-wood-result,#oe-burn:checked ~ .oe-results #oe-burn-result,#oe-fmt:checked ~ .oe-results #oe-fmt-result", &[("display", "block")]);
    s.media("(max-width: 940px)", |s| {
        s.rule(".one-edit", &[("grid-template-columns", "1fr"), ("gap", "32px")]);
        s.rule(".oe-copy h2", &[("font-size", "clamp(46px,9vw,68px)")]);
        s.rule(".oe-copy p", &[("margin-top", "14px")]);
        s.rule(".oe-copy .oe-lead", &[("max-width", "38ch")]);
    });
    s.media("(max-width: 500px)", |s| {
        s.rule(".oe-board", &[("padding", "12px 8px 16px")]);
        s.rule(".oe-board legend", &[("padding", "0 4px"), ("font-size", "clamp(21px,6.5vw,28px)")]);
        s.rule(".oe-track label,.oe-track span", &[("border-width", "1px")]);
        s.rule(".oe-results", &[("padding", "12px 5px 0")]);
        s.rule(".oe-results span", &[("min-height", "4.4em")]);
    });
}
