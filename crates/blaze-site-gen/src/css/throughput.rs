//! Responsive comparison of shared and separate builds.

use super::CssSheet;

pub(super) fn write(s: &mut CssSheet<'_>) {
    s.rule(".throughput", &[("display", "grid"), ("grid-template-columns", "minmax(0,4fr) minmax(0,6fr)"), ("align-items", "center"), ("gap", "clamp(32px,5vw,84px)"), ("padding", "clamp(56px,7vw,104px) 0"), ("scroll-margin-top", "48px"), ("color", "var(--cream)")]);
    s.rule(".tp-copy h2", &[("margin", "0"), ("font", "400 clamp(50px,5.6vw,84px)/.9 var(--display)"), ("text-wrap", "balance")]);
    s.rule(".tp-why", &[("display", "block"), ("margin-bottom", "14px"), ("font", "400 14px/1.4 var(--pixel)"), ("color", "var(--amber)")]);
    s.rule(".tp-try", &[("display", "inline-flex"), ("align-items", "center"), ("min-height", "44px"), ("margin-top", "8px"), ("color", "var(--amber)"), ("font", "500 16px/1.4 var(--sans)"), ("text-decoration", "underline"), ("text-underline-offset", "4px")]);
    s.rule(".tp-try:is(:hover,:focus-visible)", &[("color", "var(--cream)")]);
    s.rule(".tp-copy p", &[("margin", "20px 0 0"), ("font", "400 16px/1.6 var(--sans)"), ("color", "var(--secondary)"), ("max-width", "58ch")]);
    s.rule(".tp-copy .tp-lead", &[("font", "400 clamp(25px,2.4vw,34px)/1.06 'Jersey 15',var(--display)"), ("color", "var(--cream)"), ("text-wrap", "pretty")]);
    s.rule(".tp-board", &[("position", "relative"), ("min-inline-size", "0"), ("margin", "0"), ("padding", "16px clamp(14px,2.5vw,36px) 24px"), ("border", "2px solid var(--forest-edge)"), ("background", "#0c1510"), ("box-shadow", "0 5px #080e0a"), ("container-type", "inline-size")]);
    s.rule(".tp-board legend", &[("padding", "0 10px"), ("font", "400 clamp(24px,2.4vw,34px)/1 var(--display)"), ("color", "var(--cream)"), ("background", "var(--forest-ink)")]);
    s.rule(".tp-board input", &[("position", "absolute"), ("left", "50%"), ("top", "50%"), ("width", "1px"), ("height", "1px"), ("clip-path", "inset(50%)")]);
    s.rule(".tp-controls", &[("display", "grid"), ("grid-template-columns", "repeat(3,1fr)"), ("gap", "8px")]);
    s.rule(".tp-controls label", &[("display", "grid"), ("place-items", "center"), ("min-height", "44px"), ("cursor", "pointer"), ("background", "var(--forest-panel)"), ("border", "2px solid #66745e"), ("font", "400 clamp(11px,3.5cqw,16px)/1.2 var(--mono)")]);
    s.rule(".tp-controls label:hover", &[("border-color", "var(--amber)")]);
    s.rule("#tp-one:checked ~ .tp-controls [for=tp-one],#tp-ten:checked ~ .tp-controls [for=tp-ten],#tp-hundred:checked ~ .tp-controls [for=tp-hundred]", &[("background", "var(--amber)"), ("border-color", "var(--amber)"), ("color", "var(--forest-ink)"), ("box-shadow", "0 3px #934513")]);
    s.rule("#tp-one:focus-visible ~ .tp-controls [for=tp-one],#tp-ten:focus-visible ~ .tp-controls [for=tp-ten],#tp-hundred:focus-visible ~ .tp-controls [for=tp-hundred]", &[("outline", "3px solid var(--cream)"), ("outline-offset", "3px")]);
    s.rule(".tp-example", &[("font", "400 15px/1.45 var(--sans)"), ("margin", "18px 0"), ("color", "var(--secondary)")]);
    s.rule(".tp-example code", &[("color", "var(--cream)")]);
    s.rule(".tp-grids", &[("display", "grid"), ("grid-template-columns", "1fr 1fr"), ("gap", "8px 4%"), ("text-align", "center"), ("font", "400 clamp(11px,3.6cqw,15px)/1.4 var(--mono)")]);
    s.rule(".tp-private,.tp-shared", &[("display", "grid"), ("grid-template-columns", "repeat(10,1fr)"), ("gap", "3px"), ("width", "min(100%,180px)"), ("margin", "auto")]);
    s.rule(".tp-grids i", &[("aspect-ratio", "1"), ("background", "var(--forest-panel)")]);
    s.rule(".tp-shared i + i,.tp-key span + span", &[("--job", "#8cd8b2"), ("--shape", "50%")]);
    s.rule("#tp-one:checked ~ .tp-grids i:first-child,#tp-ten:checked ~ .tp-grids i:nth-child(-n+10),#tp-hundred:checked ~ .tp-grids i,.tp-key span::before", &[("background", "var(--job,var(--amber))"), ("border-radius", "var(--shape,0)")]);
    s.rule(".tp-key", &[("display", "flex"), ("justify-content", "center"), ("gap", "24px"), ("margin-top", "12px"), ("font", "400 14px/1.5 var(--mono)")]);
    s.rule(".tp-key span::before", &[("content", "''"), ("display", "inline-block"), ("width", "10px"), ("height", "10px"), ("margin-right", "6px")]);
    s.rule("#tp-one:checked ~ .tp-results #tp-single,#tp-ten:checked ~ .tp-results #tp-team,#tp-hundred:checked ~ .tp-results #tp-fleet", &[("display", "block")]);
    s.rule(".tp-results", &[("border-top", "1px solid var(--forest-edge)"), ("padding-top", "14px"), ("margin-top", "10px")]);
    s.rule(".tp-results p", &[("display", "none"), ("color", "var(--amber)"), ("font", "400 clamp(25px,6.4cqw,32px)/1 var(--display)"), ("margin", "0")]);
    s.rule(".tp-results span", &[("display", "block"), ("color", "var(--cream)"), ("font", "400 15px/1.45 var(--sans)"), ("margin-top", "6px"), ("min-height", "3em")]);
    s.media("(max-width: 940px)", |s| {
        s.rule(".throughput", &[("grid-template-columns", "1fr"), ("gap", "32px")]);
        s.rule(".tp-copy h2", &[("font-size", "clamp(46px,9vw,68px)")]);
        s.rule(".tp-copy p", &[("margin-top", "14px")]);
        s.rule(".tp-copy .tp-lead", &[("max-width", "38ch")]);
    });
    s.media("(max-width: 500px)", |s| {
        s.rule(".tp-board", &[("padding", "12px 8px 16px")]);
        s.rule(".tp-board legend", &[("padding", "0 4px"), ("font-size", "clamp(21px,6.5vw,28px)")]);
        s.rule(".tp-results", &[("padding", "12px 5px 0")]);
        s.rule(".tp-results span", &[("min-height", "4.4em")]);
    });
}
