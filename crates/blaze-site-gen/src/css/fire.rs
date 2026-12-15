//! Light anchored to the furnace in each crop of the first-fire painting.

use super::CssSheet;

pub(super) fn write_fire(s: &mut CssSheet<'_>) {
    // Match object-fit: cover. One unit is a single source pixel. Keep the
    // composited glow local to the machinery even on ultrawide displays.
    s.rule(".print", &[("container-type", "size")]);
    s.rule(".print-shade", &[
        ("--unit", "max(100cqw / 1200,100cqh / 675)"),
        ("position", "absolute"),
        ("pointer-events", "none"),
        ("width", "calc(340 * var(--unit))"),
        ("height", "calc(340 * var(--unit))"),
        ("translate", "-50% -50%"),
        // Furnace (392, 275) relative to the center of the 1200 × 675 painting.
        ("left", "calc(50% - 208 * var(--unit))"),
        ("top", "calc(50% - 62.5 * var(--unit))"),
        ("--core-x", "-10"),
        ("--core-y", "269"),
        ("--grille", "80% 9%"),
        ("mix-blend-mode", "screen"),
        ("opacity", ".85"),
        ("background", "radial-gradient(circle closest-side,#e8a44766,#df681639 20%,#bd460a12 47%,transparent 76%),radial-gradient(ellipse 19% 9% at var(--grille),#db8b2a58,#c657111c 49%,transparent),radial-gradient(ellipse 24% 13% at 70% 42%,#d16e1b1c,transparent)"),
    ]);
    // On wide displays, bias the crop toward the robot at the foot of the
    // machine. Rebase the glow against the same 70% anchor (275 - .7 × 675).
    s.container("(aspect-ratio > 2 / 1)", |m| {
        m.rule(".print-still img,.print-live", &[("object-position", "50% 70%")]);
        m.rule(".print-shade", &[("top", "calc(70% - 197.5 * var(--unit))")]);
    });
    s.media("(max-width: 700px)", |m| {
        // The 400 × 500 phone crop has its own painting and 50% 72% anchor.
        m.rule(".print-shade", &[
            ("--unit", "max(100cqw / 400,100cqh / 500)"),
            ("left", "calc(50% - 92 * var(--unit))"),
            ("top", "calc(72% - 173 * var(--unit))"),
            ("--core-x", "-7"),
            ("--core-y", "232"),
            ("--grille", "76% 14%"),
        ]);
    });
    s.rule(".print-shade::before,.print-shade::after", &[
        ("content", "\"\""),
        ("position", "absolute"),
        ("translate", "-50% -50%"),
    ]);
    // A tiny stepped pilot light in the robot's breastplate.
    s.rule(".print-shade::before", &[
        ("left", "calc(50% + var(--core-x) * var(--unit))"),
        ("top", "calc(50% + var(--core-y) * var(--unit))"),
        ("width", "calc(4 * var(--unit))"),
        ("height", "calc(4 * var(--unit))"),
        ("background", "#e9ae4d"),
        ("box-shadow", "0 0 0 var(--unit) #cd741e,0 0 0 calc(2 * var(--unit)) #993e0e,0 0 calc(9 * var(--unit)) calc(3 * var(--unit)) #d86a1399"),
    ]);
    s.keyframes("firelight", &[
        ("0%,100%", &[("opacity", ".8")]),
        ("18%,67%", &[("opacity", "1")]),
        ("36%,82%", &[("opacity", ".69")]),
        ("43%", &[("opacity", ".92")]),
    ]);
    s.keyframes("cinders", &[
        ("0%,100%", &[("opacity", "0")]),
        ("16%", &[("opacity", "1")]),
        ("50%", &[("opacity", ".8"), ("transform", "translate(350%,-1200%)")]),
        ("86%,100%", &[("opacity", "0"), ("transform", "translate(100%,-2700%)")]),
    ]);
    s.media("(prefers-reduced-motion: no-preference)", |m| {
        m.rule(".print-shade", &[("animation", "firelight 2.6s steps(4) infinite")]);
        m.rule(".print-shade::after", &[
            ("left", "50%"),
            ("top", "46%"),
            ("width", "calc(2 * var(--unit))"),
            ("height", "calc(2 * var(--unit))"),
            ("background", "#e6b457"),
            ("box-shadow", "calc(-11 * var(--unit)) calc(-12 * var(--unit)) #d37622,calc(8 * var(--unit)) calc(6 * var(--unit)) #db922e"),
            ("animation", "cinders 2.2s steps(9) infinite"),
        ]);
    });
}
