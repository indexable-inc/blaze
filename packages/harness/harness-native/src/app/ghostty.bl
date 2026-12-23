//! The user's Ghostty config, live (packages/harness/harness-ghostty-config): the terminal's colours, font and padding, the
//! terminal's ground (`tone_term_ground`, under a terminal pane's grid) from the theme's background for each appearance whose
//! theme sets one, and the selection plate in its selection-background. Where nothing is set the scene's tokens and the
//! built-in theme stay. The app's own surfaces (the sidebar, the main card, the cards, menus and inks) are the scene's theme
//! (scene/00-tokens.flecs) and never follow Ghostty: one theme, whatever the terminal is painted in.
use super::*;

/// The terminal's padding when the config sets none (points: left, right, top, bottom).
const DEFAULT_PAD: [f32; 4] = [18.0, 18.0, 16.0, 16.0];

/// The `export mut` tokens (scene/00-tokens.flecs) that follow the Ghostty theme, in [`derived`]'s order: the terminal's
/// ground, alone.
const TOKENS: [&str; 1] = ["tone_term_ground"];

/// What the app takes from the config.
pub(super) struct Look {
    pub live: harness_ghostty_config::Live<'static>,
    /// The terminal's theme in the light (0) and dark (1) appearance.
    pub themes: [term::Theme; 2],
    pub size: f32,
    /// Left, right, top, bottom, points.
    pub pad: [f32; 4],
    /// The scene's value of each of [`TOKENS`], read before the first tint.
    scene: Option<[Fill; TOKENS.len()]>,
    /// The scene's selection plate (`ui.selection`'s Fill), read before the first tint.
    selection: Option<Fill>,
}

impl Look {
    /// Read the config into `alloc`, and wake the app whenever it changes after (the watch thread's copy lives in
    /// `shared`). A watch that stops says why in the log; the app keeps the config it has.
    ///
    /// # Errors
    /// The config could not be read (the environment, a file, the allocator), or the watch thread did not start.
    pub fn new(
        wake: Wake,
        alloc: blaze_own::Alloc<'static>,
        shared: blaze_own::SharedAlloc<'static>,
    ) -> Result<Self, String> {
        harness_ghostty_config::watch(shared, move |ev| match ev {
            harness_ghostty_config::Watched::Changed => wake(),
            harness_ghostty_config::Watched::Stopped(e) => {
                eprintln!("harness-native: the ghostty config watch stopped: {}", blaze_text::Shown(&e));
            }
        })
        .map_err(|e| format!("harness-native: {}", blaze_text::Shown(&e)))?;
        let live = harness_ghostty_config::Live::new(alloc)
            .map_err(|e| format!("harness-native: the ghostty config: {}", blaze_text::Shown(&e)))?;
        Ok(Self {
            live,
            themes: [term::Theme::builtin(), term::Theme::builtin()],
            size: TERM_SIZE,
            pad: DEFAULT_PAD,
            scene: None,
            selection: None,
        })
    }
}

fn rgba(v: term::Rgba) -> Rgba {
    let [r, g, b, a] = v;
    Rgba { r, g, b, a }
}

/// Each of [`TOKENS`]'s colour from theme `t` in one appearance: the terminal's ground is the theme's background.
fn derived(t: &term::Theme) -> [term::Rgba; 1] {
    [t.bg]
}

/// Token `token`'s value (`export mut`), None when the scene has no such token or it is not a Fill.
fn token(w: WorldRef<'_>, token: &str, alloc: blaze_own::Alloc<'_>) -> Option<Fill> {
    let text = match w.var_json_in(token, alloc)? {
        Ok(text) => text,
        Err(cause) => {
            eprintln!("harness-native: reading scene token {token}: {cause}");
            return None;
        }
    };
    let text = blaze_own::LinearGuard::new(text, |s| blaze_own::DropWith::drop_with(s, alloc));
    match blaze_json::read_in(text.as_bytes(), super::world::FLECS_JSON, alloc) {
        Ok(value) => fill_of(&value),
        Err(cause) => {
            eprintln!("harness-native: invalid JSON for scene token {token}: {cause}");
            None
        }
    }
}

/// `v` as a Fill, when it is one as flecs writes it (`{dark: {r, g, b, a}, light: {...}}`).
pub(super) fn fill_of<A: core::alloc::Allocator>(v: &blaze_data::Value<A>) -> Option<Fill> {
    let c = |k: &str| {
        let c = v.get(k)?;
        let n = |m: &str| c.get(m).and_then(blaze_data::Value::as_f64).filter(|v| v.is_finite()).map(crate::app::scalar);
        Some(Rgba { r: n("r")?, g: n("g")?, b: n("b")?, a: n("a")? })
    };
    Some(Fill { dark: c("dark")?, light: c("light")? })
}

/// Every entity with a Fill, prefabs too, by id.
fn fills(w: WorldRef<'_>) -> Vec<(u64, Fill)> {
    let mut all = Vec::new();
    w.new_query::<&Fill>().each_entity(|e, f| all.push((e.id().0, *f)));
    w.query::<&Fill>().with(flecs::Prefab::ID).build().each_entity(|e, f| all.push((e.id().0, *f)));
    all.sort_unstable_by_key(|&(e, _)| e);
    all.dedup_by_key(|&mut (e, _)| e);
    all
}

/// Token `token` set to `f`. Flecs re-runs the scripts that read it, which sets the Fill of the prefabs that name it; the
/// Fills copied from those when something was made from them (a prefab derived from one, a prefab's children inside another,
/// the instances made so far) do not follow on their own, so each copy that still holds its source's old Fill takes the new
/// one, down every chain of copies. A copy given its own Fill keeps it. False (and nothing changed) when the scene has no
/// such `export mut` token.
pub(super) fn retint(w: WorldRef<'_>, token: &str, f: Fill) -> bool {
    let json =
        |c: Rgba| format!("{{\"r\": {}, \"g\": {}, \"b\": {}, \"a\": {}}}", c.r, c.g, c.b, c.a);
    let before = fills(w);
    if !w.set_mut_var(token, &format!("{{\"dark\": {}, \"light\": {}}}", json(f.dark), json(f.light))) {
        return false;
    }
    let mut work: Vec<(u64, Fill, Fill)> = before
        .iter()
        .filter_map(|&(e, old)| {
            let now = w.entity_from_id(e).try_cloned::<&Fill>()?;
            (now != old).then_some((e, old, now))
        })
        .collect();
    // Each Fill's sources: what the entity is made from (IsA), and, under a parent made from a prefab, that prefab's child of
    // the same name (flecs 4.2 copies a base prefab's children into what is made from it without an IsA to them).
    let mut copies: Vec<(u64, u64)> = Vec::new();
    for &(e, _) in &before {
        let v = w.entity_from_id(e);
        v.each_target(flecs::IsA::ID, |base| copies.push((base.id().0, e)));
        if let Some(parent) = v.parent() {
            let name = v.name();
            parent.each_target(flecs::IsA::ID, |base| {
                if let Some(src) = base.lookup_child(&name) {
                    copies.push((src.id().0, e));
                }
            });
        }
    }
    copies.sort_unstable();
    while let Some((base, old, new)) = work.pop() {
        let from = copies.partition_point(|&(b, _)| b < base);
        for &(_, e) in copies.iter().skip(from).take_while(|&&(b, _)| b == base) {
            let copy = w.entity_from_id(e);
            if copy.try_cloned::<&Fill>() == Some(old) {
                copy.set(new);
                work.push((e, old, new));
            }
        }
    }
    true
}

impl App {
    /// The config changed (or the app started): take its colours, font and padding.
    pub(super) fn apply_ghostty(&mut self) {
        // Borrowed (the config lives in the app's heap and is not Clone): everything taken from it is read here, before
        // the tints, which need all of `self`.
        let cfg = self.look.live.config();
        let blink = cfg.cursor_blink.unwrap_or(false);
        self.look.themes = [
            term::Theme::from_ghostty(&cfg.theme(false), blink),
            term::Theme::from_ghostty(&cfg.theme(true), blink),
        ];
        let size = cfg.font_size.unwrap_or(TERM_SIZE);
        let (px, py) = (cfg.padding_x, cfg.padding_y);
        let [left, right, top, bottom] = DEFAULT_PAD;
        let (left, right) = px.unwrap_or((left, right));
        let (top, bottom) = py.unwrap_or((top, bottom));
        let pad = [left, right, top, bottom];
        let names = |f: &harness_ghostty_config::config::Families<'static>| {
            f.as_slice().iter().map(|s| s.as_str().to_owned()).collect::<Vec<String>>()
        };
        let families = crate::text::TermFamilies {
            regular: names(&cfg.font_family),
            bold: names(&cfg.font_family_bold),
            italic: names(&cfg.font_family_italic),
            bold_italic: names(&cfg.font_family_bold_italic),
        };
        let (found, first_family) = (cfg.found, families.regular.first().cloned());
        let light = cfg.light.background.is_some();
        let dark = cfg.dark.background.is_some();
        let refont = self.paint.get_mut().fonts.set_term_families(families) || size != self.look.size;
        self.look.size = size;
        if pad != self.look.pad {
            self.look.pad = pad;
            self.chrome_laid = None;
        }
        if refont {
            self.grid = Grid::new(&mut self.paint.get_mut().fonts, self.look.size, self.grid.scale, self.alloc);
        }
        self.tint_tokens([light, dark]);
        self.tint_selection();
        eprintln!(
            "harness-native: ghostty config {} (themed light {} dark {}; font {:?} {size}, cell {}x{} px @{}x, padding {pad:?}, blink {blink})",
            if found { "read" } else { "not found" },
            light,
            dark,
            first_family,
            self.grid.cwp(),
            self.grid.chp(),
            self.grid.scale,
        );
        self.poke();
    }

    /// The terminal's ground from each appearance's theme where it sets a background (`themed`: light, dark), else the
    /// scene's. Code in a chat keeps the app's theme (`code_ink`), as the chat does: only the terminal follows Ghostty.
    fn tint_tokens(&mut self, themed: [bool; 2]) {
        let (w, alloc) = (self.world.world_ref(), self.alloc);
        let scene = self
            .look
            .scene
            .get_or_insert_with(|| TOKENS.map(|t| token(w, t, alloc).unwrap_or_default()));
        let [l, d] = &self.look.themes;
        let [light, dark] = themed;
        for ((name, s), (dl, dd)) in TOKENS.iter().zip(scene.iter()).zip(derived(l).into_iter().zip(derived(d))) {
            let f = Fill {
                light: if light { rgba(dl) } else { s.light },
                dark: if dark { rgba(dd) } else { s.dark },
            };
            if token(w, name, alloc) != Some(f) && !retint(w, name, f) {
                eprintln!("harness-native: no scene token {name} to tint");
            }
        }
    }

    /// The selection plate (`ui.selection`, every surface's) in Ghostty's selection-background where an appearance's theme
    /// sets one, else the scene's.
    fn tint_selection(&mut self) {
        let w = self.world.world_ref();
        let scene = *self.look.selection.get_or_insert_with(|| harness_native_render::select::Look::of(w).fill);
        let e = w.lookup(harness_native_render::select::LOOK);
        let [l, d] = &self.look.themes;
        let f = Fill { light: l.select.map_or(scene.light, rgba), dark: d.select.map_or(scene.dark, rgba) };
        if e.try_cloned::<&Fill>() != Some(f) {
            e.set(f);
        }
    }

    /// Re-read the Ghostty config when one of its files changed (the frame calls this).
    pub(super) fn reload_ghostty_if_changed(&mut self) {
        // The app's frame clock is the cadence's clock.
        let now_ns = self.now_ns();
        match self.look.live.poll(now_ns) {
            Ok(true) => self.apply_ghostty(),
            Ok(false) => {}
            Err(e) => eprintln!("harness-native: re-reading the ghostty config: {}", blaze_text::Shown(&e)),
        }
    }
}
