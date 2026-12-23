//! Pure-Blaze sans-IO runtime engine for the Blaze front page (`BlazeSite`).
//!
//! Combines:
//! - Relational `blaze_ecs::World` (`ChildOf` + Flecs 4.2 `DontFragment` hover/focus/press tags)
//! - Glitch-free `blaze_ecs::ReactiveGraph` (`Signal<bool>` theme, `Signal<f32>` zoom, hover/find)
//! - `den` Slug quadratic Bézier outline font rendering (`SlugFontTable` + `gpu::slug::SiteInst`)
//! - Smooth cursor-anchored trackpad pinch-to-zoom (`0.25x..=16.0x`) + 2-finger pan/scroll
//! - Liquid multi-line selection (`selshape`) + 300ms copy-pulse sweep + double/triple click
//! - Floating hover cards (`layout_tip`), footnote jump flash, 60ms scrambled `ucki` glyphs
//! - Native WebGPU `Cmd+F` Find Bar + Zoom HUD Pill rendered in the exact same single draw call!

use core::alloc::Allocator;
use core::f32::consts::PI;
use core::fmt::Write as _;

use blaze_ecs::{Entity, ReactiveGraph, Signal, World};
use blaze_ecs::guarded::{dismiss_in, guard_in};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, String as OwnString, replace_linear};
use blaze_ui::slug::SlugFontTable;
use blaze_ui::slug_shader::{SiteInst, SiteUniform, site_kind};
use blaze_ui::types::{Rect, Rgba};
use gpu::prelude::{UVec4, Vec4, uvec4, vec4};

const ZERO_V4: Vec4 = Vec4::splat(0.0);
const ZERO_U4: UVec4 = UVec4::splat(0);

use crate::error::SiteError;
use crate::layout::{
    CharRange, MAX_COL_WIDTH, PageLayout, Pic, PlacedGlyph, Shape, ShapeKind, TipLayout, Viewport,
    block_item_range, char_at_point, char_index_at_point, copy_text, visit_matches, layout_page,
    layout_tip, word_range,
};
use crate::model::{
    Block, PageModel, SiteEcsHandles, SiteFocused, SiteHovered, SitePressed,
};
use crate::palette::{ImageName, SiteTheme, Token};
use crate::selshape::{
    PULSE_MS, ROW_IN_MS, Row, STAGGER_MS, SWEEP_ALPHA, join_rows, outline_rows, shape_of,
};

pub const MIN_ZOOM: f32 = 0.25;
pub const MAX_ZOOM: f32 = 16.0;
pub const SCRAMBLE_TICK_MS: f64 = 60.0;
pub const SCRAMBLE_ALPHA: f32 = 0.4;
pub const FLASH_MS: f64 = 1300.0;
pub const COPIED_LABEL_MS: f64 = 1500.0;
pub const TIP_FADE_MS: f64 = 120.0;
pub const TOUCH_MOMENTUM_TAU_MS: f32 = 325.0;
pub const TOUCH_MOMENTUM_MIN_START_VEL: f32 = 0.08;
pub const TOUCH_MOMENTUM_STOP_VEL: f32 = 0.025;
pub const TOUCH_MOMENTUM_MAX_VEL: f32 = 4.0;
const TOUCH_MOMENTUM_MAX_DT_MS: f32 = 40.0;
const TOUCH_MOMENTUM_STALE_MS: f64 = 100.0;
const TOUCH_PINCH_MIN_DIST: f32 = 4.0;
const TOUCH_PINCH_MIN_FACTOR: f32 = 0.5;
const TOUCH_PINCH_MAX_FACTOR: f32 = 2.0;

/// Key codes accepted by [`BlazeSite::on_key_down`].
pub mod key {
    pub const ESCAPE: u32 = 1;
    pub const ENTER: u32 = 2;
    pub const BACKSPACE: u32 = 3;
    pub const TAB: u32 = 4;
    pub const FIND_F: u32 = 10;
    pub const COPY_C: u32 = 11;
    pub const ALL_A: u32 = 12;
    pub const ZOOM_IN: u32 = 13;
    pub const ZOOM_OUT: u32 = 14;
    pub const ZOOM_RESET: u32 = 15;
    pub const THEME_L: u32 = 16;
}

/// Active pointer cursor requested by the engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CursorKind {
    Default,
    Pointer,
    Text,
}

impl CursorKind {
    pub const fn css_name(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::Pointer => "pointer",
            Self::Text => "text",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct SelectionState {
    anchor: usize,
    focus: usize,
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct NoteFlash {
    rect: Rect,
    at_ms: f64,
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct FindBarGeometry {
    bar: Rect,
    prev_btn: Rect,
    next_btn: Rect,
    close_btn: Rect,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TouchDragMode {
    None,
    StartHandle,
    EndHandle,
    LongPressExtend,
}

#[derive(Clone, Copy, PartialEq)]
struct SelectionHandles {
    start_x: f32,
    start_top: f32,
    start_bottom: f32,
    start_knob_y: f32,
    end_x: f32,
    end_top: f32,
    end_bottom: f32,
    end_knob_y: f32,
    bounds: Rect,
}

#[derive(Clone, Copy, PartialEq)]
struct SelectionMenuGeometry {
    bar: Rect,
    copy_btn: Rect,
    select_all_btn: Rect,
}

struct ActiveTip<A: Allocator + Copy> {
    key: OwnString<A>,
    layout: TipLayout<A>,
    /// Stage CSS position (column-local).
    x: f32,
    y: f32,
    above: bool,
    shown_at_ms: f64,
}

/// Complete pure-Blaze sans-IO front-page application.
#[blaze::linear]
pub struct BlazeSite<'a, A: Allocator + Copy + 'static> {
    alloc: A,
    pub world: World<'a>,
    pub reactive: ReactiveGraph<'a>,
    pub sig_dark: Signal<bool>,
    pub sig_zoom: Signal<f32>,
    pub sig_hover_link: Signal<Option<u32>>,
    pub sig_hover_part: Signal<Option<u32>>,
    pub sig_hover_button: Signal<bool>,
    pub sig_find_open: Signal<bool>,

    pub model: PageModel<A>,
    pub handles: Option<SiteEcsHandles<A>>,
    pub table: SlugFontTable<A>,
    pub layout: PageLayout<A>,
    insts: Vec<SiteInst>,
    pub uniform: SiteUniform,

    /// Normalized atlas UV rect `[u0, v0, uw, vh]` for each of the 9 embedded SVGs.
    pub svg_uvs: [[f32; 4]; ImageName::COUNT],

    // Camera & viewport (CSS pixels)
    vp_w: f32,
    vp_h: f32,
    dpr: f32,
    col_w: f32,
    col_x0: f32,
    scroll_y: f32,
    pan_x: f32,
    layout_dirty: bool,
    model_loaded: bool,
    table_loaded: bool,

    // Interaction state
    now_ms: f64,
    pointer_sx: f32,
    pointer_sy: f32,
    dragging: bool,
    press_button: bool,
    selection: Option<SelectionState>,
    touch_selection: bool,
    touch_drag_mode: TouchDragMode,
    touch_drag_moved: bool,
    touch_drag_word: Option<CharRange>,
    sel_copied_until_ms: f64,
    copied_range: Option<CharRange>,
    copied_at_ms: f64,
    copied_label_until_ms: f64,
    focus_link: Option<u32>,
    flash: Option<NoteFlash>,
    active_tip: Option<ActiveTip<A>>,
    cursor: CursorKind,

    // Touch scroll, inertial momentum, and 2-finger pinch-to-zoom state
    touch_scrolling: bool,
    touch_last_x: f32,
    touch_last_y: f32,
    touch_last_ms: f64,
    touch_vx: f32,
    touch_vy: f32,
    momentum_active: bool,
    momentum_vx: f32,
    momentum_vy: f32,
    momentum_prev_ms: f64,
    pinch_active: bool,
    pinch_dist: f32,
    pinch_mid_x: f32,
    pinch_mid_y: f32,

    // Click counting for double/triple-click selection
    last_click_ms: f64,
    last_click_x: f32,
    last_click_y: f32,
    click_count: u8,

    // Native WebGPU Cmd+F Find Bar state
    find_query: OwnString<A>,
    find_matches: Vec<CharRange>,
    find_current: usize,
    find_hover_btn: u8, // 0 none, 1 prev, 2 next, 3 close
    zoom_pill_hover: bool,

    // One-shot host side-effect queues (sans-IO!)
    pending_copy: OwnString<A>,
    pending_nav: OwnString<A>,

    // Telemetry
    pub frame_count: u64,
    pub last_glyph_count: u32,
}

impl<'a, A: Allocator + Copy + 'static> DropWith<Alloc<'a>> for BlazeSite<'a, A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { reactive, world, find_matches, insts, alloc: storage, .. } = self;
        let erased = Erased::new(storage);
        insts.drop_with(erased.handle());
        find_matches.drop_with(erased.handle());
        reactive.drop_with(alloc);
        world.drop_with(alloc);
    }
}

impl<'a, A: Allocator + Copy + 'static> BlazeSite<'a, A> {
    pub fn new_in(storage: A) -> Result<Self, SiteError>
    using alloc: Alloc<'a> {
        let mut reactive = guard_in(ReactiveGraph::new(), alloc);
        let sig_dark = reactive.0.signal(true)?;
        let sig_zoom = reactive.0.signal(1.0f32)?;
        let sig_hover_link = reactive.0.signal::<Option<u32>>(None)?;
        let sig_hover_part = reactive.0.signal::<Option<u32>>(None)?;
        let sig_hover_button = reactive.0.signal(false)?;
        let sig_find_open = reactive.0.signal(false)?;

        Ok(Self {
            alloc: storage,
            world: World::new()?,
            reactive: dismiss_in(reactive),
            sig_dark,
            sig_zoom,
            sig_hover_link,
            sig_hover_part,
            sig_hover_button,
            sig_find_open,
            model: PageModel::empty_in(storage),
            handles: None,
            table: SlugFontTable::empty_in(storage),
            layout: PageLayout::empty_in(storage),
            insts: Vec::new(),
            uniform: SiteUniform::default(),
            svg_uvs: [[0.0; 4]; ImageName::COUNT],
            vp_w: 1440.0,
            vp_h: 900.0,
            dpr: 1.0,
            col_w: MAX_COL_WIDTH,
            col_x0: (1440.0 - MAX_COL_WIDTH) * 0.5,
            scroll_y: 0.0,
            pan_x: 0.0,
            layout_dirty: true,
            model_loaded: false,
            table_loaded: false,
            now_ms: 0.0,
            pointer_sx: -1000.0,
            pointer_sy: -1000.0,
            dragging: false,
            press_button: false,
            selection: None,
            touch_selection: false,
            touch_drag_mode: TouchDragMode::None,
            touch_drag_moved: false,
            touch_drag_word: None,
            sel_copied_until_ms: -10_000.0,
            copied_range: None,
            copied_at_ms: -10_000.0,
            copied_label_until_ms: -10_000.0,
            focus_link: None,
            flash: None,
            active_tip: None,
            cursor: CursorKind::Default,
            touch_scrolling: false,
            touch_last_x: 0.0,
            touch_last_y: 0.0,
            touch_last_ms: 0.0,
            touch_vx: 0.0,
            touch_vy: 0.0,
            momentum_active: false,
            momentum_vx: 0.0,
            momentum_vy: 0.0,
            momentum_prev_ms: 0.0,
            pinch_active: false,
            pinch_dist: 0.0,
            pinch_mid_x: 0.0,
            pinch_mid_y: 0.0,
            last_click_ms: -10_000.0,
            last_click_x: 0.0,
            last_click_y: 0.0,
            click_count: 0,
            find_query: OwnString::new_in(storage),
            find_matches: Vec::new(),
            find_current: 0,
            find_hover_btn: 0,
            zoom_pill_hover: false,
            pending_copy: OwnString::new_in(storage),
            pending_nav: OwnString::new_in(storage),
            frame_count: 0,
            last_glyph_count: 0,
        })
    }

    /// Decode a `BZG1` Slug binary font table (`text.<hash>.bin`) into `den` GPU storage buffers.
    pub fn load_font_table(&mut self, bytes: &[u8]) -> Result<(), SiteError> {
        self.table = SlugFontTable::decode_bzg1(bytes, self.alloc)?;
        self.table_loaded = true;
        self.layout_dirty = true;
        Ok(())
    }

    /// Parse `page.<hash>.json` and mount its entities + `ChildOf` + `DontFragment` tags into ECS.
    pub fn load_page_json(&mut self, bytes: &[u8]) -> Result<(), SiteError>
    using alloc: Alloc<'a> {
        let model = PageModel::parse_json(bytes, self.alloc)?;
        // Keep the published handles paired with their world if mounting fails.
        let mut world = guard_in(World::new()?, alloc);
        let handles = model.mount_into_ecs(&mut world.0, self.alloc)?;
        if self.find_open() {
            world.0.add_tag_typed::<SiteFocused>(handles.find_bar)?;
        }
        self.set_hover_link(None)?;
        self.set_hover_part(None)?;
        self.set_hover_button(false)?;
        blaze_own::replace_linear(&mut self.world, dismiss_in(world)).free();
        self.model = model;
        self.handles = Some(handles);
        self.model_loaded = true;
        // Neither hit targets nor a pending press may cross page generations.
        self.pending_nav.clear();
        self.pending_copy.clear();
        self.layout = PageLayout::empty_in(self.alloc);
        self.layout_dirty = true;
        self.press_button = false;
        self.dragging = false;
        self.click_count = 0;
        self.focus_link = None;
        self.flash = None;
        self.copied_range = None;
        self.copied_label_until_ms = -10_000.0;
        self.sel_copied_until_ms = -10_000.0;
        self.cursor = CursorKind::Default;
        self.active_tip = None;
        self.selection = None;
        self.touch_selection = false;
        self.touch_drag_mode = TouchDragMode::None;
        self.touch_drag_moved = false;
        self.touch_drag_word = None;
        self.touch_scrolling = false;
        self.pinch_active = false;
        self.stop_touch_momentum();
        self.find_matches.clear();
        self.find_current = 0;
        Ok(())
    }

    pub fn set_dark(&mut self, dark: bool) -> Result<bool, SiteError>
    using alloc: Alloc<'a> {
        Ok(self.reactive.set(self.sig_dark, dark)?)
    }

    pub fn is_dark(&self) -> bool {
        self.reactive.get(self.sig_dark).copied().unwrap_or(true)
    }

    /// Project the live `blaze_ecs::World` scene graph into semantic HTML (fallback when WebGPU
    /// is unavailable or `?renderer=html`). Returns the number of projected ECS entities.
    pub fn project_html(&self, out: &mut OwnString<A>) -> Result<u32, SiteError> {
        let Some(handles) = &self.handles else {
            out.clear();
            return Ok(0);
        };
        crate::html::project_ecs_html(&self.world, handles, &self.model, self.is_dark(), out, self.alloc)
    }

    /// Render a `1200×630` Open Graph RGBA8 image strictly from the live `blaze_ecs::World`
    /// (`World::query` + SwiftUI-style `blaze_ui::ViewScope` + `LayoutEngine` + Rust GPU `slug_site_fs`).
    pub fn render_og_rgba(
        &mut self,
    ) -> Result<(crate::og::OgStats, LinearGuard<Vec<u8>, impl FnOnce(Vec<u8>)>), SiteError>
    using alloc: Alloc<'a> {
        let storage = self.alloc;
        let mut rgba = LinearGuard::new(Vec::new(), move |v: Vec<u8>| v.drop_with(Erased::new(storage).handle()));
        if !self.model_loaded {
            return Ok((crate::og::OgStats::default(), rgba));
        }
        let dark = self.is_dark();
        let stats = crate::og::render_og_card_rgba(&mut self.world, &self.table, dark, &mut rgba, storage)?;
        Ok((stats, rgba))
    }

    /// GPU instances emitted by the most recent frame.
    pub fn instances(&self) -> &[SiteInst] {
        self.insts.as_slice()
    }

    pub fn theme(&self) -> SiteTheme {
        if self.is_dark() { SiteTheme::dark() } else { SiteTheme::light() }
    }

    pub fn zoom(&self) -> f32 {
        self.reactive.get(self.sig_zoom).copied().unwrap_or(1.0)
    }

    pub fn scroll_y(&self) -> f32 {
        self.scroll_y
    }

    pub fn pan_x(&self) -> f32 {
        self.pan_x
    }

    pub fn cursor(&self) -> CursorKind {
        self.cursor
    }

    pub fn find_open(&self) -> bool {
        self.reactive.get(self.sig_find_open).copied().unwrap_or(false)
    }

    pub fn find_query(&self) -> &str {
        self.find_query.as_str()
    }

    pub fn find_match_count(&self) -> usize {
        self.find_matches.len()
    }

    pub fn find_current_index(&self) -> usize {
        self.find_current
    }

    pub fn set_svg_uv(&mut self, img_idx: usize, u0: f32, v0: f32, uw: f32, vh: f32) {
        if let Some(slot) = self.svg_uvs.get_mut(img_idx) {
            *slot = [u0, v0, uw, vh];
        }
    }

    /// Take pending clipboard text (sans-IO host pulls and writes to `navigator.clipboard`).
    pub fn take_pending_copy(&mut self, out: &mut OwnString<A>) -> Result<bool, SiteError> {
        out.clear();
        if self.pending_copy.is_empty() {
            return Ok(false);
        }
        out.try_push_str(self.pending_copy.as_str())?;
        self.pending_copy.clear();
        Ok(true)
    }

    /// Take pending external URL navigation (sans-IO host pulls and opens URL).
    pub fn take_pending_nav(&mut self, out: &mut OwnString<A>) -> Result<bool, SiteError> {
        out.clear();
        if self.pending_nav.is_empty() {
            return Ok(false);
        }
        out.try_push_str(self.pending_nav.as_str())?;
        self.pending_nav.clear();
        Ok(true)
    }

    // -------------------------------------------------------------------------
    // Camera & Trackpad Pinch-to-Zoom Transforms
    // -------------------------------------------------------------------------

    #[inline]
    pub fn screen_to_page(&self, sx: f32, sy: f32) -> (f32, f32) {
        let z = self.zoom();
        let px = (sx - self.vp_w * 0.5) / z + self.vp_w * 0.5 - self.col_x0 + self.pan_x;
        let py = sy / z + self.scroll_y;
        (px, py)
    }

    #[inline]
    pub fn page_to_screen(&self, px: f32, py: f32) -> (f32, f32) {
        let z = self.zoom();
        let sx = (px + self.col_x0 - self.pan_x - self.vp_w * 0.5) * z + self.vp_w * 0.5;
        let sy = (py - self.scroll_y) * z;
        (sx, sy)
    }

    fn max_scroll(&self, z: f32) -> f32 {
        (self.layout.height - self.vp_h / z).max(0.0)
    }

    fn max_pan(&self, z: f32) -> f32 {
        if z <= 1.001 {
            return 0.0;
        }
        let half_col = self.col_w * 0.5;
        let half_vis = (self.vp_w * 0.5) / z;
        (half_col - half_vis + 80.0).max(self.vp_w * 0.25)
    }

    fn clamp_camera(&mut self) {
        let z = self.zoom();
        self.scroll_y = self.scroll_y.clamp(0.0, self.max_scroll(z));
        let mp = self.max_pan(z);
        if mp > 0.0 {
            self.pan_x = self.pan_x.clamp(-mp, mp);
        } else {
            self.pan_x = 0.0;
        }
    }

    /// Cursor-anchored trackpad pinch-to-zoom (`factor > 1` zooms in, `< 1` zooms out).
    pub fn on_pinch(&mut self, sx: f32, sy: f32, factor: f32) -> Result<bool, SiteError>
    using alloc: Alloc<'a> {
        if !factor.is_finite() || factor <= 0.0 || !sx.is_finite() || !sy.is_finite() {
            return Ok(false);
        }
        self.stop_touch_momentum();
        let (anchor_px, anchor_py) = self.screen_to_page(sx, sy);
        let old_z = self.zoom();
        let new_z = (old_z * factor).clamp(MIN_ZOOM, MAX_ZOOM);
        let changed = self.reactive.set(self.sig_zoom, new_z)?;
        if !changed {
            return Ok(false);
        }
        if new_z <= 1.001 {
            self.pan_x = 0.0;
        } else {
            self.pan_x = anchor_px + self.col_x0 - self.vp_w * 0.5 - (sx - self.vp_w * 0.5) / new_z;
        }
        self.scroll_y = anchor_py - sy / new_z;
        self.clamp_camera();
        Ok(true)
    }

    fn apply_camera_delta(&mut self, dx: f32, dy: f32) -> (bool, bool) {
        if !dx.is_finite() || !dy.is_finite() {
            return (false, false);
        }
        let z = self.zoom();
        let prev_x = self.pan_x;
        let prev_y = self.scroll_y;
        self.scroll_y += dy / z;
        if z > 1.001 {
            self.pan_x += dx / z;
        } else {
            self.pan_x = 0.0;
        }
        self.clamp_camera();
        let moved_x = (self.pan_x - prev_x).abs() > 1e-4;
        let moved_y = (self.scroll_y - prev_y).abs() > 1e-4;
        (moved_x, moved_y)
    }

    /// Two-finger trackpad scroll / horizontal pan when zoomed in.
    pub fn on_wheel(&mut self, dx: f32, dy: f32) {
        self.stop_touch_momentum();
        self.apply_camera_delta(dx, dy);
    }

    /// Whether inertial touch momentum is currently gliding.
    pub fn is_momentum_active(&self) -> bool {
        self.momentum_active
    }

    /// Current inertial touch velocity `(vx, vy)` in CSS px/ms.
    pub fn touch_momentum_velocity(&self) -> (f32, f32) {
        (self.momentum_vx, self.momentum_vy)
    }

    /// Immediately halt inertial touch momentum.
    pub fn stop_touch_momentum(&mut self) {
        self.momentum_active = false;
        self.momentum_vx = 0.0;
        self.momentum_vy = 0.0;
        self.momentum_prev_ms = 0.0;
    }

    /// Begin a 1-finger touch scroll gesture, cancelling any active inertial glide.
    pub fn on_touch_scroll_start(&mut self, sx: f32, sy: f32, now_ms: f64) {
        self.now_ms = now_ms;
        self.stop_touch_momentum();
        self.pinch_active = false;
        if !sx.is_finite() || !sy.is_finite() {
            self.touch_scrolling = false;
            return;
        }
        self.touch_scrolling = true;
        self.touch_last_x = sx;
        self.touch_last_y = sy;
        self.touch_last_ms = now_ms;
        self.touch_vx = 0.0;
        self.touch_vy = 0.0;
    }

    /// Update an active 1-finger touch scroll gesture with overscroll clamping and EMA velocity.
    pub fn on_touch_scroll_move(&mut self, sx: f32, sy: f32, now_ms: f64) -> bool {
        self.now_ms = now_ms;
        if !self.touch_scrolling || !sx.is_finite() || !sy.is_finite() {
            return false;
        }
        let dx = self.touch_last_x - sx;
        let dy = self.touch_last_y - sy;
        if dx == 0.0 && dy == 0.0 {
            return false;
        }
        let dt = f64_to_f32((now_ms - self.touch_last_ms).max(1.0));
        self.apply_camera_delta(dx, dy);
        self.touch_vx = self.touch_vx * 0.55 + (dx / dt) * 0.45;
        self.touch_vy = self.touch_vy * 0.55 + (dy / dt) * 0.45;
        self.touch_last_x = sx;
        self.touch_last_y = sy;
        self.touch_last_ms = now_ms;
        true
    }

    /// End a 1-finger touch scroll gesture, launching bounded inertial momentum if flicked.
    pub fn on_touch_scroll_end(&mut self, now_ms: f64, cancelled: bool) -> bool {
        self.now_ms = now_ms;
        if !self.touch_scrolling {
            return false;
        }
        self.touch_scrolling = false;
        if cancelled || (now_ms - self.touch_last_ms) >= TOUCH_MOMENTUM_STALE_MS {
            self.stop_touch_momentum();
            return false;
        }
        let speed = hypot2(self.touch_vx, self.touch_vy);
        if !speed.is_finite() || speed <= TOUCH_MOMENTUM_MIN_START_VEL {
            self.stop_touch_momentum();
            return false;
        }
        self.momentum_vx = self.touch_vx.clamp(-TOUCH_MOMENTUM_MAX_VEL, TOUCH_MOMENTUM_MAX_VEL);
        self.momentum_vy = self.touch_vy.clamp(-TOUCH_MOMENTUM_MAX_VEL, TOUCH_MOMENTUM_MAX_VEL);
        self.momentum_active = true;
        self.momentum_prev_ms = now_ms;
        true
    }

    /// Advance inertial touch momentum by one bounded step with exponential friction decay and
    /// overscroll clamping. Returns `true` while momentum remains active.
    pub fn step_touch_momentum(&mut self, now_ms: f64) -> bool {
        if !self.momentum_active {
            return false;
        }
        if now_ms <= self.momentum_prev_ms {
            return true;
        }
        let dt = f64_to_f32(now_ms - self.momentum_prev_ms).clamp(1.0, TOUCH_MOMENTUM_MAX_DT_MS);
        self.momentum_prev_ms = now_ms;
        let step_dx = self.momentum_vx * dt;
        let step_dy = self.momentum_vy * dt;
        let (moved_x, moved_y) = self.apply_camera_delta(step_dx, step_dy);
        if step_dx.abs() > 1e-4 && !moved_x {
            self.momentum_vx = 0.0;
        }
        if step_dy.abs() > 1e-4 && !moved_y {
            self.momentum_vy = 0.0;
        }
        let decay = gpu::math::exp(-dt / TOUCH_MOMENTUM_TAU_MS);
        self.momentum_vx *= decay;
        self.momentum_vy *= decay;
        let speed = hypot2(self.momentum_vx, self.momentum_vy);
        if !speed.is_finite() || speed < TOUCH_MOMENTUM_STOP_VEL {
            self.stop_touch_momentum();
            return false;
        }
        true
    }

    /// Begin a 2-finger pinch-to-zoom + pan gesture.
    pub fn on_touch_pinch_start(&mut self, ax: f32, ay: f32, bx: f32, by: f32) {
        self.stop_touch_momentum();
        self.touch_scrolling = false;
        if self.touch_drag_mode != TouchDragMode::None {
            self.on_touch_end_selection();
        }
        if !ax.is_finite() || !ay.is_finite() || !bx.is_finite() || !by.is_finite() {
            self.pinch_active = false;
            return;
        }
        self.pinch_active = true;
        self.pinch_dist = hypot2(bx - ax, by - ay);
        self.pinch_mid_x = (ax + bx) * 0.5;
        self.pinch_mid_y = (ay + by) * 0.5;
    }

    /// Update an active 2-finger pinch-to-zoom + pan gesture with focal scaling clamped to
    /// [`MIN_ZOOM`]..=[`MAX_ZOOM`].
    pub fn on_touch_pinch_move(&mut self, ax: f32, ay: f32, bx: f32, by: f32) -> Result<bool, SiteError>
    using alloc: Alloc<'a> {
        if !self.pinch_active || !ax.is_finite() || !ay.is_finite() || !bx.is_finite() || !by.is_finite() {
            return Ok(false);
        }
        let dist = hypot2(bx - ax, by - ay);
        let mx = (ax + bx) * 0.5;
        let my = (ay + by) * 0.5;
        let mut changed = false;
        if self.pinch_dist > TOUCH_PINCH_MIN_DIST && dist > TOUCH_PINCH_MIN_DIST {
            let pan_dx = self.pinch_mid_x - mx;
            let pan_dy = self.pinch_mid_y - my;
            if pan_dx != 0.0 || pan_dy != 0.0 {
                let (mx_moved, my_moved) = self.apply_camera_delta(pan_dx, pan_dy);
                changed |= mx_moved || my_moved;
            }
            let factor = (dist / self.pinch_dist).clamp(TOUCH_PINCH_MIN_FACTOR, TOUCH_PINCH_MAX_FACTOR);
            changed |= self.on_pinch(mx, my, factor)?;
        }
        self.pinch_dist = dist;
        self.pinch_mid_x = mx;
        self.pinch_mid_y = my;
        Ok(changed)
    }

    /// End an active 2-finger pinch-to-zoom gesture.
    pub fn on_touch_pinch_end(&mut self) {
        self.pinch_active = false;
        self.pinch_dist = 0.0;
    }

    /// Reset zoom to `100%` and re-center column cleanly.
    pub fn reset_zoom(&mut self) -> Result<bool, SiteError>
    using alloc: Alloc<'a> {
        let changed = self.reactive.set(self.sig_zoom, 1.0)?;
        self.pan_x = 0.0;
        self.clamp_camera();
        Ok(changed)
    }

    /// Zoom around viewport center (used for `Cmd+=` / `Cmd+-`).
    pub fn zoom_center(&mut self, factor: f32) -> Result<bool, SiteError>
    using alloc: Alloc<'a> {
        self.on_pinch(self.vp_w * 0.5, self.vp_h * 0.5, factor)
    }

    // -------------------------------------------------------------------------
    // Viewport-Pinned HUD Geometry (Find Bar & Zoom Pill)
    // -------------------------------------------------------------------------

    fn find_bar_geom(&self) -> FindBarGeometry {
        let w = 310.0f32.min((self.vp_w - 28.0).max(200.0));
        let h = 40.0;
        let x = (self.vp_w - 16.0 - w).max(12.0);
        let y = 14.0;
        let bar = Rect::new(x, y, w, h);
        let btn_s = 26.0;
        let by = y + (h - btn_s) * 0.5;
        let close_btn = Rect::new(x + w - 7.0 - btn_s, by, btn_s, btn_s);
        let next_btn = Rect::new(close_btn.x - 2.0 - btn_s, by, btn_s, btn_s);
        let prev_btn = Rect::new(next_btn.x - 2.0 - btn_s, by, btn_s, btn_s);
        FindBarGeometry { bar, prev_btn, next_btn, close_btn }
    }

    fn zoom_pill_rect(&self) -> Option<Rect> {
        if (self.zoom() - 1.0).abs() <= 0.01 {
            return None;
        }
        let w = 124.0;
        let h = 30.0;
        Some(Rect::new((self.vp_w - 16.0 - w).max(12.0), (self.vp_h - 16.0 - h).max(12.0), w, h))
    }

    pub fn has_selection(&self) -> bool {
        self.selection.map_or(false, |s| s.anchor != s.focus)
    }

    pub fn selection_range(&self) -> Option<CharRange> {
        let sel = self.selection?;
        let lo = sel.anchor.min(sel.focus);
        let hi = sel.anchor.max(sel.focus).min(self.layout.chars.len());
        if lo < hi { Some(CharRange { from: lo, to: hi }) } else { None }
    }

    /// Whether the current selection-handle touch has actually moved since `on_touch_hit_selection`.
    /// Hosts use this to let an unmoved tap near a handle still dispatch to [`Self::on_touch_tap`]
    /// (preserving triple-tap paragraph selection on short words).
    pub fn has_touch_handle_moved(&self) -> bool {
        self.touch_drag_moved
    }

    fn selection_handles(&self) -> Option<SelectionHandles> {
        if !self.touch_selection {
            return None;
        }
        let r = self.selection_range()?;
        let first = self.layout.chars.get(r.from)?;
        let last = self.layout.chars.get(r.to.saturating_sub(1))?;
        let (start_x, start_top) = self.page_to_screen(first.x0, first.top);
        let (_, start_bottom) = self.page_to_screen(first.x0, first.bottom);
        let (end_x, end_top) = self.page_to_screen(last.x1, last.top);
        let (_, end_bottom) = self.page_to_screen(last.x1, last.bottom);

        let mut min_x = start_x.min(end_x);
        let mut max_x = start_x.max(end_x);
        let mut min_y = start_top.min(end_top);
        let mut max_y = start_bottom.max(end_bottom);
        for ci in r.from..r.to {
            let Some(c) = self.layout.chars.get(ci) else { continue };
            let (cx0, ctop) = self.page_to_screen(c.x0, c.top);
            let (cx1, cbot) = self.page_to_screen(c.x1, c.bottom);
            if cbot < 0.0 || ctop > self.vp_h {
                continue;
            }
            min_x = min_x.min(cx0);
            max_x = max_x.max(cx1);
            min_y = min_y.min(ctop);
            max_y = max_y.max(cbot);
        }
        Some(SelectionHandles {
            start_x,
            start_top,
            start_bottom,
            start_knob_y: start_top - 5.5,
            end_x,
            end_top,
            end_bottom,
            end_knob_y: end_bottom + 5.5,
            bounds: Rect::new(min_x, min_y, (max_x - min_x).max(1.0), (max_y - min_y).max(1.0)),
        })
    }

    fn selection_menu_geom(&self) -> Option<SelectionMenuGeometry> {
        if !self.touch_selection || self.touch_drag_mode != TouchDragMode::None {
            return None;
        }
        let handles = self.selection_handles()?;
        let copy_w = 72.0;
        let all_w = 96.0;
        let w = copy_w + 1.0 + all_w;
        let h = 36.0;
        let center_x = handles.bounds.x + handles.bounds.w * 0.5;
        let x = (center_x - w * 0.5).clamp(12.0, (self.vp_w - w - 12.0).max(12.0));
        let above_y = handles.bounds.y - h - 18.0;
        let below_y = handles.bounds.y + handles.bounds.h + 18.0;
        let y = if above_y >= 12.0 && above_y + h <= self.vp_h - 12.0 {
            above_y
        } else if below_y >= 12.0 && below_y + h <= self.vp_h - 12.0 {
            below_y
        } else {
            14.0
        };
        let bar = Rect::new(x, y, w, h);
        let copy_btn = Rect::new(x, y, copy_w, h);
        let select_all_btn = Rect::new(x + copy_w + 1.0, y, all_w, h);
        Some(SelectionMenuGeometry { bar, copy_btn, select_all_btn })
    }

    // -------------------------------------------------------------------------
    // ECS DontFragment Tag Sync (Zero Archetype Migrations!)
    // -------------------------------------------------------------------------

    fn sync_tag_hovered(&mut self, ent: Entity, active: bool) -> Result<(), SiteError>
    using alloc: Alloc<'a> {
        if active {
            self.world.add_tag_typed::<SiteHovered>(ent)?;
        } else {
            let _ = self.world.remove_tag_typed::<SiteHovered>(ent)?;
        }
        Ok(())
    }

    fn set_hover_link(&mut self, next: Option<u32>) -> Result<bool, SiteError>
    using alloc: Alloc<'a> {
        let prev = self.reactive.get(self.sig_hover_link).copied().unwrap_or(None);
        if prev == next {
            return Ok(false);
        }
        let _ = self.reactive.set(self.sig_hover_link, next)?;
        let prev_ent = prev.and_then(|id| self.handles.as_ref()?.link_entities.get(blaze_int::idx(id)).copied());
        let next_ent = next.and_then(|id| self.handles.as_ref()?.link_entities.get(blaze_int::idx(id)).copied());
        if let Some(e) = prev_ent {
            self.sync_tag_hovered(e, false)?;
        }
        if let Some(e) = next_ent {
            self.sync_tag_hovered(e, true)?;
        }
        Ok(true)
    }

    fn set_hover_part(&mut self, next: Option<u32>) -> Result<bool, SiteError>
    using alloc: Alloc<'a> {
        let prev = self.reactive.get(self.sig_hover_part).copied().unwrap_or(None);
        if prev == next {
            return Ok(false);
        }
        let _ = self.reactive.set(self.sig_hover_part, next)?;
        let prev_ent = prev.and_then(|id| self.handles.as_ref()?.part_entities.get(blaze_int::idx(id)).copied());
        let next_ent = next.and_then(|id| self.handles.as_ref()?.part_entities.get(blaze_int::idx(id)).copied());
        if let Some(e) = prev_ent {
            self.sync_tag_hovered(e, false)?;
        }
        if let Some(e) = next_ent {
            self.sync_tag_hovered(e, true)?;
        }
        Ok(true)
    }

    fn set_hover_button(&mut self, next: bool) -> Result<bool, SiteError>
    using alloc: Alloc<'a> {
        let prev = self.reactive.get(self.sig_hover_button).copied().unwrap_or(false);
        if prev == next {
            return Ok(false);
        }
        let _ = self.reactive.set(self.sig_hover_button, next)?;
        if let Some(ent) = self.handles.as_ref().map(|h| h.copy_button) {
            self.sync_tag_hovered(ent, next)?;
        }
        Ok(true)
    }

    fn set_find_open(&mut self, open: bool) -> Result<bool, SiteError>
    using alloc: Alloc<'a> {
        let changed = self.reactive.set(self.sig_find_open, open)?;
        if changed {
            if let Some(ent) = self.handles.as_ref().map(|h| h.find_bar) {
                if open {
                    self.world.add_tag_typed::<SiteFocused>(ent)?;
                } else {
                    let _ = self.world.remove_tag_typed::<SiteFocused>(ent)?;
                }
            }
        }
        Ok(changed)
    }

    // -------------------------------------------------------------------------
    // Hover Card Management
    // -------------------------------------------------------------------------

    fn update_hover_tip(&mut self, key: Option<&str>, anchor: Option<Rect>) -> Result<(), SiteError> {
        let Some(k) = key else {
            self.active_tip = None;
            return Ok(());
        };
        let Some(a) = anchor else {
            self.active_tip = None;
            return Ok(());
        };
        if let Some(cur) = &self.active_tip {
            if cur.key.as_str() == k {
                return Ok(());
            }
        }
        let Some(tip_layout) = layout_tip(&self.model, k, self.col_w, &self.table, self.alloc)? else {
            self.active_tip = None;
            return Ok(());
        };
        let mut x = a.x + (a.w - tip_layout.w) * 0.5;
        x = x.clamp(8.0, (self.col_w - tip_layout.w - 8.0).max(8.0));
        let gap = 8.0;
        let vis_top = self.scroll_y;
        let above_y = a.y - tip_layout.h - gap;
        let (y, above) = if above_y >= vis_top + 8.0 {
            (above_y, true)
        } else {
            (a.y + a.h + gap, false)
        };
        let mut key_copy = OwnString::new_in(self.alloc);
        key_copy.try_push_str(k)?;
        self.active_tip = Some(ActiveTip {
            key: key_copy,
            layout: tip_layout,
            x,
            y,
            above,
            shown_at_ms: self.now_ms,
        });
        Ok(())
    }

    // -------------------------------------------------------------------------
    // Pointer & Keyboard Input Handlers
    // -------------------------------------------------------------------------

    fn hit_link(&self, px: f32, py: f32) -> Option<(u32, Rect)> {
        for (lid, rects) in self.layout.links.as_slice().iter().enumerate() {
            for &r in rects.as_slice() {
                if point_in_rect(px, py, r) {
                    return Some((u32::try_from(lid).unwrap_or(0), r));
                }
            }
        }
        None
    }

    fn hit_part(&self, px: f32, py: f32) -> Option<(u32, Rect)> {
        for (pid, slot) in self.layout.parts.as_slice().iter().enumerate() {
            if let Some(r) = slot {
                let expanded = Rect::new(r.x - 3.0, r.y - 3.0, r.w + 6.0, r.h + 6.0);
                if point_in_rect(px, py, expanded) {
                    return Some((u32::try_from(pid).unwrap_or(0), *r));
                }
            }
        }
        None
    }

    pub fn on_pointer_move(&mut self, sx: f32, sy: f32, now_ms: f64) -> Result<(), SiteError>
    using alloc: Alloc<'a> {
        self.now_ms = now_ms;
        self.pointer_sx = sx;
        self.pointer_sy = sy;
        self.ensure_layout()?;

        // Check viewport-pinned HUD first
        self.find_hover_btn = 0;
        self.zoom_pill_hover = false;
        if self.find_open() {
            let g = self.find_bar_geom();
            if point_in_rect(sx, sy, g.bar) {
                if point_in_rect(sx, sy, g.prev_btn) {
                    self.find_hover_btn = 1;
                    self.cursor = CursorKind::Pointer;
                } else if point_in_rect(sx, sy, g.next_btn) {
                    self.find_hover_btn = 2;
                    self.cursor = CursorKind::Pointer;
                } else if point_in_rect(sx, sy, g.close_btn) {
                    self.find_hover_btn = 3;
                    self.cursor = CursorKind::Pointer;
                } else {
                    self.cursor = CursorKind::Text;
                }
                return Ok(());
            }
        }
        if let Some(zr) = self.zoom_pill_rect() {
            if point_in_rect(sx, sy, zr) {
                self.zoom_pill_hover = true;
                self.cursor = CursorKind::Pointer;
                return Ok(());
            }
        }

        let (px, py) = self.screen_to_page(sx, sy);
        if self.dragging {
            let idx = char_at_point(&self.layout, px, py);
            if let Some(sel) = &mut self.selection {
                sel.focus = idx;
            }
            self.cursor = CursorKind::Text;
            return Ok(());
        }

        let over_btn = self.layout.button.map_or(false, |r| point_in_rect(px, py, r));
        let _ = self.set_hover_button(over_btn)?;
        if over_btn {
            let _ = self.set_hover_link(None)?;
            let _ = self.set_hover_part(None)?;
            self.active_tip = None;
            self.cursor = CursorKind::Pointer;
            return Ok(());
        }

        if let Some((pid, pr)) = self.hit_part(px, py) {
            let _ = self.set_hover_link(None)?;
            let _ = self.set_hover_part(Some(pid))?;
            let mut key_buf = OwnString::new_in(self.alloc);
            crate::html::try_write_fmt(&mut key_buf, format_args!("part:{pid}"))?;
            if self.model.find_tip(key_buf.as_str()).is_none() {
                key_buf.clear();
                if let Some(k) = self.command_part_tip_key(pid) {
                    key_buf.try_push_str(k)?;
                }
            }
            self.update_hover_tip(
                if key_buf.is_empty() { None } else { Some(key_buf.as_str()) },
                Some(pr),
            )?;
            self.cursor = CursorKind::Default;
            return Ok(());
        }
        let _ = self.set_hover_part(None)?;

        if let Some((lid, lr)) = self.hit_link(px, py) {
            let _ = self.set_hover_link(Some(lid))?;
            let mut key_buf = OwnString::new_in(self.alloc);
            if let Some(link) = self.model.links.get(usize::try_from(lid).unwrap_or(usize::MAX)) {
                if let Some(tip) = &link.tip {
                    key_buf.try_push_str(tip.as_str())?;
                }
            }
            self.update_hover_tip(
                if key_buf.is_empty() { None } else { Some(key_buf.as_str()) },
                Some(lr),
            )?;
            self.cursor = CursorKind::Pointer;
            return Ok(());
        }
        let _ = self.set_hover_link(None)?;
        self.active_tip = None;

        // Text I-beam cursor when hovering over any text char box
        let over_text = self.layout.chars.as_slice().iter().any(|c| {
            px >= c.x0 - 4.0 && px <= c.x1 + 4.0 && py >= c.top && py <= c.bottom
        });
        self.cursor = if over_text { CursorKind::Text } else { CursorKind::Default };
        Ok(())
    }

    pub fn on_pointer_down(&mut self, sx: f32, sy: f32, now_ms: f64) -> Result<(), SiteError>
    using alloc: Alloc<'a> {
        self.now_ms = now_ms;
        self.pointer_sx = sx;
        self.pointer_sy = sy;
        self.stop_touch_momentum();
        self.touch_selection = false;
        self.touch_drag_mode = TouchDragMode::None;
        self.touch_drag_moved = false;
        self.touch_drag_word = None;
        self.ensure_layout()?;

        // Find bar buttons
        if self.find_open() {
            let g = self.find_bar_geom();
            if point_in_rect(sx, sy, g.bar) {
                if point_in_rect(sx, sy, g.prev_btn) {
                    self.step_find(-1);
                } else if point_in_rect(sx, sy, g.next_btn) {
                    self.step_find(1);
                } else if point_in_rect(sx, sy, g.close_btn) {
                    let _ = self.set_find_open(false)?;
                }
                return Ok(());
            }
        }
        // Zoom pill click -> reset zoom to 100%
        if let Some(zr) = self.zoom_pill_rect() {
            if point_in_rect(sx, sy, zr) {
                let _ = self.reset_zoom()?;
                return Ok(());
            }
        }

        let (px, py) = self.screen_to_page(sx, sy);

        // Copy button press
        if self.layout.button.map_or(false, |r| point_in_rect(px, py, r)) {
            self.press_button = true;
            if let Some(ent) = self.handles.as_ref().map(|h| h.copy_button) {
                self.world.add_tag_typed::<SitePressed>(ent)?;
            }
            return Ok(());
        }

        // Link click (if not dragging)
        if let Some((lid, _)) = self.hit_link(px, py) {
            self.focus_link = Some(lid);
            self.selection = None;
            let mut nav_href = OwnString::new_in(self.alloc);
            let mut note_id = OwnString::new_in(self.alloc);
            if let Some(link) = self.model.links.get(usize::try_from(lid).unwrap_or(usize::MAX)) {
                if let Some(n) = &link.note {
                    note_id.try_push_str(n.as_str())?;
                } else if !link.href.is_empty() {
                    nav_href.try_push_str(crate::href::safe_href(link.href.as_str()))?;
                }
            }
            if !note_id.is_empty() {
                if let Some(nr) = self.layout.note_rect(note_id.as_str()) {
                    let z = self.zoom();
                    self.scroll_y = nr.y + nr.h * 0.5 - (self.vp_h * 0.5) / z;
                    self.clamp_camera();
                    self.flash = Some(NoteFlash { rect: nr, at_ms: now_ms });
                }
            } else if !nav_href.is_empty() {
                self.pending_nav.clear();
                self.pending_nav.try_push_str(nav_href.as_str())?;
            }
            return Ok(());
        }

        // Multi-click & drag text selection
        let dt = now_ms - self.last_click_ms;
        let dist = (sx - self.last_click_x).abs() + (sy - self.last_click_y).abs();
        if dt < 420.0 && dist < 8.0 {
            self.click_count = self.click_count.saturating_add(1).min(3);
        } else {
            self.click_count = 1;
        }
        self.last_click_ms = now_ms;
        self.last_click_x = sx;
        self.last_click_y = sy;
        self.focus_link = None;

        let idx = char_at_point(&self.layout, px, py);
        match self.click_count {
            2 => {
                let hit = char_index_at_point(&self.layout, px, py).unwrap_or(idx);
                let r = word_range(&self.layout, hit);
                self.selection = Some(SelectionState { anchor: r.from, focus: r.to });
                self.dragging = false;
            }
            3 => {
                let hit = char_index_at_point(&self.layout, px, py).unwrap_or(idx);
                let r = block_item_range(&self.layout, hit);
                self.selection = Some(SelectionState { anchor: r.from, focus: r.to });
                self.dragging = false;
            }
            _ => {
                self.selection = Some(SelectionState { anchor: idx, focus: idx });
                self.dragging = true;
            }
        }
        Ok(())
    }

    pub fn on_pointer_up(&mut self, sx: f32, sy: f32, now_ms: f64) -> Result<(), SiteError>
    using alloc: Alloc<'a> {
        self.now_ms = now_ms;
        self.pointer_sx = sx;
        self.pointer_sy = sy;
        let (px, py) = self.screen_to_page(sx, sy);

        if self.press_button {
            self.press_button = false;
            if let Some(ent) = self.handles.as_ref().map(|h| h.copy_button) {
                let _ = self.world.remove_tag_typed::<SitePressed>(ent)?;
            }
            if self.layout.button.map_or(false, |r| point_in_rect(px, py, r)) {
                self.trigger_copy_command(now_ms)?;
            }
        }
        if self.dragging {
            self.dragging = false;
            if let Some(sel) = self.selection {
                if sel.anchor == sel.focus {
                    self.selection = None;
                }
            }
        }
        Ok(())
    }

    // -------------------------------------------------------------------------
    // Mobile / iOS Touch Text Selection (Long-Press, Handles, Copy/Select All)
    // -------------------------------------------------------------------------

    fn point_near_text(&self, px: f32, py: f32) -> bool {
        self.layout.chars.as_slice().iter().any(|c| {
            px >= c.x0 - 28.0 && px <= c.x1 + 28.0 && py >= c.top - 18.0 && py <= c.bottom + 18.0
        })
    }

    fn copy_active_selection(&mut self, now_ms: f64) -> Result<bool, SiteError> {
        let Some(r) = self.selection_range() else {
            return Ok(false);
        };
        let mut buf = OwnString::new_in(self.alloc);
        copy_text(&self.layout, r.from, r.to, &mut buf)?;
        self.pending_copy = buf;
        self.copied_range = Some(r);
        self.copied_at_ms = now_ms;
        Ok(true)
    }

    /// Hit-test active iOS selection handles / floating action pill on `touchstart`.
    /// Returns: `0` = none, `1` = start handle, `2` = end handle, `3` = Copy/Select All pill.
    pub fn on_touch_hit_selection(&mut self, sx: f32, sy: f32) -> u8 {
        if !self.touch_selection {
            return 0;
        }
        if let Some(menu) = self.selection_menu_geom() {
            let expanded = Rect::new(menu.bar.x - 6.0, menu.bar.y - 6.0, menu.bar.w + 12.0, menu.bar.h + 12.0);
            if point_in_rect(sx, sy, expanded) {
                return 3;
            }
        }
        let Some(h) = self.selection_handles() else {
            return 0;
        };
        let start_dist = dist_to_handle(sx, sy, h.start_x, h.start_knob_y, h.start_top, h.start_bottom);
        let end_dist = dist_to_handle(sx, sy, h.end_x, h.end_knob_y, h.end_top, h.end_bottom);
        let max_r = 32.0;
        if start_dist <= max_r && start_dist <= end_dist {
            self.touch_drag_mode = TouchDragMode::StartHandle;
            self.touch_drag_moved = false;
            self.touch_drag_word = None;
            return 1;
        }
        if end_dist <= max_r {
            self.touch_drag_mode = TouchDragMode::EndHandle;
            self.touch_drag_moved = false;
            self.touch_drag_word = None;
            return 2;
        }
        0
    }

    /// Long-press on touch (~380ms): selects the word under the finger and enters live drag-extend mode.
    pub fn on_touch_long_press(&mut self, sx: f32, sy: f32, now_ms: f64) -> Result<bool, SiteError> {
        self.now_ms = now_ms;
        self.pointer_sx = sx;
        self.pointer_sy = sy;
        self.stop_touch_momentum();
        self.ensure_layout()?;
        if self.layout.chars.is_empty() {
            return Ok(false);
        }
        let (px, py) = self.screen_to_page(sx, sy);
        if self.layout.button.map_or(false, |r| point_in_rect(px, py, r)) {
            return Ok(false);
        }
        if !self.point_near_text(px, py) {
            return Ok(false);
        }
        let Some(idx) = char_index_at_point(&self.layout, px, py) else {
            return Ok(false);
        };
        let mut word = word_range(&self.layout, idx);
        if word.from >= word.to {
            word = CharRange { from: idx, to: (idx + 1).min(self.layout.chars.len()) };
        }
        self.selection = Some(SelectionState { anchor: word.from, focus: word.to });
        self.touch_selection = true;
        self.touch_drag_mode = TouchDragMode::LongPressExtend;
        self.touch_drag_moved = true;
        self.touch_drag_word = Some(word);
        self.active_tip = None;
        self.focus_link = None;
        Ok(true)
    }

    /// Drag either iOS selection handle (`StartHandle`/`EndHandle`) or extend directly after
    /// long-press (`LongPressExtend`), with crossover and viewport edge auto-scroll.
    pub fn on_touch_drag_selection(&mut self, sx: f32, sy: f32, now_ms: f64) -> Result<bool, SiteError> {
        self.now_ms = now_ms;
        self.pointer_sx = sx;
        self.pointer_sy = sy;
        if !self.touch_selection || self.touch_drag_mode == TouchDragMode::None {
            return Ok(false);
        }
        self.ensure_layout()?;
        let len = self.layout.chars.len();
        if len == 0 {
            return Ok(false);
        }
        self.touch_drag_moved = true;

        // Gentle auto-scroll when dragging near top/bottom edges of the viewport
        let edge = 64.0f32.min(self.vp_h * 0.2);
        let z = self.zoom();
        if sy < edge {
            let t = ((edge - sy) / edge.max(1.0)).clamp(0.0, 1.0);
            self.scroll_y -= (4.0 + 14.0 * t) / z;
            self.clamp_camera();
        } else if sy > self.vp_h - edge {
            let t = ((sy - (self.vp_h - edge)) / edge.max(1.0)).clamp(0.0, 1.0);
            self.scroll_y += (4.0 + 14.0 * t) / z;
            self.clamp_camera();
        }

        let target_sy = match self.touch_drag_mode {
            TouchDragMode::StartHandle => sy + 8.0,
            TouchDragMode::EndHandle => sy - 8.0,
            TouchDragMode::LongPressExtend | TouchDragMode::None => sy,
        };
        let (px, py) = self.screen_to_page(sx, target_sy);
        let idx = char_at_point(&self.layout, px, py);

        match self.touch_drag_mode {
            TouchDragMode::StartHandle => {
                let hi = self.selection.map_or(len, |s| s.anchor.max(s.focus)).min(len);
                if idx > hi {
                    // Seamless handle crossover: start handle crosses past end handle
                    self.touch_drag_mode = TouchDragMode::EndHandle;
                    self.selection = Some(SelectionState { anchor: hi, focus: idx });
                } else {
                    let lo = idx.min(hi.saturating_sub(1));
                    self.selection = Some(SelectionState { anchor: hi, focus: lo });
                }
            }
            TouchDragMode::EndHandle => {
                let lo = self.selection.map_or(0, |s| s.anchor.min(s.focus)).min(len);
                if idx < lo {
                    // Seamless handle crossover: end handle crosses before start handle
                    self.touch_drag_mode = TouchDragMode::StartHandle;
                    self.selection = Some(SelectionState { anchor: lo, focus: idx });
                } else {
                    let hi = idx.max((lo + 1).min(len));
                    self.selection = Some(SelectionState { anchor: lo, focus: hi });
                }
            }
            TouchDragMode::LongPressExtend => {
                if let Some(w) = self.touch_drag_word {
                    if idx < w.from {
                        self.selection = Some(SelectionState { anchor: w.to, focus: idx });
                    } else if idx >= w.to {
                        let hi = (idx + 1).min(len);
                        self.selection = Some(SelectionState { anchor: w.from, focus: hi });
                    } else {
                        self.selection = Some(SelectionState { anchor: w.from, focus: w.to });
                    }
                }
            }
            TouchDragMode::None => {}
        }
        Ok(true)
    }

    /// Finish dragging an iOS selection handle or long-press drag, revealing the Copy / Select All pill.
    pub fn on_touch_end_selection(&mut self) {
        self.touch_drag_mode = TouchDragMode::None;
        self.touch_drag_moved = false;
        self.touch_drag_word = None;
    }

    /// Clean touch tap handler: handles floating Copy/Select All pill, double/triple-tap word/item
    /// selection, tap-outside dismissal, plus normal links, Copy button, footnotes, and HUD pills.
    pub fn on_touch_tap(&mut self, sx: f32, sy: f32, now_ms: f64) -> Result<u32, SiteError>
    using alloc: Alloc<'a> {
        self.now_ms = now_ms;
        self.pointer_sx = sx;
        self.pointer_sy = sy;
        self.stop_touch_momentum();
        self.ensure_layout()?;

        // 1. Floating Copy | Select All pill
        if let Some(menu) = self.selection_menu_geom() {
            let expanded = Rect::new(menu.bar.x - 6.0, menu.bar.y - 6.0, menu.bar.w + 12.0, menu.bar.h + 12.0);
            if point_in_rect(sx, sy, expanded) {
                let split_x = menu.copy_btn.x + menu.copy_btn.w;
                if sx <= split_x {
                    if self.copy_active_selection(now_ms)? {
                        self.sel_copied_until_ms = now_ms + 900.0;
                    }
                } else if !self.layout.chars.is_empty() {
                    self.selection = Some(SelectionState { anchor: 0, focus: self.layout.chars.len() });
                    self.touch_selection = true;
                    self.touch_drag_mode = TouchDragMode::None;
                    self.touch_drag_moved = false;
                }
                return Ok(1);
            }
        }

        // 2. Viewport-pinned HUD (Find bar / Zoom pill)
        if self.find_open() {
            let g = self.find_bar_geom();
            if point_in_rect(sx, sy, g.bar) {
                self.on_pointer_down(sx, sy, now_ms)?;
                self.on_pointer_up(sx, sy, now_ms)?;
                return Ok(2);
            }
        }
        if let Some(zr) = self.zoom_pill_rect() {
            if point_in_rect(sx, sy, zr) {
                let _ = self.reset_zoom()?;
                return Ok(2);
            }
        }

        let (px, py) = self.screen_to_page(sx, sy);

        // 3. Double/triple tap detection (wider 24px thumb tolerance than desktop)
        let dt = now_ms - self.last_click_ms;
        let dist = (sx - self.last_click_x).abs() + (sy - self.last_click_y).abs();
        let is_multi = dt < 420.0 && dist < 24.0;

        // If an active touch selection exists and this is NOT a triple-tap upgrade, dismiss it cleanly
        if self.touch_selection && self.has_selection() {
            if is_multi && self.click_count == 2 && self.point_near_text(px, py) {
                self.click_count = 3;
                self.last_click_ms = now_ms;
                self.last_click_x = sx;
                self.last_click_y = sy;
                if let Some(idx) = char_index_at_point(&self.layout, px, py) {
                    let r = block_item_range(&self.layout, idx);
                    if r.from < r.to {
                        self.selection = Some(SelectionState { anchor: r.from, focus: r.to });
                        self.touch_selection = true;
                        self.touch_drag_mode = TouchDragMode::None;
                        self.touch_drag_moved = false;
                        return Ok(1);
                    }
                }
            }
            self.selection = None;
            self.touch_selection = false;
            self.touch_drag_mode = TouchDragMode::None;
            self.touch_drag_moved = false;
            self.touch_drag_word = None;
            self.click_count = 0;
            return Ok(1);
        }

        // 4. Copy command button / Links take priority on single tap
        if self.layout.button.map_or(false, |r| point_in_rect(px, py, r)) || self.hit_link(px, py).is_some() {
            self.click_count = 0;
            self.on_pointer_move(sx, sy, now_ms)?;
            self.on_pointer_down(sx, sy, now_ms)?;
            self.on_pointer_up(sx, sy, now_ms)?;
            return Ok(2);
        }

        // 5. Double-tap on text selects word with iOS handles + Copy pill
        if is_multi && self.point_near_text(px, py) {
            self.click_count = self.click_count.saturating_add(1).min(3);
            self.last_click_ms = now_ms;
            self.last_click_x = sx;
            self.last_click_y = sy;
            if let Some(idx) = char_index_at_point(&self.layout, px, py) {
                let r = if self.click_count >= 3 {
                    block_item_range(&self.layout, idx)
                } else {
                    word_range(&self.layout, idx)
                };
                if r.from < r.to {
                    self.selection = Some(SelectionState { anchor: r.from, focus: r.to });
                    self.touch_selection = true;
                    self.touch_drag_mode = TouchDragMode::None;
                    self.touch_drag_moved = false;
                    self.active_tip = None;
                    self.focus_link = None;
                    return Ok(1);
                }
            }
        }

        // 6. Plain single tap: update hover/part tooltips and record tap timing for double-tap
        self.click_count = 1;
        self.last_click_ms = now_ms;
        self.last_click_x = sx;
        self.last_click_y = sy;
        self.focus_link = None;
        self.on_pointer_move(sx, sy, now_ms)?;
        Ok(2)
    }

    fn trigger_copy_command(&mut self, now_ms: f64) -> Result<(), SiteError> {
        self.pending_copy.clear();
        for blk in self.model.blocks.as_slice() {
            if let Block::Command { copy, .. } = blk {
                self.pending_copy.try_push_str(copy.as_str())?;
                break;
            }
        }
        self.copied_label_until_ms = now_ms + COPIED_LABEL_MS;
        // Also select & pulse the command characters cleanly
        if let Some(cmd_r) = self.layout.command {
            let mut from = usize::MAX;
            let mut to = 0usize;
            for (i, c) in self.layout.chars.as_slice().iter().enumerate() {
                if c.top >= cmd_r.y && c.bottom <= cmd_r.y + cmd_r.h {
                    from = from.min(i);
                    to = to.max(i + 1);
                }
            }
            if from < to {
                self.selection = Some(SelectionState { anchor: from, focus: to });
                self.copied_range = Some(CharRange { from, to });
                self.copied_at_ms = now_ms;
            }
        }
        Ok(())
    }

    /// Handle keyboard shortcuts and Find Bar navigation. Returns `true` if event was handled.
    pub fn on_key_down(&mut self, code: u32, shift: bool, mod_key: bool, now_ms: f64) -> Result<bool, SiteError>
    using alloc: Alloc<'a> {
        self.now_ms = now_ms;
        self.ensure_layout()?;

        if mod_key && code == key::FIND_F {
            let _ = self.set_find_open(true)?;
            self.recompute_find(true)?;
            return Ok(true);
        }
        if mod_key && code == key::ZOOM_IN {
            let _ = self.zoom_center(1.25)?;
            return Ok(true);
        }
        if mod_key && code == key::ZOOM_OUT {
            let _ = self.zoom_center(0.8)?;
            return Ok(true);
        }
        if mod_key && code == key::ZOOM_RESET {
            let _ = self.reset_zoom()?;
            return Ok(true);
        }
        if mod_key && shift && code == key::THEME_L {
            let dark = !self.is_dark();
            let _ = self.set_dark(dark)?;
            return Ok(true);
        }
        if mod_key && code == key::ALL_A && !self.find_open() {
            if !self.layout.chars.is_empty() {
                self.selection = Some(SelectionState { anchor: 0, focus: self.layout.chars.len() });
            }
            return Ok(true);
        }
        if mod_key && code == key::COPY_C {
            if let Some(sel) = self.selection {
                let lo = sel.anchor.min(sel.focus);
                let hi = sel.anchor.max(sel.focus);
                if lo < hi {
                    let mut buf = OwnString::new_in(self.alloc);
                    copy_text(&self.layout, lo, hi, &mut buf)?;
                    self.pending_copy = buf;
                    self.copied_range = Some(CharRange { from: lo, to: hi });
                    self.copied_at_ms = now_ms;
                    return Ok(true);
                }
            }
        }

        if self.find_open() {
            match code {
                key::ESCAPE => {
                    let _ = self.set_find_open(false)?;
                    return Ok(true);
                }
                key::ENTER => {
                    self.step_find(if shift { -1 } else { 1 });
                    return Ok(true);
                }
                key::BACKSPACE => {
                    let removed = self.find_query.pop();
                    if let Err(error) = self.recompute_find(true) {
                        // pop retains capacity for the same UTF-8 bytes.
                        if let Some(ch) = removed {
                            self.find_query.try_push(ch)?;
                        }
                        return Err(error);
                    }
                    return Ok(true);
                }
                _ => {}
            }
        } else if code == key::ESCAPE {
            self.selection = None;
            self.touch_selection = false;
            self.touch_drag_mode = TouchDragMode::None;
            self.touch_drag_moved = false;
            self.touch_drag_word = None;
            self.active_tip = None;
            return Ok(true);
        }

        Ok(false)
    }

    /// Feed a printable character into the active native WebGPU Cmd+F Find Bar.
    pub fn on_text_char(&mut self, ch: char, now_ms: f64) -> Result<bool, SiteError> {
        self.now_ms = now_ms;
        if !self.find_open() || ch.is_control() {
            return Ok(false);
        }
        if self.find_query.len() < 64 {
            self.find_query.try_push(ch)?;
            if let Err(error) = self.recompute_find(true) {
                let _ = self.find_query.pop();
                return Err(error);
            }
        }
        Ok(true)
    }

    fn refresh_matches(&mut self) -> Result<(), SiteError> {
        let storage = Erased::new(self.alloc);
        let scratch = storage.handle();
        let mut matches = guard_in(Vec::new(), scratch);
        visit_matches(&self.layout, self.find_query.as_str(), self.alloc, |range| {
            with alloc = scratch { matches.0.try_push(range) }.map_err(|r| SiteError::Alloc(r.why))
        })?;
        // Keep the old matches intact on failure.
        replace_linear(&mut self.find_matches, dismiss_in(matches)).drop_with(scratch);
        Ok(())
    }

    fn recompute_find(&mut self, reveal: bool) -> Result<(), SiteError> {
        self.refresh_matches()?;
        self.find_current = 0;
        if reveal && !self.find_matches.is_empty() {
            self.reveal_current_match();
        }
        Ok(())
    }

    fn step_find(&mut self, delta: i32) {
        let n = self.find_matches.len();
        if n == 0 {
            return;
        }
        if delta >= 0 {
            self.find_current = (self.find_current + 1) % n;
        } else if self.find_current == 0 {
            self.find_current = n - 1;
        } else {
            self.find_current -= 1;
        }
        self.reveal_current_match();
    }

    fn reveal_current_match(&mut self) {
        let Some(m) = self.find_matches.get(self.find_current) else { return };
        let Some(c) = self.layout.chars.get(m.from) else { return };
        let z = self.zoom();
        let vis_top = self.scroll_y;
        let vis_h = self.vp_h / z;
        if c.top < vis_top + 60.0 || c.bottom > vis_top + vis_h - 60.0 {
            self.scroll_y = (c.top + c.bottom) * 0.5 - vis_h * 0.4;
            self.clamp_camera();
        }
    }

    fn command_part_tip_key(&self, pid: u32) -> Option<&str> {
        let idx = blaze_int::idx(pid);
        for blk in self.model.blocks.as_slice() {
            if let Block::Command { parts, .. } = blk {
                return parts.get(idx).map(|s| s.as_str());
            }
        }
        None
    }

    // -------------------------------------------------------------------------
    // Layout & Single-Pass `den` Slug + SDF Instance Emitter
    // -------------------------------------------------------------------------

    fn ensure_layout(&mut self) -> Result<(), SiteError> {
        if !self.layout_dirty || !self.model_loaded {
            return Ok(());
        }
        self.col_w = self.vp_w.min(MAX_COL_WIDTH).max(200.0);
        self.col_x0 = (self.vp_w - self.col_w) * 0.5;
        let win = Viewport { width: self.vp_w, height: self.vp_h };
        self.layout = layout_page(&self.model, self.col_w, &self.table, win, self.alloc)?;
        self.clamp_camera();
        if self.find_open() && !self.find_query.is_empty() {
            self.refresh_matches()?;
            if self.find_current >= self.find_matches.len() {
                self.find_current = 0;
            }
        }
        self.layout_dirty = false;
        Ok(())
    }

    /// Pack the entire frame (page + `den` Slug vector glyphs + hover card + native WebGPU Find Bar
    /// + Zoom HUD pill) into `self.insts` and `self.uniform`.
    ///
    /// Returns `Ok(true)` if an animation needs another frame (copy pulse, footnote flash, hover
    /// card fade, scrambled `ucki` glyphs, or blinking find-bar caret), `Ok(false)` when idle.
    pub fn render_frame(
        &mut self,
        vp_w: f32,
        vp_h: f32,
        dpr: f32,
        now_ms: f64,
    ) -> Result<bool, SiteError> {
        self.now_ms = now_ms;
        let safe_w = vp_w.max(64.0);
        let safe_h = vp_h.max(64.0);
        let safe_dpr = dpr.clamp(0.5, 4.0);
        if (safe_w - self.vp_w).abs() > 0.5 || (safe_h - self.vp_h).abs() > 0.5 {
            self.vp_w = safe_w;
            self.vp_h = safe_h;
            self.layout_dirty = true;
        }
        self.dpr = safe_dpr;
        self.ensure_layout()?;

        let mut wants_frame = self.step_touch_momentum(now_ms);

        self.insts.clear();
        self.last_glyph_count = 0;
        self.frame_count = self.frame_count.saturating_add(1);

        let theme = self.theme();
        let zoom = self.zoom();
        let page_scale = zoom * safe_dpr;
        let vp_w_dev = safe_w * safe_dpr;
        let vp_h_dev = safe_h * safe_dpr;

        let hover_link = self.reactive.get(self.sig_hover_link).copied().unwrap_or(None);
        let hover_part = self.reactive.get(self.sig_hover_part).copied().unwrap_or(None);
        let hover_button = self.reactive.get(self.sig_hover_button).copied().unwrap_or(false);

        // Compute page-to-device helper coordinates
        let col_x0 = self.col_x0;
        let pan_x = self.pan_x;
        let scroll_y = self.scroll_y;
        let p2d_x = |px: f32| -> f32 {
            ((px + col_x0 - pan_x - safe_w * 0.5) * zoom + safe_w * 0.5) * safe_dpr
        };
        let p2d_y = |py: f32| -> f32 { (py - scroll_y) * page_scale };

        // 1. Page shapes (base shapes -> hovered part plate -> hovered link plate)
        for pass in 0u8..3u8 {
            for idx in 0..self.layout.shapes.len() {
                let Some(&s) = self.layout.shapes.get(idx) else { continue };
                let emit = match pass {
                    0 => s.kind != ShapeKind::PartPlate && s.kind != ShapeKind::LinkPlate,
                    1 => s.kind == ShapeKind::PartPlate && s.part == hover_part && hover_part.is_some(),
                    _ => s.kind == ShapeKind::LinkPlate && s.link == hover_link && hover_link.is_some(),
                };
                if !emit {
                    continue;
                }
                let dy = p2d_y(s.rect.y);
                let dh = s.rect.h * page_scale;
                if dy + dh < -32.0 || dy > vp_h_dev + 32.0 {
                    continue;
                }
                self.emit_shape(s, 0.0, 0.0, 1.0, page_scale, theme, hover_link, hover_button, &p2d_x, &p2d_y)?;
            }
        }

        // 2a. Find matches highlights (warm orange `--fire`, 0.55 current / 0.22 other)
        let storage = Erased::new(self.alloc);
        let scratch = storage.handle();
        let mut rows = guard_in(Vec::<Row>::new(), scratch);
        if self.find_open() && !self.find_matches.is_empty() {
            for mi in 0..self.find_matches.len() {
                let Some(&m) = self.find_matches.get(mi) else { continue };
                rows.0.clear();
                let hi = m.to.min(self.layout.chars.len());
                for ci in m.from..hi {
                    let Some(c) = self.layout.chars.get(ci) else { continue };
                    let lx = p2d_x(c.x0);
                    let rx = p2d_x(c.x1);
                    let ty = gpu::math::round(p2d_y(c.top));
                    let by = gpu::math::round(p2d_y(c.bottom));
                    let mut merged = false;
                    for r in rows.0.as_mut_slice() {
                        if (r.top - ty).abs() < 2.0 {
                            r.left = r.left.min(lx);
                            r.right = r.right.max(rx);
                            merged = true;
                            break;
                        }
                    }
                    if !merged {
                        with alloc = scratch {
                            rows.0.try_push(Row { left: lx, top: ty, right: rx, bottom: by })
                        }
                        .map_err(|e| SiteError::Alloc(e.why))?;
                    }
                }
                let alpha = if mi == self.find_current { 0.55 } else { 0.22 };
                let fill = color_vec(theme.fire, alpha);
                let rad = 3.0 * page_scale;
                for &r in rows.0.as_slice() {
                    self.push_inst(SiteInst {
                        rect: vec4(r.left - page_scale, r.top, r.right - r.left + 2.0 * page_scale, r.bottom - r.top),
                        a: vec4(rad, rad, rad, rad),
                        color: fill,
                        fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
                        band_tf: ZERO_V4,
                        gdata: ZERO_U4,
                    })?;
                }
            }
        }

        // 2b. Liquid selection rows + copy-pulse light sweep + concave fillets
        rows.0.clear();
        if let Some(sel) = self.selection {
            let lo = sel.anchor.min(sel.focus);
            let hi = sel.anchor.max(sel.focus).min(self.layout.chars.len());
            for ci in lo..hi {
                let Some(c) = self.layout.chars.get(ci) else { continue };
                with alloc = scratch {
                    rows.0.try_push(Row {
                        left: p2d_x(c.x0),
                        top: gpu::math::round(p2d_y(c.top)),
                        right: p2d_x(c.x1),
                        bottom: gpu::math::round(p2d_y(c.bottom)),
                    })
                }
                .map_err(|e| SiteError::Alloc(e.why))?;
            }
        }
        let joined = with alloc = scratch { join_rows(rows.0.as_slice(), 10.0 * page_scale, 1.0) }?;
        let mut sel_rows = guard_in(joined, scratch);
        let room = gpu::math::round(2.0 * page_scale);
        for r in sel_rows.0.as_mut_slice() {
            r.left -= room;
            r.right += room;
        }
        let ms_since_copy = f64_to_f32(now_ms - self.copied_at_ms);
        let pulse = shape_of(sel_rows.0.as_slice(), ms_since_copy, false);
        if pulse.live || (ms_since_copy >= 0.0 && ms_since_copy < PULSE_MS + 34.0) {
            wants_frame = true;
        }
        let sel_fill = color_vec(theme.selection, 1.0);
        let (radii, fillets) = with alloc = scratch { outline_rows(sel_rows.0.as_slice(), 4.0 * page_scale) }?;
        let radii = guard_in(radii, scratch);
        let fillets = guard_in(fillets, scratch);
        for (ri, &row) in sel_rows.0.as_slice().iter().enumerate() {
            let [tl, tr, br, bl] = radii.0.get(ri).copied().unwrap_or([0.0; 4]);
            let corners = vec4(tl, tr, br, bl);
            let w = row.right - row.left;
            let h = row.bottom - row.top;
            self.push_inst(SiteInst {
                rect: vec4(row.left, row.top, w, h),
                a: corners,
                color: sel_fill,
                fx: vec4(site_kind::PLATE, 1.0, 0.0, 0.0),
                band_tf: ZERO_V4,
                gdata: ZERO_U4,
            })?;
            if pulse.live {
                let enter = ((ms_since_copy - usize_to_f32(ri) * STAGGER_MS) / ROW_IN_MS).clamp(0.0, 1.0);
                let lit = gpu::math::sin(PI * pulse.phase).max(0.0) * SWEEP_ALPHA * enter;
                self.push_inst(SiteInst {
                    rect: vec4(row.left, row.top, w, h),
                    a: corners,
                    color: vec4(1.0, 1.0, 1.0, lit),
                    fx: vec4(site_kind::LIGHT, 1.0, pulse.phase, 0.0),
                    band_tf: ZERO_V4,
                    gdata: ZERO_U4,
                })?;
            }
        }
        for &f in fillets.0.as_slice() {
            let [tx, ty] = f.towards;
            self.push_inst(SiteInst {
                rect: vec4(f.x, f.y, f.r, f.r),
                a: vec4(tx, ty, 0.0, 0.0),
                color: sel_fill,
                fx: vec4(site_kind::FILLET, 1.0, 0.0, 0.0),
                band_tf: ZERO_V4,
                gdata: ZERO_U4,
            })?;
        }

        // 3. Footnote jump flash plate
        if let Some(fl) = self.flash {
            let t = f64_to_f32((now_ms - fl.at_ms) / FLASH_MS);
            if t >= 0.0 && t < 1.0 {
                wants_frame = true;
                let a = 0.16 * if t <= 0.18 { 1.0 } else { 1.0 - ease_out((t - 0.18) / 0.82) };
                let r = 12.0 * page_scale;
                self.push_inst(SiteInst {
                    rect: vec4(
                        p2d_x(fl.rect.x - 6.0),
                        p2d_y(fl.rect.y - 6.0),
                        (fl.rect.w + 12.0) * page_scale,
                        (fl.rect.h + 12.0) * page_scale,
                    ),
                    a: vec4(r, r, r, r),
                    color: color_vec(theme.ink_1, a),
                    fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
                    band_tf: ZERO_V4,
                    gdata: ZERO_U4,
                })?;
            }
        }

        // 4. Inline & signature SVG pictures
        for idx in 0..self.layout.pics.len() {
            let Some(&p) = self.layout.pics.get(idx) else { continue };
            let dy = p2d_y(p.rect.y);
            let dh = p.rect.h * page_scale;
            if dy + dh < -32.0 || dy > vp_h_dev + 32.0 {
                continue;
            }
            self.emit_pic(p, 0.0, 0.0, 1.0, page_scale, theme, &p2d_x, &p2d_y)?;
        }

        // 5. `den` Slug GPU Quadratic Bézier Outlines (razor-sharp at ANY trackpad zoom!)
        let btn_label: u8 = if now_ms < self.copied_label_until_ms {
            wants_frame = true;
            1
        } else {
            0
        };
        let active_copied = if pulse.live { self.copied_range } else { None };
        for idx in 0..self.layout.glyphs.len() {
            let Some(&g) = self.layout.glyphs.get(idx) else { continue };
            if g.button.map_or(false, |b| b != btn_label) {
                continue;
            }
            let dy = p2d_y(g.y);
            let sz_dev = g.size * page_scale;
            if dy + sz_dev * 1.5 < -48.0 || dy - sz_dev * 1.5 > vp_h_dev + 48.0 {
                continue;
            }
            let is_copied = match (active_copied, g.char_idx) {
                (Some(cr), Some(ci)) => {
                    let cu = usize::try_from(ci).unwrap_or(usize::MAX);
                    cu >= cr.from && cu < cr.to
                }
                (None, None) | (None, Some(_)) | (Some(_), None) => false,
            };
            let scrambled_on_screen = self.emit_slug_glyph(
                g, 0.0, 0.0, 1.0, page_scale, theme, hover_link, hover_button, is_copied, now_ms, &p2d_x, &p2d_y,
            )?;
            if scrambled_on_screen {
                wants_frame = true;
            }
        }

        // 6. Keyboard focus ring around focused link
        if let Some(fl) = self.focus_link {
            let link_idx = usize::try_from(fl).unwrap_or(usize::MAX);
            let n_rects = self.layout.links.get(link_idx).map_or(0, |r| r.len());
            let r = 4.0 * page_scale;
            for ri in 0..n_rects {
                let Some(b) = self.layout.links.get(link_idx).and_then(|v| v.get(ri)).copied() else {
                    continue;
                };
                self.push_inst(SiteInst {
                    rect: vec4(
                        p2d_x(b.x - 5.0),
                        p2d_y(b.y - 5.0),
                        (b.w + 10.0) * page_scale,
                        (b.h + 10.0) * page_scale,
                    ),
                    a: vec4(r, r, r, r),
                    color: color_vec(theme.ink_1, 1.0),
                    fx: vec4(site_kind::RING, 0.0, 2.0 * page_scale, 0.0),
                    band_tf: ZERO_V4,
                    gdata: ZERO_U4,
                })?;
            }
        }

        // 7. Floating hover card (`TipLayout`) with soft SDF drop shadow + Slug glyphs
        if self.active_tip.is_some() {
            let (tx, ty, above, shown_at, n_shapes, n_pics, n_glyphs, card_rect_opt) = match &self.active_tip {
                Some(t) => (
                    t.x,
                    t.y,
                    t.above,
                    t.shown_at_ms,
                    t.layout.shapes.len(),
                    t.layout.pics.len(),
                    t.layout.glyphs.len(),
                    t.layout.shapes.first().copied(),
                ),
                None => (0.0, 0.0, false, 0.0, 0, 0, 0, None),
            };
            let prog = f64_to_f32((now_ms - shown_at) / TIP_FADE_MS).clamp(0.0, 1.0);
            if prog < 1.0 {
                wants_frame = true;
            }
            let alpha = ease_out(prog);
            let slide = (1.0 - alpha) * if above { 4.0 } else { -4.0 };
            let dy_off = ty + slide;

            if let Some(card) = card_rect_opt {
                let r = (card.r + 12.0) * page_scale;
                self.push_inst(SiteInst {
                    rect: vec4(
                        p2d_x(tx + card.rect.x - 12.0),
                        p2d_y(dy_off + card.rect.y + 8.0 - 12.0),
                        (card.rect.w + 24.0) * page_scale,
                        (card.rect.h + 24.0) * page_scale,
                    ),
                    a: vec4(r, r, r, r),
                    color: vec4(0.0, 0.0, 0.0, 0.22 * alpha),
                    fx: vec4(site_kind::SHADOW, 0.0, 12.0 * page_scale, 0.0),
                    band_tf: ZERO_V4,
                    gdata: ZERO_U4,
                })?;
            }
            for i in 0..n_shapes {
                let s_opt = self.active_tip.as_ref().and_then(|t| t.layout.shapes.get(i).copied());
                if let Some(s) = s_opt {
                    self.emit_shape(s, tx, dy_off, alpha, page_scale, theme, hover_link, false, &p2d_x, &p2d_y)?;
                }
            }
            for i in 0..n_pics {
                let p_opt = self.active_tip.as_ref().and_then(|t| t.layout.pics.get(i).copied());
                if let Some(p) = p_opt {
                    self.emit_pic(p, tx, dy_off, alpha, page_scale, theme, &p2d_x, &p2d_y)?;
                }
            }
            for i in 0..n_glyphs {
                let g_opt = self.active_tip.as_ref().and_then(|t| t.layout.glyphs.get(i).copied());
                if let Some(g) = g_opt {
                    let _ = self.emit_slug_glyph(
                        g, tx, dy_off, alpha, page_scale, theme, hover_link, false, false, now_ms, &p2d_x, &p2d_y,
                    )?;
                }
            }
        }

        // 7b. iOS / Touch Selection Handles & Floating Copy / Select All Pill
        if let Some(handles) = self.selection_handles() {
            self.emit_selection_handles(handles, safe_dpr, theme)?;
        }
        if let Some(menu) = self.selection_menu_geom() {
            if now_ms < self.sel_copied_until_ms {
                wants_frame = true;
            }
            self.emit_selection_menu(menu, safe_dpr, theme, now_ms)?;
        }

        // 8. Native WebGPU `Cmd+F` Find Bar (viewport-pinned at 1.0 * dpr, Slug vector text!)
        if self.find_open() {
            wants_frame = true; // blinking caret
            self.emit_find_bar(safe_dpr, theme, now_ms)?;
        }

        // 9. Zoom HUD Pill (bottom-right when zoom != 100%, viewport-pinned, click to reset!)
        if let Some(zr) = self.zoom_pill_rect() {
            self.emit_zoom_pill(zr, safe_dpr, theme)?;
        }

        // Pack `SiteUniform` (64 bytes, matches `gpu::slug::SiteUniform` exactly)
        let glow = if pulse.live {
            gpu::math::pow(gpu::math::sin(PI * (pulse.phase * 1.15).min(1.0)).max(0.0), 0.7)
        } else {
            0.0
        };
        let [red, green, blue, _] = theme.ink_1.0;
        let dark_flag = if theme.dark { 1.0 } else { 0.0 };
        self.uniform = SiteUniform {
            view_origin: vec4(vp_w_dev, vp_h_dev, 0.0, 0.0),
            pulse: vec4(pulse.cx, pulse.cy, pulse.scale, glow),
            pulse_ink: vec4(red, green, blue, dark_flag),
            // `den` Slug tuning: [embolden_em, gamma_dark, gamma_light, embolden_max_px]
            slug: vec4(0.008, 0.88, 1.12, 0.22),
        };

        Ok(wants_frame)
    }

    #[inline]
    fn push_inst(&mut self, inst: SiteInst) -> Result<(), SiteError> {
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() { self.insts.try_push(inst) }.map_err(|r| SiteError::Alloc(r.why))
    }

    fn emit_shape(
        &mut self,
        s: Shape,
        dx: f32,
        dy: f32,
        alpha: f32,
        scale: f32,
        theme: SiteTheme,
        hover_link: Option<u32>,
        hover_button: bool,
        p2d_x: &impl Fn(f32) -> f32,
        p2d_y: &impl Fn(f32) -> f32,
    ) -> Result<(), SiteError> {
        let mut fill_t = s.fill;
        if s.kind == ShapeKind::Underline && s.link.is_some() && s.link == hover_link {
            fill_t = Token::Ink1;
        }
        if s.kind == ShapeKind::Button && hover_button {
            fill_t = Token::Ink1;
        }
        let press_mul = if s.kind == ShapeKind::Button && self.press_button { 0.88 } else { 1.0 };
        let a = s.alpha * alpha * press_mul;
        let mut x = p2d_x(s.rect.x + dx);
        let mut y = p2d_y(s.rect.y + dy);
        let mut w = s.rect.w * scale;
        let mut h = s.rect.h * scale;
        if matches!(s.kind, ShapeKind::Rule | ShapeKind::Underline | ShapeKind::Divider) {
            x = gpu::math::round(x);
            y = gpu::math::round(y);
            if s.kind == ShapeKind::Divider {
                w = gpu::math::round(w).max(1.0);
                h = gpu::math::round(h);
            } else {
                w = gpu::math::round(w);
                h = gpu::math::round(h).max(1.0);
            }
        }
        let r = s.r * scale;
        if s.hollow {
            self.push_inst(SiteInst {
                rect: vec4(x, y, w, h),
                a: vec4(r, r, r, r),
                color: color_vec(theme.color(fill_t), a),
                fx: vec4(site_kind::RING, 0.0, scale, 0.0),
                band_tf: ZERO_V4,
                gdata: ZERO_U4,
            })?;
        } else {
            self.push_inst(SiteInst {
                rect: vec4(x, y, w, h),
                a: vec4(r, r, r, r),
                color: color_vec(theme.color(fill_t), a),
                fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
                band_tf: ZERO_V4,
                gdata: ZERO_U4,
            })?;
        }
        if let Some(ring_t) = s.ring {
            self.push_inst(SiteInst {
                rect: vec4(x, y, w, h),
                a: vec4(r, r, r, r),
                color: color_vec(theme.color(ring_t), alpha),
                fx: vec4(site_kind::RING, 0.0, scale, 0.0),
                band_tf: ZERO_V4,
                gdata: ZERO_U4,
            })?;
        }
        Ok(())
    }

    fn emit_pic(
        &mut self,
        p: Pic,
        dx: f32,
        dy: f32,
        alpha: f32,
        scale: f32,
        theme: SiteTheme,
        p2d_x: &impl Fn(f32) -> f32,
        p2d_y: &impl Fn(f32) -> f32,
    ) -> Result<(), SiteError> {
        let Some(&[u, v, width, height]) = self.svg_uvs.get(p.image.index()) else {
            return Ok(());
        };
        if width <= 0.0 || height <= 0.0 {
            return Ok(());
        }
        let is_mask = p.image.is_mask();
        let col = if is_mask {
            color_vec(theme.color(p.ink.unwrap_or(Token::Ink1)), alpha)
        } else {
            vec4(1.0, 1.0, 1.0, alpha)
        };
        self.push_inst(SiteInst {
            rect: vec4(
                gpu::math::round(p2d_x(p.rect.x + dx)),
                gpu::math::round(p2d_y(p.rect.y + dy)),
                gpu::math::round(p.rect.w * scale).max(1.0),
                gpu::math::round(p.rect.h * scale).max(1.0),
            ),
            a: vec4(u, v, width, height),
            color: col,
            fx: vec4(site_kind::IMAGE, 0.0, if is_mask { 1.0 } else { 0.0 }, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })
    }

    fn emit_slug_glyph(
        &mut self,
        g: PlacedGlyph,
        dx: f32,
        dy: f32,
        alpha: f32,
        scale: f32,
        theme: SiteTheme,
        hover_link: Option<u32>,
        hover_button: bool,
        is_copied: bool,
        now_ms: f64,
        p2d_x: &impl Fn(f32) -> f32,
        p2d_y: &impl Fn(f32) -> f32,
    ) -> Result<bool, SiteError> {
        let mut drawn = g.glyph;
        let mut shift = 0.0f32;
        let mut is_scrambled = false;

        if g.scramble {
            let pool = self.model.scramble_pool(g.role);
            if !pool.is_empty() {
                is_scrambled = true;
                let tick = f64_to_u32_wrap(now_ms / SCRAMBLE_TICK_MS);
                let gx8 = f32_to_u32_wrap(gpu::math::round(g.x * 8.0));
                let gy8 = f32_to_u32_wrap(gpu::math::round(g.y * 8.0));
                let mut h = gx8.wrapping_mul(73_856_093)
                    ^ gy8.wrapping_mul(19_349_663)
                    ^ tick.wrapping_mul(83_492_791);
                h = (h ^ (h >> 15)).wrapping_mul(2_246_822_519);

                let own_meta = self.table.glyphs().get(usize::try_from(g.glyph).unwrap_or(usize::MAX));
                let [left, _, right, _] = own_meta.map_or([0.0, 0.0, 0.5, 0.0], |m| m.bbox);
                let own_w = right - left;
                let own_mid = (left + right) * 0.5;
                let tol = (0.12 * own_w).max(0.05);

                // Count similar-width glyphs in pool without allocating
                let mut like_count = 0usize;
                for &cand in pool {
                    if let Some(cm) = self.table.glyphs().get(usize::try_from(cand).unwrap_or(usize::MAX)) {
                        let [left, _, right, _] = cm.bbox;
                        if ((right - left) - own_w).abs() <= tol {
                            like_count += 1;
                        }
                    }
                }
                if like_count >= 2 {
                    let target = usize::try_from(h).unwrap_or(0) % like_count;
                    let mut seen = 0usize;
                    for &cand in pool {
                        if let Some(cm) = self.table.glyphs().get(usize::try_from(cand).unwrap_or(usize::MAX)) {
                            let [left, _, right, _] = cm.bbox;
                            if ((right - left) - own_w).abs() <= tol {
                                if seen == target {
                                    drawn = cand;
                                    break;
                                }
                                seen += 1;
                            }
                        }
                    }
                } else {
                    let idx = usize::try_from(h).unwrap_or(0) % pool.len();
                    if let Some(&cand) = pool.get(idx) {
                        drawn = cand;
                    }
                }
                if let Some(dm) = self.table.glyphs().get(usize::try_from(drawn).unwrap_or(usize::MAX)) {
                    let [left, _, right, _] = dm.bbox;
                    let d_mid = (left + right) * 0.5;
                    shift = (own_mid - d_mid) * g.size;
                }
            }
        }

        let Some(meta) = self.table.glyphs().get(usize::try_from(drawn).unwrap_or(usize::MAX)).copied() else {
            return Ok(is_scrambled);
        };
        if !meta.drawable {
            return Ok(is_scrambled);
        }

        let ppe = (g.size * scale).max(1.0);
        let pad_em = 1.0 / ppe;
        let [left, bottom, right, top] = meta.bbox;
        let x0 = left - pad_em;
        let y0 = bottom - pad_em;
        let x1 = right + pad_em;
        let y1 = top + pad_em;
        let ox = p2d_x(g.x + shift + dx);
        let oy = gpu::math::round(p2d_y(g.y + dy));

        let spec = g.role.spec();
        let ink_tok = if g.button.is_some() {
            if hover_button { Token::Bg } else { spec.ink }
        } else if let (Some(lid), Some(ls)) = (g.link, spec.link) {
            if hover_link == Some(lid) { ls.hover } else { ls.ink }
        } else {
            spec.ink
        };
        let eff_alpha = if is_scrambled { alpha * SCRAMBLE_ALPHA } else { alpha };
        let mine = if is_copied { 1.0 } else { 0.0 };

        let [scale_x, scale_y, offset_x, offset_y] = meta.band_tf;
        let [header, vertical, horizontal, reserved] = meta.gdata;
        self.last_glyph_count = self.last_glyph_count.saturating_add(1);
        self.push_inst(SiteInst {
            rect: vec4(ox + x0 * ppe, oy - y1 * ppe, (x1 - x0) * ppe, (y1 - y0) * ppe),
            a: vec4(x0, y1, x1 - x0, y0 - y1),
            color: color_vec(theme.color(ink_tok), eff_alpha),
            fx: vec4(site_kind::SLUG_GLYPH, mine, 0.0, mine),
            band_tf: vec4(scale_x, scale_y, offset_x, offset_y),
            gdata: uvec4(header, vertical, horizontal, reserved),
        })?;
        Ok(is_scrambled)
    }

    // -------------------------------------------------------------------------
    // Native WebGPU Cmd+F Find Bar & Zoom HUD Pill (Viewport-Pinned)
    // -------------------------------------------------------------------------

    fn emit_ui_slug_text(
        &mut self,
        text: &str,
        start_x_css: f32,
        baseline_y_css: f32,
        size_css: f32,
        family: u32,
        wght: u32,
        opsz: f32,
        color: Vec4,
        dpr: f32,
    ) -> Result<f32, SiteError> {
        let Some(inst) = self.table.find_instance(family, wght, opsz).copied() else {
            return Ok(start_x_css);
        };
        let fallback_inst = if wght != 400 {
            self.table.find_instance(family, 400, opsz).copied()
        } else {
            None
        };
        let ppe = (size_css * dpr).max(1.0);
        let pad_em = 1.0 / ppe;
        let mut cx = start_x_css;
        let oy = gpu::math::round(baseline_y_css * dpr);

        for ch in text.chars() {
            if ch == ' ' {
                cx += if family == 1 { 0.60 * size_css } else { 0.28 * size_css };
                continue;
            }
            let gid_opt = self
                .table
                .lookup_glyph(&inst, ch)
                .or_else(|| fallback_inst.as_ref().and_then(|fi| self.table.lookup_glyph(fi, ch)));
            if let Some(gid) = gid_opt {
                if let Some(meta) = self.table.glyphs().get(usize::try_from(gid).unwrap_or(usize::MAX)).copied() {
                    let [left, bottom, right, top] = meta.bbox;
                    if meta.drawable {
                        let x0 = left - pad_em;
                        let y0 = bottom - pad_em;
                        let x1 = right + pad_em;
                        let y1 = top + pad_em;
                        let ox = cx * dpr;
                        let [scale_x, scale_y, offset_x, offset_y] = meta.band_tf;
                        let [header, vertical, horizontal, reserved] = meta.gdata;
                        self.last_glyph_count = self.last_glyph_count.saturating_add(1);
                        self.push_inst(SiteInst {
                            rect: vec4(ox + x0 * ppe, oy - y1 * ppe, (x1 - x0) * ppe, (y1 - y0) * ppe),
                            a: vec4(x0, y1, x1 - x0, y0 - y1),
                            color,
                            fx: vec4(site_kind::SLUG_GLYPH, 0.0, 0.0, 0.0),
                            band_tf: vec4(scale_x, scale_y, offset_x, offset_y),
                            gdata: uvec4(header, vertical, horizontal, reserved),
                        })?;
                    }
                    let adv = if family == 1 {
                        0.60
                    } else {
                        (right.max(0.32) + 0.075).clamp(0.26, 0.92)
                    };
                    cx += adv * size_css;
                    continue;
                }
            }
            cx += 0.50 * size_css;
        }
        Ok(cx)
    }

    fn emit_find_bar(&mut self, dpr: f32, theme: SiteTheme, now_ms: f64) -> Result<(), SiteError> {
        let g = self.find_bar_geom();
        let r = 10.0 * dpr;

        // Soft SDF shadow (matching intro.css `.page-find`)
        let sr = r + 14.0 * dpr;
        self.push_inst(SiteInst {
            rect: vec4(
                (g.bar.x - 14.0) * dpr,
                (g.bar.y + 8.0 - 14.0) * dpr,
                (g.bar.w + 28.0) * dpr,
                (g.bar.h + 28.0) * dpr,
            ),
            a: vec4(sr, sr, sr, sr),
            color: vec4(0.0, 0.0, 0.0, if theme.dark { 0.42 } else { 0.16 }),
            fx: vec4(site_kind::SHADOW, 0.0, 14.0 * dpr, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;

        // Bar body (`bg-2` + crisp 1px `line-2` ring)
        self.push_inst(SiteInst {
            rect: vec4(g.bar.x * dpr, g.bar.y * dpr, g.bar.w * dpr, g.bar.h * dpr),
            a: vec4(r, r, r, r),
            color: color_vec(theme.bg_2, 0.98),
            fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;
        self.push_inst(SiteInst {
            rect: vec4(g.bar.x * dpr, g.bar.y * dpr, g.bar.w * dpr, g.bar.h * dpr),
            a: vec4(r, r, r, r),
            color: color_vec(theme.line_2, 1.0),
            fx: vec4(site_kind::RING, 0.0, 1.0 * dpr, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;

        // Magnifier icon (hollow ring + small accent dot)
        let mx = g.bar.x + 12.0;
        let my = g.bar.y + 14.0;
        let mr = 5.0 * dpr;
        self.push_inst(SiteInst {
            rect: vec4(mx * dpr, my * dpr, 10.0 * dpr, 10.0 * dpr),
            a: vec4(mr, mr, mr, mr),
            color: color_vec(theme.ink_3, 1.0),
            fx: vec4(site_kind::RING, 0.0, 1.4 * dpr, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;
        self.push_inst(SiteInst {
            rect: vec4((mx + 8.5) * dpr, (my + 8.5) * dpr, 3.5 * dpr, 1.6 * dpr),
            a: vec4(0.8 * dpr, 0.8 * dpr, 0.8 * dpr, 0.8 * dpr),
            color: color_vec(theme.ink_3, 1.0),
            fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;

        // Query string or placeholder + blinking caret in Slug vector glyphs
        let text_x = g.bar.x + 30.0;
        let baseline_y = g.bar.y + 25.0;
        let mut q_copy = OwnString::new_in(self.alloc);
        q_copy.try_push_str(self.find_query.as_str())?;
        let caret_x = if q_copy.is_empty() {
            let _ = self.emit_ui_slug_text(
                "Find",
                text_x,
                baseline_y,
                13.0,
                0,
                400,
                14.0,
                color_vec(theme.ink_4, 1.0),
                dpr,
            )?;
            text_x
        } else {
            self.emit_ui_slug_text(
                q_copy.as_str(),
                text_x,
                baseline_y,
                13.0,
                0,
                400,
                14.0,
                color_vec(theme.ink_1, 1.0),
                dpr,
            )?
        };

        // Blinking caret (530ms period)
        if (f64_to_u32_wrap(now_ms / 530.0) & 1) == 0 {
            self.push_inst(SiteInst {
                rect: vec4((caret_x + 1.0) * dpr, (g.bar.y + 11.0) * dpr, 1.5 * dpr, 18.0 * dpr),
                a: vec4(0.5 * dpr, 0.5 * dpr, 0.5 * dpr, 0.5 * dpr),
                color: color_vec(theme.fire, 1.0),
                fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
                band_tf: ZERO_V4,
                gdata: ZERO_U4,
            })?;
        }

        // Match count `"2 of 3"` or `"0 of 0"`
        if !q_copy.is_empty() {
            // Two 20-digit usize values and " of " on a 64-bit host.
            let mut cnt = gpu::emit::StackWriter::<44>::new();
            let total = self.find_matches.len();
            if total == 0 {
                write!(&mut cnt, "0/0")?;
            } else {
                write!(&mut cnt, "{} of {}", self.find_current + 1, total)?;
            }
            let cnt_x = g.prev_btn.x - 46.0;
            let _ = self.emit_ui_slug_text(
                cnt.as_str(),
                cnt_x,
                baseline_y,
                12.0,
                0,
                400,
                14.0,
                color_vec(if total == 0 { theme.fire } else { theme.ink_3 }, 1.0),
                dpr,
            )?;
        }

        // Divider before buttons
        self.push_inst(SiteInst {
            rect: vec4(gpu::math::round((g.prev_btn.x - 5.0) * dpr), (g.bar.y + 11.0) * dpr, 1.0, 18.0 * dpr),
            a: ZERO_V4,
            color: color_vec(theme.line, 1.0),
            fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;

        // Prev (`<`), Next (`>`), Close (`x`) buttons
        let btns = [(1u8, g.prev_btn, "<"), (2u8, g.next_btn, ">"), (3u8, g.close_btn, "x")];
        for (id, br, lbl) in btns {
            if self.find_hover_btn == id {
                let br_r = 6.0 * dpr;
                self.push_inst(SiteInst {
                    rect: vec4(br.x * dpr, br.y * dpr, br.w * dpr, br.h * dpr),
                    a: vec4(br_r, br_r, br_r, br_r),
                    color: color_vec(theme.s_tint, 1.0),
                    fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
                    band_tf: ZERO_V4,
                    gdata: ZERO_U4,
                })?;
            }
            let ink = if self.find_hover_btn == id { theme.ink_1 } else { theme.ink_3 };
            let _ = self.emit_ui_slug_text(
                lbl,
                br.x + 9.0,
                br.y + 17.5,
                13.0,
                1,
                400,
                0.0,
                color_vec(ink, 1.0),
                dpr,
            )?;
        }
        Ok(())
    }

    fn emit_zoom_pill(&mut self, zr: Rect, dpr: f32, theme: SiteTheme) -> Result<(), SiteError> {
        let r = (zr.h * 0.5) * dpr;
        let sr = r + 10.0 * dpr;
        self.push_inst(SiteInst {
            rect: vec4((zr.x - 10.0) * dpr, (zr.y + 4.0 - 10.0) * dpr, (zr.w + 20.0) * dpr, (zr.h + 20.0) * dpr),
            a: vec4(sr, sr, sr, sr),
            color: vec4(0.0, 0.0, 0.0, 0.28),
            fx: vec4(site_kind::SHADOW, 0.0, 10.0 * dpr, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;
        self.push_inst(SiteInst {
            rect: vec4(zr.x * dpr, zr.y * dpr, zr.w * dpr, zr.h * dpr),
            a: vec4(r, r, r, r),
            color: color_vec(if self.zoom_pill_hover { theme.bg_3 } else { theme.bg_2 }, 0.96),
            fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;
        self.push_inst(SiteInst {
            rect: vec4(zr.x * dpr, zr.y * dpr, zr.w * dpr, zr.h * dpr),
            a: vec4(r, r, r, r),
            color: color_vec(if self.zoom_pill_hover { theme.ink_3 } else { theme.line_2 }, 1.0),
            fx: vec4(site_kind::RING, 0.0, 1.0 * dpr, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;

        let pct = f32_to_u32_wrap(gpu::math::round(self.zoom() * 100.0));
        let mut label = gpu::emit::StackWriter::<24>::new();
        write!(&mut label, "{}%  Reset", pct)?;
        let _ = self.emit_ui_slug_text(
            label.as_str(),
            zr.x + 13.0,
            zr.y + 19.5,
            12.0,
            1,
            400,
            0.0,
            color_vec(theme.ink_1, 1.0),
            dpr,
        )?;
        Ok(())
    }

    fn emit_selection_handles(
        &mut self,
        h: SelectionHandles,
        dpr: f32,
        theme: SiteTheme,
    ) -> Result<(), SiteError> {
        let accent = if theme.dark {
            vec4(0.32, 0.60, 1.0, 1.0)
        } else {
            vec4(0.05, 0.46, 0.98, 1.0)
        };
        let stem_w = (2.0 * dpr).max(2.0);
        let knob_r = 5.5 * dpr;
        let knob_d = knob_r * 2.0;

        // Start handle: vertical stem + top circular lollipop
        if h.start_bottom >= -16.0 && h.start_top <= self.vp_h + 16.0 {
            let sx = gpu::math::round(h.start_x * dpr);
            let sy0 = gpu::math::round(h.start_top * dpr);
            let sy1 = gpu::math::round(h.start_bottom * dpr);
            self.push_inst(SiteInst {
                rect: vec4(sx - stem_w * 0.5, sy0, stem_w, (sy1 - sy0).max(2.0)),
                a: vec4(stem_w * 0.5, stem_w * 0.5, stem_w * 0.5, stem_w * 0.5),
                color: accent,
                fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
                band_tf: ZERO_V4,
                gdata: ZERO_U4,
            })?;
            let ky = h.start_knob_y * dpr;
            self.push_inst(SiteInst {
                rect: vec4(sx - knob_r, ky - knob_r, knob_d, knob_d),
                a: vec4(knob_r, knob_r, knob_r, knob_r),
                color: accent,
                fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
                band_tf: ZERO_V4,
                gdata: ZERO_U4,
            })?;
        }

        // End handle: vertical stem + bottom circular lollipop
        if h.end_bottom >= -16.0 && h.end_top <= self.vp_h + 16.0 {
            let ex = gpu::math::round(h.end_x * dpr);
            let ey0 = gpu::math::round(h.end_top * dpr);
            let ey1 = gpu::math::round(h.end_bottom * dpr);
            self.push_inst(SiteInst {
                rect: vec4(ex - stem_w * 0.5, ey0, stem_w, (ey1 - ey0).max(2.0)),
                a: vec4(stem_w * 0.5, stem_w * 0.5, stem_w * 0.5, stem_w * 0.5),
                color: accent,
                fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
                band_tf: ZERO_V4,
                gdata: ZERO_U4,
            })?;
            let ky = h.end_knob_y * dpr;
            self.push_inst(SiteInst {
                rect: vec4(ex - knob_r, ky - knob_r, knob_d, knob_d),
                a: vec4(knob_r, knob_r, knob_r, knob_r),
                color: accent,
                fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
                band_tf: ZERO_V4,
                gdata: ZERO_U4,
            })?;
        }
        Ok(())
    }

    fn emit_selection_menu(
        &mut self,
        menu: SelectionMenuGeometry,
        dpr: f32,
        theme: SiteTheme,
        now_ms: f64,
    ) -> Result<(), SiteError> {
        let r = 10.0 * dpr;
        let sr = r + 12.0 * dpr;
        // Soft drop shadow
        self.push_inst(SiteInst {
            rect: vec4(
                (menu.bar.x - 12.0) * dpr,
                (menu.bar.y + 6.0 - 12.0) * dpr,
                (menu.bar.w + 24.0) * dpr,
                (menu.bar.h + 24.0) * dpr,
            ),
            a: vec4(sr, sr, sr, sr),
            color: vec4(0.0, 0.0, 0.0, if theme.dark { 0.46 } else { 0.18 }),
            fx: vec4(site_kind::SHADOW, 0.0, 12.0 * dpr, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;
        // Pill plate + crisp ring
        self.push_inst(SiteInst {
            rect: vec4(menu.bar.x * dpr, menu.bar.y * dpr, menu.bar.w * dpr, menu.bar.h * dpr),
            a: vec4(r, r, r, r),
            color: color_vec(theme.bg_3, 0.98),
            fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;
        self.push_inst(SiteInst {
            rect: vec4(menu.bar.x * dpr, menu.bar.y * dpr, menu.bar.w * dpr, menu.bar.h * dpr),
            a: vec4(r, r, r, r),
            color: color_vec(theme.line_2, 1.0),
            fx: vec4(site_kind::RING, 0.0, 1.0 * dpr, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;
        // Vertical divider between Copy and Select All
        let div_x = gpu::math::round((menu.copy_btn.x + menu.copy_btn.w) * dpr);
        self.push_inst(SiteInst {
            rect: vec4(div_x, (menu.bar.y + 8.0) * dpr, 1.0, (menu.bar.h - 16.0) * dpr),
            a: ZERO_V4,
            color: color_vec(theme.line_2, 1.0),
            fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
            band_tf: ZERO_V4,
            gdata: ZERO_U4,
        })?;

        let copied = now_ms < self.sel_copied_until_ms;
        let copy_label = if copied { "Copied" } else { "Copy" };
        let copy_x = menu.copy_btn.x + if copied { 13.0 } else { 19.0 };
        let baseline = menu.bar.y + 22.5;
        let _ = self.emit_ui_slug_text(
            copy_label,
            copy_x,
            baseline,
            13.0,
            0,
            500,
            14.0,
            color_vec(if copied { theme.fire } else { theme.ink_1 }, 1.0),
            dpr,
        )?;
        let _ = self.emit_ui_slug_text(
            "Select All",
            menu.select_all_btn.x + 15.0,
            baseline,
            13.0,
            0,
            500,
            14.0,
            color_vec(theme.ink_1, 1.0),
            dpr,
        )?;
        Ok(())
    }
}

#[inline]
fn hypot2(dx: f32, dy: f32) -> f32 {
    gpu::math::sqrt(dx * dx + dy * dy)
}

#[inline]
fn dist_to_handle(sx: f32, sy: f32, hx: f32, knob_y: f32, stem_top: f32, stem_bot: f32) -> f32 {
    let low = stem_top.min(knob_y);
    let high = stem_bot.max(knob_y);
    if low.is_nan() || high.is_nan() || low > high {
        return f32::INFINITY;
    }
    let clamped_y = sy.clamp(low, high);
    hypot2(sx - hx, sy - clamped_y)
}

#[inline]
fn point_in_rect(x: f32, y: f32, r: Rect) -> bool {
    x >= r.x && x <= r.x + r.w && y >= r.y && y <= r.y + r.h
}

#[inline]
fn ease_out(t: f32) -> f32 {
    let u = 1.0 - t.clamp(0.0, 1.0);
    1.0 - u * u * u
}

#[inline]
fn color_vec(c: Rgba, alpha_mul: f32) -> Vec4 {
    let [red, green, blue, alpha] = c.0;
    vec4(red, green, blue, alpha * alpha_mul)
}

fn usize_to_f32(v: usize) -> f32 {
    let u = u32::try_from(v).unwrap_or(u32::MAX);
    let hi = u16::try_from(u >> 16).unwrap_or(0);
    let lo = u16::try_from(u & 0xffff).unwrap_or(0);
    f32::from(hi) * 65536.0 + f32::from(lo)
}

fn f32_to_u32_wrap(v: f32) -> u32 {
    if !v.is_finite() || v <= 0.0 {
        return 0;
    }
    let clamped = v.min(16_777_215.0);
    // Exact IEEE-754 f32 -> integer extraction (zero `as` cast!)
    let bits = clamped.to_bits();
    let exp = i32::try_from((bits >> 23) & 0xff).unwrap_or(0) - 127;
    if exp < 0 {
        return 0;
    }
    let mant = (bits & 0x007f_ffff) | 0x0080_0000;
    if exp >= 23 {
        let sh = u32::try_from(exp - 23).unwrap_or(0).min(8);
        mant.wrapping_shl(sh)
    } else {
        let sh = u32::try_from(23 - exp).unwrap_or(0);
        mant >> sh
    }
}

fn f64_to_f32(v: f64) -> f32 {
    if v == 0.0 {
        return if v.is_sign_negative() { -0.0 } else { 0.0 };
    }
    let bits = v.to_bits();
    let sign = u32::try_from((bits >> 63) & 1).unwrap_or(0) << 31;
    let exp64 = i32::try_from((bits >> 52) & 0x7ff).unwrap_or(0);
    let mant64 = bits & 0x000f_ffff_ffff_ffff;
    if exp64 == 0x7ff {
        let nan = if mant64 != 0 { 0x0040_0000 } else { 0 };
        return f32::from_bits(sign | 0x7f80_0000 | nan);
    }
    let exp32 = exp64 - 1023 + 127;
    if exp32 <= 0 {
        return f32::from_bits(sign);
    }
    if exp32 >= 255 {
        return f32::from_bits(sign | 0x7f80_0000);
    }
    let mant32 = u32::try_from((mant64 >> 29) & 0x007f_ffff).unwrap_or(0);
    let e = u32::try_from(exp32).unwrap_or(0);
    f32::from_bits(sign | (e << 23) | mant32)
}

fn f64_to_u32_wrap(v: f64) -> u32 {
    if !v.is_finite() || v <= 0.0 {
        return 0;
    }
    let bits = v.to_bits();
    let exp = i32::try_from((bits >> 52) & 0x7ff).unwrap_or(0) - 1023;
    if exp < 0 {
        return 0;
    }
    let mant = (bits & 0x000f_ffff_ffff_ffff) | 0x0010_0000_0000_0000;
    let shifted = if exp >= 52 {
        let sh = u32::try_from(exp - 52).unwrap_or(0).min(31);
        mant.wrapping_shl(sh)
    } else {
        let sh = u32::try_from(52 - exp).unwrap_or(0);
        mant >> sh
    };
    u32::try_from(shifted & 0xffff_ffff).unwrap_or(0)
}
