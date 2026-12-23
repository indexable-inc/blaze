//! Native `#![no_std]` Rust scene builders for `harness-native-ui-prims`.
//!
//! Replaces all 28 `.flecs` scene scripts (`prims`, `search_menu`, `level`, `kip`, `field`, `inline`,
//! `cue`, `voice`, `gallery`, and `examples/*`) with direct typed ECS construction over `WorldRef`.

pub mod cue;
mod examples;
mod field;
mod gallery;
mod inline;
mod kip;
mod level;
mod prims;
mod search_menu;
mod voice;

use harness_native_flecs::prelude::*;
use harness_native_ui_input_api::Action;
use harness_native_ui_layout_api::{Align, Flex, FlexAxis, Justify, Padding, Size, SizeKind, Sizing};
use harness_native_ui_look_api::{Edge, Fill, Shape, TextStyle};
use harness_native_ui_node_api::{narrow_f32, trunc_i64};
use harness_native_ui_text_api::{Drawing, Icon, Mark, Text};

/// Build all 8 core UI scenes in exact load order after the host's tokens:
/// `prims`, `search_menu`, `level`, `kip`, `field`, `inline`, `cue`, `voice`.
pub fn build_scenes(world: &World) {
    let w = world.world_ref();
    prims::build(w);
    search_menu::build(w);
    level::build(w);
    kip::build(w);
    field::build(w);
    inline::build(w);
    cue::build(w);
    voice::build(w);
}

/// Build the primitives gallery scene (`gallery` + `gallery_tip`).
pub fn build_gallery(world: &World) {
    gallery::build(world.world_ref());
}

/// Build all 19 SwiftUI-vocabulary example scenes in exact load order (`00-card` through `99-gallery`).
pub fn build_examples(world: &World) {
    examples::build(world.world_ref());
}

/// The last scene token that was absent or had an incompatible type.
/// Its scalar becomes zero or its fill transparent so the host can still render the scene.
#[derive(Component, Clone, Default)]
pub struct MissingToken {
    pub name: ScriptString,
}

fn missing_token<T: Default>(w: WorldRef<'_>, name: &str) -> T {
    w.set(MissingToken { name: ScriptString::from(name) });
    T::default()
}

#[inline]
pub(crate) fn var_f32(w: WorldRef<'_>, name: &str) -> f32 {
    if let Some(v) = w.try_var::<f32>(name) {
        v
    } else if let Some(v) = w.try_var::<f64>(name) {
        narrow_f32(v)
    } else if let Some(v) = w.try_var::<i32>(name) {
        narrow_f32(f64::from(v))
    } else {
        missing_token(w, name)
    }
}

#[inline]
pub(crate) fn var_i32(w: WorldRef<'_>, name: &str) -> i32 {
    if let Some(v) = w.try_var::<i32>(name) {
        return v;
    }
    let Some(v) = w.try_var::<f32>(name).map(f64::from).or_else(|| w.try_var::<f64>(name)) else {
        return missing_token(w, name);
    };
    i32::try_from(trunc_i64(v)).unwrap_or(if v.is_sign_negative() { i32::MIN } else { i32::MAX })
}

#[inline]
pub(crate) fn fill(w: WorldRef<'_>, name: &str) -> Fill {
    w.try_var::<Fill>(name).unwrap_or_else(|| missing_token(w, name))
}

#[inline]
pub(crate) const fn edge(f: Fill) -> Edge {
    Edge { dark: f.dark, light: f.light }
}

#[inline]
pub(crate) const fn fit() -> Sizing {
    Sizing { kind: SizeKind::Fit, value: 0.0, min: 0.0, max: 0.0 }
}

#[inline]
pub(crate) const fn fit_bounds(min: f32, max: f32) -> Sizing {
    Sizing { kind: SizeKind::Fit, value: 0.0, min, max }
}

#[inline]
pub(crate) const fn grow() -> Sizing {
    Sizing { kind: SizeKind::Grow, value: 1.0, min: 0.0, max: 0.0 }
}

#[inline]
pub(crate) const fn grow_w(value: f32, min: f32, max: f32) -> Sizing {
    Sizing { kind: SizeKind::Grow, value, min, max }
}

#[inline]
pub(crate) const fn fixed(value: f32) -> Sizing {
    Sizing { kind: SizeKind::Fixed, value, min: 0.0, max: 0.0 }
}

#[inline]
pub(crate) const fn size(w: Sizing, h: Sizing) -> Size {
    Size { w, h }
}

#[inline]
pub(crate) const fn pad(l: f32, r: f32, t: f32, b: f32) -> Padding {
    Padding { l, r, t, b }
}

#[inline]
pub(crate) const fn pad_all(v: f32) -> Padding {
    Padding { l: v, r: v, t: v, b: v }
}

#[inline]
pub(crate) const fn flex_row(gap: f32, align: Align, justify: Justify) -> Flex {
    Flex { axis: FlexAxis::Row, gap, align, justify, wrap: false }
}

#[inline]
pub(crate) const fn flex_col(gap: f32, align: Align, justify: Justify) -> Flex {
    Flex { axis: FlexAxis::Column, gap, align, justify, wrap: false }
}

#[inline]
pub(crate) const fn flex_z(align: Align, justify: Justify) -> Flex {
    Flex { axis: FlexAxis::Z, gap: 0.0, align, justify, wrap: false }
}

#[inline]
pub(crate) const fn shape(radius: f32, n: f32, border: f32, feather: f32) -> Shape {
    Shape { radius, n, border, feather }
}

#[inline]
pub(crate) const fn text_style(size: f32, line: f32, role: i32, bold: i32, weight: i32) -> TextStyle {
    TextStyle { size, line, code_line: 0.0, role, bold, weight }
}

#[inline]
pub(crate) fn text(s: &str) -> Text {
    Text { s: ScriptString::from(s) }
}

#[inline]
pub(crate) fn icon(glyph: &str) -> Icon {
    Icon { glyph: ScriptString::from(glyph) }
}

#[inline]
pub(crate) fn mark(name: &str) -> Mark {
    Mark { name: ScriptString::from(name) }
}

#[inline]
pub(crate) fn drawing(name: &str) -> Drawing {
    Drawing { name: ScriptString::from(name) }
}

#[inline]
pub(crate) fn action(name: &str) -> Action {
    Action { name: ScriptString::from(name) }
}
