//! Pure Blaze static site generator (`crates/blaze-site-gen`).
//!
//! Replaces all legacy TypeScript (`site/gen/*.ts`, `site/client/*.ts`), external Flecs C/WASM
//! (`site/content/*.flecs`, `site/flecs/`, `site/renderer/`), and hand-written `.css`/`.html`
//! files with one `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` Blaze core built
//! directly on [`blaze_ecs::World`] (`Parent` hierarchy, prefabs, typed relations, `using alloc`).

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

#[cfg(test)]
extern crate std;

pub mod css;
pub mod highlight;
mod href;
pub mod html;
pub mod pages;
pub mod schema;
pub mod world;

use core::fmt;

use blaze_ecs::EcsError;
use blaze_own::{Alloc, AllocFailure, String as OwnString, Vec as OwnVec};

// Bound speculative reservations while allowing rendered output to grow as needed.
const MAX_INITIAL_BYTES: usize = 64 * 1024;

/// Typed site-generation error (lossless, never collapses causes).
#[derive(Debug)]
pub enum SiteGenError {
    Ecs(EcsError),
    Alloc(AllocFailure),
    Json { file: &'static str, detail: &'static str },
    MissingEntity { path: &'static str },
    InvalidData { what: &'static str },
}

impl fmt::Display for SiteGenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SiteGenError::Ecs(err) => write!(f, "blaze-ecs error: {err}"),
            SiteGenError::Alloc(err) => write!(f, "allocation failed: {err:?}"),
            SiteGenError::Json { file, detail } => write!(f, "invalid JSON in {file}: {detail}"),
            SiteGenError::MissingEntity { path } => write!(f, "missing site ECS entity: {path}"),
            SiteGenError::InvalidData { what } => write!(f, "invalid site data: {what}"),
        }
    }
}

impl From<EcsError> for SiteGenError {
    fn from(err: EcsError) -> Self {
        SiteGenError::Ecs(err)
    }
}

impl From<AllocFailure> for SiteGenError {
    fn from(err: AllocFailure) -> Self {
        SiteGenError::Alloc(err)
    }
}

/// One generated output artifact destined for `site/dist/` or `site/.gen/`.
pub struct GeneratedFile<'a> {
    pub rel_path: OwnString<Alloc<'a>>,
    pub bytes: OwnVec<u8, Alloc<'a>>,
    pub is_gen_meta: bool,
}

/// Optional external inputs read by the thin `bstd::fs` edge driver and passed into the pure core.
#[derive(Clone, Copy, Default)]
pub struct BuildInputs<'a> {
    pub yc_svg: &'a str,
    pub signature_svg: &'a str,
    pub tweets_json: &'a str,
    pub github_json: &'a str,
    pub brand_json: &'a str,
    pub shim_js_bytes: &'a [u8],
    pub wasm_bytes: &'a [u8],
}

/// One complete pure sans-IO site build: constructs the `blaze-ecs` site world, renders all HTML
/// pages, typed CSS stylesheets, `search.json`, `sitemap.xml`, and `.gen/` metadata.
pub fn generate_site<'a>(
    inputs: &BuildInputs<'_>,
    alloc: Alloc<'a>,
) -> Result<OwnVec<GeneratedFile<'a>, Alloc<'a>>, SiteGenError> {
    with alloc = alloc {
        let site_world = world::build_site_world()?;
        let out = pages::render_all(&site_world, inputs, alloc);
        site_world.world.free();
        out
    }
}
