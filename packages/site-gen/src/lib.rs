//! Pure Blaze static site generator (`packages/site-gen`).
//!
//! Replaces all legacy TypeScript (`packages/site-web/gen/*.ts`, `site/client/*.ts`), external Flecs C/WASM
//! (`site/content/*.flecs`, `site/flecs/`, `site/renderer/`), and hand-written `.css`/`.html`
//! files with one `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` Blaze core built
//! directly on [`blaze_ecs::World`] (`Parent` hierarchy, prefabs, typed relations, `using alloc`).

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

#[expect(blaze::std_use, reason = "in edition = \"blaze-2026.11\", `std` is Blaze's `bstd`; `#![no_std]` omits implicit `std` from the extern prelude")]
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
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};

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

/// HTML, CSS and JSON use chained writes. Keep the first growth failure until
/// the caller reads or publishes the output. No partial text can escape.
pub struct RenderBuffer<'a> {
    state: Result<(String, Alloc<'a>), AllocFailure>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RenderBuffer<'static>>() == 40);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<css::CssSheet<'static>>() == 40);

impl<'a> RenderBuffer<'a> {
    pub fn new_in(cap: usize, alloc: Alloc<'a>) -> Self {
        let reserved = with alloc = alloc { String::try_with_capacity(cap.min(MAX_INITIAL_BYTES)) };
        Self { state: reserved.map(|text| (text, alloc)) }
    }

    fn push_str(&mut self, value: &str) {
        let Ok((text, alloc)) = &mut self.state else { return };
        let result = with alloc = *alloc { text.try_push_str(value) };
        if let Err(err) = result {
            // Failed writes make the partial text unreachable. Release it now.
            if let Ok((partial, owner)) = replace_linear(&mut self.state, Err(err)) {
                partial.drop_with(owner);
            }
        }
    }

    fn push(&mut self, ch: char) {
        self.push_str(ch.encode_utf8(&mut [0; 4]));
    }

    pub fn as_str(&self) -> Result<&str, AllocFailure> {
        match &self.state {
            Ok((text, _)) => Ok(text.as_str()),
            Err(err) => Err(*err),
        }
    }

    fn into_bytes(mut self) -> Result<Vec<u8>, AllocFailure> {
        match &mut self.state {
            Ok((text, _)) => Ok(replace_linear(text, String::new()).into_bytes()),
            Err(err) => Err(*err),
        }
    }
}

impl fmt::Write for RenderBuffer<'_> {
    fn write_str(&mut self, value: &str) -> fmt::Result {
        self.push_str(value);
        Ok(())
    }
}

impl Drop for RenderBuffer<'_> {
    fn drop(&mut self) {
        if let Ok((text, alloc)) = &mut self.state {
            replace_linear(text, String::new()).drop_with(*alloc);
        }
    }
}

/// One generated output artifact destined for `packages/site-web/dist/` or `packages/site-web/.gen/`.
#[blaze::linear]
pub struct GeneratedFile {
    pub rel_path: &'static str,
    pub bytes: Vec<u8>,
    pub is_gen_meta: bool,
}

impl<'a> DropWith<Alloc<'a>> for GeneratedFile {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.bytes.drop_with(alloc);
    }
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
/// Release the result with `files.drop_with_alloc_elems(alloc)`.
pub fn generate_site<'a>(
    inputs: &BuildInputs<'_>,
    alloc: Alloc<'a>,
) -> Result<Vec<GeneratedFile>, SiteGenError> {
    with alloc = alloc {
        let site_world = LinearGuard::new(world::build_site_world()?, |site| {
            site.world.drop_with(alloc)
        });
        pages::render_all(&site_world, inputs, alloc)
    }
}
