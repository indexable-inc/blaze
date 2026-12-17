//! Declarative Blaze + `blaze-ecs` site world (replaces `site/content/*.flecs`).
//!
//! Uses `blaze_ecs::World` (`using alloc: Alloc<'a>`), Flecs 4.2 non-fragmenting `Parent`
//! hierarchy (`world.set_parent`), `Page` / `Rfc` prefabs (`world.spawn_prefab` /
//! `world.instantiate`), and typed relations (`Status`, `Cites`, `DependsOn`, `InGroup`).

mod refs_film;
mod rfcs;

use blaze_ecs::{EcsError, Entity, World};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::SiteGenError;
use crate::schema::{
    Block, Brand, Cites, CodeLang, Description, Icon, InGroup, NavGroup, NavItem, NavLink,
    PageRoute, PageTag, RefEntry, RfcTag, Served, Status, StatusKind, TabTitle, Title,
};

pub use refs_film::ALL_REFS;

pub(crate) const WORDMARK: Brand = Brand {
    dark: "/brand/fire/header-dark.webp",
    light: "/brand/fire/header-light.webp",
    width: 43,
    height: 23,
};

/// Populated `blaze-ecs` world and well-known root/prefab/status entity handles.
pub struct SiteWorld<'a> {
    pub world: World<'a>,
    pub site_root: Entity,
    pub nav_root: Entity,
    pub refs_root: Entity,
    pub film_root: Entity,
    pub page_prefab: Entity,
    pub rfc_prefab: Entity,
    pub status_draft: Entity,
    pub status_open: Entity,
    pub page_index: Entity,
    pub page_install: Entity,
    pub page_charter: Entity,
    pub page_rfcs: Entity,
    pub page_404: Entity,
    pub rfc_capabilities: Entity,
    pub rfc_linear_types: Entity,
    pub rfc_lean: Entity,
    pub rfc_specs: Entity,
}

impl<'a> SiteWorld<'a> {
    /// Look up a `RefEntry` entity by its key (e.g. `"koka"`).
    pub fn ref_entity(&self, key: &str) -> Result<Option<Entity>, EcsError> {
        for &child in self.world.parent_children_slice(self.refs_root) {
            if let Some(entry) = self.world.get::<RefEntry>(child)? {
                if entry.key == key {
                    return Ok(Some(child));
                }
            }
        }
        Ok(None)
    }

    /// All site pages in deterministic declaration order.
    pub fn all_pages(&self) -> [Entity; 9] {
        [
            self.page_index,
            self.page_install,
            self.page_charter,
            self.page_rfcs,
            self.rfc_capabilities,
            self.rfc_linear_types,
            self.rfc_lean,
            self.rfc_specs,
            self.page_404,
        ]
    }
}

/// Helper: spawn a block child attached via Flecs 4.2 `Parent` storage (`world.set_parent`).
pub(crate) fn add_block<'a>(
    w: &mut World<'a>,
    parent: Entity,
    block: Block,
) -> Result<Entity, EcsError>
using alloc: Alloc<'a> {
    let e = w.spawn()?;
    w.set_parent(e, parent)?;
    w.set(e, block)?;
    Ok(e)
}

/// Helper: attach one or more `(Cites, refs.<key>)` pairs onto a content block entity.
pub(crate) fn cite_keys<'a>(
    w: &mut World<'a>,
    refs_root: Entity,
    block_entity: Entity,
    keys: &[&str],
) -> Result<(), SiteGenError>
using alloc: Alloc<'a> {
    for &key in keys {
        let mut found = None;
        for &child in w.parent_children_slice(refs_root) {
            if let Some(entry) = w.get::<RefEntry>(child)? {
                if entry.key == key {
                    found = Some(child);
                    break;
                }
            }
        }
        let target = found.ok_or(SiteGenError::MissingEntity { path: "refs.<key>" })?;
        w.relate::<Cites>(block_entity, target)?;
    }
    Ok(())
}

/// Construct the complete Blaze site `World` using `blaze-ecs` `Parent` hierarchy, prefabs,
/// and typed relations.
pub fn build_site_world<'a>() -> Result<SiteWorld<'a>, SiteGenError>
using alloc: Alloc<'a> {
    fn release_world<'a>(#[blaze::consumes] (world, alloc): (World<'a>, Alloc<'a>)) {
        world.drop_with(alloc);
    }
    let release_fn: fn((World<'a>, Alloc<'a>)) = release_world;
    let mut guarded = LinearGuard::new((World::new()?, alloc), release_fn);
    let w = &mut guarded.0;

    // Register copyable components so `Page` / `Rfc` prefab instantiation copies them cleanly.
    let _ = w.register_copy::<PageTag>()?;
    let _ = w.register_copy::<RfcTag>()?;
    let _ = w.register_copy::<StatusKind>()?;
    let _ = w.register_copy::<Served>()?;
    let _ = w.register_copy::<Brand>()?;
    let _ = w.register_copy::<PageRoute>()?;
    let _ = w.register_copy::<Title>()?;
    let _ = w.register_copy::<TabTitle>()?;
    let _ = w.register_copy::<Description>()?;
    let _ = w.register_copy::<crate::schema::RfcNumber>()?;
    let _ = w.register_copy::<NavItem>()?;
    let _ = w.register_copy::<NavLink>()?;
    let _ = w.register_copy::<NavGroup>()?;
    let _ = w.register_copy::<Icon>()?;
    let _ = w.register_copy::<Block>()?;
    let _ = w.register_copy::<RefEntry>()?;

    // Status target entities
    let status_draft = w.spawn_named("status.Draft")?;
    w.set(status_draft, StatusKind { label: "Draft", css_class: "status-draft" })?;
    let status_open = w.spawn_named("status.Open")?;
    w.set(status_open, StatusKind { label: "Open", css_class: "status-open" })?;

    // Prefabs: `Page` and `Rfc : Page` (mirrors `schema.flecs` lines 166-171)
    let page_prefab = w.spawn_prefab("Page")?;
    w.set_copy(page_prefab, PageTag)?;

    let rfc_prefab = w.spawn_prefab("Rfc")?;
    let is_a = w.is_a();
    w.add_pair(rfc_prefab, is_a, page_prefab)?;
    w.set_copy(rfc_prefab, PageTag)?;
    w.set_copy(rfc_prefab, RfcTag)?;
    w.relate::<Status>(rfc_prefab, status_draft)?;

    // Root entities: `site`, `nav`, `refs`, `film`
    let site_root = w.spawn_named("site")?;
    w.set(site_root, Served { origin: "https://ix.dev", base: "/blaze" })?;
    w.set(site_root, WORDMARK)?;

    let nav_root = w.spawn_named("nav")?;
    let nav_reference = w.spawn_named("nav.reference")?;
    w.set_parent(nav_reference, nav_root)?;
    w.set(nav_reference, NavGroup { title: "Reference", order: 0 })?;
    w.set(nav_reference, Icon { name: "books" })?;
    let nav_github = w.spawn_named("nav.reference.github")?;
    w.set_parent(nav_github, nav_reference)?;
    w.set(
        nav_github,
        NavLink {
            label: "GitHub",
            href: "https://github.com/indexable-inc/blaze",
            order: 9,
        },
    )?;
    w.set(nav_github, Icon { name: "github" })?;

    let refs_root = refs_film::populate_refs(w)?;
    let film_root = refs_film::populate_film(w)?;

    // Page: `/` (`site.index`)
    let page_index = w.instantiate(page_prefab)?;
    w.set_name(page_index, "site.index")?;
    w.set_parent(page_index, site_root)?;
    w.set(page_index, PageRoute { url: "/", file: "index.html" })?;
    w.set(page_index, Title { text: "blaze" })?;
    w.set(page_index, TabTitle { text: "blaze: Rust that compiles in milliseconds" })?;
    w.set(
        page_index,
        Description {
            text: "A new Rust compiler. Your Cargo projects build unchanged, and an edit rebuilds in milliseconds. Opt in to new language features, formal verification, and Rust on the GPU.",
        },
    )?;

    // Page: `/install` (`site.install`)
    let page_install = build_install_page(w, page_prefab, site_root, nav_reference)?;

    // Page: `/charter` (`site.charter`)
    let page_charter = build_charter_page(w, page_prefab, site_root, nav_reference)?;

    // Page: `/rfcs` (`site.rfcs`)
    let page_rfcs = w.instantiate(page_prefab)?;
    w.set_name(page_rfcs, "site.rfcs")?;
    w.set_parent(page_rfcs, site_root)?;
    w.set(page_rfcs, PageRoute { url: "/rfcs", file: "rfcs.html" })?;
    w.set(page_rfcs, Title { text: "RFCs" })?;
    w.set(page_rfcs, NavItem { label: "RFCs", order: 4 })?;
    w.set(page_rfcs, Icon { name: "files" })?;
    w.relate::<InGroup>(page_rfcs, nav_reference)?;
    w.set(page_rfcs, Description { text: "Designs for what blaze adds to Rust." })?;
    add_block(
        w,
        page_rfcs,
        Block::Lede("Designs for what blaze adds to Rust. Read the [charter](/charter) first: it says what every RFC has to keep."),
    )?;
    add_block(w, page_rfcs, Block::RfcIndex)?;
    add_block(
        w,
        page_rfcs,
        Block::Dim("Each RFC is defined declaratively in `blaze-ecs` inside [crates/blaze-site-gen](https://github.com/indexable-inc/blaze/tree/main/crates/blaze-site-gen). To propose one, open a pull request."),
    )?;

    // RFC pages (`site.rfcs.*`)
    let (rfc_capabilities, rfc_linear_types, rfc_lean, rfc_specs) = rfcs::populate_rfcs(
        w,
        rfc_prefab,
        page_rfcs,
        page_charter,
        refs_root,
        status_draft,
        status_open,
    )?;

    // Page: `/404` (`site.404`)
    let page_404 = w.instantiate(page_prefab)?;
    w.set_name(page_404, "site.404")?;
    w.set_parent(page_404, site_root)?;
    w.set(page_404, PageRoute { url: "/404", file: "404.html" })?;
    w.set(page_404, Title { text: "Not found" })?;
    w.set(page_404, Description { text: "Page not found." })?;
    add_block(w, page_404, Block::Paragraph("Nothing here. [Back to blaze](/)."))?;

    let (world, _alloc) = LinearGuard::dismiss(guarded);
    Ok(SiteWorld {
        world,
        site_root,
        nav_root,
        refs_root,
        film_root,
        page_prefab,
        rfc_prefab,
        status_draft,
        status_open,
        page_index,
        page_install,
        page_charter,
        page_rfcs,
        page_404,
        rfc_capabilities,
        rfc_linear_types,
        rfc_lean,
        rfc_specs,
    })
}

fn build_install_page<'a>(
    w: &mut World<'a>,
    page_prefab: Entity,
    site_root: Entity,
    nav_reference: Entity,
) -> Result<Entity, SiteGenError>
using alloc: Alloc<'a> {
    let page = w.instantiate(page_prefab)?;
    w.set_name(page, "site.install")?;
    w.set_parent(page, site_root)?;
    w.set(page, PageRoute { url: "/install", file: "install.html" })?;
    w.set(page, Title { text: "Install" })?;
    w.set(page, NavItem { label: "Install", order: 1 })?;
    w.set(page, Icon { name: "download" })?;
    w.relate::<InGroup>(page, nav_reference)?;
    w.set(
        page,
        Description {
            text: "Install Blaze on macOS, Linux or Windows, then check an existing Rust project.",
        },
    )?;

    add_block(
        w,
        page,
        Block::Lede("Choose your platform and run the command in a terminal. Blaze includes its own Rust compiler."),
    )?;

    add_block(w, page, Block::Paragraph("Some releases include only ARM64 builds. Check that your target appears in the selected release’s `SHA256SUMS` ([latest release checksums](https://github.com/indexable-inc/blaze/releases/latest/download/SHA256SUMS))."))?;
    let picker = add_block(w, page, Block::Picker { label: "Platform" })?;
    let unix = add_block(w, picker, Block::Pick { label: "macOS / Linux", picked: true })?;
    add_block(w, unix, Block::Command("curl -fsSL https://ix.dev/blaze | sh"))?;
    let win = add_block(w, picker, Block::Pick { label: "Windows (experimental)", picked: false })?;
    add_block(w, win, Block::Command("irm https://ix.dev/blaze/install.ps1 | iex"))?;

    add_block(
        w,
        page,
        Block::Paragraph("Follow any `PATH` instructions the installer prints. In the directory containing your project's `Cargo.toml`, check for type errors and lint warnings, then run the tests."),
    )?;
    add_block(w, page, Block::Command("blaze check"))?;
    add_block(w, page, Block::Command("blaze test"))?;
    add_block(w, page, Block::Paragraph("Edit a function and run `blaze test` again to rerun affected tests. If the project has a binary, start it with `blaze run`."))?;

    let needs = add_block(w, page, Block::Section { id: "needs", title: "What you need" })?;
    let list = add_block(w, needs, Block::Ul)?;
    add_block(w, list, Block::Li("**Supported platforms.** macOS on Apple silicon, Linux on x86-64 or ARM64, and Windows on x86-64 (experimental). Track Windows support in [#1389](https://github.com/indexable-inc/blaze/issues/1389)."))?;
    add_block(w, list, Block::Li("**On Linux, glibc 2.34 or newer:** RHEL 9, Debian 12, Ubuntu 22.04 and anything newer. Alpine and other musl systems are not supported; the installer says so."))?;
    add_block(w, list, Block::Li("**A C compiler for linking:** `gcc` or `cc` on Linux, Apple's command line tools on macOS (`xcode-select --install`), or Visual Studio Build Tools (MSVC) on Windows for native C/C++ crates."))?;
    add_block(w, list, Block::Li("**Linux containers.** If the container blocks sandboxed builds or tests, see the [Docker setup guide](https://github.com/indexable-inc/blaze/blob/main/docs/docker.md) for the required permissions."))?;
    add_block(
        w,
        needs,
        Block::Paragraph("Blaze uses its own [pinned Rust version](https://github.com/indexable-inc/blaze/blob/main/docs/toolchain.md), even if your project specifies another version in `rust-toolchain.toml`."),
    )?;

    let installer = add_block(w, page, Block::Section { id: "installer", title: "What the installer does" })?;
    add_block(
        w,
        installer,
        Block::Paragraph("The installer downloads the [release](https://github.com/indexable-inc/blaze/releases) for your machine, verifies its checksum and prepares the standard libraries. On macOS and Linux it installs Blaze in `~/.blaze/bin` by default and prints shell instructions if that directory is missing from `PATH`. On Windows it adds `%USERPROFILE%\\.blaze\\bin` to your user `PATH` by default."),
    )?;
    add_block(
        w,
        installer,
        Block::Paragraph("The default channel is `stable`. Run the installer again to upgrade. For a canary build or a specific release on macOS or Linux, replace `| sh` with `| sh -s -- --channel canary` or `| sh -s -- --version VERSION`. In PowerShell, pass `-Channel canary` or `-Version VERSION` to `install.ps1`."),
    )?;

    let nix = add_block(w, page, Block::Section { id: "nix", title: "With Nix" })?;
    add_block(
        w,
        nix,
        Block::Code {
            lang: CodeLang::Bash,
            text: "nix profile install github:indexable-inc/blaze\nnix run github:indexable-inc/blaze -- build   # try it without installing",
        },
    )?;
    add_block(
        w,
        nix,
        Block::Dim("Nix compiles blaze from source; there is no binary cache yet. In a flake, take `blaze.packages.${system}.blaze` from the input `github:indexable-inc/blaze`."),
    )?;

    let from_src = add_block(w, page, Block::Section { id: "from_source", title: "Building blaze itself" })?;
    add_block(
        w,
        from_src,
        Block::Paragraph("Every way to build blaze itself: [contributing](https://github.com/indexable-inc/blaze/blob/main/docs/contributing.md)."),
    )?;

    Ok(page)
}

fn build_charter_page<'a>(
    w: &mut World<'a>,
    page_prefab: Entity,
    site_root: Entity,
    nav_reference: Entity,
) -> Result<Entity, SiteGenError>
using alloc: Alloc<'a> {
    let page = w.instantiate(page_prefab)?;
    w.set_name(page, "site.charter")?;
    w.set_parent(page, site_root)?;
    w.set(page, PageRoute { url: "/charter", file: "charter.html" })?;
    w.set(page, Title { text: "Charter" })?;
    w.set(page, NavItem { label: "Charter", order: 3 })?;
    w.set(page, Icon { name: "scroll" })?;
    w.relate::<InGroup>(page, nav_reference)?;
    w.set(
        page,
        Description {
            text: "The blaze engineering charter: open source, drop-in Standard Rust compatibility, incremental speed, sandboxed deterministic builds, explicit effects, and stewardship.",
        },
    )?;

    let sections: [(&str, &str, &str); 6] = [
        (
            "open-source",
            "1. Open Source & License",
            "Blaze is open-source software licensed under Apache-2.0 ([LICENSE-APACHE](https://github.com/indexable-inc/blaze/blob/main/LICENSE-APACHE)) and developed openly at [github.com/indexable-inc/blaze](https://github.com/indexable-inc/blaze). Anyone can build, inspect, modify, distribute, or fork the toolchain without proprietary gates.",
        ),
        (
            "standard-rust",
            "2. Drop-In Standard Rust",
            "Valid Stable Rust crates and Cargo workspaces should build and run with the same well-defined behavior as upstream `rustc`, without source changes. Blaze\u{2019}s own language extensions, stricter checks, and standard library (`bstd`) are strictly opt-in, interoperate with standard Rust crates in the same build, and may evolve rapidly without breaking standard Rust.",
        ),
        (
            "performance",
            "3. Incremental Speed & Honest Performance",
            "Build work scales with the scope of an edit rather than repository size, keeping routine incremental rebuilds and affected test runs fast. Release builds optimize for the target hardware, and compile-time checks do not add hidden runtime overhead.",
        ),
        (
            "isolation",
            "4. Sandboxed, Deterministic Builds by Default",
            "Compile-time execution (`build.rs` and procedural macros) runs sandboxed and deterministically by default, failing closed rather than falling back to unsandboxed host execution unless host access is explicitly granted. Builds depend on declared inputs rather than host paths, wall-clock time, or ambient machine state.",
        ),
        (
            "verification",
            "5. Explicit Effects & Mechanical Verification",
            "In Blaze\u{2019}s own libraries and opt-in features, allocation, I/O, clocks, and randomness are explicit rather than ambient. Where an invariant can be checked mechanically\u{2014}through types, static checks, deterministic simulation, or narrow formal verifiers\u{2014}Blaze prefers that over convention.",
        ),
        (
            "stewardship",
            "6. Stewardship",
            "Blaze is maintained openly by Indexable, Inc. and contributors via public issues, pull requests, and RFCs, prioritizing architectural coherence and working code over committee process. This charter states current engineering commitments; amendments happen openly by pull request.",
        ),
    ];

    for (id, title, body) in sections {
        let sec = add_block(w, page, Block::Section { id, title })?;
        add_block(w, sec, Block::Paragraph(body))?;
    }

    Ok(page)
}
