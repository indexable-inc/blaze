//! Typed `blaze-ecs` schema for the Blaze website.
//!
//! Replaces `site/content/schema.flecs` with zero-cost Rust/Blaze components, tags, and typed
//! Flecs 4.2 [`Relation`] markers (`Exclusive`, `Traversable`, `Acyclic`, `Parent` hierarchy,
//! and `Page` / `Rfc` prefabs).

use blaze_ecs::{OnDeletePolicy, Relation};

// -----------------------------------------------------------------------------
// Typed Relations (Flecs 4.2 parity)
// -----------------------------------------------------------------------------

/// Exclusive status relation on RFCs and open issues: `(Status, Draft | Discussing | Accepted | Rejected | Open | Resolved)`.
pub struct Status;
impl Relation for Status {
    const EXCLUSIVE: bool = true;
}

/// Citation pair from a content block to a `RefEntry` entity: `(Cites, refs::<id>)`.
pub struct Cites;
impl Relation for Cites {}

/// Reading dependency pair between pages: `(DependsOn, site::<page>)`.
pub struct DependsOn;
impl Relation for DependsOn {}

/// Exclusive sidebar group membership: `(InGroup, nav::<section>)`.
pub struct InGroup;
impl Relation for InGroup {
    const EXCLUSIVE: bool = true;
    const ON_DELETE_TARGET: OnDeletePolicy = OnDeletePolicy::Remove;
}

// -----------------------------------------------------------------------------
// Status & Marker Tags
// -----------------------------------------------------------------------------

/// Marks an entity as a site page (attached to the `Page` prefab).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PageTag;

/// Marks an entity as an RFC page (attached to the `Rfc` prefab).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RfcTag;

/// Container marker: unordered bullet list `<ul>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UlTag;

/// Container marker: ordered numbered list `<ol>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OlTag;

/// Widget marker: renders the sorted index of all `Rfc` entities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RfcIndexTag;

/// Widget marker: renders the numbered References list of all cited `RefEntry` entities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReferencesTag;

/// Marks the default-selected `Pick` inside a `Picker`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PickedTag;

/// Status target marker tag for status entities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatusKind {
    pub label: &'static str,
    pub css_class: &'static str,
}

// -----------------------------------------------------------------------------
// Site & Page Metadata Components
// -----------------------------------------------------------------------------

/// Where the site is served (`https://ix.dev`, `/blaze`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Served {
    pub origin: &'static str,
    pub base: &'static str,
}

/// Pixel-art wordmark lockup metadata (`56x16` cells).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Brand {
    pub dark: &'static str,
    pub light: &'static str,
    pub width: u32,
    pub height: u32,
}

/// Page URL slug and output filename relative to `dist/`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PageRoute {
    pub url: &'static str,
    pub file: &'static str,
}

/// Page `<title>` / `<h1>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Title {
    pub text: &'static str,
}

/// Optional `<title>` override when distinct from `<h1>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabTitle {
    pub text: &'static str,
}

/// Page `<meta name="description">`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Description {
    pub text: &'static str,
}

/// RFC sequence number (`0001`, `0002`, ...).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RfcNumber {
    pub value: u32,
}

/// Sidebar row for a page (`label` and sort `order` inside its `NavGroup`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NavItem {
    pub label: &'static str,
    pub order: u32,
}

/// External sidebar link child under a `NavGroup`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NavLink {
    pub label: &'static str,
    pub href: &'static str,
    pub order: u32,
}

/// Sidebar section heading (`Reference`, order 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NavGroup {
    pub title: &'static str,
    pub order: u32,
}

/// Icon key (`files`, `books`, `github`, `download`, `scroll`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Icon {
    pub name: &'static str,
}

// -----------------------------------------------------------------------------
// Document Block Components
// -----------------------------------------------------------------------------

/// Unified document block payload stored on content entities under a page's `Parent` tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Block {
    Lede(&'static str),
    Paragraph(&'static str),
    Dim(&'static str),
    H3 { id: &'static str, text: &'static str },
    Li(&'static str),
    Code { lang: CodeLang, text: &'static str },
    Command(&'static str),
    Section { id: &'static str, title: &'static str },
    Issue { id: &'static str, title: &'static str },
    Table(&'static str),
    Ul,
    Ol,
    Picker { label: &'static str },
    Pick { label: &'static str, picked: bool },
    RfcIndex,
    References,
}

/// Supported syntax highlighting languages for `Code` blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CodeLang {
    Plain,
    Rust,
    Toml,
    Bash,
}

impl CodeLang {
    pub const fn class_name(self) -> &'static str {
        match self {
            CodeLang::Plain => "",
            CodeLang::Rust => "language-rust",
            CodeLang::Toml => "language-toml",
            CodeLang::Bash => "language-bash",
        }
    }
}

/// Reference citation target entity (`refs.*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefEntry {
    pub key: &'static str,
    pub href: &'static str,
    pub label: &'static str,
    pub note: &'static str,
}

// -----------------------------------------------------------------------------
// Film Script Components (replaces `site/content/film.flecs`)
// -----------------------------------------------------------------------------

/// Known interactive WebGPU film scene identifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FilmScene {
    Dawn,
    Fork,
    Comet,
    Spire,
    Storm,
    Peaks,
    Descent,
    End,
}

impl FilmScene {
    pub const fn as_str(self) -> &'static str {
        match self {
            FilmScene::Dawn => "dawn",
            FilmScene::Fork => "fork",
            FilmScene::Comet => "comet",
            FilmScene::Spire => "spire",
            FilmScene::Storm => "storm",
            FilmScene::Peaks => "peaks",
            FilmScene::Descent => "descent",
            FilmScene::End => "end",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FilmChapter {
    pub id: &'static str,
    pub title: &'static str,
    pub scene: FilmScene,
    pub seconds: f32,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FilmBeat {
    pub text: &'static str,
    pub from: f32,
    pub to: f32,
    pub card: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FilmNum {
    pub key: &'static str,
    pub value: f64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilmText {
    pub key: &'static str,
    pub text: &'static str,
}
