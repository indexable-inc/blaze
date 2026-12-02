//! Self-contained interactive HTML5 reader & `TypedSemanticDiff` viewer for `blaze-project-ruby`.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**,
//! **zero external JS frameworks**, **zero W2 `blaze-html` dependency**.
//!
//! Features:
//! - Clickable `MerkleEdge` jump anchors (`#item-<hex16>`) for callers, callees, trait impls, and
//!   type refs,
//! - Rich hover popovers displaying exact Rust signature, `EffectSet`, hidden lifetimes &
//!   capability params (`&BrandedAlloc`, `&Cx`), `where` bounds, `NodeDigest`, and `BZAT01`
//!   green/red/amber test-attestation badges,
//! - Instant `Ruby <-> Full Rust` toggle per item AND per module/document,
//! - Interactive `TypedSemanticDiff` viewer distinguishing `BodyOnlyChanged` (0 callers
//!   invalidated) vs `SurfaceChanged` with interactive blast-radius pills!

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_code_db::{
    AttestationDelta, CommandVerdict, TypedSemanticDiff, TypedSnapshot, UsageHit,
};
use blaze_id::ItemKey;
use blaze_item_merkle::EdgeKind;
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedString, UnmanagedVec};
use blaze_project::{ProjectError, ProjectionOpts};

use crate::syntax::{RubyProjectionModel, RubyUnit};

const READER_CSS: &str = r#"
:root {
  --bg: #0f1117; --panel: #161923; --card: #1c2030; --border: #2c3248;
  --fg: #e6eaf5; --muted: #9aa4bf; --accent: #ff5c77; --rust: #f48c5b;
  --pass: #22c55e; --fail: #ef4444; --partial: #f59e0b; --pill: #252b42;
}
* { box-sizing: border-box; }
body { margin: 0; font-family: -apple-system, BlinkMacSystemFont, "Inter", sans-serif;
  background: var(--bg); color: var(--fg); line-height: 1.5; }
header.topbar { position: sticky; top: 0; z-index: 20; display: flex; align-items: center;
  justify-content: space-between; gap: 1rem; padding: 0.75rem 1.25rem;
  background: var(--panel); border-bottom: 1px solid var(--border); }
header.topbar h1 { margin: 0; font-size: 1rem; letter-spacing: -0.01em; }
.layout { display: grid; grid-template-columns: 260px 1fr; min-height: calc(100vh - 54px); }
aside.sidebar { padding: 1rem; background: var(--panel); border-right: 1px solid var(--border);
  overflow-y: auto; }
aside.sidebar ul { list-style: none; padding: 0; margin: 0; }
aside.sidebar li { margin: 0.25rem 0; }
aside.sidebar a { color: var(--fg); text-decoration: none; display: flex;
  justify-content: space-between; align-items: center; padding: 0.3rem 0.5rem;
  border-radius: 6px; font-size: 0.875rem; }
aside.sidebar a:hover { background: var(--pill); }
main.content { padding: 1.25rem 1.75rem; max-width: 1080px; }
article.item-card { position: relative; background: var(--card); border: 1px solid var(--border);
  border-radius: 10px; margin-bottom: 1.25rem; padding: 1rem 1.1rem; }
.card-head { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem;
  flex-wrap: wrap; margin-bottom: 0.6rem; }
.card-title { font-weight: 600; font-size: 1rem; }
.mod-tag { color: var(--muted); font-size: 0.78rem; font-family: ui-monospace, monospace; }
.badge { display: inline-block; padding: 0.12rem 0.48rem; border-radius: 999px;
  font-size: 0.72rem; font-weight: 600; font-family: ui-monospace, monospace; }
.badge-pass { background: rgba(34,197,94,0.18); color: var(--pass); border: 1px solid var(--pass); }
.badge-fail { background: rgba(239,68,68,0.18); color: var(--fail); border: 1px solid var(--fail); }
.badge-partial { background: rgba(245,158,11,0.18); color: var(--partial); border: 1px solid var(--partial); }
.badge-body { background: rgba(34,197,94,0.15); color: var(--pass); }
.badge-surface { background: rgba(239,68,68,0.15); color: var(--fail); }
.badge-effect { background: var(--pill); color: #a5b4fc; }
button.toggle-btn { background: var(--pill); color: var(--fg); border: 1px solid var(--border);
  border-radius: 6px; padding: 0.25rem 0.65rem; font-size: 0.78rem; cursor: pointer; }
button.toggle-btn:hover { border-color: var(--accent); }
pre.code-pane { margin: 0.5rem 0; padding: 0.85rem 1rem; background: #10131c;
  border: 1px solid var(--border); border-radius: 8px; overflow-x: auto;
  font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.86rem; }
.view-rust { display: none; border-color: rgba(244,140,91,0.45); }
article.show-rust .view-ruby { display: none; }
article.show-rust .view-rust { display: block; }
.edges-bar { display: flex; flex-wrap: wrap; gap: 0.35rem; margin-top: 0.6rem; }
a.edge-pill, a.blast-pill { display: inline-block; text-decoration: none; font-size: 0.75rem;
  padding: 0.15rem 0.5rem; border-radius: 999px; background: var(--pill); color: #c7d2fe;
  border: 1px solid var(--border); }
a.edge-pill:hover, a.blast-pill:hover { border-color: var(--accent); color: #fff; }
a.blast-pill { background: rgba(239,68,68,0.15); color: #fca5a5; border-color: rgba(239,68,68,0.45); }
details.hover-popover { margin-top: 0.55rem; font-size: 0.8rem; color: var(--muted); }
details.hover-popover summary { cursor: pointer; color: #c7d2fe; }
.meta-grid { display: grid; grid-template-columns: 140px 1fr; gap: 0.25rem 0.75rem;
  margin-top: 0.4rem; padding: 0.6rem; background: #121521; border-radius: 6px;
  font-family: ui-monospace, monospace; font-size: 0.76rem; }
.diff-section { margin-bottom: 1.75rem; }
.diff-summary { display: flex; flex-wrap: wrap; gap: 0.6rem; margin-bottom: 1.25rem; }
"#;

const READER_JS: &str = r#"
<script>
(function() {
  var globalRust = false;
  var globalBtn = document.getElementById('toggle-all-btn');
  if (globalBtn) {
    globalBtn.addEventListener('click', function() {
      globalRust = !globalRust;
      document.querySelectorAll('article.item-card').forEach(function(el) {
        el.classList.toggle('show-rust', globalRust);
      });
      globalBtn.textContent = globalRust ? 'View All: Ruby' : 'View All: Full Rust';
    });
  }
  document.querySelectorAll('button[data-toggle-item]').forEach(function(btn) {
    btn.addEventListener('click', function() {
      var id = btn.getAttribute('data-toggle-item');
      var card = document.getElementById(id);
      if (card) {
        var nowRust = card.classList.toggle('show-rust');
        btn.textContent = nowRust ? 'Ruby' : 'Full Rust';
      }
    });
  });
})();
</script>
"#;

/// Renders a full [`RubyProjectionModel`] + [`TypedSnapshot`] into a self-contained interactive
/// HTML5 reader document with clickable `MerkleEdge` anchors, rich hover popovers, `BZAT01`
/// attestation badges, and instant `Ruby <-> Full Rust` toggles.
pub fn render_snapshot_html<'id, A: Allocator>(
    snapshot: &TypedSnapshot<'id>,
    model: &RubyProjectionModel<'id>,
    opts: &ProjectionOpts,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, ProjectError> {
    let mut html = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );

    push(&mut html, "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n", alloc)?;
    push(&mut html, "<title>Blaze Ruby Reader</title>\n<style>", alloc)?;
    push(&mut html, READER_CSS, alloc)?;
    push(&mut html, "</style>\n</head>\n<body>\n", alloc)?;

    // Top bar with global Ruby <-> Full Rust toggle.
    push(&mut html, "<header class=\"topbar\"><h1>Blaze DHH Ruby Reader</h1><div>", alloc)?;
    if opts.include_rust_toggle {
        push(
            &mut html,
            "<button id=\"toggle-all-btn\" class=\"toggle-btn\" type=\"button\">View All: Full Rust</button>",
            alloc,
        )?;
    }
    push(&mut html, "</div></header>\n<div class=\"layout\">\n", alloc)?;

    // Sidebar index of unified units.
    push(&mut html, "<aside class=\"sidebar\"><ul>\n", alloc)?;
    for u in model.units.as_slice() {
        push(&mut html, "<li><a href=\"#", alloc)?;
        push_anchor_id(&mut html, u.primary_key, alloc)?;
        push(&mut html, "\"><span>", alloc)?;
        push_html_escaped(&mut html, u.meta.ruby_name(), alloc)?;
        push(&mut html, "</span>", alloc)?;
        if opts.include_attestations {
            push_attestation_badge(&mut html, u.meta.attestation, alloc)?;
        }
        push(&mut html, "</a></li>\n", alloc)?;
    }
    push(&mut html, "</ul></aside>\n<main class=\"content\">\n", alloc)?;

    // Main content: one interactive card per unified Ruby unit.
    for u in model.units.as_slice() {
        render_unit_card(snapshot, model, u, opts, &mut html, alloc)?;
    }

    push(&mut html, "</main>\n</div>\n", alloc)?;
    if opts.include_rust_toggle {
        push(&mut html, READER_JS, alloc)?;
    }
    push(&mut html, "</body>\n</html>\n", alloc)?;

    Ok(LinearGuard::dismiss(html))
}

/// Renders an interactive [`TypedSemanticDiff`] HTML5 document distinguishing `BodyOnlyChanged`
/// (0 callers invalidated) vs `SurfaceChanged` (with interactive blast-radius pills!), plus
/// `Added`, `Removed`, `Moved`, `Renamed`, and `AttestationDelta`.
pub fn render_diff_html<'id, A: Allocator>(
    old: &TypedSnapshot<'id>,
    new: &TypedSnapshot<'id>,
    diff: &TypedSemanticDiff<'id>,
    old_model: &RubyProjectionModel<'id>,
    new_model: &RubyProjectionModel<'id>,
    opts: &ProjectionOpts,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, ProjectError> {
    let mut html = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );

    push(&mut html, "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n", alloc)?;
    push(&mut html, "<title>Blaze Semantic Diff (Ruby &harr; Rust)</title>\n<style>", alloc)?;
    push(&mut html, READER_CSS, alloc)?;
    push(&mut html, "</style>\n</head>\n<body>\n", alloc)?;

    push(&mut html, "<header class=\"topbar\"><h1>Blaze Semantic Diff Viewer</h1><div>", alloc)?;
    if opts.include_rust_toggle {
        push(
            &mut html,
            "<button id=\"toggle-all-btn\" class=\"toggle-btn\" type=\"button\">View All: Full Rust</button>",
            alloc,
        )?;
    }
    push(&mut html, "</div></header>\n<main class=\"content\">\n", alloc)?;

    // Summary pills bar.
    push(&mut html, "<div class=\"diff-summary\">\n", alloc)?;
    push_count_pill(&mut html, "badge badge-body", "BodyOnlyChanged", diff.body_only_changed().len(), alloc)?;
    push_count_pill(&mut html, "badge badge-surface", "SurfaceChanged", diff.surface_changed().len(), alloc)?;
    push_count_pill(&mut html, "badge badge-effect", "BlastRadius", diff.invalidated_dependents().len(), alloc)?;
    push_count_pill(&mut html, "badge badge-effect", "Added", diff.added().len(), alloc)?;
    push_count_pill(&mut html, "badge badge-effect", "Removed", diff.removed().len(), alloc)?;
    push_count_pill(&mut html, "badge badge-effect", "Moved", diff.moved().len(), alloc)?;
    push_count_pill(&mut html, "badge badge-effect", "Renamed", diff.renamed().len(), alloc)?;
    push_attestation_delta_pill(&mut html, diff.attestation_delta, alloc)?;
    push(&mut html, "</div>\n", alloc)?;

    // Section 1: BodyOnlyChanged (green — 0 callers invalidated!).
    push(
        &mut html,
        "<section class=\"diff-section\" id=\"sec-body-only\"><h2>BodyOnlyChanged <span class=\"badge badge-body\">0 callers invalidated</span></h2>\n",
        alloc,
    )?;
    for &k in diff.body_only_changed() {
        if let Some(u) = new_model.unit_for_key(k) {
            render_unit_card(new, new_model, u, opts, &mut html, alloc)?;
        }
    }
    push(&mut html, "</section>\n", alloc)?;

    // Section 2: SurfaceChanged + interactive Blast-Radius Pills!
    push(
        &mut html,
        "<section class=\"diff-section\" id=\"sec-surface\"><h2>SurfaceChanged <span class=\"badge badge-surface\">Surface Breaking</span></h2>\n",
        alloc,
    )?;
    if !diff.invalidated_dependents().is_empty() {
        push(&mut html, "<div class=\"edges-bar\"><strong>Blast radius:</strong> ", alloc)?;
        for &dep_key in diff.invalidated_dependents() {
            let label = old
                .index_of_key(dep_key)
                .and_then(|i| old.item_meta(i))
                .map_or("dependent", |m| m.item_name);
            push(&mut html, "<a class=\"blast-pill\" href=\"#", alloc)?;
            push_anchor_id(&mut html, dep_key, alloc)?;
            push(&mut html, "\">", alloc)?;
            push_html_escaped(&mut html, label, alloc)?;
            push(&mut html, "</a> ", alloc)?;
        }
        push(&mut html, "</div>\n", alloc)?;
    }
    for &k in diff.surface_changed() {
        if let Some(u) = new_model.unit_for_key(k) {
            render_unit_card(new, new_model, u, opts, &mut html, alloc)?;
        }
    }
    push(&mut html, "</section>\n", alloc)?;

    // Section 3: Added & Removed.
    if !diff.added().is_empty() {
        push(&mut html, "<section class=\"diff-section\" id=\"sec-added\"><h2>Added</h2>\n", alloc)?;
        for &k in diff.added() {
            if let Some(u) = new_model.unit_for_key(k) {
                render_unit_card(new, new_model, u, opts, &mut html, alloc)?;
            }
        }
        push(&mut html, "</section>\n", alloc)?;
    }
    if !diff.removed().is_empty() {
        push(&mut html, "<section class=\"diff-section\" id=\"sec-removed\"><h2>Removed</h2>\n", alloc)?;
        for &k in diff.removed() {
            if let Some(u) = old_model.unit_for_key(k) {
                render_unit_card(old, old_model, u, opts, &mut html, alloc)?;
            }
        }
        push(&mut html, "</section>\n", alloc)?;
    }

    push(&mut html, "</main>\n", alloc)?;
    if opts.include_rust_toggle {
        push(&mut html, READER_JS, alloc)?;
    }
    push(&mut html, "</body>\n</html>\n", alloc)?;
    Ok(LinearGuard::dismiss(html))
}

fn render_unit_card<'id, A: Allocator>(
    snapshot: &TypedSnapshot<'id>,
    model: &RubyProjectionModel<'id>,
    unit: &RubyUnit<'id>,
    opts: &ProjectionOpts,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let mut anchor = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    push_anchor_id(&mut anchor, unit.primary_key, alloc)?;

    let mut eff_label = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    unit.meta.effects.push_label(&mut eff_label, alloc)?;

    let mut node_hex = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    push_hex_bytes(&mut node_hex, unit.meta.node_digest.as_bytes(), alloc)?;

    // Card wrapper carrying structured `data-*` hover attributes!
    push(out, "<article class=\"item-card\" id=\"", alloc)?;
    push(out, anchor.as_str(), alloc)?;
    push(out, "\" data-rust-type=\"", alloc)?;
    push_html_escaped(out, unit.meta.rust_signature(), alloc)?;
    push(out, "\" data-effects=\"", alloc)?;
    push_html_escaped(out, eff_label.as_str(), alloc)?;
    push(out, "\" data-capabilities=\"", alloc)?;
    push_html_escaped(out, unit.meta.hidden_capabilities(), alloc)?;
    push(out, "\" data-node-digest=\"", alloc)?;
    push(out, node_hex.as_str(), alloc)?;
    push(out, "\">\n", alloc)?;

    // Header: Name, module path, EffectSet badge, BZAT01 badge, per-item Ruby <-> Rust toggle!
    push(out, "<div class=\"card-head\"><div><span class=\"card-title\">", alloc)?;
    push_html_escaped(out, unit.meta.ruby_name(), alloc)?;
    push(out, "</span> <span class=\"mod-tag\">", alloc)?;
    push_html_escaped(out, unit.meta.module_path(), alloc)?;
    push(out, "</span></div><div>", alloc)?;
    push(out, "<span class=\"badge badge-effect\">", alloc)?;
    push_html_escaped(out, eff_label.as_str(), alloc)?;
    push(out, "</span> ", alloc)?;
    if opts.include_attestations {
        push_attestation_badge(out, unit.meta.attestation, alloc)?;
        push(out, " ", alloc)?;
    }
    if opts.include_rust_toggle {
        push(out, "<button class=\"toggle-btn\" type=\"button\" data-toggle-item=\"", alloc)?;
        push(out, anchor.as_str(), alloc)?;
        push(out, "\">Full Rust</button>", alloc)?;
    }
    push(out, "</div></div>\n", alloc)?;

    // Ruby view + hidden Full Rust view (toggled instantaneously!).
    push(out, "<pre class=\"code-pane view-ruby\"><code>", alloc)?;
    push_html_escaped(out, unit.ruby_code.as_str(), alloc)?;
    push(out, "</code></pre>\n", alloc)?;
    if opts.include_rust_toggle {
        push(out, "<pre class=\"code-pane view-rust\"><code>", alloc)?;
        push_html_escaped(out, unit.rust_code.as_str(), alloc)?;
        push(out, "</code></pre>\n", alloc)?;
    }

    // Clickable `MerkleEdge` jump anchors (callers, callees, trait impls, type refs)!
    render_merkle_edge_anchors(snapshot, model, unit, out, alloc)?;

    // Rich hover popover showing elided Rust ceremony, EffectSet, NodeDigest & BZAT01 status!
    push(out, "<details class=\"hover-popover\"><summary>Rust Type, Effects &amp; Hidden Ceremony</summary><div class=\"meta-grid\">\n", alloc)?;
    push_meta_row(out, "Rust Signature", unit.meta.rust_signature(), alloc)?;
    push_meta_row(out, "EffectSet", eff_label.as_str(), alloc)?;
    if !unit.meta.visibility().is_empty() {
        push_meta_row(out, "Visibility", unit.meta.visibility(), alloc)?;
    }
    if !unit.meta.hidden_lifetimes().is_empty() {
        push_meta_row(out, "Hidden Lifetimes", unit.meta.hidden_lifetimes(), alloc)?;
    }
    if !unit.meta.hidden_capabilities().is_empty() {
        push_meta_row(out, "Hidden Caps", unit.meta.hidden_capabilities(), alloc)?;
    }
    if !unit.meta.hidden_where_bounds().is_empty() {
        push_meta_row(out, "Where Bounds", unit.meta.hidden_where_bounds(), alloc)?;
    }
    push_meta_row(out, "NodeDigest", node_hex.as_str(), alloc)?;
    push(out, "</div></details>\n</article>\n", alloc)?;
    Ok(())
}

fn render_merkle_edge_anchors<'id, A: Allocator>(
    snapshot: &TypedSnapshot<'id>,
    model: &RubyProjectionModel<'id>,
    unit: &RubyUnit<'id>,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let mut callers = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, (ItemKey, EdgeKind)>| v.free(alloc),
    );
    let mut callees = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, (ItemKey, EdgeKind)>| v.free(alloc),
    );

    for &mk in unit.member_keys.as_slice() {
        if let Ok(usages) = snapshot.usages(mk, 1, alloc) {
            let usages = LinearGuard::new(usages, move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc));
            for h in usages.as_slice() {
                let target_anchor = model.unit_for_key(h.key).map_or(h.key, |u| u.primary_key);
                if target_anchor != unit.primary_key
                    && !callers.as_slice().iter().any(|&(k, _)| k == target_anchor)
                {
                    callers
                        .try_push(alloc, (target_anchor, h.edge_kind))
                        .map_err(|_| ProjectError::AllocFailure)?;
                }
            }
        }
        if let Ok(deps) = snapshot.deps(mk, 1, alloc) {
            let deps = LinearGuard::new(deps, move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc));
            for h in deps.as_slice() {
                let target_anchor = model.unit_for_key(h.key).map_or(h.key, |u| u.primary_key);
                if target_anchor != unit.primary_key
                    && !callees.as_slice().iter().any(|&(k, _)| k == target_anchor)
                {
                    callees
                        .try_push(alloc, (target_anchor, h.edge_kind))
                        .map_err(|_| ProjectError::AllocFailure)?;
                }
            }
        }
    }

    if callers.is_empty() && callees.is_empty() {
        return Ok(());
    }

    push(out, "<div class=\"edges-bar\">", alloc)?;
    for &(ck, ek) in callers.as_slice() {
        let name = model.unit_for_key(ck).map_or("caller", |u| u.meta.ruby_name());
        push(out, "<a class=\"edge-pill\" href=\"#", alloc)?;
        push_anchor_id(out, ck, alloc)?;
        push(out, "\">&larr; ", alloc)?;
        push(out, edge_kind_label(ek), alloc)?;
        push(out, ": ", alloc)?;
        push_html_escaped(out, name, alloc)?;
        push(out, "</a>", alloc)?;
    }
    for &(dk, ek) in callees.as_slice() {
        let name = model.unit_for_key(dk).map_or("callee", |u| u.meta.ruby_name());
        push(out, "<a class=\"edge-pill\" href=\"#", alloc)?;
        push_anchor_id(out, dk, alloc)?;
        push(out, "\">&rarr; ", alloc)?;
        push(out, edge_kind_label(ek), alloc)?;
        push(out, ": ", alloc)?;
        push_html_escaped(out, name, alloc)?;
        push(out, "</a>", alloc)?;
    }
    push(out, "</div>\n", alloc)?;
    Ok(())
}

#[inline]
fn edge_kind_label(ek: EdgeKind) -> &'static str {
    match ek {
        EdgeKind::Call => "call",
        EdgeKind::TypeRef => "type",
        EdgeKind::TraitBound => "trait",
        EdgeKind::ImplTarget => "impl",
        EdgeKind::ConstRef => "const",
        EdgeKind::MacroUse => "macro",
        EdgeKind::ModuleChild => "mod",
    }
}

fn push_attestation_badge<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    verdict: Option<CommandVerdict>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    match verdict {
        Some(CommandVerdict::Pass) => {
            push(out, "<span class=\"badge badge-pass\">BZAT01 PASS</span>", alloc)
        }
        Some(CommandVerdict::Fail) => {
            push(out, "<span class=\"badge badge-fail\">BZAT01 FAIL</span>", alloc)
        }
        Some(CommandVerdict::Partial) => {
            push(out, "<span class=\"badge badge-partial\">BZAT01 PARTIAL</span>", alloc)
        }
        None => Ok(()),
    }
}

fn push_attestation_delta_pill<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    delta: AttestationDelta,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let label = match delta {
        AttestationDelta::Unchanged(Some(_)) => "Attestation: Unchanged (Signed)",
        AttestationDelta::Unchanged(None) => "Attestation: None",
        AttestationDelta::Added(_) => "Attestation: Added",
        AttestationDelta::Removed(_) => "Attestation: Removed",
        AttestationDelta::Changed { .. } => "Attestation: Updated",
    };
    push(out, "<span class=\"badge badge-pass\">", alloc)?;
    push(out, label, alloc)?;
    push(out, "</span>", alloc)
}

fn push_count_pill<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    class_name: &str,
    label: &str,
    count: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    push(out, "<span class=\"", alloc)?;
    push(out, class_name, alloc)?;
    push(out, "\">", alloc)?;
    push(out, label, alloc)?;
    push(out, ": ", alloc)?;
    push_usize_dec(out, count, alloc)?;
    push(out, "</span>", alloc)
}

fn push_meta_row<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    label: &str,
    value: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    push(out, "<div><strong>", alloc)?;
    push_html_escaped(out, label, alloc)?;
    push(out, "</strong></div><div>", alloc)?;
    push_html_escaped(out, value, alloc)?;
    push(out, "</div>\n", alloc)
}

/// Deterministic HTML anchor id `item-<first 16 hex chars of ItemKey>`.
pub fn push_anchor_id<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    key: ItemKey,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    push(out, "item-", alloc)?;
    push_hex_bytes(out, &key.0.0[..8], alloc)
}

fn push_hex_bytes<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for &b in bytes {
        out.try_push(alloc, HEX[(b >> 4) as usize] as char).map_err(|_| ProjectError::AllocFailure)?;
        out.try_push(alloc, HEX[(b & 0x0f) as usize] as char).map_err(|_| ProjectError::AllocFailure)?;
    }
    Ok(())
}

fn push_usize_dec<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    mut n: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    if n == 0 {
        out.try_push(alloc, '0').map_err(|_| ProjectError::AllocFailure)?;
        return Ok(());
    }
    let mut buf = [0u8; 20];
    let mut len = 0usize;
    while n > 0 {
        buf[len] = b'0' + (n % 10) as u8;
        n /= 10;
        len += 1;
    }
    while len > 0 {
        len -= 1;
        out.try_push(alloc, buf[len] as char).map_err(|_| ProjectError::AllocFailure)?;
    }
    Ok(())
}

/// Escapes HTML special characters (`&`, `<`, `>`, `"`, `'`) into `out`.
pub fn push_html_escaped<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    s: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    for ch in s.chars() {
        match ch {
            '&' => push(out, "&amp;", alloc)?,
            '<' => push(out, "&lt;", alloc)?,
            '>' => push(out, "&gt;", alloc)?,
            '"' => push(out, "&quot;", alloc)?,
            '\'' => push(out, "&#39;", alloc)?,
            other => out.try_push(alloc, other).map_err(|_| ProjectError::AllocFailure)?,
        }
    }
    Ok(())
}

#[inline]
fn push<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    s: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    out.try_push_str(alloc, s).map_err(|_| ProjectError::AllocFailure)
}
