//! A plain-text summary: one line per part, in scene order, fields separated by a tab:
//!
//! ```text
//! "name"  parent="name"|-  triangles=N  vertices=N  roles=a,b  mass=x|-  lods=N
//! ```
//!
//! Names are quoted and escaped as Rust strings are (blaze-text's `escaped`), so a tab or a
//! newline in a name cannot break the line; a role past the scene's materials is written `#id`;
//! the mass is the shortest form that reads back as the same `f64`; every line ends in `\n`.
//! Written with blaze-text, never `core::fmt`.

#![blaze::sans_io]

use blaze_int::idx;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, LinearGuard, cap::Vec};
use blaze_text::Writes;

use crate::plant::SummaryPlant;
use crate::scene::Scene;
use crate::sink::Bytes;

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct SummaryOpts<'a, 's> {
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SummaryError {
    /// A parent that is not an earlier part.
    ParentOrder { part: usize, parent: u32 },
    NonFiniteMass { part: usize },
    Alloc(AllocFailure),
}

impl From<AllocFailure> for SummaryError {
    fn from(e: AllocFailure) -> Self {
        Self::Alloc(e)
    }
}

/// The summary as UTF-8 text in `opts.alloc`.
pub fn summary<'a>(scene: &Scene<'_>, opts: SummaryOpts<'a, '_>) -> Result<Vec<u8>, SummaryError> {
    summary_planted(scene, opts, NoPlant)
}

/// [`summary`] with a planted bug, for the tests' controls.
pub fn summary_planted<'a>(
    scene: &Scene<'_>,
    opts: SummaryOpts<'a, '_>,
    plant: impl Planted<SummaryPlant>,
) -> Result<Vec<u8>, SummaryError> {
    let mut bytes = crate::work_vec(0, opts.alloc)?;
    let mut out = Bytes::new(&mut bytes, opts.alloc);
    let mut roles = crate::work_vec::<u32>(0, opts.scratch)?;
    for (i, part) in scene.parts.iter().enumerate() {
        let parent = match part.parent {
            Some(p) => Some(
                scene.parts.get(idx(p)).filter(|_| idx(p) < i)
                    .ok_or(SummaryError::ParentOrder { part: i, parent: p })?,
            ),
            None => None,
        };
        if part.mesh.is_none() && plant.has(SummaryPlant::SkipGroups) {
            continue;
        }
        out.escaped(part.name);
        out.str("\tparent=");
        match parent {
            Some(p) => {
                out.escaped(p.name);
            }
            None => {
                out.str("-");
            }
        }
        let (triangles, vertices) = match &part.mesh {
            Some(view) => (view.triangle_count(), view.vertex_count()),
            None => (0, 0),
        };
        out.str("\ttriangles=").int(triangles).str("\tvertices=").int(vertices).str("\troles=");
        roles.clear();
        if let Some(view) = &part.mesh {
            for role in view.roles() {
                with alloc = opts.scratch { roles.try_push(role.0).map_err(|r| r.why)? };
            }
        }
        roles.sort_unstable();
        roles.dedup();
        for (k, &role) in roles.iter().enumerate() {
            if k > 0 {
                out.str(",");
            }
            match scene.materials.get(idx(role)) {
                Some(m) => {
                    // Reserve the empty field for no roles and #id for a missing material.
                    if m.name.is_empty()
                        || m.name.starts_with('#')
                        || m.name.chars().any(|c| c.is_control() || matches!(c, ',' | '"' | '\\'))
                    {
                        out.escaped(m.name);
                    } else {
                        out.str(m.name);
                    }
                }
                None => {
                    out.str("#").int(role);
                }
            }
        }
        out.str("\tmass=");
        match part.mass {
            Some(m) => {
                if !m.mass.is_finite() {
                    return Err(SummaryError::NonFiniteMass { part: i });
                }
                out.float(m.mass);
            }
            None => {
                out.str("-");
            }
        }
        out.str("\tlods=").int(part.lods.len()).str("\n");
    }
    out.finish().map_err(SummaryError::Alloc)?;
    Ok(LinearGuard::dismiss(bytes))
}
