//! Direct polyhedral B-Rep CAD kernel (`#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`,
//! zero external deps, explicit `Alloc<'_>`, `blaze_units::Length`, bit-deterministic).
//!
//! - [`mesh`]: `f64` n-gon [`PolyMesh`] with persistent topological lineage (`LineageId`, `FaceTag`,
//!   `OpId`, `MatId`), on-demand deterministic [`EdgeAdjacency`], exact [`PolyInvariants`], lossless
//!   triangulation into [`blaze_cad_mesh::Soup`] / [`Verified`](blaze_cad_mesh::Verified), and
//!   exact-plane primitives (`box_poly`, `cylinder_poly`, `cone_poly`, `prism_poly`, `extrude_polygon_2d`).
//! - [`selector`]: Composable zero-alloc [`FaceSelector`] & [`EdgeSelector`] algebra with iterative evaluation.
//! - [`ops`]: Direct B-Rep modeling operations (`extrude_faces`, `inset_faces`, `bevel_edges`,
//!   crease-aware Catmull-Clark `subsurf`, `bisect_mesh`, trilinear `deform_lattice`).
//! - [`boolean`]: BVH-localized mesh-arrangement CSG booleans (`union`, `difference`, `intersection`).

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes, default_field_values)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod boolean;
pub mod mesh;
pub mod ops;
pub mod selector;
mod vec3;

#[cfg(test)]
mod tests;

use blaze_cad_mesh::{Defect, WeldError};
use blaze_own::AllocFailure;

pub use boolean::{BoolOp, boolean_op, difference, intersection, union};
pub use mesh::{
    EdgeAdjacency, FaceMeta, FaceTag, HalfEdge, LineageId, MatId, OpId, PolyEdge, PolyInvariants, PolyMesh,
    SoupBuffers, box_poly, cone_poly, cylinder_poly, extrude_polygon_2d, prism_poly,
};
pub use ops::{
    EdgeCrease, bevel_edges, bisect_mesh, creases_from_selector, deform_lattice, extrude_faces, identity_lattice,
    inset_faces, subsurf,
};
pub use selector::{Axis, EdgeSelector, FaceSelector, count_selected_faces, select_edges, select_faces};

/// Typed error returned by every operation in `blaze-cad-poly`.
#[derive(Clone, Copy, PartialEq)]
pub enum PolyError {
    Alloc(AllocFailure),
    InvalidParameter,
    LineageExhausted,
    OperationExhausted,
    NonFiniteCoordinate,
    InvalidVertexIndex,
    DegenerateFace,
    NonManifoldEdge,
    NonManifoldVertex,
    InsetTooLarge,
    InvertedLattice,
    SelectorDepthExceeded,
    Weld(WeldError),
    Verify(Defect),
}

impl From<AllocFailure> for PolyError {
    #[inline]
    fn from(e: AllocFailure) -> Self {
        PolyError::Alloc(e)
    }
}
