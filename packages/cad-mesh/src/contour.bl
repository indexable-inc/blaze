//! THE MESHER (D183): a field tape (blaze-cad-field) to a closed, oriented, VERIFIED triangle
//! mesh, on an ADAPTIVE octree whose cells stop where the surface in them is flat enough, made in
//! PIECES a cache can keep.
//!
//! # The grid
//!
//! Every cell is a cube on ONE absolute dyadic grid of nanometres: the cell at shift `j` and
//! index `i` is `[i 2^j, (i + 1) 2^j]` nm on each axis. The grid never moves with the model, so
//! a far edit changes no cell's box, and every tolerance uses the same cells (only where the
//! walk stops differs).
//!
//! - LEAF: the largest power of two of nanometres at most half the tolerance (`leaf ≤ t/2`), so
//!   every tolerance of one octave meshes to the same bytes and shares pieces. The finest cell.
//! - FEATURE: [`MeshOpts::feature`] rounded down to a power of two (between the leaf and the
//!   piece): the largest cell a surface may stop in.
//! - PIECE: the cells of side [`MeshOpts::piece`] (rounded down to a power of two, at least two
//!   leaves): the unit that is keyed, cached and recomputed.
//! - ROOTS: the cells of the least shift whose side covers the tape's box grown by a leaf; at
//!   most two per axis. From the roots down to pieces a cell is kept when `eval_box` of the root
//!   tape over it does not exclude zero.
//!
//! # Where the walk stops (the residual test)
//!
//! Within a piece the walk goes down from the piece's cell. A cell `eval_box` excludes is empty or
//! full and stops at once, with its subtree. A cell of side `s` the surface may cross STOPS when it
//! is a leaf, or when all of these hold, and SPLITS into its eight children otherwise:
//!
//! 1. `s` is at most the feature side;
//! 2. ONE SHEET: on the 3×3×3 lattice of samples at half-side spacing, each of the 12 edges
//!    changes sign at most once along its three samples, each face's eight border samples change
//!    at most twice around (none: its centre agrees), the centre is not an island the border
//!    samples all disagree with, and the crossings of the 12 edges close into exactly one cycle;
//! 3. THE RESIDUAL: with each edge crossing `pᵢ` found to a leaf (below) and its unit normal `nᵢ`
//!    from `eval_grad`, the vertex `x` (the quadric's minimiser, below, clamped into the cell and
//!    moved onto the surface by at most two Newton steps) is within a leaf of every crossing's
//!    tangent plane, `|nᵢ · (x − pᵢ)| ≤ leaf`, and `|f(x)| ≤ leaf`.
//!
//! The residual is the sagitta of the cell's chord: on a surface of curvature radius `R` a cell of
//! side `s` spans an arc of chord up to `√2 s`, whose tangent planes miss a common point by about
//! `s²/(4R)`. So a flat face stops at the feature side whatever the tolerance; a curved one at
//! `s ≈ √(2 R T)` with `T = 2 leaf`; a crease or a corner stops as soon as the cell is one sheet
//! (the planes meet at a point, residual zero); only ROUNDS (small `R`) and THIN FEATURES (two
//! sheets in one cell) go deep. What can be missed: a closed feature that fits between the lattice
//! samples of a cell that stopped above the leaf, so smaller than half the feature side on every
//! axis. That is the trade [`MeshOpts::feature`] names; at the feature side equal to the leaf the
//! walk is the uniform one and misses nothing larger than a leaf.
//!
//! # How many triangles (the expected count, from geometry)
//!
//! A chord error `t` on a circle of radius `R` gives segments of angle `θ = 2 acos(1 − t/R)`,
//! chords `2 √(2Rt − t²) ≈ √(8Rt)`: the IDEAL (anisotropic) mesh of a cylinder of radius `R` has
//! `⌈2π/θ⌉` segments around, `4⌈2π/θ⌉ − 4` triangles, its sides and caps. The octree cannot
//! stretch its cells along the straight direction; it crosses about `(|n_x| + |n_y| + |n_z|) A/s²`
//! cells of side `s` for a surface of area `A` and normal `n` (`4/π` on average around a cylinder,
//! 1 for a face along an axis), and a cell's fan has as many triangles as its border has crossings
//! and facet points: 3 to 6 for a plane through a cube, about 6 counting the splits finer
//! neighbours add. So the OCTREE COUNT is `N ≈ 6 k A / s²` with `s` the power of two at most
//! `min(piece, feature, √(2 R T))`; [`crate::decimate`] at the same tolerance takes it toward the
//! ideal, and blaze-cad's export runs it by default. The tests hold a cylinder within four times
//! `N` and a box's count independent of the tolerance (the planted uniform walk breaks the first).
//!
//! The hull section of blaze-cad's example at `t = 1 mm`: leaf `2^18` nm (0.262 mm), `T` 0.524 mm,
//! `√(2·300·0.524) = 17.7` mm, so every face stops at the feature side, `2^23` nm (8.39 mm, 70.4
//! mm² a cell), except the rounds (the opening's `r = 25` mm at 4.19 mm, the cover's `r = 10` mm at
//! 2.10 mm). Skin: 1.11 m² curved (`k = 4/π`) and 0.03 m² flat, about 20,500 cells, 1.2·10⁵
//! triangles (the uniform walk made 4.2·10⁷). Frames: 0.48 m² weighted, about 4·10⁴ (1.4·10⁷).
//! Deck: 0.64 m², about 5.5·10⁴ (1.87·10⁷). Cover: 0.145 m² and 0.015 m² of rounds at 2.1 mm,
//! about 3·10⁴ (3.7·10⁶). The ideal at 1 mm (`θ = 9.4°` at `R = 300`): about 160, 590, 130 and 200.
//!
//! # Contouring: manifold by construction
//!
//! A corner is INSIDE when its value is below zero (zero is outside). Contouring reads only the
//! tree's stopped cells, never a fixed resolution, and no 2:1 balance is needed for it to be
//! crack-free:
//!
//! - FACETS. Two stopped cells that share part of a face share a FACET: the face of the smaller
//!   one (either, when equal). A cell's faces are cut into the facets of the cells across them.
//! - BORDERS. A facet's border is walked counter-clockwise about `+k` (`k` its normal axis), with
//!   every corner of every stopped cell that lies on it: the corners of all the cells around each
//!   border line, found by point location in the tree. So every segment between two border points
//!   is one segment of the grid, the same for every facet that has it: no T-junction can form.
//! - CROSSINGS. On each grid segment whose ends differ, one crossing: regula falsi with a
//!   half-leaf squeeze, then bisection, to a bracket of at most a leaf, its linear interpolation
//!   kept an eighth of a leaf from both ends. A function of the segment alone.
//! - SEGMENTS. On each facet, each inside arc of the border, from the crossing where the walk
//!   enters the inside (ENTRY) to the next (EXIT), is cut off by one segment: ENTRY to EXIT for the
//!   cell the facet is the high face of, EXIT to ENTRY for the other. A facet with one segment
//!   whose two tangent lines (the normals projected into the facet) meet at an angle of 30° or
//!   more, inside the facet, more than half a leaf off the chord and where `|f| ≤ leaf/2` gets
//!   that meeting point as a FACET POINT in its segment: a crease crossing the facet is kept.
//! - CYCLES. A cell's segments chain into cycles: each crossing on its border lies on one grid
//!   segment, which lies on exactly two of its facets, and is left once and entered once. A cycle
//!   of two points cuts nothing off and is dropped; each other cycle is a fan from one CENTRE.
//! - CENTRES. A cell with one cycle: the quadric's minimiser over its crossings; with several:
//!   each cycle's mean; either clamped into the cell shrunk by an eighth of a leaf, then moved
//!   toward the surface by at most two Newton steps (clamped, kept only when `|f|` drops).
//!
//! Why that is a closed 2-manifold: every segment is in the two cells sharing its facet, once each
//! way, so every edge of a fan's rim is in two triangles of opposite directions; every crossing is
//! entered and left once in each cell around its grid segment, so its triangles form one fan; a
//! centre's triangles are its cycle's fan. Every triangle is a centre and two points of one facet,
//! and the centre is at least an eighth of a leaf off that facet's plane, so none is degenerate;
//! crossings are a quarter leaf apart, facet points an eighth of a leaf inside their facet, centres
//! an eighth of a leaf inside their cell, and f32 keeps an eighth of a leaf ([`MeshError::TooFine`]),
//! so welding by exact position joins exactly the copies of one vertex. The argument is the
//! design; the PROOF of each result is the verifier, which runs on every mesh this module returns
//! ([`Meshed::verified`]).
//!
//! # The vertex: the quadric's minimiser
//!
//! `Σ (nᵢ · (x − pᵢ))²` over the crossings, solved about their mean `m` by the eigenvectors of
//! `Σ nᵢ nᵢᵀ` (Jacobi, a fixed order): directions whose eigenvalue is below [`QEF_RANK_CUT`] of the
//! largest are left at the mean. So a flat patch's vertex is its mean moved onto its plane, a
//! crease's is on the crease nearest the mean, and a corner's is the corner.
//!
//! # Seams are bit-identical by construction
//!
//! A piece is meshed from the ROOT tape simplified over the piece grown by one leaf (`simplify`
//! is bit-exact inside its box). Every number on a piece's boundary (a corner's value, a crossing,
//! its normal, a facet point) is a function of the boundary segment or facet alone, computed by
//! `eval_point` and `eval_grad` at the same points in the same order by both pieces, and the
//! borders' corners come from the trees of both. Each cell belongs to one piece and emits its own
//! fans, so each triangle is made exactly once, and the stitch is `weld` by exact position.
//!
//! # Records (D183: a record earns its place)
//!
//! | thing | kept as | key | cost to make | size |
//! |---|---|---|---|---|
//! | the skeleton (roots down to pieces) | RECOMPUTED every run | — | one `eval_box` of the root tape per kept cell above the pieces: about `8/7 × pieces` boxes | a list of cell indices |
//! | a piece's tree (its stopped and split cells) | the session's [`PieceCache`] | [`RegionKey`] with `around` zero: the region's tape, box, leaf, feature, schema | per cell looked at one `eval_box`; per cell tested 27 points, its crossings and normals, a 3×3 eigensolve | 32 bytes a cell |
//! | a piece's triangles | the session's [`PieceCache`]; to disk only at a checkpoint (commit, a passed check, an export) | [`RegionKey`]: the tree's key and `around`, the 26 neighbours' tape digests (their trees cut its facets) | per stopped cell: its facets' borders, a point per border corner, a crossing and a gradient per crossing, a centre | 36 bytes a triangle, about 6 a stopped cell |
//! | the welded, verified mesh and its levels of detail | CHECKPOINT only (an export or a passed check writes it): rebuilt from pieces by a weld, a sort over its corners | the model's key and the tolerance | a weld and a verify: `O(T log T)` | 12 bytes a vertex, 12 a triangle |
//!
//! Whether a piece or a tree came from the cache never changes a byte of the result: the tests
//! hold the cached mesh equal to a from-scratch one, digest for digest.
//!
//! # What the key covers (rule 21)
//!
//! The tape digest covers every instruction and constant of the region's field (its `Detail`
//! too, which the caller compiled it at); the box is the piece's; `leaf_nm` and `feature_nm` are
//! the tolerance and the feature side as the grid sees them; `around` covers the neighbours whose
//! trees cut the piece's border; `schema` is [`CONTOUR_SCHEMA`], raised whenever a rule above
//! changes. The halo (one leaf) is a function of the leaf and the box. Nothing of the machine is
//! in it.

#![blaze::sans_io]

use blaze_blake3::Hasher;
use blaze_cad_field::{
    CadError, CadPlant, CompileError, CompileOpts, Digest, EvalError, Exact, Graph, GridOpts, Lanes, Node, Points, Scratch, Solid, Tape,
    compile, eval_box_with, eval_grad, eval_grads, eval_point, eval_points, simplify,
};
use blaze_math::{Aabb3, Interval, Vec3};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, DropWith, cap::{BTreeMap, Vec}, replace_linear};
use blaze_units::Length;

use crate::{MeshLimits, item, slot};
use crate::check::{CheckOpts, CheckedMesh, Defect, Verified};
use crate::feature::FeatureZone;
use crate::geom::{D3, M3, P3, add, dot, length_up, narrow, scale, sub, unit};
use crate::ids::{MaterialRole, PartId};
use crate::mesh::Mesh;
use crate::plant::{ContourPlant, RedistancePlant};
use crate::vecs::{V, extend, filled, push};
use crate::weld::{Soup, Twins, WeldError, WeldOpts, weld};

/// The version of the rules above, held in every [`RegionKey`]: raised when a rule changes, so a
/// piece made by older rules is never read as a newer one's.
pub const CONTOUR_SCHEMA: u32 = 3;

/// The quadric's rank cut: an eigendirection of `Σ nᵢ nᵢᵀ` whose eigenvalue is below this share of
/// the largest is left at the crossings' mean (normals within about 14° are one plane).
pub const QEF_RANK_CUT: f64 = 1.0 / 32.0;

/// `√3`, a cell's diagonal over its side.
const SQRT_3: f64 = 1.732_050_807_568_877_3;

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct MeshOpts<'a, 's, 'z> {
    /// Where the mesh and its key list live.
    pub alloc: Alloc<'a>,
    /// Where the walk's lists, the region tapes and the soup live.
    pub scratch: Alloc<'s>,
    /// The tolerance: sets the leaf (module documentation). At least 16 nm.
    pub tolerance: Length,
    /// The side of a piece, the unit of caching (rounded down to a power of two of nanometres, at
    /// least two leaves). 2^24 nm is about 17 mm.
    pub piece: Length = Length::nm(1 << 24),
    /// The largest cell a surface may stop in (rounded down to a power of two of nanometres,
    /// between the leaf and the piece): a closed feature smaller than half of it on every axis can
    /// fall between a stopped cell's samples (module documentation). 2^23 nm is about 8.4 mm.
    pub feature: Length = Length::nm(1 << 23),
    /// Optional spatial feature zones that tighten local octree refinement (`feature` and settle
    /// tolerance) only in pieces intersecting those regions, keeping the rest of the part coarse.
    pub zones: &'z [FeatureZone] = &[],
    /// The most cells the walk may look at.
    pub most_cells: u64 = 1 << 28,
    /// The weld's and the verifier's caps.
    pub limits: MeshLimits = MeshLimits::SHIPPED,
}

/// What a piece is keyed by: the README's `RegionKey`, with the tolerance as the leaf it maps to
/// (so every tolerance of one octave shares pieces), the feature side, the neighbours and the
/// rules' version.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RegionKey {
    /// `simplify(root, eval_box(root, piece grown by a leaf)).digest()`.
    pub tape: Digest,
    /// The piece's box, nanometres: low corner then high corner.
    pub cell: [i64; 6],
    /// The leaf's side, nanometres.
    pub leaf_nm: i64,
    /// The feature side, nanometres.
    pub feature_nm: i64,
    /// BLAKE3 of the 26 neighbouring pieces' tape digests (zeros for a piece the walk did not
    /// keep), in `z`, `y`, `x` order: their trees cut this piece's border. Zero in a tree's key.
    pub around: Digest,
    pub schema: u32,
}

/// What a run did, in work units, not time (D183).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct MeshStats {
    /// `eval_box` calls: cells looked at.
    pub boxes: u64,
    /// Stopped cells the surface may cross, in recomputed pieces: the cells contoured.
    pub leaves: u64,
    /// Points evaluated.
    pub points: u64,
    /// Gradients evaluated.
    pub grads: u64,
    /// Instructions run: each evaluation's tape length, summed.
    pub work: u64,
    pub pieces: u32,
    /// Pieces whose triangles were made in this run.
    pub recomputed: u32,
    /// Pieces whose triangles were read from the cache.
    pub reused: u32,
    /// Pieces whose tree was read from the cache.
    pub trees_reused: u32,
    /// Made pieces or trees the cache had no room for.
    pub not_stored: u32,
    /// Triangles in the result.
    pub triangles: u32,
}

fn count_evals(count: &mut u64, work: &mut u64, n: u64, instrs: u64) -> Result<(), MeshError> {
    let cost = n.checked_mul(instrs).ok_or(MeshError::OutOfRange)?;
    *work = (*work).checked_add(cost).ok_or(MeshError::OutOfRange)?;
    *count = (*count).checked_add(n).ok_or(MeshError::OutOfRange)?;
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum MeshError {
    /// A tolerance below 16 nm (a leaf must hold an eighth of itself in whole nanometres).
    BadTolerance { tolerance: Length },
    /// A piece side that is not positive.
    BadPiece { piece: Length },
    /// A feature side that is not positive.
    BadFeature { feature: Length },
    /// The solid's box is empty: there is no surface to mesh.
    Empty,
    /// The solid has no finite box (a half-space not cut off): there is nothing to bound a walk.
    Unbounded,
    /// The solid's box is beyond ±10^9 m, a sample is nonfinite or grid arithmetic exceeded its range.
    OutOfRange,
    /// At this extent f32 positions cannot keep vertices an eighth of a leaf apart: a coarser
    /// tolerance, or a model nearer the origin.
    TooFine { leaf: Length, extent: Length },
    TooManyCells { most: u64 },
    /// A cell's border segments did not close into cycles, or a point its border needs was not
    /// found: a bug here.
    Unpaired { cell: [i64; 3], shift: u32 },
    /// Two cycles of one cell put their centres at one f32 position.
    CoincidentCentres { cell: [i64; 3], shift: u32 },
    Compile(CompileError),
    Eval(EvalError),
    Weld(WeldError),
    /// The verifier refused the result (see the module documentation for why it should not).
    Verify(Defect),
    Alloc(AllocFailure),
    /// [`solve_redistance`] was given a solid whose node is not a redistance.
    NotRedistance,
    /// [`solve_redistance`] requires a positive step and a positive band.
    BadGrid { step: Length, band: Length },
    Graph(CadError),
    TooManyGridValues { values: u64, most: u64 },
}

/// The mesh, its proof and its stated bounds.
#[derive(Debug)]
#[non_exhaustive]
pub struct Meshed<'a> {
    pub mesh: Mesh<'a>,
    original: CheckedMesh<'a>,
    /// THE f32 QUANTISATION, stated: positions are f32 metres, each rounded to nearest from the
    /// f64 vertex, so each is within half an f32 step at the model's largest coordinate, at most
    /// this (rounded up to the nanometre).
    pub quantum: Length,
    /// Every vertex `v` has `|f(v)|` at most this. The f64 crossings are within a leaf of a sign
    /// change along their segment and a leaf cell's centre within the leaf's diagonal of the
    /// surface, so for a 1-Lipschitz field they are under `√3 leaf`; facet points were taken only
    /// where `|f| ≤ leaf/2`; every centre's `|f|` is measured and the largest kept. The bound is
    /// the larger of `√3 leaf` and that largest, plus two quanta (the f32 rounding moves a vertex
    /// by at most `√3` quanta). For a field that is a distance it is a distance bound.
    pub vertex_bound: Length,
    /// Every piece's key, in the canonical order, and whether this run made its triangles.
    keys: V<'a, (RegionKey, bool)>,
    pub stats: MeshStats,
}

impl Meshed<'_> {
    /// Piece keys in canonical order and whether the run recomputed each piece.
    pub fn keys(&self) -> &[(RegionKey, bool)] {
        self.keys.as_slice()
    }

    /// The mesh with its proof, or the original verified geometry if the public mesh
    /// was replaced without verification. Use [`Self::try_verified`] to detect replacement.
    pub fn verified(&self) -> Verified<'_> {
        self.try_verified().unwrap_or_else(|| self.original.verified())
    }

    /// Returns None if the public mesh was replaced with an unverified mesh.
    pub fn try_verified(&self) -> Option<Verified<'_>> {
        self.mesh.bound_verification()
    }
}

/// A cell of the grid: its shift and its index at that shift.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Cell {
    shift: u32,
    i: [i64; 3],
}

/// A cell of a piece's tree: split into its children, or stopped (and possibly crossed).
#[derive(Clone, Copy, Debug)]
struct TreeCell {
    i: [i64; 3],
    shift: u32,
    split: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<TreeCell>() == 32);

impl TreeCell {
    fn cell(self) -> Cell {
        Cell { shift: self.shift, i: self.i }
    }
}

/// Append-only piece data with logarithmic key lookup and insertion. The row limit
/// also bounds the number of keys, including pieces with no surface triangles.
#[blaze::linear]
struct PieceTable<T, M> {
    spans: BTreeMap<RegionKey, (core::ops::Range<usize>, M)>,
    rows: Vec<T>,
    limit: usize,
}

impl<T, M> DropWith<Alloc<'_>> for PieceTable<T, M> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.spans.drop_with(alloc);
        self.rows.drop_with(alloc);
    }
}

impl<T: Copy, M: Copy> PieceTable<T, M> {
    fn new(limit: u32) -> Self {
        Self {
            spans: BTreeMap::new(),
            rows: Vec::new(),
            limit: blaze_int::idx(limit),
        }
    }

    fn get(&self, key: &RegionKey) -> Option<(&[T], M)> {
        let (range, meta) = self.spans.get(key)?;
        Some((self.rows.get(range.start..range.end)?, *meta))
    }

    fn put(&mut self, key: RegionKey, rows: &[T], meta: M, alloc: Alloc<'_>) -> Result<bool, AllocFailure> {
        if self.spans.contains_key(&key) {
            return Ok(true);
        }
        let full = self.spans.len() >= self.limit;
        let start = self.rows.len();
        let Some(end) = start.checked_add(rows.len()) else { return Ok(false) };
        if full || end > self.limit {
            return Ok(false);
        }
        // Roll back the unpublished rows if indexing them fails.
        with alloc = alloc { self.rows.try_extend_from_slice(rows) }?;
        let inserted = with alloc = alloc { self.spans.try_insert(key, (start..end, meta)) };
        if let Err(refused) = inserted {
            self.rows.truncate(start);
            return Err(refused.why);
        }
        Ok(true)
    }
}

/// The session's piece cache: bounded, read in place, sorted by key (no hash order anywhere).
/// Two tables: each piece's tree under its own key (`around` zero), and each piece's triangles
/// under its full key. What does not fit under its cap is not kept, and that is counted; it never
/// changes a result.
pub struct PieceCache<'c> {
    alloc: Alloc<'c>,
    triangles: PieceTable<[P3; 3], f64>,
    trees: PieceTable<TreeCell, ()>,
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct PieceCacheOpts<'c> {
    pub alloc: Alloc<'c>,
    /// The most triangles kept (36 bytes each), and the most triangle keys.
    pub most_triangles: u32 = 1 << 24,
    /// The most tree cells kept (32 bytes each), and the most tree keys.
    pub most_cells: u32 = 1 << 24,
}

impl Drop for PieceCache<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.triangles, PieceTable::new(0)).drop_with(self.alloc);
        replace_linear(&mut self.trees, PieceTable::new(0)).drop_with(self.alloc);
    }
}

impl<'c> PieceCache<'c> {
    pub fn new(o: PieceCacheOpts<'c>) -> PieceCache<'c> {
        PieceCache {
            alloc: o.alloc,
            triangles: PieceTable::new(o.most_triangles),
            trees: PieceTable::new(o.most_cells),
        }
    }

    /// How many pieces' triangles are kept.
    pub fn len(&self) -> usize {
        self.triangles.spans.len()
    }

    pub fn is_empty(&self) -> bool {
        self.triangles.spans.is_empty()
    }

    /// The triangles of the piece under `key`, if kept.
    pub fn get(&self, key: &RegionKey) -> Option<&[[P3; 3]]> {
        self.piece(key).map(|(tris, _)| tris)
    }

    fn piece(&self, key: &RegionKey) -> Option<(&[[P3; 3]], f64)> {
        self.triangles.get(key)
    }

    /// Keeps `tris` under `key`; `false` when there is no room under the cap.
    fn put(&mut self, key: RegionKey, tris: &[[P3; 3]], far: f64) -> Result<bool, AllocFailure> {
        self.triangles.put(key, tris, far, self.alloc)
    }

    fn tree(&self, key: &RegionKey) -> Option<&[TreeCell]> {
        self.trees.get(key).map(|(cells, ())| cells)
    }

    fn put_tree(&mut self, key: RegionKey, cells: &[TreeCell]) -> Result<bool, AllocFailure> {
        self.trees.put(key, cells, (), self.alloc)
    }
}

/// Scale-aware dyadic octree grid parameters returned by [`auto_grid`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GridSizing {
    /// Side of a cached octree piece (a power of two of nanometres, at least two leaves).
    pub piece: Length,
    /// Largest cell side a surface may stop in (a power of two of nanometres, between leaf and
    /// piece). Features wider than this on any axis are always hit by the 3×3×3 cell lattice.
    pub feature: Length,
}

/// Choose deterministic, dyadic-grid-aligned [`MeshOpts::piece`] and [`MeshOpts::feature`] sizes
/// from a solid's bounding box `bounds`, target `tolerance`, and optional smallest feature size
/// `min_feature` (such as a window frame, trim, or hole diameter that must never fall between
/// stopped-cell lattice samples).
///
/// Why this matters: [`MeshOpts`]'s legacy fixed defaults (`piece = 16.8 mm`, `feature = 8.4 mm`)
/// subdivide a 6 m flat cabin wall into hundreds of thousands of cells before decimation even runs.
/// Scaling `feature` to the part's extent (while clamping to `min_feature` when specified) keeps
/// flat faces coarse on meter-scale game assets while still refining curved rounds and thin walls
/// down to `leaf <= tolerance / 2` via the QEF residual test.
pub fn auto_grid(bounds: &Aabb3, tolerance: Length, min_feature: Option<Length>) -> GridSizing {
    let tol_nm = tolerance.as_nm().max(16);
    let leaf = floor_log2(tol_nm / 2);
    let leaf_nm = 1i64 << leaf;

    let extent_m = if bounds.is_empty() {
        0.1
    } else {
        let d = bounds.hi - bounds.lo;
        let max_d = d.x.max(d.y).max(d.z);
        if max_d.is_finite() && max_d > 0.0 { max_d } else { 0.1 }
    };
    let extent_nm = crate::geom::trunc_i64((extent_m.min(1e6) * 1e9).max(16.0));

    // Default feature ceiling: ~1/16 of the part's extent, at least 16× tolerance (so flat faces
    // stay coarse on meter-scale assets) and at most 1/4 of the extent or ~1.07 m (2^30 nm).
    let max_feature_cap = (extent_nm / 4).min(1i64 << 30).max(leaf_nm);
    let auto_feature_nm = (extent_nm / 16).max(tol_nm.saturating_mul(16)).clamp(leaf_nm, max_feature_cap);

    // When `min_feature` is stated, cap `feature` so the cell's 3×3×3 half-step lattice (`feature / 2`)
    // samples at least twice across any feature of width `min_feature`.
    let feature_target = match min_feature {
        Some(mf) if mf.as_nm() > 0 => auto_feature_nm.min(mf.as_nm().max(leaf_nm)),
        Some(_) | None => auto_feature_nm,
    };
    let feature_shift = floor_log2(feature_target.max(leaf_nm)).max(leaf);
    // Piece is one octave above `feature` (or at least 4 leaves so a piece holds a compact subtree
    // of cells rather than exploding into tens of thousands of tiny pieces on meter-scale assets).
    let piece_shift = (feature_shift + 1).max(leaf + 2).min(31).max(leaf + 1);
    let feature_shift = feature_shift.min(piece_shift);

    GridSizing { piece: Length::nm(1i64 << piece_shift), feature: Length::nm(1i64 << feature_shift) }
}

/// The mesh of `t`'s solid, every piece made here.
pub fn mesh<'a>(t: &Tape<'_>, o: MeshOpts<'a, '_, '_>) -> Result<Meshed<'a>, MeshError> {
    contour(t, o, None, NoPlant)
}

/// The mesh of `t`'s solid, each piece's tree and triangles read from `cache` when their keys are
/// there, and each made here kept in it. The bytes equal [`mesh`]'s.
pub fn mesh_cached<'a>(t: &Tape<'_>, o: MeshOpts<'a, '_, '_>, cache: &mut PieceCache<'_>) -> Result<Meshed<'a>, MeshError> {
    contour(t, o, Some(cache), NoPlant)
}

/// [`mesh_cached`] with a planted bug, for the tests' controls.
pub fn mesh_planted<'a>(
    t: &Tape<'_>,
    o: MeshOpts<'a, '_, '_>,
    cache: Option<&mut PieceCache<'_>>,
    plant: impl Planted<ContourPlant>,
) -> Result<Meshed<'a>, MeshError> {
    contour(t, o, cache, plant)
}

/// Convert the signed high and unsigned low words exactly, rounding only at the sum.
fn grid_float(value: i64) -> f64 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    f64::from(i32::from_le_bytes([e, f, g, h])) * 4_294_967_296.0 + f64::from(u32::from_le_bytes([a, b, c, d]))
}

// Integer conversions have a single failure mode and no payload.
fn grid_overflow(_: core::num::TryFromIntError) -> MeshError {
    MeshError::OutOfRange
}

fn grid_index(index: usize) -> Result<f64, MeshError> {
    u32::try_from(index).map(f64::from).map_err(grid_overflow)
}

fn eval_count(n: usize) -> Result<u64, MeshError> {
    u64::try_from(n).map_err(grid_overflow)
}

/// Nanometres to metres: THE conversion (blaze-units' `as_m`, blaze-cad-field's `m`).
fn m(nm: i64) -> f64 {
    grid_float(nm) / 1e9
}

/// `⌊log2 x⌋` of a positive `x`.
fn floor_log2(x: i64) -> u32 {
    63u32.saturating_sub(x.leading_zeros())
}

/// `⌈log2 x⌉` of a positive `x`.
fn ceil_log2(x: i64) -> u32 {
    if x <= 1 { 0 } else { floor_log2(x - 1) + 1 }
}

/// The box of the cell at `shift` and index `i`, grown by `grow` nm on every side, in metres.
fn cell_box(i: [i64; 3], shift: u32, grow: i64) -> Aabb3 {
    let lo = i.map(|v| m((v << shift) - grow));
    let hi = i.map(|v| m(((v + 1) << shift) + grow));
    let [lx, ly, lz] = lo;
    let [hx, hy, hz] = hi;
    Aabb3::new(Vec3::new(lx, ly, lz), Vec3::new(hx, hy, hz))
}

/// The cell `[lo, lo + side]` (nm) shrunk by an eighth of a leaf, in metres.
fn shrunk(lo: [i64; 3], side: i64, leaf_nm: i64) -> (D3, D3) {
    let e = leaf_nm / 8;
    (lo.map(|v| m(v + e)), lo.map(|v| m(v + side - e)))
}

/// Whether an interval does not exclude zero (a NaN bound excludes nothing).
fn spans_zero(iv: Interval) -> bool {
    !(iv.lo() > 0.0) && !(iv.hi() < 0.0)
}

fn inside(v: f64) -> bool {
    v < 0.0
}

/// Child `d` (bit 0 x, 1 y, 2 z) of cell `c`, one shift down.
fn child(c: [i64; 3], d: i64) -> [i64; 3] {
    let [x, y, z] = c;
    [2 * x + (d & 1), 2 * y + ((d >> 1) & 1), 2 * z + ((d >> 2) & 1)]
}

/// The 12 edges of a cell by their corners (corner `x + 2y + 4z`): 0..4 along x, 4..8 along y,
/// 8..12 along z, each from its lower corner, lower corners in increasing order.
const EDGES: [(usize, usize); 12] =
    [(0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7)];

/// A face's eight border samples on the 3×3 lattice, counter-clockwise.
const FACE_LOOP: [(usize, usize); 8] = [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1)];

struct Grid {
    leaf: u32,
    piece: u32,
    feature: u32,
}

impl Grid {
    fn leaf_nm(&self) -> i64 {
        1i64 << self.leaf
    }
}

// Cap speculative reservations for caller-supplied zones. Further growth is fallible.
const ZONE_RESERVE: usize = 1 << 16;

/// Preorder median BVH. Each zone occurs once. A rejected subtree advances by
/// exactly its input range length, so a query needs no stack or allocation.
struct ZoneNode {
    bounds: Aabb3,
    count: usize,
    id: usize,
}

fn zone_index<'s>(zones: &[FeatureZone], s: Alloc<'s>) -> Result<V<'s, ZoneNode>, MeshError> {
    let mut nodes = V::try_with_capacity_in(zones.len().min(ZONE_RESERVE), s)?;
    let mut ids = V::try_with_capacity_in(zones.len().min(ZONE_RESERVE), s)?;
    for id in 0..zones.len() {
        push(&mut ids, id)?;
    }
    let mut ranges = V::new_in(s);
    if !zones.is_empty() {
        push(&mut ranges, (0usize, zones.len()))?;
    }
    // Every partition consumes exactly one pivot.
    for _ in 0..zones.len() {
        let Some((lo, hi)) = ranges.pop() else { break };
        let range = ids.as_mut_slice().get_mut(lo..hi).ok_or(MeshError::OutOfRange)?;
        let (&first, rest) = range.split_first().ok_or(MeshError::OutOfRange)?;
        let mut bounds = zones.get(first).ok_or(MeshError::OutOfRange)?.region.aabb();
        for &id in rest {
            bounds = bounds.union(&zones.get(id).ok_or(MeshError::OutOfRange)?.region.aabb());
        }
        let d = bounds.hi - bounds.lo;
        let axis = if d.x >= d.y && d.x >= d.z { 0 } else if d.y >= d.z { 1 } else { 2 };
        let center = |id: usize| {
            let Some(zone) = zones.get(id) else { return f64::INFINITY };
            let b = zone.region.aabb();
            let coord = |p: Vec3| match axis { 0 => p.x, 1 => p.y, _ => p.z };
            coord(b.lo) * 0.5 + coord(b.hi) * 0.5
        };
        let mid = (hi - lo) / 2;
        range.sort_unstable_by(|&a, &b| center(a).total_cmp(&center(b)).then(a.cmp(&b)));
        push(&mut nodes, ZoneNode { bounds, count: hi - lo, id: item(range, mid)? })?;
        let pivot = lo + mid;
        if pivot + 1 < hi {
            push(&mut ranges, (pivot + 1, hi))?;
        }
        if lo < pivot {
            push(&mut ranges, (lo, pivot))?;
        }
    }
    Ok(nodes)
}

fn visit_zones(nodes: &[ZoneNode], zones: &[FeatureZone], query: &Aabb3, mut visit: impl FnMut(usize) -> Result<(), MeshError>) -> Result<(), MeshError> {
    let mut i = 0;
    while i < nodes.len() {
        let node = nodes.get(i).ok_or(MeshError::OutOfRange)?;
        if !crate::feature::FeatureRegion::Box(node.bounds).intersects_aabb(query) {
            i += node.count;
        } else {
            if zones.get(node.id).ok_or(MeshError::OutOfRange)?.region.intersects_aabb(query) {
                visit(node.id)?;
            }
            i += 1;
        }
    }
    Ok(())
}

fn contour<'a>(
    t: &Tape<'_>,
    o: MeshOpts<'a, '_, '_>,
    mut cache: Option<&mut PieceCache<'_>>,
    plant: impl Planted<ContourPlant>,
) -> Result<Meshed<'a>, MeshError> {
    let s = o.scratch;
    let tol = o.tolerance.as_nm();
    if tol < 16 {
        return Err(MeshError::BadTolerance { tolerance: o.tolerance });
    }
    if o.piece.as_nm() < 1 {
        return Err(MeshError::BadPiece { piece: o.piece });
    }
    if o.feature.as_nm() < 1 {
        return Err(MeshError::BadFeature { feature: o.feature });
    }
    let base_leaf = floor_log2(tol / 2);
    // Allow spatial feature zones to refine up to 3 octaves (8×) finer than the part's baseline
    // leaf without letting an ultra-tight tolerance target on a meter-scale part explode sharp
    // rabbet/miter edges into millions of micron-scale leaves.
    let min_zone_leaf = base_leaf.saturating_sub(3).max(3);
    let mut leaf = base_leaf;
    for z in o.zones {
        if !z.region.is_valid() {
            return Err(MeshError::OutOfRange);
        }
        if let Some(me) = z.max_error {
            let znm = me.as_nm();
            if znm < 16 {
                return Err(MeshError::BadTolerance { tolerance: me });
            }
            leaf = leaf.min(floor_log2(znm / 2).max(min_zone_leaf));
        }
    }
    let piece = floor_log2(o.piece.as_nm()).max(base_leaf + 1).max(leaf + 1);
    let feature = floor_log2(o.feature.as_nm()).max(base_leaf).min(piece);
    let leaf_nm = 1i64 << leaf;
    let base_leaf_nm = 1i64 << base_leaf;
    let b = t.aabb();
    if b.is_empty() {
        return Err(MeshError::Empty);
    }
    let (blo, bhi) = (b.lo.to_array(), b.hi.to_array());
    if !blo.iter().chain(bhi.iter()).all(|x| x.is_finite()) {
        return Err(MeshError::Unbounded);
    }
    let mut lo = [0i64; 3];
    let mut hi = [0i64; 3];
    for k in 0..3 {
        let (l, h) = (blaze_math::floor(item(&blo, k)? * 1e9), blaze_math::ceil(item(&bhi, k)? * 1e9));
        if !l.is_finite() || !h.is_finite() || l.abs() >= 1e18 || h.abs() >= 1e18 {
            return Err(MeshError::OutOfRange);
        }
        // Whole numbers below 2^60 in magnitude: exact.
        *slot(&mut lo, k)? = crate::geom::trunc_i64(l) - leaf_nm;
        *slot(&mut hi, k)? = crate::geom::trunc_i64(h) + leaf_nm;
    }
    let extent = hi.iter().zip(lo).map(|(&h, l)| h - l).max().unwrap_or(1).max(1);
    let root = piece.max(ceil_log2(extent));
    // A 2^63 nm root cannot represent its positive face in signed grid coordinates.
    if root > 62 {
        return Err(MeshError::OutOfRange);
    }
    // f32 must keep vertices an eighth of a leaf apart: the f32 spacing at the largest coordinate
    // is at most `|x| 2^-23`, and a rounding moves a point by half of it.
    let most_abs = lo.iter().chain(&hi).map(|&x| m(x).abs()).fold(0.0f64, f64::max);
    let spacing = most_abs / 8_388_608.0;
    if !(m(leaf_nm) / 8.0 > 4.0 * spacing) {
        return Err(MeshError::TooFine { leaf: Length::nm(leaf_nm), extent: Length::nm(extent) });
    }

    let mut sc = Scratch::new(s);
    let mut stats = MeshStats::default();

    // The skeleton: roots down to pieces, simplifying the tape hierarchically at intermediate
    // levels (over each kept cell grown by a leaf) into a shared tape pool so deep branches and
    // leaf pieces evaluate tiny specialised tapes and skip redundant `simplify` calls when no
    // choice sites are decided, while keeping every piece's `RegionKey` bit-identical to
    // simplifying directly from the root tape.
    const SIMPLIFY_MIN_OPS: usize = 64;
    struct SkelFrame {
        cell: [i64; 3],
        shift: u32,
        next_child: u8,
        tape_idx: usize,
    }
    let mut root_cells: V<'_, [i64; 3]> = V::new_in(s);
    let [x0, y0, z0] = lo.map(|v| v >> root);
    let [x1, y1, z1] = hi.map(|v| v >> root);
    for z in z0..=z1 {
        for y in y0..=y1 {
            for x in x0..=x1 {
                push(&mut root_cells, [x, y, z])?;
            }
        }
    }
    // Index 0 is the root tape `t`; index `i >= 1` is `&tapes[i - 1]`.
    let mut tapes: V<'_, Tape<'_>> = V::new_in(s);
    let mut stack: V<'_, SkelFrame> = V::new_in(s);
    let mut kept_pieces: V<'_, ([i64; 3], usize)> = V::new_in(s);

    let mut visit = |c: [i64; 3], sh: u32, tidx: usize, stack: &mut V<'_, SkelFrame>| -> Result<(), MeshError> {
        if stats.boxes >= o.most_cells {
            return Err(MeshError::TooManyCells { most: o.most_cells });
        }
        let cur = if tidx == 0 { t } else { tapes.as_slice().get(tidx - 1).ok_or(MeshError::OutOfRange)? };
        count_evals(&mut stats.boxes, &mut stats.work, 1, eval_count(cur.len())?)?;
        let (iv, ch_e) = eval_box_with(cur, &cell_box(c, sh, 0), &mut sc, NoPlant)?;
        if spans_zero(iv) {
            let sites_total = ch_e.as_slice().len();
            if sh == piece {
                let piece_tidx = if sites_total == 0 {
                    tidx
                } else {
                    if stats.boxes >= o.most_cells {
                        return Err(MeshError::TooManyCells { most: o.most_cells });
                    }
                    count_evals(&mut stats.boxes, &mut stats.work, 1, eval_count(cur.len())?)?;
                    let (_, ch_g) = eval_box_with(cur, &cell_box(c, piece, leaf_nm), &mut sc, NoPlant)?;
                    if ch_g.decided() == 0 {
                        tidx
                    } else {
                        let region = simplify(cur, ch_g, s).map_err(MeshError::Compile)?;
                        push(&mut tapes, region)?;
                        tapes.len()
                    }
                };
                // Each piece may miss both cache inserts. All piece counters are u32.
                if kept_pieces.len() >= blaze_int::idx(u32::MAX / 2) {
                    return Err(MeshError::TooManyCells { most: u64::from(u32::MAX / 2) });
                }
                push(&mut kept_pieces, (c, piece_tidx))?;
            } else {
                let next_tidx = if cur.len() >= SIMPLIFY_MIN_OPS && sites_total > 0 && ch_e.decided().saturating_mul(4) >= sites_total {
                    if stats.boxes >= o.most_cells {
                        return Err(MeshError::TooManyCells { most: o.most_cells });
                    }
                    count_evals(&mut stats.boxes, &mut stats.work, 1, eval_count(cur.len())?)?;
                    let (_, ch_g) = eval_box_with(cur, &cell_box(c, sh, leaf_nm), &mut sc, NoPlant)?;
                    if ch_g.decided().saturating_mul(4) >= sites_total {
                        let sub = simplify(cur, ch_g, s).map_err(MeshError::Compile)?;
                        push(&mut tapes, sub)?;
                        tapes.len()
                    } else {
                        tidx
                    }
                } else {
                    tidx
                };
                push(stack, SkelFrame { cell: c, shift: sh, next_child: 0, tape_idx: next_tidx })?;
            }
        }
        Ok(())
    };

    for &rc in root_cells.as_slice() {
        visit(rc, root, 0, &mut stack)?;
        while let Some(top) = stack.as_mut_slice().last_mut() {
            if top.next_child == 8 {
                stack.pop();
                continue;
            }
            let d = top.next_child;
            top.next_child += 1;
            let c = child(top.cell, i64::from(d));
            let child_shift = top.shift - 1;
            let tidx = top.tape_idx;
            visit(c, child_shift, tidx, &mut stack)?;
        }
    }
    kept_pieces.as_mut_slice().sort_unstable_by_key(|&(c, _)| c);
    let mut cells: V<'_, [i64; 3]> = V::try_with_capacity_in(kept_pieces.len(), s)?;
    let mut region_tidx: V<'_, usize> = V::try_with_capacity_in(kept_pieces.len(), s)?;
    let mut region_digests: V<'_, Digest> = V::try_with_capacity_in(kept_pieces.len(), s)?;
    for &(c, tidx) in kept_pieces.as_slice() {
        push(&mut cells, c)?;
        push(&mut region_tidx, tidx)?;
        let rt = if tidx == 0 { t } else { tapes.as_slice().get(tidx - 1).ok_or(MeshError::OutOfRange)? };
        push(&mut region_digests, rt.digest())?;
    }
    let grid = Grid { leaf, piece, feature };
    // Precompute per-zone dyadic `(feature_shift, leaf_shift)` and per-piece cache digests so
    // untouched pieces keep bit-identical `RegionKey`s while pieces overlapping a `FeatureZone`
    // refine ONLY the cells that actually intersect the zone (never the whole piece!).
    let mut zone_shifts: V<'_, (u32, u32)> = V::try_with_capacity_in(o.zones.len().min(ZONE_RESERVE), s)?;
    for z in o.zones {
        let zl = match z.max_error {
            Some(me) => floor_log2(me.as_nm() / 2).max(leaf).min(base_leaf),
            None => base_leaf,
        };
        let zf = match z.min_feature {
            Some(fnm) if fnm.as_nm() > 0 => floor_log2(fnm.as_nm().max(leaf_nm)).max(zl).min(feature),
            Some(_) | None => feature.max(zl),
        };
        push(&mut zone_shifts, (zf, zl))?;
    }
    let zone_nodes = zone_index(o.zones, s)?;
    let mut hits: V<'_, usize> = V::try_with_capacity_in(o.zones.len().min(ZONE_RESERVE), s)?;
    let mut piece_digests: V<'_, Digest> = V::try_with_capacity_in(cells.len(), s)?;
    let mut piece_has_zone: V<'_, bool> = V::try_with_capacity_in(cells.len(), s)?;
    for (n, &p) in cells.as_slice().iter().enumerate() {
        let mut touched = false;
        if !o.zones.is_empty() {
            let pbox = cell_box(p, piece, leaf_nm);
            let mut zh = Hasher::new();
            zh.update(region_digests.as_slice().get(n).ok_or(MeshError::OutOfRange)?);
            if leaf != base_leaf {
                zh.update(&base_leaf.to_le_bytes());
            }
            // At most one visit per zone.
            hits.clear();
            visit_zones(zone_nodes.as_slice(), o.zones, &pbox, |zi| push(&mut hits, zi).map_err(MeshError::Alloc))?;
            hits.as_mut_slice().sort_unstable();
            for &zi in hits.as_slice() {
                let z = o.zones.get(zi).ok_or(MeshError::OutOfRange)?;
                touched = true;
                let (zf, zl) = item(zone_shifts.as_slice(), zi)?;
                hash_zone_into(&mut zh, z, zf, zl);
            }
            if touched || leaf != base_leaf {
                push(&mut piece_digests, zh.finalize())?;
            } else {
                push(&mut piece_digests, item(region_digests.as_slice(), n)?)?;
            }
        } else {
            push(&mut piece_digests, item(region_digests.as_slice(), n)?)?;
        }
        push(&mut piece_has_zone, touched)?;
    }
    let key_without_tol = plant.has(ContourPlant::KeyWithoutTolerance);
    let uniform = plant.has(ContourPlant::NoResidualTest);
    let own = |n: usize| -> Result<RegionKey, MeshError> {
        let [x, y, z] = item(cells.as_slice(), n)?;
        Ok(RegionKey {
            tape: item(piece_digests.as_slice(), n)?,
            cell: [x << piece, y << piece, z << piece, (x + 1) << piece, (y + 1) << piece, (z + 1) << piece],
            // Every piece in this contour run bisects shared boundary crossings at `leaf_nm`, so
            // `RegionKey.leaf_nm` must record `leaf_nm` (never a coarser local settle leaf) so
            // cached pieces from a coarser bisection leaf can never mix with finer neighbours.
            leaf_nm: if key_without_tol { 0 } else { leaf_nm },
            // Local refinements are in the digest. Their minimum would mask changes
            // to the baseline used by cells outside the zone in this same piece.
            feature_nm: 1i64 << feature,
            around: [0u8; 32],
            schema: CONTOUR_SCHEMA,
        })
    };

    // Pass one: every piece's tree.
    let mut tree: V<'_, TreeCell> = V::new_in(s);
    let mut tree_stack: V<'_, Cell> = V::new_in(s);
    let mut spans: V<'_, (usize, usize)> = V::try_with_capacity_in(cells.len(), s)?;
    let base_grid = Grid { leaf: base_leaf, piece, feature };
    for (n, &p) in cells.as_slice().iter().enumerate() {
        let key = own(n)?;
        let start = tree.len();
        if let Some(kept) = cache.as_deref().and_then(|c| c.tree(&key)) {
            extend(&mut tree, kept)?;
            stats.trees_reused += 1;
        } else {
            let tidx = item(region_tidx.as_slice(), n)?;
            let rt = if tidx == 0 { t } else { tapes.as_slice().get(tidx - 1).ok_or(MeshError::OutOfRange)? };
            let zones_slice: &[FeatureZone] = if item(piece_has_zone.as_slice(), n)? { o.zones } else { &[] };
            let nodes: &[ZoneNode] = if item(piece_has_zone.as_slice(), n)? { zone_nodes.as_slice() } else { &[] };
            piece_tree(
                rt,
                p,
                &base_grid,
                zones_slice,
                nodes,
                zone_shifts.as_slice(),
                uniform,
                &mut tree,
                &mut tree_stack,
                &mut sc,
                &mut stats,
                o.most_cells,
            )?;
            if let Some(c) = cache.as_deref_mut() {
                if !c.put_tree(key, tree.as_slice().get(start..).ok_or(MeshError::OutOfRange)?)? {
                    stats.not_stored += 1;
                }
            }
        }
        push(&mut spans, (start, tree.len()))?;
    }

    // Pass two: every piece's triangles, in canonical order.
    let mut soup: V<'_, [P3; 3]> = V::new_in(s);
    let most_triangles = o.limits.most_triangles.min(u32::MAX / 3);
    let mut keys = V::try_with_capacity_in(cells.len(), o.alloc)?;
    let mut stopped: V<'_, Cell> = V::new_in(s);
    let mut ps = PieceScratch::new(s);
    let mut far = 0.0f64;
    for (n, &p) in cells.as_slice().iter().enumerate() {
        let (around_digest, nb_indices, nb_count) = around_and_neighbours(cells.as_slice(), piece_digests.as_slice(), p)?;
        let key = RegionKey { around: around_digest, ..own(n)? };
        stats.pieces += 1;
        if let Some((tris, piece_far)) = cache.as_deref().and_then(|c| c.piece(&key)) {
            check_soup_size(soup.len(), tris.len(), most_triangles)?;
            extend(&mut soup, tris)?;
            push(&mut keys, (key, false))?;
            far = far.max(piece_far);
            stats.reused += 1;
            continue;
        }
        stopped.clear();
        ps.local_splits.clear();
        let (a, z) = item(spans.as_slice(), n)?;
        for tc in tree.as_slice().get(a..z).ok_or(MeshError::OutOfRange)? {
            if tc.split {
                push(&mut ps.local_splits, tc.cell())?;
            } else {
                push(&mut stopped, tc.cell())?;
            }
        }
        for &nb in nb_indices.get(..nb_count).ok_or(MeshError::OutOfRange)? {
            let (na, nz) = item(spans.as_slice(), nb)?;
            for tc in tree.as_slice().get(na..nz).ok_or(MeshError::OutOfRange)? {
                if tc.split {
                    push(&mut ps.local_splits, tc.cell())?;
                }
            }
        }
        ps.local_splits.as_mut_slice().sort_unstable();
        stats.leaves = stats.leaves.checked_add(eval_count(stopped.len())?).ok_or(MeshError::OutOfRange)?;
        let start = soup.len();
        let tidx = item(region_tidx.as_slice(), n)?;
        let rt = if tidx == 0 { t } else { tapes.as_slice().get(tidx - 1).ok_or(MeshError::OutOfRange)? };
        let piece_far = piece_triangles(rt, stopped.as_slice(), &grid, &mut soup, most_triangles, &mut ps, &mut sc, &mut stats)?;
        far = far.max(piece_far);
        stats.recomputed += 1;
        push(&mut keys, (key, true))?;
        if let Some(c) = cache.as_deref_mut() {
            if !c.put(key, soup.as_slice().get(start..).ok_or(MeshError::OutOfRange)?, piece_far)? {
                stats.not_stored += 1;
            }
        }
    }

    // The stitch: one weld by exact position, then the verifier.
    let parts = filled(soup.len(), PartId(0), s)?;
    let roles = filled(soup.len(), MaterialRole(0), s)?;
    let welded = weld(
        Soup { corners: soup.as_slice(), parts: parts.as_slice(), roles: roles.as_slice() },
        WeldOpts { twins: Twins::Keep, limits: o.limits, alloc: o.alloc, scratch: s },
    )
    .map_err(MeshError::Weld)?;
    let original = CheckedMesh::new(welded.mesh, CheckOpts { limits: o.limits, scratch: s })
        .map_err(MeshError::Verify)?;
    let mesh = original.copy_in(o.alloc)?;
    stats.triangles = mesh.view().triangle_count();
    let quantum = length_up(most_abs / 16_777_216.0);
    let bound = length_up((m(base_leaf_nm) * SQRT_3).max(far)).as_nm()
        .checked_add(quantum.as_nm()).and_then(|x| x.checked_add(quantum.as_nm()))
        .ok_or(MeshError::OutOfRange)?;
    Ok(Meshed { mesh, original, quantum, vertex_bound: Length::nm(bound), keys, stats })
}

/// Deterministically hash a [`FeatureZone`]'s spatial bounds and resolved dyadic shifts into a
/// piece digest so `PieceCache` keys cover every local refinement input (rule 21).
fn hash_zone_into(h: &mut Hasher, z: &FeatureZone, zf: u32, zl: u32) {
    match z.region {
        crate::feature::FeatureRegion::Box(b) => {
            h.update(&[1u8]);
            for x in [b.lo.x, b.lo.y, b.lo.z, b.hi.x, b.hi.y, b.hi.z] {
                h.update(&x.to_bits().to_le_bytes());
            }
        }
        crate::feature::FeatureRegion::Ball { center, radius } => {
            h.update(&[2u8]);
            for x in [center.x, center.y, center.z] {
                h.update(&x.to_bits().to_le_bytes());
            }
            h.update(&radius.as_nm().to_le_bytes());
        }
        crate::feature::FeatureRegion::Capsule { a, b, radius } => {
            h.update(&[3u8]);
            for x in [a.x, a.y, a.z, b.x, b.y, b.z] {
                h.update(&x.to_bits().to_le_bytes());
            }
            h.update(&radius.as_nm().to_le_bytes());
        }
    }
    h.update(&zf.to_le_bytes());
    h.update(&zl.to_le_bytes());
}

/// The `around` of piece `p` (BLAKE3 of its 26 neighbours' piece digests, zeros where the walk
/// kept no piece, in `z`, `y`, `x` order) together with the indices of the kept neighbours.
fn around_and_neighbours(cells: &[[i64; 3]], digests: &[Digest], p: [i64; 3]) -> Result<(Digest, [usize; 26], usize), MeshError> {
    let [x, y, z] = p;
    let mut h = Hasher::new_derive_key("blaze-cad-mesh contour piece neighbours 1");
    let mut nbs = [0usize; 26];
    let mut count = 0usize;
    for dz in -1..=1i64 {
        for dy in -1..=1i64 {
            for dx in -1..=1i64 {
                if dx == 0 && dy == 0 && dz == 0 {
                    continue;
                }
                let d = match cells.binary_search(&[x + dx, y + dy, z + dz]) {
                    Ok(i) => {
                        *slot(&mut nbs, count)? = i;
                        count += 1;
                        item(digests, i)?
                    }
                    Err(_) => [0u8; 32],
                };
                h.update(&d);
            }
        }
    }
    Ok((h.finalize(), nbs, count))
}

/// The stopped cell holding the point just inside `q` (a point `q` of the grid offset by less
/// than a leaf: the caller passes `p` or `p − 1` per axis to pick the side).
fn locate(splits: &[Cell], g: &Grid, q: [i64; 3]) -> Cell {
    for j in (g.leaf + 1..=g.piece).rev() {
        let c = Cell { shift: j, i: q.map(|v| v >> j) };
        if splits.binary_search(&c).is_err() {
            return c;
        }
    }
    Cell { shift: g.leaf, i: q.map(|x| x >> g.leaf) }
}

/// Piece `p`'s tree, from its cell down (module documentation, "Where the walk stops"), appended
/// to `out` depth first: each cell `eval_box` keeps, split or stopped. When `zones` is non-empty,
/// only cells that intersect a zone refine to that zone's tighter `(feature, leaf)`.
fn piece_tree(
    r: &Tape<'_>,
    p: [i64; 3],
    g: &Grid,
    zones: &[FeatureZone],
    nodes: &[ZoneNode],
    zone_shifts: &[(u32, u32)],
    uniform: bool,
    out: &mut V<'_, TreeCell>,
    stack: &mut V<'_, Cell>,
    sc: &mut Scratch<'_>,
    stats: &mut MeshStats,
    most_cells: u64,
) -> Result<(), MeshError> {
    let instrs = eval_count(r.len())?;
    stack.clear();
    push(stack, Cell { shift: g.piece, i: p })?;
    while let Some(c) = stack.pop() {
        if stats.boxes >= most_cells {
            return Err(MeshError::TooManyCells { most: most_cells });
        }
        count_evals(&mut stats.boxes, &mut stats.work, 1, instrs)?;
        let cbox = cell_box(c.i, c.shift, 0);
        let (iv, _) = eval_box_with(r, &cbox, sc, NoPlant)?;
        if !spans_zero(iv) {
            continue;
        }
        let mut cell_grid = Grid { leaf: g.leaf, piece: g.piece, feature: g.feature };
        if !zones.is_empty() {
            visit_zones(nodes, zones, &cbox, |zi| {
                let (zf, zl) = item(zone_shifts, zi)?;
                cell_grid.feature = cell_grid.feature.min(zf);
                cell_grid.leaf = cell_grid.leaf.min(zl);
                Ok(())
            })?;
            cell_grid.feature = cell_grid.feature.max(cell_grid.leaf);
        }
        let split = c.shift > cell_grid.leaf
            && (uniform || c.shift > cell_grid.feature || !settles(r, c, &cell_grid, sc, stats)?);
        push(out, TreeCell { i: c.i, shift: c.shift, split })?;
        if split {
            for d in (0..8).rev() {
                push(stack, Cell { shift: c.shift - 1, i: child(c.i, d) })?;
            }
        }
    }
    Ok(())
}

/// Union-find over a cell's 12 edges.
fn root_of(parent: &[u8; 12], mut e: usize) -> Result<usize, MeshError> {
    for _ in 0..parent.len() {
        let next = usize::from(item(parent, e)?);
        if next == e {
            return Ok(e);
        }
        e = next;
    }
    Err(MeshError::OutOfRange)
}

fn join(parent: &mut [u8; 12], a: usize, b: usize) -> Result<(), MeshError> {
    let (ra, rb) = (root_of(parent, a)?, root_of(parent, b)?);
    // The lesser root stays: the result does not depend on the order of joins.
    let (keep, gone) = if ra < rb { (ra, rb) } else { (rb, ra) };
    // Below 12.
    *slot(parent, gone)? = u8::try_from(keep).map_err(grid_overflow)?;
    Ok(())
}

/// Whether the surface in cell `c` (above the leaf) is one sheet its fan holds within a leaf: the
/// module documentation's tests 2 and 3.
fn settles(r: &Tape<'_>, c: Cell, g: &Grid, sc: &mut Scratch<'_>, stats: &mut MeshStats) -> Result<bool, MeshError> {
    let instrs = eval_count(r.len())?;
    let leaf_nm = g.leaf_nm();
    let side = 1i64 << c.shift;
    let half = side / 2;
    let lo = c.i.map(|v| v << c.shift);
    // Sample `n` is lattice point `(n % 3, n / 3 % 3, n / 9)`; every index below 27.
    // Padded to 32 lanes so `eval_points(..., Lanes::Eight, sc)` runs 4 full SIMD8 passes with no scalar tail.
    let [x0, y0, z0] = lo;
    let point = |n: usize| -> Result<[i64; 3], MeshError> {
        let n = i64::try_from(n).map_err(grid_overflow)?;
        Ok([x0 + n % 3 * half, y0 + (n / 3 % 3) * half, z0 + n / 9 * half])
    };
    let lat = |x: usize, y: usize, z: usize| x + 3 * y + 9 * z;
    let corner = |k: usize| lat(2 * (k & 1), 2 * ((k >> 1) & 1), 2 * ((k >> 2) & 1));
    let mut xs = [0.0f64; 32];
    let mut ys = [0.0f64; 32];
    let mut zs = [0.0f64; 32];
    for n in 0..27 {
        let [x, y, z] = point(n)?;
        *slot(&mut xs, n)? = m(x);
        *slot(&mut ys, n)? = m(y);
        *slot(&mut zs, n)? = m(z);
    }
    for n in 27..32 {
        *slot(&mut xs, n)? = m(x0);
        *slot(&mut ys, n)? = m(y0);
        *slot(&mut zs, n)? = m(z0);
    }
    let mut v = [0.0f64; 32];
    eval_simd(r, &xs, &ys, &zs, &mut v, None, sc)?;
    count_evals(&mut stats.points, &mut stats.work, 27, instrs)?;
    let sign = |n: usize| v.get(n).copied().map(inside).ok_or(MeshError::OutOfRange);

    // Nothing at the samples: the cell stops (and is contoured, should finer neighbours see more).
    let initial = sign(0)?;
    if v.iter().take(27).all(|&x| inside(x) == initial) {
        return Ok(true);
    }
    // An island around the centre.
    if v.iter().take(27).enumerate().all(|(i, &x)| i == 13 || inside(x) == initial) {
        return Ok(false);
    }
    // Each edge changes at most once.
    for &(ca, cb) in EDGES.iter() {
        let (la, lb) = (corner(ca), corner(cb));
        let lm = (la + lb) / 2;
        if sign(la)? == sign(lb)? && sign(lm)? != sign(la)? {
            return Ok(false);
        }
    }
    // Each face changes at most twice around; with none, its centre agrees.
    for face in 0..6usize {
        let (k, high) = (face / 2, face % 2);
        let at = |pa: usize, pb: usize| match k {
            0 => lat(2 * high, pa, pb),
            1 => lat(pb, 2 * high, pa),
            _ => lat(pa, pb, 2 * high),
        };
        let mut changes = 0;
        for n in 0..8 {
            let (p, q) = (item(&FACE_LOOP, n)?, item(&FACE_LOOP, (n + 1) % 8)?);
            if sign(at(p.0, p.1))? != sign(at(q.0, q.1))? {
                changes += 1;
            }
        }
        if changes > 2 || (changes == 0 && sign(at(1, 1))? != sign(at(0, 0))?) {
            return Ok(false);
        }
    }
    // The corners' crossings close into exactly one cycle (no face has four: its loop would
    // change four times).
    let crossing = |e: usize| -> Result<bool, MeshError> {
        let (a, b) = item(&EDGES, e)?;
        Ok(sign(corner(a))? != sign(corner(b))?)
    };
    let mut parent = [0u8; 12];
    for (e, p) in parent.iter_mut().enumerate() {
        // Below 12.
        *p = u8::try_from(e).map_err(grid_overflow)?;
    }
    for face in 0..6usize {
        let (k, high) = (face / 2, face % 2);
        let mut on = [0usize; 2];
        let mut n = 0;
        for (e, &(ca, _)) in EDGES.iter().enumerate() {
            if e / 4 != k && (ca >> k) & 1 == high && crossing(e)? {
                if n < 2 {
                    *slot(&mut on, n)? = e;
                }
                n += 1;
            }
        }
        if n == 2 {
            let [a, b] = on;
            join(&mut parent, a, b)?;
        } else if n != 0 {
            return Ok(false);
        }
    }
    let mut first_root = None;
    for e in 0..12 {
        if !crossing(e)? {
            continue;
        }
        let r0 = root_of(&parent, e)?;
        match first_root {
            None => first_root = Some(r0),
            Some(x) if x != r0 => return Ok(false),
            Some(_) => {}
        }
    }
    if first_root.is_none() {
        return Ok(false);
    }

    // The residual: lockstep SIMD crossing bisection and batched SIMD gradients.
    let mut states = [CrossingState::ZERO; 12];
    let mut n = 0;
    for e in 0..12 {
        if !crossing(e)? {
            continue;
        }
        let (la, lb) = (corner(item(&EDGES, e)?.0), corner(item(&EDGES, e)?.1));
        let lm = (la + lb) / 2;
        let (from, fa, fb) = if sign(la)? != sign(lm)? { (la, item(&v, la)?, item(&v, lm)?) } else { (lm, item(&v, lm)?, item(&v, lb)?) };
        *slot(&mut states, n)? = CrossingState::new(point(from)?, e / 4, half, fa, fb)?;
        n += 1;
    }
    let mut pts = [[0.0f64; 3]; 12];
    let mut nrm = [None::<D3>; 12];
    let pts = pts.get_mut(..n).ok_or(MeshError::OutOfRange)?;
    let nrm = nrm.get_mut(..n).ok_or(MeshError::OutOfRange)?;
    resolve_crossings_stack(r, states.get_mut(..n).ok_or(MeshError::OutOfRange)?, leaf_nm, pts, nrm, sc, stats)?;
    if nrm.iter().all(|u| u.is_none()) {
        return Ok(false);
    }
    let (blo, bhi) = shrunk(lo, side, leaf_nm);
    let x = place(pts, nrm, mean_of(pts));
    let (x, fx) = settle(r, x, blo, bhi, sc, stats)?;
    let tol = m(leaf_nm);
    if !(fx <= tol) {
        return Ok(false);
    }
    for (&normal, &point) in nrm.iter().zip(pts.iter()) {
        if let Some(u) = normal {
            if !(dot(u, sub(x, point)).abs() <= tol) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Eight-wide evaluation with optional gradients. Pad a tail of 2..=7 with its first
/// point to the next SIMD width. Only a singleton needs scalar evaluation.
fn eval_simd(
    r: &Tape<'_>,
    xs: &[f64],
    ys: &[f64],
    zs: &[f64],
    vals: &mut [f64],
    mut grads: Option<&mut [Vec3]>,
    sc: &mut Scratch<'_>,
) -> Result<(), MeshError> {
    let n = vals.len();
    if xs.len() < n || ys.len() < n || zs.len() < n {
        return Err(MeshError::OutOfRange);
    }
    if let Some(g) = grads.as_deref() {
        if g.len() < n {
            return Err(MeshError::OutOfRange);
        }
    }
    let n8 = n & !7;
    if n8 > 0 {
        let pts = Points {
            x: xs.get(..n8).ok_or(MeshError::OutOfRange)?,
            y: ys.get(..n8).ok_or(MeshError::OutOfRange)?,
            z: zs.get(..n8).ok_or(MeshError::OutOfRange)?,
        };
        match grads.as_deref_mut() {
            Some(g) => eval_grads(r, pts, vals.get_mut(..n8).ok_or(MeshError::OutOfRange)?, g.get_mut(..n8).ok_or(MeshError::OutOfRange)?, Lanes::Eight, sc),
            None => eval_points(r, pts, vals.get_mut(..n8).ok_or(MeshError::OutOfRange)?, Lanes::Eight, sc),
        }
        .map_err(MeshError::Eval)?;
    }
    let rem = n - n8;
    if rem == 1 {
        let p = Vec3::new(item(xs, n8)?, item(ys, n8)?, item(zs, n8)?);
        match grads.as_deref_mut() {
            Some(g) => {
                let (value, grad) = eval_grad(r, p, sc)?;
                *slot(vals, n8)? = value;
                *slot(g, n8)? = grad;
            }
            None => *slot(vals, n8)? = eval_point(r, p, sc)?,
        }
    } else if rem > 1 {
        let (width, lanes) = if rem <= 4 { (4, Lanes::Four) } else { (8, Lanes::Eight) };
        let pad = |column: &[f64]| -> Result<[f64; 8], MeshError> {
            let mut block = [item(column, n8)?; 8];
            block.get_mut(..rem).ok_or(MeshError::OutOfRange)?.copy_from_slice(column.get(n8..n).ok_or(MeshError::OutOfRange)?);
            Ok(block)
        };
        let (x, y, z) = (pad(xs)?, pad(ys)?, pad(zs)?);
        let pts = Points {
            x: x.get(..width).ok_or(MeshError::OutOfRange)?,
            y: y.get(..width).ok_or(MeshError::OutOfRange)?,
            z: z.get(..width).ok_or(MeshError::OutOfRange)?,
        };
        let mut values = [0.0; 8];
        if let Some(g) = grads.as_deref_mut() {
            let mut normals = [Vec3::ZERO; 8];
            eval_grads(
                r,
                pts,
                values.get_mut(..width).ok_or(MeshError::OutOfRange)?,
                normals.get_mut(..width).ok_or(MeshError::OutOfRange)?,
                lanes,
                sc,
            ).map_err(MeshError::Eval)?;
            g.get_mut(n8..n).ok_or(MeshError::OutOfRange)?.copy_from_slice(normals.get(..rem).ok_or(MeshError::OutOfRange)?);
        } else {
            eval_points(r, pts, values.get_mut(..width).ok_or(MeshError::OutOfRange)?, lanes, sc).map_err(MeshError::Eval)?;
        }
        vals.get_mut(n8..n).ok_or(MeshError::OutOfRange)?.copy_from_slice(values.get(..rem).ok_or(MeshError::OutOfRange)?);
    }
    if vals.iter().any(|v| !v.is_finite()) {
        return Err(MeshError::OutOfRange);
    }
    if let Some(g) = grads {
        if g.iter().take(n).any(|p| !p.x.is_finite() || !p.y.is_finite() || !p.z.is_finite()) {
            return Err(MeshError::OutOfRange);
        }
    }
    Ok(())
}

/// Lockstep bisection state for one grid segment crossing (identical rules to scalar regula falsi
/// with half-leaf squeeze for eight rounds, then bisection, then clamped linear interpolation).
#[derive(Clone, Copy)]
struct CrossingState {
    /// The two fixed coordinates in metres, in axis order. Only the moving axis uses nm.
    fixed: [f64; 2],
    base: f64,
    e: usize,
    len: f64,
    x0: f64,
    x1: f64,
    f0: f64,
    f1: f64,
    cand: f64,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CrossingState>() == 80);

impl CrossingState {
    const ZERO: CrossingState = CrossingState {
        fixed: [0.0; 2],
        base: 0.0,
        e: 0,
        len: 0.0,
        x0: 0.0,
        x1: 0.0,
        f0: 0.0,
        f1: 0.0,
        cand: 0.0,
    };

    #[inline]
    fn new(a: [i64; 3], e: usize, len: i64, fa: f64, fb: f64) -> Result<CrossingState, MeshError> {
        let [x, y, z] = a;
        let (base, fixed) = match e {
            0 => (x, [y, z]),
            1 => (y, [x, z]),
            2 => (z, [x, y]),
            _ => return Err(MeshError::OutOfRange),
        };
        let len = grid_float(len);
        Ok(CrossingState {
            fixed: fixed.map(m),
            base: grid_float(base),
            e,
            len,
            x0: 0.0,
            x1: len,
            f0: fa,
            f1: fb,
            cand: 0.0,
        })
    }

    #[inline]
    fn at(&self, x: f64) -> D3 {
        let [a, b] = self.fixed;
        let v = (self.base + x) / 1e9;
        match self.e {
            0 => [v, a, b],
            1 => [a, v, b],
            _ => [a, b, v],
        }
    }

    #[inline]
    fn candidate(&mut self, round: u32) -> Result<D3, MeshError> {
        // Eight interpolation rounds, then one bisection per coordinate bit.
        if round >= 8 + i64::BITS {
            return Err(MeshError::OutOfRange);
        }
        let w = self.x1 - self.x0;
        self.cand = if round < 8 {
            (self.x0 + w * crossing_frac(self.f0, self.f1)).max(self.x0 + w / 8.0).min(self.x1 - w / 8.0)
        } else {
            self.x0 + w / 2.0
        };
        // A large segment can have adjacent f64 offsets farther apart than a
        // leaf. Sampling either endpoint again would never shrink the bracket.
        if !(self.x0 < self.cand && self.cand < self.x1) {
            return Err(MeshError::OutOfRange);
        }
        Ok(self.at(self.cand))
    }

    #[inline]
    fn update(&mut self, value: f64) -> bool {
        let low = inside(value) == inside(self.f0);
        if low {
            (self.x0, self.f0) = (self.cand, value);
        } else {
            (self.x1, self.f1) = (self.cand, value);
        }
        low
    }

    #[inline]
    fn squeeze(&mut self, value: f64, round: u32, leaf: f64) -> Option<D3> {
        let low = self.update(value);
        if round < 8 && self.x1 - self.x0 > leaf {
            self.cand = if low { self.x0 + leaf / 2.0 } else { self.x1 - leaf / 2.0 };
            Some(self.at(self.cand))
        } else {
            None
        }
    }

    #[inline]
    fn finish(&self, leaf: f64) -> D3 {
        let f = crossing_frac(self.f0, self.f1);
        self.at((self.x0 + f * (self.x1 - self.x0)).max(leaf / 8.0).min(self.len - leaf / 8.0))
    }
}

/// Resolves up to 12 crossings and their unit normals in lockstep SIMD on the stack (for `settles`).
fn resolve_crossings_stack(
    r: &Tape<'_>,
    states: &mut [CrossingState],
    leaf_nm: i64,
    pts: &mut [D3],
    nrm: &mut [Option<D3>],
    sc: &mut Scratch<'_>,
    stats: &mut MeshStats,
) -> Result<(), MeshError> {
    let n = states.len();
    if n == 0 {
        return Ok(());
    }
    let instrs = eval_count(r.len())?;
    let leaf = grid_float(leaf_nm);
    let mut xs = [0.0f64; 12];
    let mut ys = [0.0f64; 12];
    let mut zs = [0.0f64; 12];
    let mut out = [0.0f64; 12];
    let mut active = [0usize; 12];
    let mut squeeze = [0usize; 12];
    let mut round = 0u32;
    loop {
        let mut na = 0usize;
        for (i, st) in states.iter_mut().enumerate() {
            let w = st.x1 - st.x0;
            if !(w > leaf) {
                continue;
            }
            let p = st.candidate(round)?;
            let [px, py, pz] = p;
            *slot(&mut xs, na)? = px;
            *slot(&mut ys, na)? = py;
            *slot(&mut zs, na)? = pz;
            *slot(&mut active, na)? = i;
            na += 1;
        }
        if na == 0 {
            break;
        }
        eval_simd(
            r,
            xs.get(..na).ok_or(MeshError::OutOfRange)?,
            ys.get(..na).ok_or(MeshError::OutOfRange)?,
            zs.get(..na).ok_or(MeshError::OutOfRange)?,
            out.get_mut(..na).ok_or(MeshError::OutOfRange)?,
            None,
            sc,
        )?;
        count_evals(&mut stats.points, &mut stats.work, eval_count(na)?, instrs)?;
        let mut ns = 0usize;
        for k in 0..na {
            let i = item(&active, k)?;
            let st = states.get_mut(i).ok_or(MeshError::OutOfRange)?;
            if let Some(p) = st.squeeze(item(&out, k)?, round, leaf) {
                let [px, py, pz] = p;
                *slot(&mut xs, ns)? = px;
                *slot(&mut ys, ns)? = py;
                *slot(&mut zs, ns)? = pz;
                *slot(&mut squeeze, ns)? = i;
                ns += 1;
            }
        }
        if ns > 0 {
            eval_simd(
                r,
                xs.get(..ns).ok_or(MeshError::OutOfRange)?,
                ys.get(..ns).ok_or(MeshError::OutOfRange)?,
                zs.get(..ns).ok_or(MeshError::OutOfRange)?,
                out.get_mut(..ns).ok_or(MeshError::OutOfRange)?,
                None,
                sc,
            )?;
            count_evals(&mut stats.points, &mut stats.work, eval_count(ns)?, instrs)?;
            for k in 0..ns {
                let i = item(&squeeze, k)?;
                let st = states.get_mut(i).ok_or(MeshError::OutOfRange)?;
                st.update(item(&out, k)?);
            }
        }
        round += 1;
    }
    for (i, st) in states.iter().enumerate() {
        let p = st.finish(leaf);
        *slot(pts, i)? = p;
        let [px, py, pz] = p;
        *slot(&mut xs, i)? = px;
        *slot(&mut ys, i)? = py;
        *slot(&mut zs, i)? = pz;
    }
    let mut grads = [Vec3::ZERO; 12];
    eval_simd(
        r,
        xs.get(..n).ok_or(MeshError::OutOfRange)?,
        ys.get(..n).ok_or(MeshError::OutOfRange)?,
        zs.get(..n).ok_or(MeshError::OutOfRange)?,
        out.get_mut(..n).ok_or(MeshError::OutOfRange)?,
        Some(grads.get_mut(..n).ok_or(MeshError::OutOfRange)?),
        sc,
    )?;
    count_evals(&mut stats.grads, &mut stats.work, eval_count(n)?, instrs)?;
    for i in 0..n {
        let gr = item(&grads, i)?;
        *slot(nrm, i)? = unit([gr.x, gr.y, gr.z]);
    }
    Ok(())
}

/// Resolves an arbitrary batch of grid segments into crossings and unit normals using 8-wide SIMD
/// lockstep bisection and a single 8-wide `eval_grads` batch. Bit-equal to scalar `crossing_on` + `eval_grad`.
fn resolve_crossings_batch(
    r: &Tape<'_>,
    leaf_nm: i64,
    ps: &mut PieceScratch<'_>,
    sc: &mut Scratch<'_>,
    stats: &mut MeshStats,
) -> Result<(), MeshError> {
    let n = ps.segs.len();
    ps.cross.clear();
    if n == 0 {
        return Ok(());
    }
    let instrs = eval_count(r.len())?;
    let leaf = grid_float(leaf_nm);
    ps.c_states.clear();
    ps.c_active.clear();
    for (i, sg) in ps.segs.as_slice().iter().enumerate() {
        let e = sg.p.iter().zip(&sg.q).position(|(a, b)| a != b).ok_or(MeshError::OutOfRange)?;
        let st = CrossingState::new(sg.p, e, item(&sg.q, e)? - item(&sg.p, e)?, sg.vp, sg.vq)?;
        if st.x1 - st.x0 > leaf {
            push(&mut ps.c_active, i)?;
        }
        push(&mut ps.c_states, st)?;
    }
    let mut round = 0u32;
    while !ps.c_active.is_empty() {
        ps.xs.clear();
        ps.ys.clear();
        ps.zs.clear();
        ps.out.clear();
        for &i in ps.c_active.as_slice() {
            let st = ps.c_states.as_mut_slice().get_mut(i).ok_or(MeshError::OutOfRange)?;
            let p = st.candidate(round)?;
            let [px, py, pz] = p;
            push(&mut ps.xs, px)?;
            push(&mut ps.ys, py)?;
            push(&mut ps.zs, pz)?;
            push(&mut ps.out, 0.0)?;
        }
        eval_simd(r, ps.xs.as_slice(), ps.ys.as_slice(), ps.zs.as_slice(), ps.out.as_mut_slice(), None, sc)?;
        count_evals(&mut stats.points, &mut stats.work, eval_count(ps.c_active.len())?, instrs)?;
        ps.c_squeeze.clear();
        ps.xs.clear();
        ps.ys.clear();
        ps.zs.clear();
        for (k, &i) in ps.c_active.as_slice().iter().enumerate() {
            let st = ps.c_states.as_mut_slice().get_mut(i).ok_or(MeshError::OutOfRange)?;
            if let Some(p) = st.squeeze(item(ps.out.as_slice(), k)?, round, leaf) {
                let [px, py, pz] = p;
                push(&mut ps.xs, px)?;
                push(&mut ps.ys, py)?;
                push(&mut ps.zs, pz)?;
                push(&mut ps.c_squeeze, i)?;
            }
        }
        if !ps.c_squeeze.is_empty() {
            ps.out.truncate(ps.c_squeeze.len());
            eval_simd(r, ps.xs.as_slice(), ps.ys.as_slice(), ps.zs.as_slice(), ps.out.as_mut_slice(), None, sc)?;
            count_evals(&mut stats.points, &mut stats.work, eval_count(ps.c_squeeze.len())?, instrs)?;
            for (k, &i) in ps.c_squeeze.as_slice().iter().enumerate() {
                let st = ps.c_states.as_mut_slice().get_mut(i).ok_or(MeshError::OutOfRange)?;
                st.update(item(ps.out.as_slice(), k)?);
            }
        }
        ps.c_next.clear();
        for &i in ps.c_active.as_slice() {
            let state = ps.c_states.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
            if state.x1 - state.x0 > leaf {
                push(&mut ps.c_next, i)?;
            }
        }
        core::mem::swap(&mut ps.c_active, &mut ps.c_next);
        round += 1;
    }
    ps.xs.clear();
    ps.ys.clear();
    ps.zs.clear();
    ps.out.clear();
    ps.grads.clear();
    ps.positions.clear();
    for st in ps.c_states.as_slice() {
        let p = st.finish(leaf);
        push(&mut ps.positions, p)?;
        let [px, py, pz] = p;
        push(&mut ps.xs, px)?;
        push(&mut ps.ys, py)?;
        push(&mut ps.zs, pz)?;
        push(&mut ps.out, 0.0)?;
        push(&mut ps.grads, Vec3::ZERO)?;
    }
    eval_simd(r, ps.xs.as_slice(), ps.ys.as_slice(), ps.zs.as_slice(), ps.out.as_mut_slice(), Some(ps.grads.as_mut_slice()), sc)?;
    count_evals(&mut stats.grads, &mut stats.work, eval_count(n)?, instrs)?;
    for i in 0..n {
        let gr = item(ps.grads.as_slice(), i)?;
        push(&mut ps.cross, (item(ps.positions.as_slice(), i)?, unit([gr.x, gr.y, gr.z])))?;
    }
    Ok(())
}

/// The mean of `points` (at least one), summed in order.
fn mean_of(points: &[D3]) -> D3 {
    let mut sum = [0.0f64; 3];
    for p in points {
        sum = add(sum, *p);
    }
    // A few hundred points at most, so f64 represents the count exactly.
    scale(sum, 1.0 / grid_float(i64::try_from(points.len().max(1)).unwrap_or(i64::MAX)))
}

/// The eigenvalues and eigenvectors (the columns of the matrix) of a symmetric 3×3 matrix, by
/// cyclic Jacobi rotations in a fixed order and count.
fn eigen3(mut a: M3) -> ([f64; 3], M3) {
    let mut v: M3 = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]];
    for _ in 0..8 {
        for pair in 0..3 {
            let [[aa, ab, ac], [_, bb, bc], [_, _, cc]] = a;
            let (pp, pq, qq) = match pair {
                0 => (aa, ab, bb),
                1 => (aa, ac, cc),
                _ => (bb, bc, cc),
            };
            // Skip pivots too small to square the rotation ratio safely.
            if pq.abs() < 1e-150 {
                continue;
            }
            let theta = (qq - pp) / (2.0 * pq);
            let t = (if theta >= 0.0 { 1.0 } else { -1.0 }) / (theta.abs() + blaze_math::sqrt(theta * theta + 1.0));
            let c = 1.0 / blaze_math::sqrt(t * t + 1.0);
            let s = t * c;
            let rotate = |[x, y, z]: &mut D3| {
                let (p, q) = match pair {
                    0 => (x, y),
                    1 => (x, z),
                    _ => (y, z),
                };
                (*p, *q) = (c * *p - s * *q, s * *p + c * *q);
            };
            for row in &mut a {
                rotate(row);
            }
            let [x, y, z] = &mut a;
            for ((a, b), d) in x.iter_mut().zip(y).zip(z) {
                let mut column = [*a, *b, *d];
                rotate(&mut column);
                [*a, *b, *d] = column;
            }
            for row in &mut v {
                rotate(row);
            }
        }
    }
    let [[x, _, _], [_, y, _], [_, _, z]] = a;
    ([x, y, z], v)
}

/// The quadric's minimiser over `points` with `normals`, about `mean` (module documentation).
fn place(points: &[D3], normals: &[Option<D3>], mean: D3) -> D3 {
    let mut ata: M3 = [[0.0; 3]; 3];
    let mut atb: D3 = [0.0; 3];
    for (p, n) in points.iter().zip(normals) {
        let Some(n) = n else { continue };
        let r = dot(*n, sub(*p, mean));
        for ((row, rhs), &ni) in ata.iter_mut().zip(&mut atb).zip(n) {
            for (entry, &nj) in row.iter_mut().zip(n) {
                *entry += ni * nj;
            }
            *rhs += ni * r;
        }
    }
    let (values, vectors) = eigen3(ata);
    let [a, b, c] = values;
    let top = a.max(b).max(c);
    if !(top > 0.0 && top.is_finite()) {
        return mean;
    }
    let mut x = mean;
    let [vx, vy, vz] = vectors;
    for (((a, b), c), value) in vx.into_iter().zip(vy).zip(vz).zip(values) {
        if !(value > QEF_RANK_CUT * top) {
            continue;
        }
        let vk = [a, b, c];
        x = add(x, scale(vk, dot(vk, atb) / value));
    }
    x
}

fn clamp_point(mut x: D3, lo: D3, hi: D3) -> D3 {
    for ((v, low), high) in x.iter_mut().zip(lo).zip(hi) {
        *v = (*v).max(low).min(high);
    }
    x
}

fn newton_point(x: D3, v: f64, gr: Vec3, lo: D3, hi: D3) -> Option<D3> {
    let gg = gr.x * gr.x + gr.y * gr.y + gr.z * gr.z;
    if !gg.is_finite() || gg <= f64::EPSILON * f64::EPSILON || !v.is_finite() {
        return None;
    }
    let [a, b, c] = x;
    let y = [a - v * gr.x / gg, b - v * gr.y / gg, c - v * gr.z / gg];
    if !y.iter().all(|p| p.is_finite()) {
        return None;
    }
    Some(clamp_point(y, lo, hi))
}

/// `x` clamped into `[lo, hi]`, then moved toward the zero set by at most two Newton steps, each
/// clamped and kept only when it lowers `|f|`: the vertex and its `|f|`.
fn settle(r: &Tape<'_>, x: D3, lo: D3, hi: D3, sc: &mut Scratch<'_>, stats: &mut MeshStats) -> Result<(D3, f64), MeshError> {
    let instrs = eval_count(r.len())?;
    let mut x = clamp_point(x, lo, hi);
    let [px, py, pz] = x;
    let (mut v, mut gr) = eval_grad(r, Vec3::new(px, py, pz), sc)?;
    if !v.is_finite() || !gr.x.is_finite() || !gr.y.is_finite() || !gr.z.is_finite() {
        return Err(MeshError::OutOfRange);
    }
    count_evals(&mut stats.grads, &mut stats.work, 1, instrs)?;
    for _ in 0..2 {
        let Some(y) = newton_point(x, v, gr, lo, hi) else { break };
        let [px, py, pz] = y;
        let (w, g2) = eval_grad(r, Vec3::new(px, py, pz), sc)?;
        if !w.is_finite() || !g2.x.is_finite() || !g2.y.is_finite() || !g2.z.is_finite() {
            return Err(MeshError::OutOfRange);
        }
        count_evals(&mut stats.grads, &mut stats.work, 1, instrs)?;
        if !(w.abs() < v.abs()) {
            break;
        }
        (x, v, gr) = (y, w, g2);
    }
    Ok((x, v.abs()))
}

/// The points of the grid on the segment from `from` along axis `e`, `len` nm long, strictly
/// between its ends: the ends of the stopped cells in the four quadrants around it, ascending.
fn cuts_on(splits: &[Cell], g: &Grid, from: [i64; 3], e: usize, len: i64, cuts: &mut V<'_, i64>) -> Result<(), MeshError> {
    cuts.clear();
    if len <= g.leaf_nm() || splits.is_empty() {
        return Ok(());
    }
    let (u, w) = ((e + 1) % 3, (e + 2) % 3);
    let end = item(&from, e)? + len;
    for quad in 0..4 {
        let mut q = from;
        if quad & 1 == 1 {
            *slot(&mut q, u)? -= 1;
        }
        if quad & 2 == 2 {
            *slot(&mut q, w)? -= 1;
        }
        let mut x = item(&from, e)?;
        // Each aligned cell advances by at least one leaf.
        for _ in 0..len / g.leaf_nm() {
            *slot(&mut q, e)? = x;
            let c = locate(splits, g, q);
            let next = (item(&c.i, e)? + 1) << c.shift;
            if next <= x {
                return Err(MeshError::OutOfRange);
            }
            if next >= end {
                break;
            }
            push(cuts, next)?;
            x = next;
        }
    }
    if cuts.len() > 1 {
        cuts.as_mut_slice().sort_unstable();
        cuts.dedup();
    }
    Ok(())
}

/// The border of the square at `lo` (side `2^j`, normal axis `k`), walked counter-clockwise about
/// `+k` with every grid point on it, appended to `walk` (the first corner once).
fn border(splits: &[Cell], g: &Grid, lo: [i64; 3], k: usize, j: u32, walk: &mut V<'_, [i64; 3]>, cuts: &mut V<'_, i64>) -> Result<(), MeshError> {
    let (a, b) = ((k + 1) % 3, (k + 2) % 3);
    let side = 1i64 << j;
    let mut c1 = lo;
    *slot(&mut c1, a)? += side;
    let mut c3 = lo;
    *slot(&mut c3, b)? += side;
    for (from, along, forward) in [(lo, a, true), (c1, b, true), (c3, a, false), (lo, b, false)] {
        cuts_on(splits, g, from, along, side, cuts)?;
        let mut first = from;
        if !forward {
            *slot(&mut first, along)? += side;
        }
        push(walk, first)?;
        let mut p = from;
        if forward {
            for &x in cuts.as_slice() {
                *slot(&mut p, along)? = x;
                push(walk, p)?;
            }
        } else {
            for &x in cuts.as_slice().iter().rev() {
                *slot(&mut p, along)? = x;
                push(walk, p)?;
            }
        }
    }
    Ok(())
}

/// A facet of a cell: the square at `lo` of side `2^shift` on the cell's face of normal axis `k`
/// (its high face or its low one), and its border's span of the walk.
#[derive(Clone, Copy)]
struct Facet {
    lo: [i64; 3],
    start: usize,
    end: usize,
    shift: u32,
    face: u8,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Facet>() == 48);

/// A grid segment of a border whose ends differ, low end first, and its ends' values.
#[derive(Clone, Copy)]
struct Seg {
    p: [i64; 3],
    q: [i64; 3],
    vp: f64,
    vq: f64,
}

/// One segment of a cell's cycles: crossing `from` to crossing `to` (indices of the piece's
/// crossings), through the facet point `mid` when it has one.
#[derive(Clone, Copy)]
struct Link {
    from: usize,
    to: usize,
    mid: Option<D3>,
}

/// The facet point of a facet whose one segment joins crossings `u` and `v` (module
/// documentation), when it has one.
fn facet_point(r: &Tape<'_>, f: &Facet, u: (D3, Option<D3>), v: (D3, Option<D3>), leaf_nm: i64, sc: &mut Scratch<'_>, stats: &mut MeshStats) -> Result<Option<D3>, MeshError> {
    let k = usize::from(f.face / 2);
    let (a, b) = ((k + 1) % 3, (k + 2) % 3);
    let (Some(nu), Some(nv)) = (u.1, v.1) else { return Ok(None) };
    let flat = |n: D3| {
        let x = *n.get(a)?;
        let y = *n.get(b)?;
        let l = blaze_math::sqrt(x * x + y * y);
        if l.is_finite() && l >= 0.25 { Some([x / l, y / l]) } else { None }
    };
    let (Some([ux, uy]), Some([vx, vy])) = (flat(nu), flat(nv)) else { return Ok(None) };
    let det = ux * vy - uy * vx;
    if !(det.abs() >= 0.5) {
        return Ok(None);
    }
    let (pu, pv) = ((item(&u.0, a)?, item(&u.0, b)?), (item(&v.0, a)?, item(&v.0, b)?));
    let (ru, rv) = (ux * pu.0 + uy * pu.1, vx * pv.0 + vy * pv.1);
    let x = (ru * vy - uy * rv) / det;
    let y = (ux * rv - vx * ru) / det;
    let leaf = m(leaf_nm);
    let side = 1i64 << f.shift;
    let e = leaf_nm / 8;
    let (alo, ahi) = (m(item(&f.lo, a)? + e), m(item(&f.lo, a)? + side - e));
    let (blo, bhi) = (m(item(&f.lo, b)? + e), m(item(&f.lo, b)? + side - e));
    if !(x >= alo && x <= ahi && y >= blo && y <= bhi) {
        return Ok(None);
    }
    let (dx, dy) = (pv.0 - pu.0, pv.1 - pu.1);
    let cl = blaze_math::sqrt(dx * dx + dy * dy);
    if !cl.is_finite() || cl < f64::MIN_POSITIVE || !(((x - pu.0) * dy - (y - pu.1) * dx).abs() / cl > leaf / 2.0) {
        return Ok(None);
    }
    let mut p = [0.0f64; 3];
    *slot(&mut p, k)? = m(item(&f.lo, k)?);
    *slot(&mut p, a)? = x;
    *slot(&mut p, b)? = y;
    let [px, py, pz] = p;
    let fv = eval_point(r, Vec3::new(px, py, pz), sc)?;
    count_evals(&mut stats.points, &mut stats.work, 1, eval_count(r.len())?)?;
    if !fv.is_finite() {
        return Err(MeshError::OutOfRange);
    }
    Ok(if fv.abs() <= leaf / 2.0 { Some(p) } else { None })
}

/// One live cell cycle queued for batched 8-wide SIMD Newton `settle`.
struct CycleJob {
    cell_idx: usize,
    p0: usize,
    p1: usize,
    blo: D3,
    bhi: D3,
    x: D3,
    v: f64,
    gr: Vec3,
    active: bool,
}

/// Reusable scratch buffers across all `piece_triangles` calls in a `contour` run (zero per-piece
/// heap allocations once warmed up).
struct PieceScratch<'s> {
    local_splits: V<'s, Cell>,
    facets: V<'s, Facet>,
    walk: V<'s, [i64; 3]>,
    ranges: V<'s, (usize, usize)>,
    squares: V<'s, (i64, i64, u32)>,
    cuts: V<'s, i64>,
    pts: V<'s, [i64; 3]>,
    vals: V<'s, f64>,
    wv: V<'s, f64>,
    segs: V<'s, Seg>,
    cross: V<'s, (D3, Option<D3>)>,
    c_states: V<'s, CrossingState>,
    c_active: V<'s, usize>,
    c_squeeze: V<'s, usize>,
    c_next: V<'s, usize>,
    xs: V<'s, f64>,
    ys: V<'s, f64>,
    zs: V<'s, f64>,
    out: V<'s, f64>,
    grads: V<'s, Vec3>,
    positions: V<'s, D3>,
    links: V<'s, Link>,
    marks: V<'s, (usize, bool)>,
    all_poly: V<'s, D3>,
    poly_n: V<'s, Option<D3>>,
    cycles: V<'s, (usize, usize)>,
    seen: V<'s, bool>,
    jobs: V<'s, CycleJob>,
    cands: V<'s, D3>,
    centres: V<'s, P3>,
}

impl<'s> PieceScratch<'s> {
    fn new(s: Alloc<'s>) -> PieceScratch<'s> {
        PieceScratch {
            local_splits: V::new_in(s),
            facets: V::new_in(s),
            walk: V::new_in(s),
            ranges: V::new_in(s),
            squares: V::new_in(s),
            cuts: V::new_in(s),
            pts: V::new_in(s),
            vals: V::new_in(s),
            wv: V::new_in(s),
            segs: V::new_in(s),
            cross: V::new_in(s),
            c_states: V::new_in(s),
            c_active: V::new_in(s),
            c_squeeze: V::new_in(s),
            c_next: V::new_in(s),
            xs: V::new_in(s),
            ys: V::new_in(s),
            zs: V::new_in(s),
            out: V::new_in(s),
            grads: V::new_in(s),
            positions: V::new_in(s),
            links: V::new_in(s),
            marks: V::new_in(s),
            all_poly: V::new_in(s),
            poly_n: V::new_in(s),
            cycles: V::new_in(s),
            seen: V::new_in(s),
            jobs: V::new_in(s),
            cands: V::new_in(s),
            centres: V::new_in(s),
        }
    }
}

fn check_soup_size(current: usize, added: usize, most: u32) -> Result<(), MeshError> {
    let triangles = current.checked_add(added).ok_or(MeshError::OutOfRange)?;
    if triangles > blaze_int::idx(most) {
        return Err(MeshError::Weld(WeldError::TooManyTriangles { triangles, most }));
    }
    Ok(())
}

/// The triangles of a piece's stopped `cells` (module documentation, "Contouring") appended to
/// `soup`; the largest `|f|` at their centres.
fn piece_triangles(
    r: &Tape<'_>,
    cells: &[Cell],
    g: &Grid,
    soup: &mut V<'_, [P3; 3]>,
    most_triangles: u32,
    ps: &mut PieceScratch<'_>,
    sc: &mut Scratch<'_>,
    stats: &mut MeshStats,
) -> Result<f64, MeshError> {
    let instrs = eval_count(r.len())?;
    let leaf_nm = g.leaf_nm();

    // Each cell's facets and their borders (using only this piece's and its 26 neighbours' splits).
    ps.facets.clear();
    ps.walk.clear();
    ps.ranges.clear();
    for c in cells.iter() {
        let first = ps.facets.len();
        for face in 0..6u8 {
            let (k, high) = (usize::from(face / 2), face % 2 == 1);
            let (a, b) = ((k + 1) % 3, (k + 2) % 3);
            let w = (item(&c.i, k)? + i64::from(high)) << c.shift;
            ps.squares.clear();
            push(&mut ps.squares, (item(&c.i, a)? << c.shift, item(&c.i, b)? << c.shift, c.shift))?;
            // Every subdivision uses a distinct neighbouring split cell.
            let mut remaining = ps.local_splits.len();
            while let Some((qa, qb, j)) = ps.squares.pop() {
                if j > g.leaf && !ps.local_splits.is_empty() {
                    let mut q = [0i64; 3];
                    *slot(&mut q, k)? = if high { w } else { w - 1 };
                    *slot(&mut q, a)? = qa;
                    *slot(&mut q, b)? = qb;
                    if locate(ps.local_splits.as_slice(), g, q).shift < j {
                        remaining = remaining.checked_sub(1).ok_or(MeshError::OutOfRange)?;
                        let h = 1i64 << (j - 1);
                        for (da, db) in [(1i64, 1i64), (0, 1), (1, 0), (0, 0)] {
                            push(&mut ps.squares, (qa + da * h, qb + db * h, j - 1))?;
                        }
                        continue;
                    }
                }
                let mut lo = [0i64; 3];
                *slot(&mut lo, k)? = w;
                *slot(&mut lo, a)? = qa;
                *slot(&mut lo, b)? = qb;
                let start = ps.walk.len();
                border(ps.local_splits.as_slice(), g, lo, k, j, &mut ps.walk, &mut ps.cuts)?;
                push(&mut ps.facets, Facet { lo, start, end: ps.walk.len(), shift: j, face })?;
            }
        }
        push(&mut ps.ranges, (first, ps.facets.len()))?;
    }

    // A value at every border point, each point once, evaluated in 8-wide SIMD chunks.
    ps.pts.clear();
    extend(&mut ps.pts, ps.walk.as_slice())?;
    ps.pts.as_mut_slice().sort_unstable();
    ps.pts.dedup();
    let n_pts = ps.pts.len();
    ps.vals.clear();
    ps.vals.try_reserve(n_pts)?;
    for _ in 0..n_pts {
        push(&mut ps.vals, 0.0f64)?;
    }
    let mut cxs = [0.0f64; 64];
    let mut cys = [0.0f64; 64];
    let mut czs = [0.0f64; 64];
    let mut off = 0usize;
    while off < n_pts {
        let len = (n_pts - off).min(64);
        for k in 0..len {
            let p = item(ps.pts.as_slice(), off + k)?;
            let [px, py, pz] = p;
            *slot(&mut cxs, k)? = m(px);
            *slot(&mut cys, k)? = m(py);
            *slot(&mut czs, k)? = m(pz);
        }
        eval_simd(
            r,
            cxs.get(..len).ok_or(MeshError::OutOfRange)?,
            cys.get(..len).ok_or(MeshError::OutOfRange)?,
            czs.get(..len).ok_or(MeshError::OutOfRange)?,
            ps.vals.as_mut_slice().get_mut(off..off + len).ok_or(MeshError::OutOfRange)?,
            None,
            sc,
        )?;
        off += len;
    }
    count_evals(&mut stats.points, &mut stats.work, eval_count(n_pts)?, instrs)?;
    ps.wv.clear();
    ps.wv.try_reserve(ps.walk.len())?;
    for p in ps.walk.as_slice() {
        match ps.pts.as_slice().binary_search(p) {
            Ok(i) => push(&mut ps.wv, item(ps.vals.as_slice(), i)?)?,
            Err(_) => return Err(MeshError::Unpaired { cell: *p, shift: g.leaf }),
        }
    }

    // A crossing on every grid segment of a border whose ends differ, each segment once,
    // resolved in lockstep 8-wide SIMD bisection + a single 8-wide `eval_grads` batch.
    ps.segs.clear();
    for f in ps.facets.as_slice() {
        let len = f.end - f.start;
        for n in 0..len {
            let (i, j) = (f.start + n, f.start + (n + 1) % len);
            let (vi, vj) = (item(ps.wv.as_slice(), i)?, item(ps.wv.as_slice(), j)?);
            if inside(vi) == inside(vj) {
                continue;
            }
            let (a, b) = (item(ps.walk.as_slice(), i)?, item(ps.walk.as_slice(), j)?);
            let seg = if a < b {
                Seg { p: a, q: b, vp: vi, vq: vj }
            } else {
                Seg { p: b, q: a, vp: vj, vq: vi }
            };
            push(&mut ps.segs, seg)?;
        }
    }
    ps.segs.as_mut_slice().sort_unstable_by(|x, y| (x.p, x.q).cmp(&(y.p, y.q)));
    ps.segs.dedup_by_key(|x| (x.p, x.q));
    resolve_crossings_batch(r, leaf_nm, ps, sc, stats)?;

    // Each cell's cycles, collected first so all centres' Newton `settle` steps run in 8-wide SIMD.
    ps.all_poly.clear();
    ps.jobs.clear();
    for (ci, c) in cells.iter().enumerate() {
        let bug = MeshError::Unpaired { cell: c.i, shift: c.shift };
        ps.links.clear();
        let (f0, f1) = item(ps.ranges.as_slice(), ci)?;
        for fi in f0..f1 {
            let f = item(ps.facets.as_slice(), fi)?;
            ps.marks.clear();
            let len = f.end - f.start;
            for n in 0..len {
                let (i, j) = (f.start + n, f.start + (n + 1) % len);
                if inside(item(ps.wv.as_slice(), i)?) == inside(item(ps.wv.as_slice(), j)?) {
                    continue;
                }
                let (a, b) = (item(ps.walk.as_slice(), i)?, item(ps.walk.as_slice(), j)?);
                let key = if a < b { (a, b) } else { (b, a) };
                let Ok(id) = ps.segs.as_slice().binary_search_by(|x| (x.p, x.q).cmp(&key)) else {
                    return Err(bug);
                };
                // An ENTRY when the walk goes into the inside.
                push(&mut ps.marks, (id, inside(item(ps.wv.as_slice(), j)?)))?;
            }
            if ps.marks.is_empty() {
                continue;
            }
            let count = ps.marks.len();
            let Some(first) = ps.marks.as_slice().iter().position(|&(_, entry)| entry) else { return Err(bug) };
            if count % 2 != 0 {
                return Err(bug);
            }
            let pairs = count / 2;
            for n in 0..pairs {
                let (en, is_entry) = item(ps.marks.as_slice(), (first + 2 * n) % count)?;
                let (ex, is_exit_entry) = item(ps.marks.as_slice(), (first + 2 * n + 1) % count)?;
                if !is_entry || is_exit_entry {
                    return Err(bug);
                }
                let (from, to) = if f.face % 2 == 1 { (en, ex) } else { (ex, en) };
                // The two cells sharing the facet ask with the ends swapped: order them by
                // position, so both compute the same bits.
                let (a, b) = (item(ps.cross.as_slice(), en)?, item(ps.cross.as_slice(), ex)?);
                let (u, v) = if a.0 < b.0 { (a, b) } else { (b, a) };
                let mid = if pairs == 1 { facet_point(r, &f, u, v, leaf_nm, sc, stats)? } else { None };
                push(&mut ps.links, Link { from, to, mid })?;
            }
        }
        if ps.links.is_empty() {
            continue;
        }
        ps.links.as_mut_slice().sort_unstable_by_key(|l| l.from);
        if ps.links.as_slice().windows(2).any(|w| matches!(w, [a, b] if a.from == b.from)) {
            return Err(bug);
        }
        ps.seen.clear();
        for _ in 0..ps.links.len() {
            push(&mut ps.seen, false)?;
        }
        let poly_base = ps.all_poly.len();
        ps.poly_n.clear();
        ps.cycles.clear();
        for start in 0..ps.links.len() {
            if item(ps.seen.as_slice(), start)? {
                continue;
            }
            let p0 = ps.all_poly.len();
            let mut at = start;
            for _ in 0..ps.links.len() {
                if item(ps.seen.as_slice(), at)? {
                    return Err(bug);
                }
                *slot(ps.seen.as_mut_slice(), at)? = true;
                let l = item(ps.links.as_slice(), at)?;
                push(&mut ps.all_poly, item(ps.cross.as_slice(), l.from)?.0)?;
                push(&mut ps.poly_n, item(ps.cross.as_slice(), l.from)?.1)?;
                if let Some(mp) = l.mid {
                    push(&mut ps.all_poly, mp)?;
                    push(&mut ps.poly_n, None)?;
                }
                let Ok(next) = ps.links.as_slice().binary_search_by_key(&l.to, |x| x.from) else {
                    return Err(bug);
                };
                at = next;
                if at == start {
                    break;
                }
            }
            if at != start {
                return Err(bug);
            }
            push(&mut ps.cycles, (p0, ps.all_poly.len()))?;
        }
        // A cycle of two points cuts nothing off.
        let live = ps.cycles.as_slice().iter().filter(|&&(p0, p1)| p1 - p0 >= 3).count();
        if live == 0 {
            continue;
        }
        let side = 1i64 << c.shift;
        let lo = c.i.map(|v| v << c.shift);
        let (blo, bhi) = shrunk(lo, side, leaf_nm);
        for &(p0, p1) in ps.cycles.as_slice() {
            if p1 - p0 < 3 {
                continue;
            }
            let ring = ps.all_poly.as_slice().get(p0..p1).ok_or(MeshError::OutOfRange)?;
            let x0 = if live == 1 {
                place(ring, ps.poly_n.as_slice().get(p0 - poly_base..p1 - poly_base).ok_or(MeshError::OutOfRange)?, mean_of(ring))
            } else {
                mean_of(ring)
            };
            let x = clamp_point(x0, blo, bhi);
            push(&mut ps.jobs, CycleJob { cell_idx: ci, p0, p1, blo, bhi, x, v: 0.0, gr: Vec3::ZERO, active: true })?;
        }
    }

    // Batched 3-wave SIMD8 Newton `settle` across all live cycles in this piece (bit-equal to scalar `settle`).
    if !ps.jobs.is_empty() {
        let nj = ps.jobs.len();
        ps.xs.clear();
        ps.ys.clear();
        ps.zs.clear();
        ps.out.clear();
        ps.grads.clear();
        for job in ps.jobs.as_slice() {
            let [px, py, pz] = job.x;
            push(&mut ps.xs, px)?;
            push(&mut ps.ys, py)?;
            push(&mut ps.zs, pz)?;
            push(&mut ps.out, 0.0)?;
            push(&mut ps.grads, Vec3::ZERO)?;
        }
        eval_simd(r, ps.xs.as_slice(), ps.ys.as_slice(), ps.zs.as_slice(), ps.out.as_mut_slice(), Some(ps.grads.as_mut_slice()), sc)?;
        count_evals(&mut stats.grads, &mut stats.work, eval_count(nj)?, instrs)?;
        for (i, job) in ps.jobs.as_mut_slice().iter_mut().enumerate() {
            job.v = item(ps.out.as_slice(), i)?;
            job.gr = item(ps.grads.as_slice(), i)?;
        }
        for _ in 0..2 {
            ps.c_active.clear();
            ps.cands.clear();
            ps.xs.clear();
            ps.ys.clear();
            ps.zs.clear();
            for (i, job) in ps.jobs.as_mut_slice().iter_mut().enumerate() {
                if !job.active {
                    continue;
                }
                let Some(y) = newton_point(job.x, job.v, job.gr, job.blo, job.bhi) else {
                    job.active = false;
                    continue;
                };
                push(&mut ps.c_active, i)?;
                push(&mut ps.cands, y)?;
                let [px, py, pz] = y;
                push(&mut ps.xs, px)?;
                push(&mut ps.ys, py)?;
                push(&mut ps.zs, pz)?;
            }
            let na = ps.c_active.len();
            if na == 0 {
                break;
            }
            eval_simd(
                r,
                ps.xs.as_slice(),
                ps.ys.as_slice(),
                ps.zs.as_slice(),
                ps.out.as_mut_slice().get_mut(..na).ok_or(MeshError::OutOfRange)?,
                Some(ps.grads.as_mut_slice().get_mut(..na).ok_or(MeshError::OutOfRange)?),
                sc,
            )?;
            count_evals(&mut stats.grads, &mut stats.work, eval_count(na)?, instrs)?;
            for (k, &ji) in ps.c_active.as_slice().iter().enumerate() {
                let job = ps.jobs.as_mut_slice().get_mut(ji).ok_or(MeshError::OutOfRange)?;
                let w = item(ps.out.as_slice(), k)?;
                if !(w.abs() < job.v.abs()) {
                    job.active = false;
                } else {
                    job.x = item(ps.cands.as_slice(), k)?;
                    job.v = w;
                    job.gr = item(ps.grads.as_slice(), k)?;
                }
            }
        }
    }

    // Emit each cycle's fan in canonical cell & cycle order.
    ps.centres.clear();
    let mut far = 0.0f64;
    for (i, job) in ps.jobs.as_slice().iter().enumerate() {
        far = far.max(job.v.abs());
        let cx = narrow(job.x);
        push(&mut ps.centres, cx)?;
        if ps.jobs.as_slice().get(i + 1).map_or(true, |next| next.cell_idx != job.cell_idx) {
            // Sort a copy of the centres only, preserving canonical triangle order.
            ps.centres.as_mut_slice().sort_unstable_by_key(|p| p.map(|x| if x == 0.0 { 0 } else { x.to_bits() }));
            if ps.centres.as_slice().windows(2).any(|w| matches!(w, [a, b] if a == b)) {
                let c = item(cells, job.cell_idx)?;
                return Err(MeshError::CoincidentCentres { cell: c.i, shift: c.shift });
            }
            ps.centres.clear();
        }
        check_soup_size(soup.len(), job.p1 - job.p0, most_triangles)?;
        for n in job.p0..job.p1 {
            let next = if n + 1 == job.p1 { job.p0 } else { n + 1 };
            push(soup, [cx, narrow(item(ps.all_poly.as_slice(), n)?), narrow(item(ps.all_poly.as_slice(), next)?)])?;
        }
    }
    Ok(far)
}

// ---- redistance --------------------------------------------------------------------------

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct RedistanceOpts<'s> {
    /// Where the operand's tape, the samples and the crossings live.
    pub scratch: Alloc<'s>,
    /// The grid's spacing (the mesher's leaf is the natural choice).
    pub step: Length,
    /// Positive distance from the surface over which the grid holds distances.
    /// Beyond it, values are `±band`. Zero would erase every inside/outside sign.
    pub band: Length,
    /// The most grid values.
    pub most_values: u64 = 1 << 24,
}

/// Exact crossing fraction along a sign-changing grid edge `(va, vb)`.
#[inline]
fn crossing_frac(va: f64, vb: f64) -> f64 {
    // Finite opposite signs guarantee a nonzero difference. Halve both endpoints
    // when their difference exceeds the largest representable finite number.
    let d = va - vb;
    if d.is_finite() { va / d } else { (va * 0.5) / (va * 0.5 - vb * 0.5) }
}

/// Exact 1D squared distance (in grid-step units) to the nearest sub-voxel sign-changing edge
/// crossing along a grid line of length `len`, in two linear passes (`O(len)`).
fn scan_line_crossings(len: usize, get_val: impl Fn(usize) -> Result<f64, MeshError>, out: &mut [f64]) -> Result<(), MeshError> {
    let last = len.checked_sub(1).ok_or(MeshError::OutOfRange)?;
    let mut last_c: Option<f64> = None;
    let mut prev_v = get_val(0)?;
    let mut prev_in = inside(prev_v);
    *slot(out, 0)? = f64::INFINITY;
    for i in 1..len {
        let cur_v = get_val(i)?;
        let cur_in = inside(cur_v);
        if prev_in != cur_in {
            last_c = Some(grid_index(i - 1)? + crossing_frac(prev_v, cur_v));
        }
        *slot(out, i)? = match last_c {
            Some(c) => {
                let d = grid_index(i)? - c;
                d * d
            }
            None => f64::INFINITY,
        };
        prev_v = cur_v;
        prev_in = cur_in;
    }
    let mut next_c: Option<f64> = None;
    let mut next_v = get_val(last)?;
    let mut next_in = inside(next_v);
    for i in (0..last).rev() {
        let cur_v = get_val(i)?;
        let cur_in = inside(cur_v);
        if cur_in != next_in {
            next_c = Some(grid_index(i)? + crossing_frac(cur_v, next_v));
        }
        if let Some(c) = next_c {
            let d = c - grid_index(i)?;
            *slot(out, i)? = item(out, i)?.min(d * d);
        }
        next_v = cur_v;
        next_in = cur_in;
    }
    Ok(())
}

/// Exact 1D Felzenszwalb-Huttenlocher parabolic lower envelope in grid-step units:
/// `out[p] = min_q (f[q] + (p - q)^2)`, skipping entries `!(f[q] < cut_sq)`.
fn edt_1d(f: &[f64], out: &mut [f64], cut_sq: f64, v: &mut [usize], z: &mut [f64]) -> Result<(), MeshError> {
    let len = f.len();
    let mut count = 0usize;
    for (q, &fq) in f.iter().enumerate() {
        if !(fq < cut_sq) {
            continue;
        }
        let qf = grid_index(q)?;
        let mut start = f64::NEG_INFINITY;
        while let Some(k) = count.checked_sub(1) {
            let vk = item(v, k)?;
            let vkf = grid_index(vk)?;
            let s = 0.5 * ((fq - item(f, vk)?) / (qf - vkf) + (qf + vkf));
            if s > item(z, k)? {
                start = s;
                break;
            }
            count = k;
        }
        *slot(v, count)? = q;
        *slot(z, count)? = start;
        count += 1;
    }
    if count == 0 {
        for o in out.iter_mut() {
            *o = f64::INFINITY;
        }
        return Ok(());
    }
    let mut idx = 0usize;
    for p in 0..len {
        let pf = grid_index(p)?;
        while idx + 1 < count && item(z, idx + 1)? < pf {
            idx += 1;
        }
        let vp = item(v, idx)?;
        let d = pf - grid_index(vp)?;
        *slot(out, p)? = d * d + item(f, vp)?;
    }
    Ok(())
}

/// Exact `O(N)` 3D sub-voxel squared Euclidean distance (in grid-step squared units) from every
/// grid point to the nearest sign-changing grid-edge crossing, separated across X, Y, Z crossings:
/// - `A = FH_Y(F_X)` and `B = FH_X(F_Y)` give exact XY-plane squared distance to X and Y crossings;
/// - `FH_Z(min(A, B))` gives exact 3D squared distance to X and Y crossings;
/// - `FH_Y(FH_X(F_Z))` gives exact 3D squared distance to Z crossings;
/// - `min` of the two gives the exact 3D squared distance to all edge crossings in 5 linear passes.
fn exact_subvoxel_edt3(
    vals: &[f64],
    nx: usize,
    ny: usize,
    nz: usize,
    cut_sq: f64,
    out: &mut [f64],
    s: Alloc<'_>,
) -> Result<(), MeshError> {
    let stride_z = nx.checked_mul(ny).ok_or(MeshError::OutOfRange)?;
    let n_total = stride_z.checked_mul(nz).ok_or(MeshError::OutOfRange)?;
    if n_total == 0 || vals.len() != n_total || out.len() != n_total {
        return Err(MeshError::OutOfRange);
    }
    let max_dim = nx.max(ny).max(nz);
    let mut buf2 = filled(n_total, f64::INFINITY, s)?;
    let buf2 = buf2.as_mut_slice();
    let mut line_in = filled(max_dim, f64::INFINITY, s)?;
    let line_in = line_in.as_mut_slice();
    let mut line_out = filled(max_dim, f64::INFINITY, s)?;
    let line_out = line_out.as_mut_slice();
    let mut env_v = filled(max_dim, 0usize, s)?;
    let env_v = env_v.as_mut_slice();
    let mut env_z = filled(max_dim, 0.0f64, s)?;
    let env_z = env_z.as_mut_slice();

    // 1. X-crossings: 1D scan along X into `out`, then FH along Y in-place on `out`.
    for iz in 0..nz {
        let z_off = iz * stride_z;
        for iy in 0..ny {
            let row = z_off + iy * nx;
            scan_line_crossings(nx, |ix| Ok(item(vals, row + ix)?), out.get_mut(row..row + nx).ok_or(MeshError::OutOfRange)?)?;
        }
        for ix in 0..nx {
            let col = z_off + ix;
            for iy in 0..ny {
                *slot(line_in, iy)? = item(out, col + iy * nx)?;
            }
            edt_1d(
                line_in.get(..ny).ok_or(MeshError::OutOfRange)?,
                line_out.get_mut(..ny).ok_or(MeshError::OutOfRange)?,
                cut_sq,
                env_v,
                env_z,
            )?;
            for iy in 0..ny {
                *slot(out, col + iy * nx)? = item(line_out, iy)?;
            }
        }
    }

    // 2. Y-crossings: 1D scan along Y into `buf2`, then FH along X fused with `min` into `out`.
    for iz in 0..nz {
        let z_off = iz * stride_z;
        for ix in 0..nx {
            let col = z_off + ix;
            scan_line_crossings(ny, |iy| Ok(item(vals, col + iy * nx)?), line_out.get_mut(..ny).ok_or(MeshError::OutOfRange)?)?;
            for iy in 0..ny {
                *slot(buf2, col + iy * nx)? = item(line_out, iy)?;
            }
        }
        for iy in 0..ny {
            let row = z_off + iy * nx;
            edt_1d(
                buf2.get(row..row + nx).ok_or(MeshError::OutOfRange)?,
                line_out.get_mut(..nx).ok_or(MeshError::OutOfRange)?,
                cut_sq,
                env_v,
                env_z,
            )?;
            for ix in 0..nx {
                *slot(out, row + ix)? = item(out, row + ix)?.min(item(line_out, ix)?);
            }
        }
    }

    // 3. FH along Z on `out`: exact 3D squared distance to all X and Y crossings.
    for iy in 0..ny {
        let y_off = iy * nx;
        for ix in 0..nx {
            let base = y_off + ix;
            for iz in 0..nz {
                *slot(line_in, iz)? = item(out, base + iz * stride_z)?;
            }
            edt_1d(
                line_in.get(..nz).ok_or(MeshError::OutOfRange)?,
                line_out.get_mut(..nz).ok_or(MeshError::OutOfRange)?,
                cut_sq,
                env_v,
                env_z,
            )?;
            for iz in 0..nz {
                *slot(out, base + iz * stride_z)? = item(line_out, iz)?;
            }
        }
    }

    // 4. Z-crossings: 1D scan along Z into `buf2`, then FH along X, then FH along Y fused with `min` into `out`.
    for iy in 0..ny {
        let y_off = iy * nx;
        for ix in 0..nx {
            let base = y_off + ix;
            scan_line_crossings(nz, |iz| Ok(item(vals, base + iz * stride_z)?), line_out.get_mut(..nz).ok_or(MeshError::OutOfRange)?)?;
            for iz in 0..nz {
                *slot(buf2, base + iz * stride_z)? = item(line_out, iz)?;
            }
        }
    }
    for iz in 0..nz {
        let z_off = iz * stride_z;
        for iy in 0..ny {
            let row = z_off + iy * nx;
            edt_1d(
                buf2.get(row..row + nx).ok_or(MeshError::OutOfRange)?,
                line_out.get_mut(..nx).ok_or(MeshError::OutOfRange)?,
                cut_sq,
                env_v,
                env_z,
            )?;
            buf2.get_mut(row..row + nx).ok_or(MeshError::OutOfRange)?.copy_from_slice(line_out.get(..nx).ok_or(MeshError::OutOfRange)?);
        }
        for ix in 0..nx {
            let col = z_off + ix;
            for iy in 0..ny {
                *slot(line_in, iy)? = item(buf2, col + iy * nx)?;
            }
            edt_1d(
                line_in.get(..ny).ok_or(MeshError::OutOfRange)?,
                line_out.get_mut(..ny).ok_or(MeshError::OutOfRange)?,
                cut_sq,
                env_v,
                env_z,
            )?;
            for iy in 0..ny {
                *slot(out, col + iy * nx)? = item(out, col + iy * nx)?.min(item(line_out, iy)?);
            }
        }
    }
    Ok(())
}

/// Solves the grid of a redistance node (`Graph::redistance` gave `r`) and attaches it, so the
/// node compiles.
///
/// The grid covers the operand's box grown by `band`, on the absolute `step` lattice (a far edit
/// does not move it). Each value is the distance from the grid point to the nearest crossing of
/// the operand's zero set with a grid edge (linear interpolation of the edge's values), signed by
/// the operand at the point, and clamped to `±band`: within `step · √3 / 2` of the true distance
/// where that is below `band` (the crossings sample the surface at the grid's spacing). Points
/// and sums in grid order; no hash order.
pub fn solve_redistance<P: Planted<CadPlant>>(g: &mut Graph<'_, P>, r: Solid<Exact>, o: RedistanceOpts<'_>) -> Result<(), MeshError> {
    solve_redistance_planted(g, r, o, NoPlant)
}

/// [`solve_redistance`] with a planted bug, for the tests' controls.
pub fn solve_redistance_planted<P: Planted<CadPlant>>(
    g: &mut Graph<'_, P>,
    r: Solid<Exact>,
    o: RedistanceOpts<'_>,
    plant: impl Planted<RedistancePlant>,
) -> Result<(), MeshError> {
    let s = o.scratch;
    let (step, band) = (o.step.as_nm(), o.band.as_nm());
    if step < 1 || band < 1 {
        return Err(MeshError::BadGrid { step: o.step, band: o.band });
    }
    let (_, local) = g.split_placement(r).map_err(MeshError::Graph)?;
    let Node::Redistance { inner } = *g.node(local.id()) else {
        return Err(MeshError::NotRedistance);
    };
    let t = compile(g, inner, CompileOpts { alloc: s, .. }).map_err(MeshError::Compile)?;
    let b = g.aabb(inner);
    let (blo, bhi) = (b.lo.to_array(), b.hi.to_array());
    if b.is_empty() || !blo.iter().chain(bhi.iter()).all(|x| x.is_finite()) {
        return Err(MeshError::Unbounded);
    }
    let mut origin = [0i64; 3];
    let mut dims = [0u32; 3];
    for k in 0..3 {
        let (l, h) = (blaze_math::floor(item(&blo, k)? * 1e9), blaze_math::ceil(item(&bhi, k)? * 1e9));
        if !l.is_finite() || !h.is_finite() || l.abs() >= 1e18 || h.abs() >= 1e18 {
            return Err(MeshError::OutOfRange);
        }
        let lo = crate::geom::trunc_i64(l).checked_sub(band).ok_or(MeshError::OutOfRange)?.div_euclid(step);
        let hi = crate::geom::trunc_i64(h).checked_add(band).ok_or(MeshError::OutOfRange)?.div_euclid(step)
            .checked_add(1).ok_or(MeshError::OutOfRange)?;
        *slot(&mut origin, k)? = lo.checked_mul(step).ok_or(MeshError::OutOfRange)?;
        // Prove both operations of origin + step * i for every sample on this axis.
        let span = hi.checked_sub(lo).ok_or(MeshError::OutOfRange)?;
        let offset = span.checked_mul(step).ok_or(MeshError::OutOfRange)?;
        origin.get(k).ok_or(MeshError::OutOfRange)?.checked_add(offset).ok_or(MeshError::OutOfRange)?;
        let d = span.checked_add(1).ok_or(MeshError::OutOfRange)?;
        let Ok(dim) = u32::try_from(d) else {
            return Err(MeshError::TooManyGridValues { values: u64::MAX, most: o.most_values });
        };
        *slot(&mut dims, k)? = dim;
    }
    let most = o.most_values.min(u64::from(g.limits().most_grid_values));
    let [dx, dy, dz] = dims.map(u64::from);
    let n = dx.checked_mul(dy).and_then(|xy| xy.checked_mul(dz))
        .ok_or(MeshError::TooManyGridValues { values: u64::MAX, most })?;
    if n > most {
        return Err(MeshError::TooManyGridValues { values: n, most });
    }
    let [nx, ny, nz] = dims.map(blaze_int::idx);
    let [ox, oy, oz] = origin;
    let n_total = usize::try_from(n).map_err(grid_overflow)?;
    let mut sc = Scratch::new(s);
    let mut vals = filled(n_total, 0.0f64, s)?;
    let vals = vals.as_mut_slice();

    // Sample the entire 3D grid in 8-wide SIMD batches (64 points per batch).
    let mut px_table = filled(nx, 0.0f64, s)?;
    let px_table = px_table.as_mut_slice();
    for ix in 0..nx {
        *slot(px_table, ix)? = m(ox + step * i64::try_from(ix).map_err(grid_overflow)?);
    }
    let mut cxs = [0.0f64; 64];
    let mut cys = [0.0f64; 64];
    let mut czs = [0.0f64; 64];
    let mut batch_len = 0usize;
    let mut batch_start = 0usize;
    for iz in 0..nz {
        let pz = m(oz + step * i64::try_from(iz).map_err(grid_overflow)?);
        for iy in 0..ny {
            let py = m(oy + step * i64::try_from(iy).map_err(grid_overflow)?);
            for ix in 0..nx {
                *slot(&mut cxs, batch_len)? = item(px_table, ix)?;
                *slot(&mut cys, batch_len)? = py;
                *slot(&mut czs, batch_len)? = pz;
                batch_len += 1;
                if batch_len == 64 {
                    eval_simd(
                        &t,
                        &cxs,
                        &cys,
                        &czs,
                        vals.get_mut(batch_start..batch_start + 64).ok_or(MeshError::OutOfRange)?,
                        None,
                        &mut sc,
                    )?;
                    batch_start += 64;
                    batch_len = 0;
                }
            }
        }
    }
    if batch_len > 0 {
        eval_simd(
            &t,
            cxs.get(..batch_len).ok_or(MeshError::OutOfRange)?,
            cys.get(..batch_len).ok_or(MeshError::OutOfRange)?,
            czs.get(..batch_len).ok_or(MeshError::OutOfRange)?,
            vals.get_mut(batch_start..batch_start + batch_len).ok_or(MeshError::OutOfRange)?,
            None,
            &mut sc,
        )?;
    }

    // Exact O(N) 3D sub-voxel squared Euclidean distance transform to all sign-changing edges.
    let step_m = m(step);
    let band_m = m(band);
    let band_steps = grid_float(band) / grid_float(step) + 1.0;
    let cut_sq = band_steps * band_steps;
    let mut out = filled(n_total, f64::INFINITY, s)?;
    let out = out.as_mut_slice();
    exact_subvoxel_edt3(vals, nx, ny, nz, cut_sq, out, s)?;
    let unsigned = plant.has(RedistancePlant::Unsigned);
    for (here, o) in out.iter_mut().enumerate() {
        let d = if o.is_finite() { (blaze_math::sqrt((*o).max(0.0)) * step_m).min(band_m) } else { band_m };
        *o = if inside(item(vals, here)?) && !unsigned { -d } else { d };
    }
    g.attach_grid(
        r,
        GridOpts { origin: origin.map(Length::nm), step: o.step, dims, values: out, band: o.band, .. },
    )
    .map_err(MeshError::Graph)
}
