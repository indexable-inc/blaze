//! THE TAPE: a field as a flat SSA program of fixed-size instructions, canonical, and the
//! register program the interpreters run.
//!
//! # Form
//!
//! An [`Instr`] is 24 bytes: an [`Op`] byte, four operand indices (`u32`, each an EARLIER
//! instruction; unused ones are zero) and one `extra` word (a constant pool index or a table
//! index). Constants live in a pool of f64 (a `Const` reads one, a `Row` four, a `BoxBound`
//! six, a `PowConst` its exponent); path and grid tables live in a data block. The
//! register program beside it is 16 bytes an instruction (`u16` registers), made by one forward
//! scan with last uses (a value's register is freed after its last reader, freed registers are
//! reused last-in first-out), so an interpreter's working set is the number of values live at
//! once, not the tape's length.
//!
//! # Canonical
//!
//! Every tape this crate makes (by [`crate::compile`], [`crate::simplify`] and
//! [`crate::section`]) is the output of ONE emitter (a decoded tape is what was encoded, its
//! digest taken again from its bytes): a depth-first post-order walk from the
//! root, operands in order, with hash-consing (one instruction per distinct op and operands),
//! constant folding (an op of constants becomes the constant the point interpreter would compute)
//! and the bit-exact identities (`x * 1`, `x / 1`, `x - 0`, `-(-x)`, `min(x, x)`, `max(x, x)`,
//! `select(.., c, c)`). The walk visits only what the root reaches, so the emitter is also the
//! dead-code pass. Two tapes of one DAG are therefore equal byte for byte however the DAG was
//! built or what was simplified away around it, and [`Tape::digest`] is a key: it is what a
//! region of a mesh is keyed by (the simplified tape's digest, the box and the tolerance).
//!
//! # Cost
//!
//! Emitting is linear in the instructions reached (one hash probe each); register allocation is
//! one forward pass; the digest one BLAKE3 pass over the encoded bytes. A rewrite that could
//! orphan an instruction already emitted (a fold) marks the emitter, and only then is a second
//! emitting pass run to drop it.
//!
//! # Encoding
//!
//! Little-endian, in this order: `BCFT`, the schema digest (32 bytes), the level byte and three
//! zero bytes, the root, the counts (instructions, pool, tables, data, each `u32`), the box (six
//! f64), the instructions (24 bytes each: op, three zero bytes, four operands, extra), the pool
//! (f64 bits), the tables (kind byte, three zero bytes, start, length, eight f64 of head) and
//! the data (f64 bits). The DIGEST covers everything but the box: the box is where the root's
//! solid lies, metadata a simplified tape inherits from its whole model, and a region key must
//! not change when a part far away grows. [`Tape::decode`] checks every byte before the tape is
//! used.

use blaze_blake3::Hasher;
use blaze_hash::cap::Map;
use blaze_math::{Aabb3, Vec3};
use blaze_own::planted::Planted;
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec, replace_linear};

use crate::{Limits, idx, narrow, wide};
use crate::error::{CompileError, DecodeError};
use crate::level::Level;
use crate::node::Digest;
use crate::plant::CadPlant;
use crate::profile::SEG_WIDTH;

/// An instruction's operation.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    /// The query point's coordinates.
    X = 0,
    Y = 1,
    Z = 2,
    /// `pool[extra]`.
    Const = 3,
    Neg = 4,
    Abs = 5,
    Sqrt = 6,
    Square = 7,
    Sin = 8,
    Cos = 9,
    /// Halves away from zero.
    Round = 10,
    Add = 11,
    Sub = 12,
    Mul = 13,
    Div = 14,
    /// `if b < a { b } else { a }`: a choice site.
    Min = 15,
    /// `if a < b { b } else { a }`: a choice site.
    Max = 16,
    /// `atan2(a, b)`: `a` is `y`.
    Atan2 = 17,
    /// `a ^ pool[extra]`, `a >= 0`.
    PowConst = 18,
    /// `if a < b { c } else { d }`: a choice site.
    Select = 19,
    /// `k0 a + k1 b + k2 c + k3` with `k = pool[extra..extra + 4]`, summed in that order: a
    /// local coordinate.
    Row = 20,
    /// `max_i(|p_i - centre_i| - half_i)` of `p = (a, b, c)`, centre and half extents at
    /// `pool[extra..extra + 6]`: a bound of the distance to the box.
    BoxBound = 21,
    /// The signed distance at `(a, b)` to the closed path of table `extra`.
    Path2 = 22,
    /// The solved distance grid of table `extra` at `(a, b, c)`.
    Grid3 = 23,
}

impl Op {
    const fn byte(self) -> u8 {
        match self {
            Op::X => 0,
            Op::Y => 1,
            Op::Z => 2,
            Op::Const => 3,
            Op::Neg => 4,
            Op::Abs => 5,
            Op::Sqrt => 6,
            Op::Square => 7,
            Op::Sin => 8,
            Op::Cos => 9,
            Op::Round => 10,
            Op::Add => 11,
            Op::Sub => 12,
            Op::Mul => 13,
            Op::Div => 14,
            Op::Min => 15,
            Op::Max => 16,
            Op::Atan2 => 17,
            Op::PowConst => 18,
            Op::Select => 19,
            Op::Row => 20,
            Op::BoxBound => 21,
            Op::Path2 => 22,
            Op::Grid3 => 23,
        }
    }

    /// The op of a byte.
    pub const fn from_byte(b: u8) -> Option<Op> {
        match b {
            0 => Some(Op::X),
            1 => Some(Op::Y),
            2 => Some(Op::Z),
            3 => Some(Op::Const),
            4 => Some(Op::Neg),
            5 => Some(Op::Abs),
            6 => Some(Op::Sqrt),
            7 => Some(Op::Square),
            8 => Some(Op::Sin),
            9 => Some(Op::Cos),
            10 => Some(Op::Round),
            11 => Some(Op::Add),
            12 => Some(Op::Sub),
            13 => Some(Op::Mul),
            14 => Some(Op::Div),
            15 => Some(Op::Min),
            16 => Some(Op::Max),
            17 => Some(Op::Atan2),
            18 => Some(Op::PowConst),
            19 => Some(Op::Select),
            20 => Some(Op::Row),
            21 => Some(Op::BoxBound),
            22 => Some(Op::Path2),
            23 => Some(Op::Grid3),
            _ => None,
        }
    }

    /// The op's name.
    pub const fn name(self) -> &'static str {
        match self {
            Op::X => "x",
            Op::Y => "y",
            Op::Z => "z",
            Op::Const => "const",
            Op::Neg => "neg",
            Op::Abs => "abs",
            Op::Sqrt => "sqrt",
            Op::Square => "square",
            Op::Sin => "sin",
            Op::Cos => "cos",
            Op::Round => "round",
            Op::Add => "add",
            Op::Sub => "sub",
            Op::Mul => "mul",
            Op::Div => "div",
            Op::Min => "min",
            Op::Max => "max",
            Op::Atan2 => "atan2",
            Op::PowConst => "powc",
            Op::Select => "select",
            Op::Row => "row",
            Op::BoxBound => "boxbound",
            Op::Path2 => "path2",
            Op::Grid3 => "grid3",
        }
    }

    /// How many value operands it reads (`a`, `b`, `c`, `d` in order).
    pub const fn arity(self) -> usize {
        match self {
            Op::X | Op::Y | Op::Z | Op::Const => 0,
            Op::Neg | Op::Abs | Op::Sqrt | Op::Square | Op::Sin | Op::Cos | Op::Round | Op::PowConst => 1,
            Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Min | Op::Max | Op::Atan2 | Op::Path2 => 2,
            Op::Row | Op::BoxBound | Op::Grid3 => 3,
            Op::Select => 4,
        }
    }

    /// How many pool constants `extra` names.
    pub const fn pool(self) -> usize {
        match self {
            Op::Const | Op::PowConst => 1,
            Op::Row => 4,
            Op::BoxBound => 6,
            Op::X | Op::Y | Op::Z | Op::Neg | Op::Abs | Op::Sqrt | Op::Square | Op::Sin | Op::Cos
            | Op::Round | Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Min | Op::Max | Op::Atan2
            | Op::Select | Op::Path2 | Op::Grid3 => 0,
        }
    }

    /// Whether `extra` names a table.
    pub const fn table(self) -> bool {
        matches!(self, Op::Path2 | Op::Grid3)
    }

    /// Whether it is a choice site (`eval_box` records a [`crate::Choice`] for it).
    pub const fn choice(self) -> bool {
        matches!(self, Op::Min | Op::Max | Op::Select)
    }
}

/// One SSA instruction (24 bytes).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Instr {
    pub op: Op,
    /// Earlier instructions read; unused ones are zero.
    pub args: [u32; 4],
    /// A pool index or a table index; zero when the op has neither.
    pub extra: u32,
}

/// The size of an [`Instr`] in the encoding.
pub const INSTR_BYTES: usize = 24;

/// What a table holds.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum TableKind {
    /// Path rows, `SEG_WIDTH` values each; the head is unused (zeros).
    Path2 = 0,
    /// Grid values, `i` fastest; the head is `[origin x, y, z, step, band, nx, ny, nz]`.
    Grid3 = 1,
}

impl TableKind {
    const fn byte(self) -> u8 {
        match self {
            TableKind::Path2 => 0,
            TableKind::Grid3 => 1,
        }
    }
}

/// A table: its kind, its head and its rows `data[start..start + len]`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) struct Table {
    pub kind: TableKind,
    pub head: [f64; 8],
    pub start: u32,
    pub len: u32,
}

/// Coarse min-max block edge length (`4 x 4 x 4` voxels per level-1 block,
/// `16 x 16 x 16` voxels per level-2 superblock).
pub(crate) const GRID_BLOCK: usize = 4;
pub(crate) const GRID_SUPER: usize = GRID_BLOCK * GRID_BLOCK;

/// Coarse min-max summary metadata for one [`Table`] (zeros for `Path2`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct GridSummary {
    pub b1_start: u32,
    pub b1_dims: [u32; 3],
    pub b2_start: u32,
    pub b2_dims: [u32; 3],
}

/// One register instruction (16 bytes): the SSA instruction with registers for indices.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RInstr {
    pub op: Op,
    pub out: u16,
    pub args: [u16; 4],
    pub extra: u32,
}

/// A compiled field (see the module).
pub struct Tape<'a> {
    // The release function must accept every storage lifetime. Simplified
    // and parent tapes can then share the shorter of their lifetimes.
    pub(crate) buffers: LinearGuard<TapeBuffers<'a>, for<'b> fn(TapeBuffers<'b>)>,
    pub(crate) root: u32,
    pub(crate) level: Level,
    pub(crate) aabb: Aabb3,
    pub(crate) sites: u32,
    pub(crate) regs: u32,
    pub(crate) out: u16,
    pub(crate) digest: Digest,
    pub(crate) limits: Limits,
}

pub(crate) struct TapeBuffers<'a> {
    alloc: Alloc<'a>,
    pub(crate) instrs: Vec<Instr>,
    pub(crate) pool: Vec<f64>,
    pub(crate) tables: Vec<Table>,
    pub(crate) data: Vec<f64>,
    pub(crate) grid_blocks: Vec<[f64; 2]>,
    pub(crate) grid_summaries: Vec<GridSummary>,
    pub(crate) prog: Vec<RInstr>,
}

impl<'a> DropWith<Alloc<'a>> for TapeBuffers<'a> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.instrs.drop_with(alloc);
        self.pool.drop_with(alloc);
        self.tables.drop_with(alloc);
        self.data.drop_with(alloc);
        self.grid_blocks.drop_with(alloc);
        self.grid_summaries.drop_with(alloc);
        self.prog.drop_with(alloc);
    }
}

/// The schema text the schema digest is taken of: the op table and the layout. Any change to
/// either changes it, and a tape written under another schema is refused.
const SCHEMA: &str = "blaze-cad-field tape v1: instr 24 bytes (op u8, 3 zero, a b c d u32, extra u32) LE; \
ops x y z const neg abs sqrt square sin cos round add sub mul div min max atan2 powc select row boxbound path2 grid3; \
pool f64; table (kind u8, 3 zero, start u32, len u32, head 8 f64); path rows 8 f64 (x0 y0 x1 y1 cx cy r bulge); \
grid head (ox oy oz step band nx ny nz), values i fastest; min = b<a?b:a; max = a<b?b:a; select = a<b?c:d; \
row sums k0a+k1b then +k2c then +k3; boxbound max over x y z of |p-c|-h";

/// The schema's digest.
pub fn schema_digest() -> Digest {
    let mut h = Hasher::new_derive_key("blaze-cad-field tape schema 1");
    h.update(SCHEMA.as_bytes());
    h.finalize()
}

/// What a write includes.
#[derive(Clone, Copy)]
struct Writes {
    aabb: bool,
    pool: bool,
    pool_as_f32: bool,
}

const MAGIC: [u8; 4] = *b"BCFT";

#[cfg(test)]
#[test]
fn search_digest_includes_root_box_but_piece_digest_ignores_it() {
    use crate::tests::ok;
    use crate::{BoxOpts, CompileOpts, Graph, GraphOpts, compile};
    let alloc = blaze_own::testing::heap().alloc();
    let mut graph = Graph::new(GraphOpts { alloc, .. });
    let solid = ok(graph.cuboid(BoxOpts { size: [blaze_units::Length::mm(1.0); 3], .. }));
    let mut tape = ok(compile(&graph, solid.id(), CompileOpts { alloc, .. }));
    let shape = tape.digest();
    let search = tape.search_digest();
    tape.aabb.hi.x += 1.0;
    assert_eq!(shape, tape.digest());
    assert_ne!(search, tape.search_digest());
}

impl<'a> Tape<'a> {
    /// Instructions.
    pub fn len(&self) -> usize {
        self.buffers.instrs.len()
    }

    /// Whether there are none (never, for a tape this crate made).
    pub fn is_empty(&self) -> bool {
        self.buffers.instrs.is_empty()
    }

    /// The SSA instructions.
    pub fn instrs(&self) -> &[Instr] {
        &self.buffers.instrs
    }

    /// The root's index.
    pub fn root(&self) -> u32 {
        self.root
    }

    /// The tape's digest: BLAKE3 of its encoding without the box (see the module).
    pub fn digest(&self) -> Digest {
        self.digest
    }

    /// Identity for searches that subdivide the root box. Unlike a mesh piece key,
    /// a budgeted search can change its result when only that box changes.
    pub fn search_digest(&self) -> Digest {
        let mut h = Hasher::new_derive_key("blaze-cad-field bounded search 1");
        h.update(&self.digest);
        for corner in [self.aabb.lo, self.aabb.hi] {
            for x in corner.to_array() {
                h.update(&x.to_le_bytes());
            }
        }
        h.finalize()
    }

    /// The level of the field it computes.
    pub fn level(&self) -> Level {
        self.level
    }

    /// The box the root's solid lies in (world frame).
    pub fn aabb(&self) -> Aabb3 {
        self.aabb
    }

    /// Choice sites.
    pub fn sites(&self) -> u32 {
        self.sites
    }

    /// Registers the interpreters need.
    pub fn registers(&self) -> u32 {
        self.regs
    }

    /// The limits it was made under (a simplified tape keeps them).
    pub fn limits(&self) -> &Limits {
        &self.limits
    }

    /// The values of its `Const` instructions, in order.
    pub fn consts(&self) -> impl Iterator<Item = f64> + '_ {
        self.buffers.instrs.iter().filter(|i| i.op == Op::Const).filter_map(|i| self.buffers.pool.get(idx(i.extra)).copied())
    }

    /// Whether a `Const` instruction holds exactly `v`.
    pub fn holds_const(&self, v: f64) -> bool {
        self.consts().any(|c| c.to_bits() == v.to_bits())
    }

    /// Appends the encoding to `out`.
    pub fn encode(&self, out: &mut Vec<u8>) -> Result<(), blaze_own::AllocFailure> using alloc: Alloc<'_> {
        self.encode_with(out, blaze_own::planted::NoPlant)
    }

    /// [`Tape::encode`] through the plant seam.
    pub fn encode_with(&self, out: &mut Vec<u8>, plant: impl Planted<CadPlant>) -> Result<(), blaze_own::AllocFailure> using alloc: Alloc<'_> {
        let parts = Writes { aabb: true, pool: true, pool_as_f32: plant.has(CadPlant::EncodeConstsAsF32) };
        let start = out.len();
        let mut written = Ok(());
        self.write(|bytes| {
            if written.is_ok() {
                written = with alloc = alloc { out.try_extend_from_slice(bytes) };
            }
        }, parts);
        if written.is_err() {
            out.truncate(start);
        }
        written
    }

    fn write(&self, mut put: impl FnMut(&[u8]), parts: Writes) {
        put(&MAGIC);
        put(&schema_digest());
        let level = match self.level {
            Level::Bound => 0,
            Level::Outside => 1,
            Level::Inside => 2,
            Level::Exact => 3,
        };
        put(&[level, 0, 0, 0]);
        put(&self.root.to_le_bytes());
        for n in [self.buffers.instrs.len(), self.buffers.pool.len(), self.buffers.tables.len(), self.buffers.data.len()] {
            // Construction and decoding both limit every column to u32::MAX.
            put(&u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes());
        }
        if parts.aabb {
            for v in self.aabb.lo.to_array().iter().chain(self.aabb.hi.to_array().iter()) {
                put(&v.to_bits().to_le_bytes());
            }
        }
        for i in self.buffers.instrs.iter() {
            put(&[i.op.byte(), 0, 0, 0]);
            for a in i.args {
                put(&a.to_le_bytes());
            }
            put(&i.extra.to_le_bytes());
        }
        if parts.pool {
            for v in self.buffers.pool.iter() {
                let v = if parts.pool_as_f32 { f64::from(narrow(*v)) } else { *v };
                put(&v.to_bits().to_le_bytes());
            }
        }
        for t in self.buffers.tables.iter() {
            put(&[t.kind.byte(), 0, 0, 0]);
            put(&t.start.to_le_bytes());
            put(&t.len.to_le_bytes());
            for v in t.head {
                put(&v.to_bits().to_le_bytes());
            }
        }
        for v in self.buffers.data.iter() {
            put(&v.to_bits().to_le_bytes());
        }
    }

    /// The tape `bytes` encode, every byte checked, in `alloc`, under `limits`.
    pub fn decode(bytes: &[u8], alloc: Alloc<'a>, limits: Limits) -> Result<Tape<'a>, DecodeError> {
        let mut r = Reader { bytes, at: 0 };
        if r.take::<4>()? != MAGIC {
            return Err(DecodeError::Magic);
        }
        if r.take::<32>()? != schema_digest() {
            return Err(DecodeError::Schema);
        }
        let [level, a, b, c] = r.take::<4>()?;
        if [a, b, c] != [0; 3] {
            return Err(DecodeError::Schema);
        }
        let level = match level {
            0 => Level::Bound,
            1 => Level::Outside,
            2 => Level::Inside,
            3 => Level::Exact,
            byte => return Err(DecodeError::Level { byte }),
        };
        let root = r.u32()?;
        let (n, np, nt, nd) = (r.u32()?, r.u32()?, r.u32()?, r.u32()?);
        // All four counts are u32, so even the largest sum fits u64.
        let most = u64::from(limits.most_instrs);
        if u64::from(n) > most {
            return Err(DecodeError::TooLong { most });
        }
        let need = wide(r.at) + 48 + u64::from(n) * wide(INSTR_BYTES)
            + u64::from(np) * 8 + u64::from(nt) * 76 + u64::from(nd) * 8;
        let have = wide(bytes.len());
        if need > have {
            return Err(DecodeError::Short { need, have });
        }
        if need < have {
            return Err(DecodeError::Trailing { extra: have - need });
        }
        if root >= n {
            return Err(DecodeError::Root { root, len: u64::from(n) });
        }
        // A single instruction can name at most six pool words and one
        // table. The exact byte count above also bounds all four buffers.
        if u64::from(np) > most * 6 {
            return Err(DecodeError::TooLong { most: most * 6 });
        }
        if u64::from(nt) > most {
            return Err(DecodeError::TooLong { most });
        }
        let mut f = [0.0; 6];
        for v in f.iter_mut() {
            *v = f64::from_bits(r.u64()?);
            // Infinite endpoints represent empty and unbounded solids.
            if v.is_nan() {
                return Err(DecodeError::NonFinite { at: wide(r.at) - 8 });
            }
        }
        let [x0, y0, z0, x1, y1, z1] = f;
        let aabb = Aabb3::new(Vec3::new(x0, y0, z0), Vec3::new(x1, y1, z1));
        let mut instrs = with alloc = alloc { crate::work_vec::<Instr>(idx(n)).map_err(DecodeError::Alloc)? };
        for at in 0..n {
            let [byte, p, q, s] = r.take::<4>()?;
            let Some(op) = Op::from_byte(byte) else {
                return Err(DecodeError::Op { at: u64::from(at), byte });
            };
            let mut args = [0u32; 4];
            for (k, a) in args.iter_mut().enumerate() {
                *a = r.u32()?;
                let ok = if k < op.arity() { *a < at } else { *a == 0 };
                if !ok || [p, q, s] != [0, 0, 0] {
                    return Err(DecodeError::Operand { at: u64::from(at), operand: *a });
                }
            }
            let extra = r.u32()?;
            let ok_extra = if op.pool() > 0 {
                u64::from(extra) + wide(op.pool()) <= u64::from(np)
            } else if op.table() {
                extra < nt
            } else {
                extra == 0
            };
            if !ok_extra {
                return Err(if op.table() { DecodeError::Table { at: u64::from(at) } } else { DecodeError::Pool { at: u64::from(at) } });
            }
            with alloc = alloc { instrs.try_push(Instr { op, args, extra }).map_err(|err| DecodeError::Alloc(err.why))? };
        }
        let pool_start = wide(r.at);
        let mut pool = with alloc = alloc { crate::work_vec::<f64>(idx(np)).map_err(DecodeError::Alloc)? };
        for _ in 0..np {
            let value = f64::from_bits(r.u64()?);
            if value.is_nan() {
                return Err(DecodeError::NonFinite { at: wide(r.at) - 8 });
            }
            with alloc = alloc { pool.try_push(value).map_err(|err| DecodeError::Alloc(err.why))? };
        }
        let mut tables = with alloc = alloc { crate::work_vec::<Table>(idx(nt)).map_err(DecodeError::Alloc)? };
        // Each table owns its rows. Aliasing could amplify one small input into
        // quadratic grid summary work and wrap the summary offsets.
        let mut next_row = 0u32;
        for at in 0..nt {
            let [byte, p, q, s] = r.take::<4>()?;
            let kind = match byte {
                0 => TableKind::Path2,
                1 => TableKind::Grid3,
                _ => return Err(DecodeError::Table { at: u64::from(at) }),
            };
            let (start, len) = (r.u32()?, r.u32()?);
            let mut head = [0.0; 8];
            for v in head.iter_mut() {
                *v = f64::from_bits(r.u64()?);
                if !v.is_finite() {
                    return Err(DecodeError::NonFinite { at: wide(r.at) - 8 });
                }
            }
            if start != next_row || len > nd - next_row {
                return Err(DecodeError::Table { at: u64::from(at) });
            }
            next_row += len;
            let shaped = match kind {
                TableKind::Path2 => {
                    if idx(len) / SEG_WIDTH > idx(limits.most_profile_points) {
                        return Err(DecodeError::TooLong { most: u64::from(limits.most_profile_points) });
                    }
                    len != 0 && idx(len) % SEG_WIDTH == 0
                }
                TableKind::Grid3 => {
                    if len > limits.most_grid_values {
                        return Err(DecodeError::TooLong { most: u64::from(limits.most_grid_values) });
                    }
                    let [_, _, _, _, band, _, _, _] = head;
                    band >= 0.0 && crate::eval::grid_dims(&head, idx(len)).is_some()
                }
            };
            if [p, q, s] != [0, 0, 0] || !shaped {
                return Err(DecodeError::Table { at: u64::from(at) });
            }
            with alloc = alloc { tables.try_push(Table { kind, head, start, len }).map_err(|err| DecodeError::Alloc(err.why))? };
        }
        if next_row != nd {
            return Err(DecodeError::Table { at: u64::from(nt) });
        }
        for (at, i) in instrs.iter().enumerate() {
            let at = wide(at);
            if i.op.table() {
                let table = tables.get(idx(i.extra)).ok_or(DecodeError::Table { at })?;
                if !matches!((i.op, table.kind), (Op::Path2, TableKind::Path2) | (Op::Grid3, TableKind::Grid3)) {
                    return Err(DecodeError::Table { at });
                }
            }
            // Infinite scalar constants encode empty fields and their negations.
            if i.op != Op::Const && i.op.pool() != 0 {
                let values = pool.get(idx(i.extra)..).and_then(|tail| tail.get(..i.op.pool()))
                    .ok_or(DecodeError::Pool { at })?;
                for (j, value) in values.iter().enumerate() {
                    if !value.is_finite() {
                        return Err(DecodeError::NonFinite { at: pool_start + (u64::from(i.extra) + wide(j)) * 8 });
                    }
                    if i.op == Op::PowConst && *value <= 0.0 {
                        return Err(DecodeError::Pool { at });
                    }
                }
            }
            if i.op == Op::Div {
                let [_, operand, _, _] = i.args;
                let divisor = instrs.get(idx(operand)).ok_or(DecodeError::Operand { at, operand })?;
                if divisor.op == Op::Const {
                    let value = *pool.get(idx(divisor.extra)).ok_or(DecodeError::Pool { at })?;
                    if !value.is_finite() || value == 0.0 {
                        return Err(DecodeError::Operand { at, operand });
                    }
                }
            }
        }
        let mut data = with alloc = alloc { crate::work_vec::<f64>(idx(nd)).map_err(DecodeError::Alloc)? };
        for _ in 0..nd {
            let value = f64::from_bits(r.u64()?);
            if !value.is_finite() {
                return Err(DecodeError::NonFinite { at: wide(r.at) - 8 });
            }
            with alloc = alloc { data.try_push(value).map_err(|err| DecodeError::Alloc(err.why))? };
        }
        for (at, table) in tables.iter().enumerate() {
            if table.kind == TableKind::Path2 {
                // Keep squared distances and cross products representable in
                // path_field. Quantized endpoints and arc centers fit easily.
                let rows = data.get(idx(table.start)..).and_then(|tail| tail.get(..idx(table.len)))
                    .ok_or(DecodeError::Table { at: wide(at) })?;
                if rows.chunks_exact(SEG_WIDTH).any(|r| {
                    let [_, _, _, _, _, _, radius, bulge] = r else { return true };
                    r.iter().any(|x| x.abs() > 1e100) || (*bulge != 0.0 && *radius <= 0.0)
                }) {
                    return Err(DecodeError::Table { at: wide(at) });
                }
            }
        }
        let parts = Parts {
            instrs: LinearGuard::dismiss(instrs),
            pool: LinearGuard::dismiss(pool),
            tables: LinearGuard::dismiss(tables),
            data: LinearGuard::dismiss(data),
            root,
        };
        with alloc = alloc { finish(parts, level, aabb, limits, blaze_own::planted::NoPlant) }
            .map_err(|err| match err {
                FinishError::Operand { at, operand } => DecodeError::Operand { at, operand },
                FinishError::Registers(most) => DecodeError::TooWide { most },
                FinishError::Grid(at) => DecodeError::Table { at },
                FinishError::Alloc(error) => DecodeError::Alloc(error),
            })
    }
}

/// Reads little-endian values, refusing a short read.
struct Reader<'b> {
    bytes: &'b [u8],
    at: usize,
}

impl<'b> Reader<'b> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], DecodeError> {
        let end = self.at.saturating_add(N);
        let short = DecodeError::Short { need: wide(end), have: wide(self.bytes.len()) };
        let slice = self.bytes.get(self.at..).and_then(|tail| tail.get(..N)).ok_or(short)?;
        let mut bytes = [0u8; N];
        bytes.copy_from_slice(slice);
        self.at = end;
        Ok(bytes)
    }
    fn u32(&mut self) -> Result<u32, DecodeError> {
        Ok(u32::from_le_bytes(self.take()?))
    }
    fn u64(&mut self) -> Result<u64, DecodeError> {
        Ok(u64::from_le_bytes(self.take()?))
    }
}

/// The parts of a tape before its register program and digest.
#[blaze::linear]
struct Parts {
    instrs: Vec<Instr>,
    pool: Vec<f64>,
    tables: Vec<Table>,
    data: Vec<f64>,
    root: u32,
}

impl<'a> DropWith<Alloc<'a>> for Parts {
    fn drop_with(self, alloc: Alloc<'a>) {
        let Parts { instrs, pool, tables, data, root: _ } = self;
        instrs.drop_with(alloc);
        pool.drop_with(alloc);
        tables.drop_with(alloc);
        data.drop_with(alloc);
    }
}

#[derive(Clone, Copy)]
enum FinishError {
    Operand { at: u64, operand: u32 },
    Registers(u64),
    Grid(u64),
    Alloc(blaze_own::AllocFailure),
}

/// Builds the register program, counts the sites and takes the digest.
fn finish<'a>(
    #[blaze::consumes] parts: Parts,
    level: Level,
    aabb: Aabb3,
    limits: Limits,
    plant: impl Planted<CadPlant>,
) -> Result<Tape<'a>, FinishError> using alloc: Alloc<'a> {
    let parts = LinearGuard::new(parts, move |parts: Parts| parts.drop_with(alloc));
    let root = parts.root;
    let Parts { instrs, tables, data, .. } = &*parts;
    let n = instrs.len();
    // Last uses: a value is freed after the last instruction reading it; the root never is.
    let mut last = crate::work_vec::<u32>(n).map_err(FinishError::Alloc)?;
    let Ok(end) = u32::try_from(n) else {
        return Err(FinishError::Operand { at: wide(n), operand: root });
    };
    for j in 0..end {
        last.try_push(j).map_err(|err| FinishError::Alloc(err.why))?;
    }
    for (j, i) in (0..end).zip(instrs.iter()) {
        for &a in i.args.iter().take(i.op.arity()) {
            *last.get_mut(idx(a)).ok_or(FinishError::Operand { at: u64::from(j), operand: a })? = j;
        }
    }
    let bad_root = FinishError::Operand { at: wide(n), operand: root };
    *last.get_mut(idx(root)).ok_or(bad_root)? = u32::MAX;
    let mut reg = crate::work_vec::<u16>(n).map_err(FinishError::Alloc)?;
    let mut free = crate::work_vec::<u16>(0).map_err(FinishError::Alloc)?;
    let mut prog = crate::work_vec::<RInstr>(n).map_err(FinishError::Alloc)?;
    let mut next: u32 = 0;
    let mut sites = 0u32;
    for (j, i) in (0..end).zip(instrs.iter()) {
        let mut args = [0u16; 4];
        for (x, (slot, &a)) in args.iter_mut().zip(i.args.iter().take(i.op.arity())).enumerate() {
            let bad = FinishError::Operand { at: u64::from(j), operand: a };
            *slot = *reg.get(idx(a)).ok_or(bad)?;
            if *last.get(idx(a)).ok_or(bad)? == j && !i.args.iter().take(x).any(|&prev| prev == a) {
                free.try_push(*slot).map_err(|err| FinishError::Alloc(err.why))?;
            }
        }
        let out = match free.pop() {
            Some(r) => r,
            None => {
                if next >= limits.most_registers.min(65_535) {
                    return Err(FinishError::Registers(u64::from(limits.most_registers.min(65_535))));
                }
                let Ok(r) = u16::try_from(next) else {
                    return Err(FinishError::Registers(u64::from(u16::MAX)));
                };
                next += 1;
                r
            }
        };
        reg.try_push(out).map_err(|err| FinishError::Alloc(err.why))?;
        prog.try_push(RInstr { op: i.op, out, args, extra: i.extra }).map_err(|err| FinishError::Alloc(err.why))?;
        if i.op.choice() {
            sites += 1;
        }
    }
    let out = *reg.get(idx(root)).ok_or(bad_root)?;
    // Deterministic 2-level coarse min-max block summaries (4^3 and 16^3) for `Grid3` tables.
    let mut grid_blocks = crate::work_vec::<[f64; 2]>(0).map_err(FinishError::Alloc)?;
    let mut grid_summaries = crate::work_vec::<GridSummary>(tables.len()).map_err(FinishError::Alloc)?;
    for (at, tb) in tables.iter().enumerate() {
        if tb.kind != TableKind::Grid3 {
            grid_summaries.try_push(GridSummary { b1_start: 0, b1_dims: [0; 3], b2_start: 0, b2_dims: [0; 3] }).map_err(|err| FinishError::Alloc(err.why))?;
            continue;
        }
        let bad = FinishError::Grid(wide(at));
        let gn = crate::eval::grid_dims(&tb.head, idx(tb.len)).ok_or(bad)?;
        let vals = data.get(idx(tb.start)..).and_then(|tail| tail.get(..idx(tb.len))).ok_or(bad)?;
        let blocks = |size: usize| size / GRID_BLOCK + usize::from(size % GRID_BLOCK != 0);
        let [nx, ny, nz] = gn;
        let b1 = gn.map(blocks);
        let [bx, by, bz] = b1;
        // Each dimension is >= 2 and ceil(n/4) <= n/2, so each
        // summary level uses at most 1/8 of its disjoint u32-sized rows.
        let b1_start = grid_blocks.len();
        let b1_len = bx * by * bz;
        grid_blocks.try_reserve(b1_len).map_err(FinishError::Alloc)?;
        for _ in 0..b1_len {
            grid_blocks.try_push([f64::INFINITY, f64::NEG_INFINITY]).map_err(|err| FinishError::Alloc(err.why))?;
        }
        for k in 0..nz {
            let bk = k / GRID_BLOCK;
            for j in 0..ny {
                let bj = j / GRID_BLOCK;
                let row_ofs = nx * (j + ny * k);
                let b_row = b1_start + bx * (bj + by * bk);
                for i in 0..nx {
                    let v = *vals.get(row_ofs + i).ok_or(bad)?;
                    let [lo, hi] = grid_blocks.get_mut(b_row + (i / GRID_BLOCK)).ok_or(bad)?;
                    *lo = (*lo).min(v);
                    *hi = (*hi).max(v);
                }
            }
        }
        let [sx, sy, sz] = b1.map(blocks);
        let b2_start = grid_blocks.len();
        let b2_len = sx * sy * sz;
        grid_blocks.try_reserve(b2_len).map_err(FinishError::Alloc)?;
        for _ in 0..b2_len {
            grid_blocks.try_push([f64::INFINITY, f64::NEG_INFINITY]).map_err(|err| FinishError::Alloc(err.why))?;
        }
        for bk in 0..bz {
            let sk = bk / GRID_BLOCK;
            for bj in 0..by {
                let sj = bj / GRID_BLOCK;
                let b1_row = b1_start + bx * (bj + by * bk);
                let b2_row = b2_start + sx * (sj + sy * sk);
                for bi in 0..bx {
                    let [min, max] = *grid_blocks.get(b1_row + bi).ok_or(bad)?;
                    let [lo, hi] = grid_blocks.get_mut(b2_row + (bi / GRID_BLOCK)).ok_or(bad)?;
                    *lo = (*lo).min(min);
                    *hi = (*hi).max(max);
                }
            }
        }
        let count = |n: usize| match u32::try_from(n) {
            Ok(count) => Ok(count),
            Err(_) => Err(bad),
        };
        grid_summaries.try_push(GridSummary {
            b1_start: count(b1_start)?,
            b1_dims: [count(bx)?, count(by)?, count(bz)?],
            b2_start: count(b2_start)?,
            b2_dims: [count(sx)?, count(sy)?, count(sz)?],
        }).map_err(|err| FinishError::Alloc(err.why))?;
    }
    let Parts { instrs, pool, tables, data, root } = LinearGuard::dismiss(parts);
    let release: for<'b> fn(TapeBuffers<'b>) = |buffers| {
        let alloc = buffers.alloc;
        buffers.drop_with(alloc);
    };
    let mut tape = Tape {
        buffers: LinearGuard::new(TapeBuffers {
            alloc,
            instrs,
            pool,
            tables,
            data,
            grid_blocks: LinearGuard::dismiss(grid_blocks),
            grid_summaries: LinearGuard::dismiss(grid_summaries),
            prog: LinearGuard::dismiss(prog),
        }, release),
        root,
        level,
        aabb,
        sites,
        regs: next,
        out,
        digest: [0; 32],
        limits,
    };
    let mut h = Hasher::new_derive_key("blaze-cad-field tape 1");
    let skip = plant.has(CadPlant::TapeDigestSkipsConsts);
    tape.write(|bytes| { h.update(bytes); }, Writes { aabb: false, pool: !skip, pool_as_f32: false });
    tape.digest = h.finalize();
    Ok(tape)
}

/// What the emitter does with one source instruction.
#[derive(Clone, Copy)]
pub(crate) enum Rw {
    /// Copy it.
    Keep,
    /// It is the value of the source instruction given.
    Alias(u32),
    /// A coordinate input replaced by the row `k0 x + k1 y + k2 z + k3` of fresh inputs.
    Row([f64; 4]),
}

/// The fold of one instruction.
enum Folded {
    Keep(Instr),
    Alias(u32),
    Const(f64),
}

/// The canonical emitter (see the module): hash-consing, folding, the bit-exact identities.
pub(crate) struct Emit<'a> {
    pub(crate) buffers: crate::Buffers<EmitBuffers<'a>>,
    most: u32,
    /// Whether a fold may have left an emitted instruction unread.
    pub orphans: bool,
}

pub(crate) struct EmitBuffers<'a> {
    alloc: Alloc<'a>,
    by_instr: Map<Instr, u32>,
    by_group: Map<[u64; 7], u32>,
    by_table: Map<(u8, u64), u32>,
    pub instrs: Vec<Instr>,
    pub pool: Vec<f64>,
    pub tables: Vec<Table>,
    pub data: Vec<f64>,
}

impl<'a> DropWith<Alloc<'a>> for EmitBuffers<'a> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.by_instr.drop_with(alloc);
        self.by_group.drop_with(alloc);
        self.by_table.drop_with(alloc);
        self.instrs.drop_with(alloc);
        self.pool.drop_with(alloc);
        self.tables.drop_with(alloc);
        self.data.drop_with(alloc);
    }
}

impl<'a> Emit<'a> {
    pub fn new(alloc: Alloc<'a>, limits: &Limits) -> Emit<'a> {
        Emit {
            buffers: LinearGuard::new(EmitBuffers {
                alloc,
                by_instr: Map::new(),
                by_group: Map::new(),
                by_table: Map::new(),
                instrs: Vec::new(),
                pool: Vec::new(),
                tables: Vec::new(),
                data: Vec::new(),
            }, |buffers| {
                let alloc = buffers.alloc;
                buffers.drop_with(alloc);
            }),
            most: limits.most_instrs,
            orphans: false,
        }
    }

    /// The pool index of `values` (at most six), hash-consed by their bits.
    fn group(&mut self, values: &[f64]) -> Result<u32, CompileError> {
        let mut key = [0u64; 7];
        let [size, rest @ ..] = &mut key;
        if values.len() > rest.len() {
            return Err(CompileError::StorageOverflow);
        }
        *size = wide(values.len());
        for (k, v) in rest.iter_mut().zip(values.iter()) {
            *k = v.to_bits();
        }
        if let Some(i) = self.buffers.by_group.get(&key) {
            return Ok(*i);
        }
        let i = u32::try_from(self.buffers.pool.len())?;
        if values.len() > idx(u32::MAX - i) {
            return Err(CompileError::StorageOverflow);
        }
        with alloc = self.buffers.alloc { self.buffers.pool.try_extend_from_slice(values).map_err(CompileError::Alloc)? };
        let _previous = with alloc = self.buffers.alloc { self.buffers.by_group.try_insert(key, i).map_err(|err| CompileError::Alloc(err.why))? };
        Ok(i)
    }

    /// The table index for the source `key` of `kind`, copied in once.
    pub fn table(&mut self, kind: TableKind, key: u64, head: [f64; 8], rows: &[f64]) -> Result<u32, CompileError> {
        if let Some(i) = self.buffers.by_table.get(&(kind.byte(), key)) {
            return Ok(*i);
        }
        let i = u32::try_from(self.buffers.tables.len())?;
        let start = u32::try_from(self.buffers.data.len())?;
        let len = u32::try_from(rows.len())?;
        if start.checked_add(len).is_none() || i == u32::MAX {
            return Err(CompileError::StorageOverflow);
        }
        if head.iter().chain(rows.iter()).any(|v| !v.is_finite()) {
            return Err(CompileError::NonFinite);
        }
        with alloc = self.buffers.alloc { self.buffers.data.try_extend_from_slice(rows).map_err(CompileError::Alloc)? };
        with alloc = self.buffers.alloc { self.buffers.tables.try_push(Table { kind, head, start, len }).map_err(|err| CompileError::Alloc(err.why))? };
        let _previous = with alloc = self.buffers.alloc { self.buffers.by_table.try_insert((kind.byte(), key), i).map_err(|err| CompileError::Alloc(err.why))? };
        Ok(i)
    }

    fn const_of(&self, v: u32) -> Option<f64> {
        let i = self.buffers.instrs.get(idx(v))?;
        if i.op == Op::Const { self.buffers.pool.get(idx(i.extra)).copied() } else { None }
    }

    fn is_const(&self, v: u32, x: f64) -> bool {
        self.const_of(v).is_some_and(|c| c.to_bits() == x.to_bits())
    }

    fn fold(&self, i: Instr) -> Folded {
        let op = i.op;
        let [a, b, c, d] = i.args;
        match op {
            Op::Mul if self.is_const(b, 1.0) => return Folded::Alias(a),
            Op::Mul if self.is_const(a, 1.0) => return Folded::Alias(b),
            Op::Div if self.is_const(b, 1.0) => return Folded::Alias(a),
            Op::Sub if self.is_const(b, 0.0) => return Folded::Alias(a),
            Op::Min | Op::Max if a == b => return Folded::Alias(a),
            Op::Select if c == d => return Folded::Alias(c),
            Op::Neg => {
                if let Some(Instr { op: Op::Neg, args: [inner, ..], .. }) = self.buffers.instrs.get(idx(a)) {
                    return Folded::Alias(*inner);
                }
            }
            Op::X | Op::Y | Op::Z | Op::Const | Op::Abs | Op::Sqrt | Op::Square
            | Op::Sin | Op::Cos | Op::Round | Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Min
            | Op::Max | Op::Atan2 | Op::PowConst | Op::Select | Op::Row | Op::BoxBound
            | Op::Path2 | Op::Grid3 => {}
        }
        let pure = matches!(
            op,
            Op::Neg
                | Op::Abs
                | Op::Sqrt
                | Op::Square
                | Op::Sin
                | Op::Cos
                | Op::Round
                | Op::Add
                | Op::Sub
                | Op::Mul
                | Op::Div
                | Op::Min
                | Op::Max
                | Op::Atan2
                | Op::PowConst
                | Op::Select
        );
        if !pure {
            return Folded::Keep(i);
        }
        if op == Op::Select {
            if let (Some(x), Some(y)) = (self.const_of(a), self.const_of(b)) {
                return Folded::Alias(if x < y { c } else { d });
            }
        }
        let n = op.arity();
        let mut v = [0.0; 4];
        for (slot, &arg) in v.iter_mut().zip(i.args.iter().take(n)) {
            match self.const_of(arg) {
                Some(x) => *slot = x,
                None => return Folded::Keep(i),
            }
        }
        let k = if op == Op::PowConst {
            let Some(&k) = self.buffers.pool.get(idx(i.extra)) else { return Folded::Keep(i) };
            k
        } else {
            0.0
        };
        let [x, y, z, w] = v;
        Folded::Const(crate::eval::pure::<f64>(op, x, y, z, w, k, false))
    }

    /// Emits `i` (folded, hash-consed) and gives its value's index.
    pub fn push(&mut self, i: Instr) -> Result<u32, CompileError> {
        let [_, divisor, _, _] = i.args;
        if i.op == Op::Div && self.const_of(divisor).is_some_and(|v| !v.is_finite() || v == 0.0) {
            return Err(CompileError::NonFinite);
        }
        let i = match self.fold(i) {
            Folded::Keep(i) => i,
            Folded::Alias(v) => {
                self.orphans = true;
                return Ok(v);
            }
            Folded::Const(x) => {
                self.orphans = true;
                // Propagate the signed infinity of an empty field, but never
                // manufacture an infinity from finite operands.
                if x.is_nan() || (!x.is_finite() && !i.args.iter().take(i.op.arity())
                    .any(|a| self.const_of(*a).is_some_and(|v| v.is_infinite()))) {
                    return Err(CompileError::NonFinite);
                }
                let extra = self.group(&[x])?;
                Instr { op: Op::Const, args: [0; 4], extra }
            }
        };
        if let Some(v) = self.buffers.by_instr.get(&i) {
            return Ok(*v);
        }
        let v = u32::try_from(self.buffers.instrs.len())?;
        if v >= self.most {
            return Err(CompileError::TooLong { most: u64::from(self.most) });
        }
        with alloc = self.buffers.alloc { self.buffers.instrs.try_push(i).map_err(|err| CompileError::Alloc(err.why))? };
        let _previous = with alloc = self.buffers.alloc { self.buffers.by_instr.try_insert(i, v).map_err(|err| CompileError::Alloc(err.why))? };
        Ok(v)
    }

    /// Emits `op` of `args` with `consts` in the pool.
    pub fn pooled(&mut self, op: Op, args: [u32; 4], consts: &[f64]) -> Result<u32, CompileError> {
        if consts.iter().any(|v| v.is_nan() || (op != Op::Const && !v.is_finite())) {
            return Err(CompileError::NonFinite);
        }
        let extra = self.group(consts)?;
        self.push(Instr { op, args, extra })
    }

    /// The parts, for [`finish`].
    fn into_parts(mut self, root: u32) -> Parts {
        Parts {
            instrs: replace_linear(&mut self.buffers.instrs, Vec::new()),
            pool: replace_linear(&mut self.buffers.pool, Vec::new()),
            tables: replace_linear(&mut self.buffers.tables, Vec::new()),
            data: replace_linear(&mut self.buffers.data, Vec::new()),
            root,
        }
    }

    pub fn alloc(&self) -> Alloc<'a> {
        self.buffers.alloc
    }
}

/// A tape's parts as a source to emit from.
#[derive(Clone, Copy)]
pub(crate) struct Source<'s> {
    pub instrs: &'s [Instr],
    pub pool: &'s [f64],
    pub tables: &'s [Table],
    pub data: &'s [f64],
}

impl<'s> Source<'s> {
    pub fn of(t: &'s Tape<'_>) -> Source<'s> {
        Source { instrs: &t.buffers.instrs, pool: &t.buffers.pool, tables: &t.buffers.tables, data: &t.buffers.data }
    }
    pub fn of_emit(e: &'s Emit<'_>) -> Source<'s> {
        Source { instrs: &e.buffers.instrs, pool: &e.buffers.pool, tables: &e.buffers.tables, data: &e.buffers.data }
    }
}

const NONE: u32 = u32::MAX;

/// Emits what `root` of `src` reaches into `out`, depth first, operands in order, each source
/// instruction rewritten by `rewrite` (see [`Rw`]); gives the new root. Linear: each source
/// instruction is emitted at most once and pushed once per reader.
pub(crate) fn emit_from(src: Source<'_>, root: u32, out: &mut Emit<'_>, rewrite: impl Fn(u32, &Instr) -> Rw) -> Result<u32, CompileError> {
    let alloc = out.alloc();
    let n = src.instrs.len();
    let mut map = with alloc = alloc { crate::work_vec::<u32>(n).map_err(CompileError::Alloc)? };
    for _ in 0..n {
        with alloc = alloc { map.try_push(NONE).map_err(|err| CompileError::Alloc(err.why))? };
    }
    let mut stack = with alloc = alloc { crate::work_vec::<(u32, bool)>(0).map_err(CompileError::Alloc)? };
    with alloc = alloc { stack.try_push((root, false)).map_err(|err| CompileError::Alloc(err.why))? };
    // Each expansion pushes one return and at most four earlier operands.
    let mut expansions = n;
    while let Some((i, ready)) = stack.pop() {
        if *map.get(idx(i)).ok_or(CompileError::StorageOverflow)? != NONE {
            continue;
        }
        let ins = *src.instrs.get(idx(i)).ok_or(CompileError::StorageOverflow)?;
        let rw = rewrite(i, &ins);
        let (deps, nd) = match rw {
            Rw::Keep => (ins.args, ins.op.arity()),
            Rw::Alias(j) => ([j, 0, 0, 0], 1),
            Rw::Row(_) => ([0; 4], 0),
        };
        if !ready {
            expansions = expansions.checked_sub(1).ok_or(CompileError::StorageOverflow)?;
            with alloc = alloc { stack.try_push((i, true)).map_err(|err| CompileError::Alloc(err.why))? };
            for &dep in deps.iter().take(nd).rev() {
                // Both retained operands and aliases must precede this instruction.
                if dep >= i {
                    return Err(CompileError::StorageOverflow);
                }
                if *map.get(idx(dep)).ok_or(CompileError::StorageOverflow)? == NONE {
                    with alloc = alloc { stack.try_push((dep, false)).map_err(|err| CompileError::Alloc(err.why))? };
                }
            }
            continue;
        }
        let m = |v: u32| map.get(idx(v)).copied().filter(|&id| id != NONE).ok_or(CompileError::StorageOverflow);
        let v = match rw {
            Rw::Alias(j) => m(j)?,
            Rw::Row(k) => {
                let x = out.push(Instr { op: Op::X, args: [0; 4], extra: 0 })?;
                let y = out.push(Instr { op: Op::Y, args: [0; 4], extra: 0 })?;
                let z = out.push(Instr { op: Op::Z, args: [0; 4], extra: 0 })?;
                out.pooled(Op::Row, [x, y, z, 0], &k)?
            }
            Rw::Keep => {
                let mut args = [0u32; 4];
                for (a, s) in args.iter_mut().zip(ins.args.iter().take(ins.op.arity())) {
                    *a = m(*s)?;
                }
                let extra = if ins.op.pool() > 0 {
                    let e = idx(ins.extra);
                    let constants = src.pool.get(e..).and_then(|tail| tail.get(..ins.op.pool()))
                        .ok_or(CompileError::StorageOverflow)?;
                    out.group(constants)?
                } else if ins.op.table() {
                    let t = src.tables.get(idx(ins.extra)).ok_or(CompileError::StorageOverflow)?;
                    let rows = src.data.get(idx(t.start)..).and_then(|tail| tail.get(..idx(t.len)))
                        .ok_or(CompileError::StorageOverflow)?;
                    out.table(t.kind, u64::from(ins.extra), t.head, rows)?
                } else {
                    0
                };
                out.push(Instr { op: ins.op, args, extra })?
            }
        };
        *map.get_mut(idx(i)).ok_or(CompileError::StorageOverflow)? = v;
    }
    map.get(idx(root)).copied().filter(|&id| id != NONE).ok_or(CompileError::StorageOverflow)
}

/// Emits `src` from `root` with `rewrite`, then once more plainly when a fold may have orphaned
/// an instruction, and finishes the tape: the one path every tape is made by.
pub(crate) fn rebuild<'a>(
    src: Source<'_>,
    root: u32,
    rewrite: impl Fn(u32, &Instr) -> Rw,
    level: Level,
    aabb: Aabb3,
    limits: Limits,
    alloc: Alloc<'a>,
    plant: impl Planted<CadPlant>,
) -> Result<Tape<'a>, CompileError> {
    if aabb.lo.to_array().iter().chain(aabb.hi.to_array().iter()).any(|v| v.is_nan()) {
        return Err(CompileError::NonFinite);
    }
    let mut first = Emit::new(alloc, &limits);
    let r1 = emit_from(src, root, &mut first, rewrite)?;
    let parts = if first.orphans {
        let mut second = Emit::new(alloc, &limits);
        let r2 = emit_from(Source::of_emit(&first), r1, &mut second, |_, _| Rw::Keep)?;
        second.into_parts(r2)
    } else {
        first.into_parts(r1)
    };

    with alloc = alloc { finish(parts, level, aabb, limits, plant) }.map_err(|err| match err {
        FinishError::Registers(most) => CompileError::TooWide { most },
        FinishError::Alloc(error) => CompileError::Alloc(error),
        FinishError::Grid(_) | FinishError::Operand { .. } => CompileError::StorageOverflow,
    })
}
