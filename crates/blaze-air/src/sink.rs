use crate::{Op, Place, StageB, Ty, VerifiedAir};
use blaze_lir::func::LirTablesView;
use blaze_zir::ItemMetadata;

/// Block labels are the instruction indices at which blocks begin. The
/// directory is available before emission, including all forward targets.
#[derive(Clone, Copy)]
pub struct AirLayout<'a> {
    /// Ordered SSA parameters, including explicit `Ty::Capability` entries.
    pub params: &'a [Ty],
    pub return_ty: Ty,
    pub metadata: ItemMetadata,
    pub places: &'a [Place],
    pub block_starts: &'a [u32],
    pub block_kinds: &'a [u8],
    pub lir: LirTablesView<'a>,
}

/// One verified instruction. Value operands and branch labels retain their
/// record indices. Operand words borrow the original AIR operand column.
/// `CallArg` carries a file-local callee item, parameter index and incoming SSA
/// value. Its result is the argument value consumed by the inlined callee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AirInstruction<'a> {
    pub index: u32,
    pub op: Op,
    pub ty: Ty,
    pub flags: u8,
    pub operands: &'a [u32],
    pub attrs: u32,
    pub loc: u32,
}

pub trait SsaSink {
    type Error;

    fn begin_function(&mut self, layout: AirLayout<'_>) -> Result<(), Self::Error>;
    fn begin_block(&mut self, label: u32, kind: u8) -> Result<(), Self::Error>;
    fn instruction(&mut self, instruction: AirInstruction<'_>) -> Result<(), Self::Error>;
    fn end_function(&mut self) -> Result<(), Self::Error>;
}

pub struct AirToSink;

impl AirToSink {
    /// Walks the block directory and instruction columns exactly once.
    /// Requires a prior verification proof. Adapter state is entirely on
    /// the stack and all variable-length payloads are borrowed slices.
    pub fn emit<S: SsaSink>(air: &VerifiedAir<'_, StageB>, sink: &mut S) -> Result<(), S::Error> {
        let f = air.func;
        sink.begin_function(AirLayout {
            params: &f.params,
            return_ty: f.return_ty,
            metadata: f.metadata,
            places: &f.places,
            block_starts: &f.block_starts,
            block_kinds: &f.block_kinds,
            lir: f.lir.view(),
        })?;
        for (block, (&label, &kind)) in f.block_starts.iter().zip(f.block_kinds.iter()).enumerate()
        {
            sink.begin_block(label, kind)?;
            let end = f.block_starts.get(block + 1).map_or(f.ops.len(), |&end| end as usize);
            for index in label as usize..end {
                sink.instruction(AirInstruction {
                    index: index as u32,
                    op: f.ops[index],
                    ty: f.tys[index],
                    flags: f.flags[index],
                    operands: f.operands(index),
                    attrs: f.attrs[index],
                    loc: f.locs[index],
                })?;
            }
        }
        sink.end_function()
    }
}
