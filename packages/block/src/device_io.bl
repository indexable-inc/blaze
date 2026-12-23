//! Bridge driver exposing any D182 [`super::Block<D, P>`] grant + [`Cx`] as a 4 KiB
//! [`BlockIo`] + [`BlockIoExt`].
//!
//! Kept outside `#![blaze::sans_io]` `block::io` (Rule 14) because it borrows the `#[blaze::capability]`
//! task context [`Cx`].

use blaze_core::DirName;
use blaze_core::planted::Planted;

use super::io::{BlockIo, BlockIoExt, check_page_buffer, core_error};
use super::{
    Aligned, AlignedMut, Block, BlockError, BlockKind, BlockOp, BlockPlant, BlockSize, Blocks, Device, Durable, Lba,
    Range,
};
use blaze_runtime::cx::Cx;

/// Bridge adapter exposing any existing D182 [`Block<D, P>`] grant + [`Cx`] as a 4 KiB
/// [`BlockIo`] + [`BlockIoExt`].
pub struct DeviceBlockIo<'a, #[blaze::linear] D: Device, P: Planted<BlockPlant>> {
    block: &'a mut Block<D, P>,
    cx: &'a Cx,
    logical_per_page: u64,
    total_pages: Blocks,
}

impl<'a, #[blaze::linear] D: Device, P: Planted<BlockPlant>> DeviceBlockIo<'a, D, P> {
    /// Wrap `block` for 4 KiB-page IO. Fails if the device's logical block does not divide
    /// 4,096 bytes.
    pub fn new(block: &'a mut Block<D, P>, cx: &'a Cx) -> Result<Self, BlockError> {
        let facts = block.facts();
        if !facts.logical.divides(BlockSize::PAGE) {
            let device = DirName::Named(block.device_mut().name().clone());
            return Err(BlockError {
                device,
                range: None,
                op: BlockOp::Open,
                kind: BlockKind::OtherBlock { buffer: BlockSize::PAGE, logical: facts.logical },
            });
        }
        let logical_per_page = BlockSize::PAGE.bytes() / facts.logical.bytes();
        let total_pages = Blocks(facts.size.0 / logical_per_page);
        Ok(Self { block, cx, logical_per_page, total_pages })
    }

    fn device_lba(&self, page_lba: Lba, op: BlockOp, len: Blocks) -> Result<Lba, BlockError> {
        page_lba.0.checked_mul(self.logical_per_page).map(Lba).ok_or_else(|| {
            core_error(op, Some(Range { at: page_lba, len }), BlockKind::Past { size: self.total_pages })
        })
    }
}

impl<#[blaze::linear] D: Device, P: Planted<BlockPlant>> BlockIo for DeviceBlockIo<'_, D, P> {
    fn read_blocks(&mut self, at: Lba, into: AlignedMut<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&DirName::Root, BlockOp::Read, at, into.size(), into.bytes().len())?;
        let dev_lba = self.device_lba(at, BlockOp::Read, pages)?;
        self.block.read(self.cx, dev_lba, into)
    }

    fn write_blocks(&mut self, at: Lba, from: Aligned<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&DirName::Root, BlockOp::Write, at, from.size(), from.bytes().len())?;
        let dev_lba = self.device_lba(at, BlockOp::Write, pages)?;
        self.block.write(self.cx, dev_lba, from, Durable::No)
    }

    fn sync_all(&mut self) -> Result<(), BlockError> {
        self.block.flush(self.cx)
    }
}

impl<#[blaze::linear] D: Device, P: Planted<BlockPlant>> BlockIoExt for DeviceBlockIo<'_, D, P> {
    fn total_blocks(&self) -> Blocks {
        self.total_pages
    }
}
