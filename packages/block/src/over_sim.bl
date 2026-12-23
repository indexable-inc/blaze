//! [`OverSim`]: blaze-core's simulated block device (`blaze_core::sim::block`) under the block
//! grant, its facts drawn by the simulation. A durable write (`Durable::Yes`) is a
//! forced-unit-access write, as `RWF_DSYNC` sends one; `Durable::Started` and
//! `Durable::Barrier` are non-FUA: the simulated block device models volatile cache vs FUA only.

use core::alloc::Allocator;
use core::num::NonZeroU32;

use blaze_core::{DirName, FileName};
use blaze_core::planted::{NoPlant, Planted};
use blaze_core::sim::block::{BlockModelPlant, Shape, ShapeError, SimBlock, SimBlockError};

use super::io::{BlockIo, BlockIoExt, PAGE_BYTES, PageBuf, check_page_buffer};
use super::{
    Aligned, AlignedMut, BlockError, BlockKind, BlockOp, BlockSize, Blocks, Device, DeviceFacts, DeviceFactsOpts,
    Durable, Lba, Range,
};
use blaze_runtime::cx::Cx;

/// The simulated device, as a block grant's device.
pub struct OverSim<A: Allocator + Clone, P: Planted<BlockModelPlant>> {
    device: SimBlock<A, P>,
    facts: DeviceFacts,
    name: FileName,
}

impl<A: Allocator + Clone, P: Planted<BlockModelPlant>> OverSim<A, P> {
    /// `device` under the grant, named `name` in errors; its shape as facts.
    pub fn new(device: SimBlock<A, P>, name: FileName) -> Result<OverSim<A, P>, BlockKind> {
        let shape = device.shape();
        let (logical, physical) = (shape.logical, shape.physical);
        // A device's shape was checked at its making; these hold the same bounds by type.
        let facts = DeviceFacts::new(DeviceFactsOpts {
            logical: BlockSize::new(logical).ok_or(BlockKind::Shape(ShapeError::Logical { logical }))?,
            physical: BlockSize::new(physical).ok_or(BlockKind::Shape(ShapeError::Physical { logical, physical }))?,
            atomic_write: Blocks(u64::from(shape.atomic)),
            queue_depth: NonZeroU32::new(shape.queue_depth)
                .ok_or(BlockKind::Shape(ShapeError::Queue { queue_depth: shape.queue_depth }))?,
            volatile_cache: shape.volatile_cache,
            size: Blocks(shape.blocks),
        })
        .map_err(BlockKind::Facts)?;
        Ok(OverSim { device, facts, name })
    }

    /// The device, for a test to crash ([`SimBlock::crash`]) or read whole.
    pub fn device(&mut self) -> &mut SimBlock<A, P> {
        &mut self.device
    }
}

fn sim(error: SimBlockError) -> BlockKind {
    match error {
        SimBlockError::Unreadable { lba } => BlockKind::Unreadable { lba: Lba(lba) },
        error => BlockKind::Sim(error),
    }
}

impl<A: Allocator + Clone, P: Planted<BlockModelPlant>> Device for OverSim<A, P> {
    fn facts(&self) -> DeviceFacts {
        self.facts
    }

    fn name(&self) -> &FileName {
        &self.name
    }

    fn read(&mut self, _cx: &Cx, at: Lba, into: &mut [u8]) -> Result<(), BlockKind> {
        self.device.read(at.0 * self.facts.logical.bytes(), into).map_err(sim)
    }

    fn write(&mut self, _cx: &Cx, at: Lba, bytes: &[u8], durable: Durable, _atomic: bool) -> Result<(), BlockKind> {
        // The device tears by its atomic unit only, which `Block::write_atomic` kept the write
        // within: nothing more to ask.
        let fua = durable == Durable::Yes;
        self.device.write(at.0 * self.facts.logical.bytes(), bytes, fua).map_err(sim)
    }

    fn flush(&mut self, _cx: &Cx) -> Result<(), BlockKind> {
        self.device.flush();
        Ok(())
    }

    fn discard(&mut self, _cx: &Cx, at: Lba, len: Blocks) -> Result<(), BlockKind> {
        let logical = self.facts.logical.bytes();
        self.device.discard(at.0 * logical, len.0 * logical).map_err(sim)
    }
}

/// 4 KiB-page [`BlockIo`] driver over [`SimBlock`] with 512-byte torn sectors and deterministic
/// mid-operation power cuts for `blaze-sim` DSTs.
///
/// Every 4 KiB `write_blocks` call spans eight 512-byte sectors (`atomic = 1`, `volatile_cache =
/// true`), so any power loss before `sync_all` tears individual 512-byte sectors across both
/// cached and in-flight writes.
pub struct SimBlockIo<A: Allocator + Clone, P: Planted<BlockModelPlant> = NoPlant> {
    device: SimBlock<A, P>,
    total_pages: Blocks,
    name: DirName,
    power_cut_in: Option<u32>,
}

impl<A: Allocator + Clone> SimBlockIo<A, NoPlant> {
    /// Creates a simulated 4 KiB-page device of `total_pages` pages backed by 512-byte atomic
    /// sectors (`logical = 512`, `physical = 4096`, `atomic = 1`, `volatile_cache = true`).
    pub fn new_4k(total_pages: Blocks, seed: u64, alloc: A) -> Result<Self, BlockError> {
        Self::new_4k_planted(total_pages, seed, alloc, NoPlant)
    }
}

impl<A: Allocator + Clone, P: Planted<BlockModelPlant>> SimBlockIo<A, P> {
    /// Creates a simulated 4 KiB-page device with a [`BlockModelPlant`] control.
    pub fn new_4k_planted(
        total_pages: Blocks,
        seed: u64,
        alloc: A,
        plant: P,
    ) -> Result<Self, BlockError> {
        let sectors = total_pages.0.checked_mul(8).ok_or_else(|| BlockError {
            device: DirName::Root,
            range: None,
            op: BlockOp::Open,
            kind: BlockKind::InvalidArg { what: "total_pages overflow" },
        })?;
        let shape = Shape {
            logical: 512,
            physical: 4096,
            atomic: 1,
            queue_depth: 8,
            volatile_cache: true,
            blocks: sectors,
            bad: None,
        };
        let device = SimBlock::new(shape, seed, alloc, plant).map_err(|err| BlockError {
            device: DirName::Root,
            range: None,
            op: BlockOp::Open,
            kind: BlockKind::Shape(err),
        })?;
        Ok(Self { device, total_pages, name: DirName::Root, power_cut_in: None })
    }

    /// Wraps an already-constructed [`SimBlock`] whose logical block size divides 4 KiB and
    /// whose total byte size is a multiple of 4 KiB.
    pub fn from_sim(device: SimBlock<A, P>, name: FileName) -> Result<Self, BlockError> {
        let shape = device.shape();
        let dir_name = DirName::Named(name);
        let logical = BlockSize::new(shape.logical).ok_or_else(|| BlockError {
            device: dir_name.clone(),
            range: None,
            op: BlockOp::Open,
            kind: BlockKind::Shape(ShapeError::Logical { logical: shape.logical }),
        })?;
        if !logical.divides(BlockSize::PAGE) || shape.bytes() % BlockSize::PAGE.bytes() != 0 {
            return Err(BlockError {
                device: dir_name,
                range: None,
                op: BlockOp::Open,
                kind: BlockKind::OtherBlock { buffer: BlockSize::PAGE, logical },
            });
        }
        let total_pages = Blocks(shape.bytes() / BlockSize::PAGE.bytes());
        Ok(Self { device, total_pages, name: dir_name, power_cut_in: None })
    }

    /// Arms a deterministic power cut after `after_ops` `write_blocks`/`sync_all` calls (`0` cuts
    /// power during the very next write or sync).
    #[inline]
    pub fn arm_power_cut(&mut self, after_ops: u32) {
        self.power_cut_in = Some(after_ops);
    }

    /// Disarms any pending power-cut countdown.
    #[inline]
    pub fn disarm_power_cut(&mut self) {
        self.power_cut_in = None;
    }

    /// Cuts power immediately: every unsynced write tears across 512-byte sectors.
    #[inline]
    pub fn crash(&mut self) {
        self.power_cut_in = None;
        self.device.crash();
    }

    /// Access the underlying [`SimBlock`].
    #[inline]
    pub fn device(&self) -> &SimBlock<A, P> {
        &self.device
    }

    /// Mutably access the underlying [`SimBlock`].
    #[inline]
    pub fn device_mut(&mut self) -> &mut SimBlock<A, P> {
        &mut self.device
    }

    /// Durably flips a single byte on page `at` at `byte_offset` with `xor_mask` (for testing
    /// corruption handling such as `BlockKind::NoHead` and WAL CRC rejection).
    pub fn corrupt_byte(&mut self, at: Lba, byte_offset: usize, xor_mask: u8) -> Result<(), BlockError> {
        if byte_offset >= PAGE_BYTES {
            return Err(BlockError {
                device: self.name.clone(),
                range: Some(Range { at, len: Blocks(1) }),
                op: BlockOp::Write,
                kind: BlockKind::InvalidArg { what: "byte_offset >= 4096" },
            });
        }
        let mut page = PageBuf::zeroed();
        self.read_blocks(at, page.as_aligned_mut())?;
        page.as_mut_slice()[byte_offset] ^= xor_mask;
        let off = at.0.checked_mul(BlockSize::PAGE.bytes()).ok_or_else(|| BlockError {
            device: self.name.clone(),
            range: Some(Range { at, len: Blocks(1) }),
            op: BlockOp::Write,
            kind: BlockKind::Past { size: self.total_pages },
        })?;
        self.device.write(off, page.as_slice(), true).map_err(|err| BlockError {
            device: self.name.clone(),
            range: Some(Range { at, len: Blocks(1) }),
            op: BlockOp::Write,
            kind: sim(err),
        })
    }

    fn check_range(&self, op: BlockOp, at: Lba, pages: Blocks) -> Result<u64, BlockError> {
        match at.plus(pages) {
            Some(end) if end.0 <= self.total_pages.0 => {
                at.0.checked_mul(BlockSize::PAGE.bytes()).ok_or_else(|| BlockError {
                    device: self.name.clone(),
                    range: Some(Range { at, len: pages }),
                    op,
                    kind: BlockKind::Past { size: self.total_pages },
                })
            }
            Some(_) | None => Err(BlockError {
                device: self.name.clone(),
                range: Some(Range { at, len: pages }),
                op,
                kind: BlockKind::Past { size: self.total_pages },
            }),
        }
    }

    fn take_power_cut_step(&mut self) -> bool {
        match self.power_cut_in {
            Some(0) => {
                self.power_cut_in = None;
                true
            }
            Some(n) => {
                self.power_cut_in = Some(n - 1);
                false
            }
            None => false,
        }
    }
}

impl<A: Allocator + Clone, P: Planted<BlockModelPlant>> BlockIo for SimBlockIo<A, P> {
    fn read_blocks(&mut self, at: Lba, mut into: AlignedMut<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&self.name, BlockOp::Read, at, into.size(), into.bytes().len())?;
        let off = self.check_range(BlockOp::Read, at, pages)?;
        self.device.read(off, into.bytes_mut()).map_err(|err| BlockError {
            device: self.name.clone(),
            range: Some(Range { at, len: pages }),
            op: BlockOp::Read,
            kind: sim(err),
        })
    }

    fn write_blocks(&mut self, at: Lba, from: Aligned<'_>) -> Result<(), BlockError> {
        let pages = check_page_buffer(&self.name, BlockOp::Write, at, from.size(), from.bytes().len())?;
        let off = self.check_range(BlockOp::Write, at, pages)?;
        if self.take_power_cut_step() {
            // Submit into flight then immediately crash so 512-byte sectors tear mid-write.
            let submitted = self.device.submit(off, from.bytes(), false);
            self.device.crash();
            return Err(BlockError {
                device: self.name.clone(),
                range: Some(Range { at, len: pages }),
                op: BlockOp::Write,
                kind: match submitted {
                    Ok(_) => BlockKind::PowerLoss,
                    Err(error) => sim(error),
                },
            });
        }
        self.device.write(off, from.bytes(), false).map_err(|err| BlockError {
            device: self.name.clone(),
            range: Some(Range { at, len: pages }),
            op: BlockOp::Write,
            kind: sim(err),
        })
    }

    fn sync_all(&mut self) -> Result<(), BlockError> {
        if self.take_power_cut_step() {
            self.device.crash();
            return Err(BlockError {
                device: self.name.clone(),
                range: None,
                op: BlockOp::Flush,
                kind: BlockKind::PowerLoss,
            });
        }
        self.device.flush();
        Ok(())
    }
}

impl<A: Allocator + Clone, P: Planted<BlockModelPlant>> BlockIoExt for SimBlockIo<A, P> {
    fn total_blocks(&self) -> Blocks {
        self.total_pages
    }
}
