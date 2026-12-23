//! 4 KiB-aligned 2-slot alternating superblock (`LBA 0` / `LBA 1`), `#![no_std]` and
//! `#![blaze::sans_io]`.
//!
//! # On-disk wire layout (4,096 bytes, little-endian)
//!
//! | Offset | Size | Field |
//! |---|---|---|
//! | `0..8` | 8 | `magic: [u8; 8]` (caller's format magic, e.g. `b"BZDB01\0\0"`) |
//! | `8..12` | 4 | `version: u32` |
//! | `12..16` | 4 | `flags: u32` |
//! | `16..24` | 8 | `generation: u64` (0 = fresh empty device, >= 1 = committed) |
//! | `24..28` | 4 | `payload_len: u32` (`<= SUPERBLOCK_MAX_PAYLOAD`) |
//! | `28..32` | 4 | `reserved: u32` (must be 0) |
//! | `32..4064` | 4,032 | `payload` (`payload_len` bytes followed by zero padding) |
//! | `4064..4096` | 32 | `blake3_digest`: domain-separated BLAKE3 over `DOMAIN || slot[0..4064]` |
//!
//! # Crash-safe flip protocol
//!
//! Generation `g` (`g >= 1`) is written strictly to slot `Lba(g % 2)`:
//! - Generation `1` writes `LBA 1`, leaving `LBA 0` untouched (all zeros = fresh gen 0).
//! - Generation `2` writes `LBA 0`, leaving `LBA 1` (durable gen 1) untouched.
//! - Each [`AlternatingSuperblock::commit_flip`] executes:
//!   1. `io.sync_all()` — barrier making all WAL/slab writes referenced by the payload durable;
//!   2. `io.write_blocks(Lba(next_gen % 2), slot)` — write new superblock to the inactive slot;
//!   3. `io.sync_all()` — barrier making the new superblock durable before returning `Ok`.
//!
//! On [`AlternatingSuperblock::open`], both `LBA 0` and `LBA 1` are read and verified
//! independently. The highest valid generation wins. If both slots are corrupt (or `LBA 0` is
//! corrupt while `LBA 1` is empty), `open()` refuses loudly with [`BlockKind::NoHead`] and never
//! silently starts empty (Rule 3 / Rule 26).

#![blaze::sans_io]

use blaze_core::planted::{NoPlant, Planted};

use super::io::{BlockIo, PAGE_BYTES, PageBuf, StoragePlant, core_error};
use super::{BlockError, BlockKind, BlockOp, Blocks, Lba, Range};
use blaze_digest::{BLAKE3_LEN, Blake3, ct_eq};
use blaze_int::idx;
use blaze_runtime::safety::IntNarrowExt;

/// Size in bytes of one superblock slot (one 4 KiB page).
pub const SUPERBLOCK_PAGE_BYTES: usize = PAGE_BYTES;

/// Fixed header size before the caller payload.
pub const SUPERBLOCK_HEADER_BYTES: usize = 32;

/// Offset of the trailing 32-byte domain-separated BLAKE3 digest.
pub const SUPERBLOCK_DIGEST_OFFSET: usize = SUPERBLOCK_PAGE_BYTES - BLAKE3_LEN;

/// Maximum caller payload bytes stored inside one 4 KiB superblock slot (`4032` bytes).
pub const SUPERBLOCK_MAX_PAYLOAD: usize = SUPERBLOCK_DIGEST_OFFSET - SUPERBLOCK_HEADER_BYTES;

/// Domain-separation prefix hashed before `slot[0..4064]` for the superblock BLAKE3 digest.
const SUPERBLOCK_DOMAIN: &[u8] = b"blaze:bstd:block:superblock:v1\0";

/// Verified header fields of an open superblock slot.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SuperblockHeader {
    pub magic: [u8; 8],
    pub version: u32,
    pub flags: u32,
    pub generation: u64,
    pub payload_len: u32,
}

/// Decoded state of the active superblock held in memory.
#[derive(Clone)]
pub struct SuperblockState {
    pub header: SuperblockHeader,
    payload: [u8; SUPERBLOCK_MAX_PAYLOAD],
}

impl SuperblockState {
    /// Active payload bytes (`0..header.payload_len`).
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub fn payload(&self) -> &[u8] {
        let len = idx(self.header.payload_len).min(SUPERBLOCK_MAX_PAYLOAD);
        self.payload.as_slice().get(..len).unwrap_or(&[])
    }
}

/// Computes the domain-separated BLAKE3 digest over `slot[0..4064]`.
#[blaze::noalloc(trusted = "BLAKE3 hashes in fixed stack state with zero heap allocation")]
#[blaze::nopanic(trusted = "BLAKE3 update/finalize operates on bounded stack chunks and never panics")]
pub fn superblock_digest(slot_prefix: &[u8]) -> [u8; BLAKE3_LEN] {
    let mut hasher = Blake3::new();
    hasher.update(SUPERBLOCK_DOMAIN);
    hasher.update(slot_prefix);
    hasher.finalize()
}

#[derive(Clone)]
enum SlotStatus {
    Empty,
    Valid(SuperblockState),
    Corrupt,
}

fn is_all_zero(bytes: &[u8]) -> bool {
    bytes.iter().all(|&b| b == 0)
}

fn decode_slot(
    bytes: &[u8],
    expected_magic: [u8; 8],
    expected_version: u32,
    verify_digest: bool,
) -> SlotStatus {
    if bytes.len() != SUPERBLOCK_PAGE_BYTES {
        return SlotStatus::Corrupt;
    }
    if is_all_zero(bytes) {
        return SlotStatus::Empty;
    }

    let Some(magic_slice) = bytes.get(0..8) else {
        return SlotStatus::Corrupt;
    };
    if magic_slice != expected_magic {
        return SlotStatus::Corrupt;
    }

    let (Some(ver_b), Some(flags_b), Some(gen_b), Some(len_b), Some(res_b)) = (
        bytes.get(8..12),
        bytes.get(12..16),
        bytes.get(16..24),
        bytes.get(24..28),
        bytes.get(28..32),
    ) else {
        return SlotStatus::Corrupt;
    };

    let Ok(ver_arr): Result<[u8; 4], _> = ver_b.try_into() else {
        return SlotStatus::Corrupt;
    };
    let Ok(flags_arr): Result<[u8; 4], _> = flags_b.try_into() else {
        return SlotStatus::Corrupt;
    };
    let Ok(gen_arr): Result<[u8; 8], _> = gen_b.try_into() else {
        return SlotStatus::Corrupt;
    };
    let Ok(len_arr): Result<[u8; 4], _> = len_b.try_into() else {
        return SlotStatus::Corrupt;
    };
    let Ok(res_arr): Result<[u8; 4], _> = res_b.try_into() else {
        return SlotStatus::Corrupt;
    };

    let version = u32::from_le_bytes(ver_arr);
    let flags = u32::from_le_bytes(flags_arr);
    let generation = u64::from_le_bytes(gen_arr);
    let payload_len = u32::from_le_bytes(len_arr);
    let plen = idx(payload_len);
    let reserved = u32::from_le_bytes(res_arr);

    if version != expected_version
        || generation == 0
        || reserved != 0
        || plen > SUPERBLOCK_MAX_PAYLOAD
    {
        return SlotStatus::Corrupt;
    }

    let Some(prefix) = bytes.get(0..SUPERBLOCK_DIGEST_OFFSET) else {
        return SlotStatus::Corrupt;
    };
    let Some(stored_digest) = bytes.get(SUPERBLOCK_DIGEST_OFFSET..SUPERBLOCK_PAGE_BYTES) else {
        return SlotStatus::Corrupt;
    };

    if verify_digest {
        let computed = superblock_digest(prefix);
        if !ct_eq(&computed, stored_digest) {
            return SlotStatus::Corrupt;
        }
    }

    let mut payload = [0u8; SUPERBLOCK_MAX_PAYLOAD];
    if let (Some(dst), Some(src)) = (
        payload.get_mut(..plen),
        bytes.get(SUPERBLOCK_HEADER_BYTES..SUPERBLOCK_HEADER_BYTES + plen),
    ) {
        dst.copy_from_slice(src);
    } else {
        return SlotStatus::Corrupt;
    }

    SlotStatus::Valid(SuperblockState {
        header: SuperblockHeader { magic: expected_magic, version, flags, generation, payload_len },
        payload,
    })
}

fn encode_slot(
    page: &mut PageBuf,
    magic: [u8; 8],
    version: u32,
    flags: u32,
    generation: u64,
    payload: &[u8],
) -> Result<u32, BlockError> {
    let Some(payload_len) = payload.len().try_u32().filter(|&len| idx(len) <= SUPERBLOCK_MAX_PAYLOAD) else {
        return Err(core_error(
            BlockOp::Write,
            None,
            BlockKind::InvalidArg { what: "superblock payload exceeds 4032 bytes" },
        ));
    };
    page.clear();
    let dst = page.as_mut_slice();
    dst[0..8].copy_from_slice(&magic);
    dst[8..12].copy_from_slice(&version.to_le_bytes());
    dst[12..16].copy_from_slice(&flags.to_le_bytes());
    dst[16..24].copy_from_slice(&generation.to_le_bytes());
    dst[24..28].copy_from_slice(&payload_len.to_le_bytes());
    dst[28..32].copy_from_slice(&0u32.to_le_bytes());
    dst[SUPERBLOCK_HEADER_BYTES..SUPERBLOCK_HEADER_BYTES + payload.len()].copy_from_slice(payload);
    let digest = superblock_digest(&dst[0..SUPERBLOCK_DIGEST_OFFSET]);
    dst[SUPERBLOCK_DIGEST_OFFSET..SUPERBLOCK_PAGE_BYTES].copy_from_slice(&digest);
    Ok(payload_len)
}

/// 4 KiB-aligned 2-slot alternating superblock manager (`LBA 0` and `LBA 1`).
pub struct AlternatingSuperblock<P: Planted<StoragePlant> = NoPlant> {
    magic: [u8; 8],
    version: u32,
    state: SuperblockState,
    plant: P,
}

impl AlternatingSuperblock<NoPlant> {
    /// Opens the alternating superblock on `io` (`LBA 0` and `LBA 1`), verifying BLAKE3 digests
    /// and selecting the highest valid generation.
    pub fn open<B: BlockIo>(
        io: &mut B,
        expected_magic: [u8; 8],
        expected_version: u32,
    ) -> Result<Self, BlockError> {
        Self::open_planted(io, expected_magic, expected_version, NoPlant)
    }
}

impl<P: Planted<StoragePlant>> AlternatingSuperblock<P> {
    /// Opens the alternating superblock with a planted-bug control `plant`.
    pub fn open_planted<B: BlockIo>(
        io: &mut B,
        expected_magic: [u8; 8],
        expected_version: u32,
        plant: P,
    ) -> Result<Self, BlockError> {
        let mut slot0_buf = PageBuf::zeroed();
        let mut slot1_buf = PageBuf::zeroed();
        io.read_blocks(Lba(0), slot0_buf.as_aligned_mut())?;
        io.read_blocks(Lba(1), slot1_buf.as_aligned_mut())?;

        let verify_digest = !plant.has(StoragePlant::TornSuperblockWrite);
        let s0 = decode_slot(slot0_buf.as_slice(), expected_magic, expected_version, verify_digest);
        let s1 = decode_slot(slot1_buf.as_slice(), expected_magic, expected_version, verify_digest);

        let fresh = SuperblockState {
            header: SuperblockHeader {
                magic: expected_magic,
                version: expected_version,
                flags: 0,
                generation: 0,
                payload_len: 0,
            },
            payload: [0u8; SUPERBLOCK_MAX_PAYLOAD],
        };

        let chosen = match (s0, s1) {
            (SlotStatus::Empty, SlotStatus::Empty) => fresh,
            // Generation 1 writes LBA 1 while LBA 0 is all zeros (gen 0): a crash tearing gen 1
            // leaves (Empty, Corrupt), which cleanly recovers the fresh gen 0 state.
            (SlotStatus::Empty, SlotStatus::Corrupt) => fresh,
            (SlotStatus::Valid(a), SlotStatus::Valid(b)) => {
                if b.header.generation > a.header.generation {
                    b
                } else {
                    a
                }
            }
            (SlotStatus::Valid(a), SlotStatus::Empty | SlotStatus::Corrupt) => a,
            (SlotStatus::Empty | SlotStatus::Corrupt, SlotStatus::Valid(b)) => b,
            // Both corrupt, or LBA 0 corrupt while LBA 1 is empty (impossible without corruption):
            // refuse loudly, never silently start empty.
            (SlotStatus::Corrupt, SlotStatus::Corrupt | SlotStatus::Empty) => {
                return Err(core_error(
                    BlockOp::Open,
                    Some(Range { at: Lba(0), len: Blocks(2) }),
                    BlockKind::NoHead,
                ));
            }
        };

        Ok(Self { magic: expected_magic, version: expected_version, state: chosen, plant })
    }

    /// Current durable generation (`0` on a fresh unopened device before the first commit).
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn generation(&self) -> u64 {
        self.state.header.generation
    }

    /// Whether the device has never been committed (generation 0).
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn is_fresh(&self) -> bool {
        self.state.header.generation == 0
    }

    /// Active superblock header.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub const fn header(&self) -> SuperblockHeader {
        self.state.header
    }

    /// Active superblock payload bytes.
    #[inline]
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    pub fn payload(&self) -> &[u8] {
        self.state.payload()
    }

    /// Atomically flips the alternating superblock to `generation + 1` with `flags` and `payload`:
    ///
    /// 1. `io.sync_all()` — ensures all WAL/slab writes referenced by `payload` are durable first;
    /// 2. `io.write_blocks(Lba(next_gen % 2), encoded_page)` — writes the inactive slot;
    /// 3. `io.sync_all()` — makes the new generation durable before returning `Ok(next_gen)`.
    ///
    /// On error (including simulated power loss), the in-memory `state` is left unchanged.
    pub fn commit_flip<B: BlockIo>(
        &mut self,
        io: &mut B,
        flags: u32,
        payload: &[u8],
    ) -> Result<u64, BlockError> {
        let next_gen = self.state.header.generation.checked_add(1).ok_or_else(|| {
            core_error(BlockOp::Write, None, BlockKind::InvalidArg { what: "superblock generation overflow" })
        })?;

        let mut page = PageBuf::zeroed();
        let payload_len = encode_slot(&mut page, self.magic, self.version, flags, next_gen, payload)?;

        // Step 1: Data/WAL durability barrier BEFORE touching either superblock slot.
        if !self.plant.has(StoragePlant::SkipPreFlipSync) {
            io.sync_all()?;
        }

        // Step 2: Write the alternating slot `Lba(next_gen % 2)`.
        let target_slot = Lba(next_gen % 2);
        if self.plant.has(StoragePlant::BothSlotsInOneStep) {
            // Planted bug: overwrite both slots without syncing between them.
            io.write_blocks(Lba(0), page.as_aligned())?;
            io.write_blocks(Lba(1), page.as_aligned())?;
        } else {
            io.write_blocks(target_slot, page.as_aligned())?;
        }

        // Step 3: Superblock durability barrier before acknowledging the commit.
        io.sync_all()?;

        self.state.header = SuperblockHeader {
            magic: self.magic,
            version: self.version,
            flags,
            generation: next_gen,
            payload_len,
        };
        self.state.payload.fill(0);
        self.state.payload[..payload.len()].copy_from_slice(payload);

        Ok(next_gen)
    }
}
