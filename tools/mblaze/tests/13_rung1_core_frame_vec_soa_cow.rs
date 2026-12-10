// Rung-1 test 13: core prelude (Layout, NonNull, Cell, MaybeUninit, AtomicU64, ptr)
// + using (alloc: &mut MbBumpAlloc) FrameVec, SoaPoints, and CowU64.

use core::alloc::Layout;
use core::cell::Cell;
use core::mem::MaybeUninit;
use core::ptr::NonNull;
use core::sync::atomic::{AtomicU64, Ordering};

struct FrameVecU64 {
    ptr: NonNull<u64>,
    len: usize,
    cap: usize,
}

impl FrameVecU64 {
    fn with_capacity(cap: usize) -> Self using (alloc: &mut MbBumpAlloc) {
        let layout = Layout::from_size_align_unchecked(cap * 8usize, 8usize);
        assert!(layout.size() == cap * 8usize);
        let buf: &mut [u64] = alloc.alloc_u64(cap);
        let raw: *mut u64 = buf.as_mut_ptr();
        FrameVecU64 {
            ptr: NonNull::new_unchecked(raw),
            len: 0usize,
            cap,
        }
    }

    fn push(&mut self, val: u64) {
        assert!(self.len < self.cap);
        let dst = self.ptr.as_ptr().add(self.len);
        *dst = val;
        self.len += 1usize;
    }

    fn sum(&self) -> u64 {
        let mut total = 0u64;
        let mut i = 0usize;
        while i < self.len {
            let p = self.ptr.as_ptr().add(i);
            total += *p;
            i += 1usize;
        }
        total
    }
}

struct SoaPoints {
    xs: FrameVecU64,
    ys: FrameVecU64,
}

impl SoaPoints {
    fn new(cap: usize) -> Self using (alloc: &mut MbBumpAlloc) {
        SoaPoints {
            xs: FrameVecU64::with_capacity(cap),
            ys: FrameVecU64::with_capacity(cap),
        }
    }

    fn push(&mut self, x: u64, y: u64) {
        self.xs.push(x);
        self.ys.push(y);
    }

    fn dot_sum(&self) -> u64 {
        self.xs.sum() + self.ys.sum()
    }
}

enum CowU64 {
    Borrowed(&[u64]),
    Owned(FrameVecU64),
}

impl CowU64 {
    fn to_owned_plus(&self, extra: u64) -> CowU64 using (alloc: &mut MbBumpAlloc) {
        match self {
            CowU64::Borrowed(s) => {
                let mut v = FrameVecU64::with_capacity(s.len() + 1usize);
                let mut i = 0usize;
                while i < s.len() {
                    v.push(s[i]);
                    i += 1usize;
                }
                v.push(extra);
                CowU64::Owned(v)
            }
            CowU64::Owned(v) => {
                let mut nv = FrameVecU64::with_capacity(v.len + 1usize);
                let mut i = 0usize;
                while i < v.len {
                    let p = v.ptr.as_ptr().add(i);
                    nv.push(*p);
                    i += 1usize;
                }
                nv.push(extra);
                CowU64::Owned(nv)
            }
        }
    }

    fn sum(&self) -> u64 {
        match self {
            CowU64::Borrowed(s) => {
                let mut t = 0u64;
                let mut i = 0usize;
                while i < s.len() {
                    t += s[i];
                    i += 1usize;
                }
                t
            }
            CowU64::Owned(v) => v.sum(),
        }
    }
}

fn run_with_frame() -> u64 using (alloc: &mut MbBumpAlloc) {
    let mut soa = SoaPoints::new(4usize);
    soa.push(10u64, 20u64);
    soa.push(30u64, 40u64);

    let seed_arr: [u64; 2] = [5u64, 6u64];
    let borrowed = CowU64::Borrowed(&seed_arr);
    let owned = borrowed.to_owned_plus(9u64);

    soa.dot_sum() + borrowed.sum() + owned.sum()
}

fn main() {
    let mut alloc: MbBumpAlloc = MbBumpAlloc::new();

    let cell = Cell::new(11u64);
    cell.set(cell.get() + 4u64);

    let mut uninit = MaybeUninit::<u64>::uninit();
    uninit.write(33u64);
    let init_val = uninit.assume_init();

    let atom = AtomicU64::new(100u64);
    let prev = atom.fetch_add(23u64, Ordering::Relaxed);
    let cur = atom.load(Ordering::Acquire);

    let bytes: [u8; 4] = [0x01u8, 0x02u8, 0x03u8, 0x04u8];
    let raw_u32 = core::ptr::read_unaligned(&bytes[0] as *const u8 as *const u32);

    let frame_total = run_with_frame();
    let used = alloc.used();
    alloc.free();

    println!("frame_soa_cow={}", frame_total);
    println!("cell_uninit={} {}", cell.get(), init_val);
    println!("atomic={} {}", prev, cur);
    println!("unaligned={} used={}", raw_u32, used);
}
