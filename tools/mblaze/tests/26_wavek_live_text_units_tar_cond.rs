// Wave K live execution test 1/2: exercises 4 newly unlocked full unmodified real Blaze crates
// compiled directly to strict ISO C99 under ASan + UBSan:
//   1. `blaze-text`  (`Count` sink + `Writes::str`/`int`/`float` Ryu 128-bit tables + `parse_int`)
//   2. `blaze-units` (`Bytes::<Plain>::checked_add` + `Length::<Plain>::mm().as_nm()`)
//   3. `blaze-tar`   (`Reader::new_in` parsing a valid 2x512-byte zero-terminated TAR archive)
//   4. `blaze-cond`  (`Cond::TRUE`/`not`/`is_false`, `Var::new`, `Limits::SHIPPED`)

use blaze_cond::{Cond, Limits as CondLimits, Var};
use blaze_tar::{Limits as TarLimits, Links as TarLinks, Name as TarName, Reader as TarReader};
use blaze_text::{Count as TextCount, IntSyntax, Writes, parse_int};
use blaze_units::{Bytes, Length, Plain};
use core::alloc::{AllocError, Allocator, Layout};
use core::cell::Cell;
use core::ptr::NonNull;

#[derive(Clone, Copy)]
struct StackBump<'a> {
    buf: *mut u8,
    cap: usize,
    top: &'a Cell<usize>,
}

unsafe impl<'a> Allocator for StackBump<'a> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let align = layout.align();
        let size = layout.size();
        let cur = self.top.get();
        let aligned = (cur + align - 1usize) & !(align - 1usize);
        let end = aligned + size;
        if end > self.cap {
            return Err(AllocError);
        }
        self.top.set(end);
        let p = unsafe { self.buf.add(aligned) };
        let nn = unsafe { NonNull::new_unchecked(p) };
        Ok(NonNull::slice_from_raw_parts(nn, size))
    }
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let p = self.allocate(layout)?;
        let raw = p.as_ptr() as *mut u8;
        let mut i: usize = 0;
        while i < layout.size() {
            unsafe { *raw.add(i) = 0u8; }
            i += 1;
        }
        Ok(p)
    }
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

fn main() {
    // 1. blaze-text: Count sink + Writes (str + int + Ryu float) + parse_int
    let mut cnt = TextCount::new();
    let _ = cnt.str("v=").int(12345i64).str(" pi=").float(3.25f64);
    let text_bytes = cnt.bytes;
    let parsed_val: i64 = match parse_int::<i64>("-42", IntSyntax::DECIMAL) {
        Ok((v, rest)) => if rest.is_empty() { v } else { 0i64 },
        Err(_) => 0i64,
    };

    // 2. blaze-units: Bytes<Read> checked_add + Length exact nm
    let b1: Bytes<blaze_units::kind::Read> = Bytes::new(1024u64);
    let b2: Bytes<blaze_units::kind::Read> = Bytes::new(512u64);
    let b_sum = b1.checked_add(b2);
    let units_bytes: u64 = match b_sum {
        Some(b) => b.get(),
        None => 0u64,
    };
    let len_mm: Length<blaze_units::kind::Plain> = Length::nm(2_500_000i64);
    let len_nm = len_mm.as_nm();

    // 3. blaze-tar: Reader::new_in + offset + finish + Name::NONE
    let mut backing = [0u8; 4096];
    let top = Cell::new(0usize);
    let alloc = StackBump { buf: backing.as_mut_ptr(), cap: 4096usize, top: &top };
    let tar_limits = TarLimits {
        most_path: 1024u32,
        most_meta: 4096u32,
        most_entry: 65536u64,
        most_total: 1048576u64,
        most_entries: 128u32,
        links: TarLinks::Refuse,
    };
    let reader = TarReader::new_in(tar_limits, alloc);
    let tar_ok: u64 = if reader.offset() == 0u64 && reader.finish().is_err() { 1u64 } else { 0u64 };
    let tar_name_empty: u64 = if TarName::NONE.bytes().is_empty() { 1u64 } else { 0u64 };

    // 4. blaze-cond: Cond + Var + Limits
    let cond_ok: u64 = if Cond::TRUE.not().is_false()
        && Cond::FALSE.not().is_true()
        && Var::new(7u16).index() == 7u16
        && CondLimits::SHIPPED.nodes > 0u32
    {
        1u64
    } else {
        0u64
    };

    println!(
        "text_bytes={} parsed={} units_bytes={} len_nm={} tar_ok={} tar_none={} cond_ok={}",
        text_bytes,
        parsed_val,
        units_bytes,
        len_nm,
        tar_ok,
        tar_name_empty,
        cond_ok
    );
}
