// Wave J live execution test: exercises ALL 5 newly unlocked full unmodified real Blaze crates
// compiled directly to strict ISO C99 under ASan + UBSan:
//   1. `blaze-paths`  (comptime `ConstPath::new`/`join`/`as_str` + runtime `.parent()`/`.file_name()`)
//   2. `blaze-spin`   (`SpinWait` bounded spin+yield backoff on real POSIX `sched_yield`)
//   3. `blaze-data`   (`Int::from_i64`/`from_u64`/`as_u64`/`as_i64`/`is_negative` + `Value` + `Kind`)
//   4. `blaze-semver` (`Limits::SHIPPED`, `Limits::CARGO`, `Op`, `Part`, `What`, `Error`)
//   5. `blaze-queue`  (`ArrayQueue::try_new_in` bounded lock-free FIFO push/pop over `&Inline<8192>`)

use blaze_data::{Int, Kind, Value};
use blaze_own::fixed::Inline;
use blaze_paths::{ConstPath, ROOT, checkout, home};
use blaze_queue::ArrayQueue;
use blaze_semver::{Error as SemverError, Limits as SemverLimits, Op, Part, What};
use blaze_spin::SpinWait;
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
    let mem: Inline<8192> = Inline::new();
    let mut backing = [0u8; 8192];
    let top = Cell::new(0usize);
    let zmem = StackBump { buf: backing.as_mut_ptr(), cap: 8192usize, top: &top };

    // 1. Real unmodified `blaze-paths`: comptime-folded ConstPath constants + runtime join/parent/file_name
    assert!(ROOT == ".blaze");
    assert!(checkout::PROFILE == ".blaze/profile.txt");
    assert!(home::STORE == ".blaze/store");
    assert!(home::BINS_CURRENT == ".blaze/bins/current");
    let custom = ConstPath::new("tools/mblaze").join("src");
    assert!(custom.as_str() == "tools/mblaze/src");
    assert!(custom.file_name() == "src");
    let parent = custom.parent().unwrap();
    assert!(parent.as_str() == "tools/mblaze");

    // 2. Real unmodified `blaze-spin`: bounded backoff state machine (`SpinWait`)
    let mut sw = SpinWait::new();
    let mut rounds: u32 = 0;
    while sw.spin() {
        rounds += 1;
    }
    assert!(rounds == 16u32);

    // 3. Real unmodified `blaze-data`: `Int` + `Value` + `Kind` (with `Inline` allocator)
    let neg = Int::from_i64(-42i64);
    assert!(neg.is_negative());
    assert!(neg.as_i64().unwrap() == -42i64);
    assert!(neg.as_u64().is_none());
    let pos = Int::from_u64(1337u64);
    assert!(!pos.is_negative());
    assert!(pos.as_u64().unwrap() == 1337u64);
    let v_int: Value<&Inline<8192>> = Value::Int(pos);
    assert!(v_int.kind() == Kind::Int);
    assert!(v_int.as_int().unwrap().as_u64().unwrap() == 1337u64);

    // 4. Real unmodified `blaze-semver`: `Limits`, `Op`, `Part`, `Error`
    assert!(SemverLimits::SHIPPED.most_len == 1024usize);
    assert!(SemverLimits::SHIPPED.most_comparators == 32usize);
    let op = Op::Caret;
    let err = SemverError { at: 5usize, part: Part::Pre, what: What::LeadingZero };
    assert!(op == Op::Caret && err.at == 5usize && err.part == Part::Pre);

    // 5. Real unmodified `blaze-queue`: bounded lock-free `ArrayQueue` FIFO push/pop
    let q_res: Result<ArrayQueue<u64, StackBump>, blaze_own::AllocFailure> = ArrayQueue::try_new_in(4usize, zmem);
    let q = q_res.unwrap();
    assert!(q.push(10u64).is_ok());
    assert!(q.push(20u64).is_ok());
    assert!(q.push(30u64).is_ok());
    assert!(q.len() == 3usize);
    let qsum = q.pop().unwrap() + q.pop().unwrap() + q.pop().unwrap();
    assert!(qsum == 60u64);
    assert!(q.pop().is_none());

    println!("paths={} spin_rounds={} data_pos={} semver_lim={} qsum={}",
             custom.as_str(), rounds, pos.as_u64().unwrap(), SemverLimits::SHIPPED.most_len, qsum);
}
