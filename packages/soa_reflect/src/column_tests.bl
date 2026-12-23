use blaze_logical_table::Table;
use blaze_own::{DropWith, Erased, LinearGuard, with_shared_len};
use blaze_own::cap::{BitCol, Buckets, Lists, SmallTagCol, Soa as TupleSoa, String, Vec};
use blaze_reflect::TypeTag;

use crate::{Soa, SoaFieldMeta, SoaLayout, SoaPushError, SoaRow, SoaSchema};

#[repr(C)]
#[derive(Clone, Copy, Debug)]
struct Point {
    x: u32,
    y: u32,
}

// SAFETY: Point consists entirely of these two independent u32 fields in declaration order.
#[expect(unsafe_code, reason = "the test row binds its exact field types and offsets")]
unsafe impl SoaRow for Point {
    const LAYOUT: SoaSchema = {
        const POINT: SoaLayout<2> = SoaLayout::new::<Point>([
            SoaFieldMeta::of::<u32>("x", 0, core::mem::offset_of!(Point, x), TypeTag::U32),
            SoaFieldMeta::of::<u32>("y", 1, core::mem::offset_of!(Point, y), TypeTag::U32),
        ]);
        POINT.as_schema()
    };
}

#[test]
fn unified_using_alloc_soa_table_and_columnar_primitives_round_trip() -> Result<(), SoaPushError<Point>> {
    let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let mut tsoa = TupleSoa::<(u64, u32)>::new();
        tsoa.push((100, 1));
        tsoa.push((200, 2));
        let (a, b) = tsoa.columns();
        let sum = with_shared_len(tsoa.len(), |len| {
            let a = len.bind_slice(a).expect("a len");
            let b = len.bind_slice(b).expect("b len");
            let mut acc = 0u64;
            for i in len.iter() {
                acc += a[i] + u64::from(b[i]);
            }
            acc
        });
        assert_eq!(sum, 303);
        tsoa.drop_with(handle);

        let mut plain_soa = Soa::<Point>::new();
        let p0 = match plain_soa.try_push(Point { x: 10, y: 20 }) {
            Ok(id) => id,
            Err(err) => {
                plain_soa.drop_with(handle);
                return Err(err);
            }
        };
        assert_eq!(plain_soa.get_row_copy(p0).map(|p| (p.x, p.y)), Some((10, 20)));
        plain_soa.drop_with(handle);

        let mut table = Table::<Point>::new();
        let r0 = table.push(Point { x: 7, y: 9 });
        assert_eq!((table[r0].x, table[r0].y), (7, 9));
        table.drop_with(handle);

        let mut lists = Lists::<u16>::new();
        lists.push_slice(&[4, 5, 6]);
        assert_eq!(lists.row(0), &[4, 5, 6]);
        lists.drop_with(handle);

        let buckets = Buckets::<u32, 2>::from_tagged_slice(&[(1, 88), (0, 11)]);
        assert_eq!((buckets.bucket(0), buckets.bucket(1)), (&[11][..], &[88][..]));
        buckets.drop_with(handle);

        let mut bits = BitCol::new();
        bits.push(true);
        bits.push(false);
        bits.push(true);
        assert_eq!(bits.count_ones(), 2);
        bits.drop_with(handle);

        let mut tags = SmallTagCol::<4>::new();
        tags.push(15);
        assert_eq!(tags.get(0), Some(15));
        tags.drop_with(handle);

        let s = String::from_str("ok=1");
        assert_eq!(s.as_str(), "ok=1");
        let mut v = LinearGuard::new(Vec::<String>::new(), move |vec: Vec<String>| {
            vec.drop_with_alloc_elems(handle);
        });
        v.push(s);
        assert_eq!(v[0].as_str(), "ok=1");
        drop(v);
    }
    counting.assert_empty();
    Ok(())
}
