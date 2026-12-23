use core::fmt::Write;

use blaze_own::FixedString;

use crate::{
    LengthMismatch, ZipExactError, try_zip_exact, try_zip_exact_mut, try_zip_exact_mut_left,
    zip_exact_mut_left,
};

#[test]
fn zip_exact_mismatch_returns_typed_error_and_formats_lengths() {
    let short = [1u8, 2];
    let long = [10u16, 20, 30, 40];

    let err_lt = try_zip_exact(&short, &long).expect_err("unequal lengths");
    assert_eq!(err_lt, ZipExactError { left: 2, right: 4 });

    let err_gt = try_zip_exact(&long, &short).expect_err("unequal lengths");
    assert_eq!(err_gt, ZipExactError { left: 4, right: 2 });

    let mut rendered = FixedString::<96>::new();
    assert_eq!(write!(&mut rendered, "{err_lt}"), Ok(()));
    assert_eq!(
        rendered.as_str(),
        "slice length mismatch in zip_exact: left has 2 elements, right has 4 elements"
    );

    // Verify `core::error::Error` impl is usable as a trait object.
    let _: &dyn core::error::Error = &err_lt;
}

#[test]
fn zip_exact_mut_forward_back_and_mismatch() -> Result<(), LengthMismatch> {
    let mut a = [1u32, 2, 3, 4];
    let mut b = [10u32, 20, 30, 40];

    {
        let mut it = try_zip_exact_mut(&mut a, &mut b)?;
        assert_eq!(ExactSizeIterator::len(&it), 4);
        assert_eq!(it.size_hint(), (4, Some(4)));
        if let Some((x, y)) = it.next() {
            core::mem::swap(x, y);
        }
        if let Some((x, y)) = it.next_back() {
            *x += *y;
            *y = 0;
        }
        assert_eq!(ExactSizeIterator::len(&it), 2);
        for (x, y) in it {
            *x *= 2;
            *y += 1;
        }
    }
    assert_eq!(a, [10, 4, 6, 44]);
    assert_eq!(b, [1, 21, 31, 0]);

    let mut short = [1u32];
    let err = try_zip_exact_mut(&mut short, &mut b).expect_err("unequal lengths");
    assert_eq!(err, LengthMismatch { left: 1, right: 4 });
    Ok(())
}

#[test]
fn zip_exact_mut_left_forward_back_nth_and_mismatch() -> Result<(), LengthMismatch> {
    let mut dst = [0u32; 4];
    let src = [3u32, 5, 7, 11];

    for (d, &s) in zip_exact_mut_left(&mut dst, &src) {
        *d = s * s;
    }
    assert_eq!(dst, [9, 25, 49, 121]);

    {
        let mut it = try_zip_exact_mut_left(&mut dst, &src)?;
        assert_eq!(ExactSizeIterator::len(&it), 4);
        if let Some((d, &s)) = it.nth(1) {
            *d += s;
        }
        if let Some((d, &s)) = it.nth_back(0) {
            *d -= s;
        }
        assert_eq!(ExactSizeIterator::len(&it), 1);
        assert_eq!(it.last().map(|(d, &s)| (*d, s)), Some((49, 7)));
    }
    assert_eq!(dst, [9, 30, 49, 110]);

    let err = try_zip_exact_mut_left(&mut dst[..2], &src).expect_err("unequal lengths");
    assert_eq!(err, LengthMismatch { left: 2, right: 4 });
    Ok(())
}
