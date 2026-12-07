use super::*;

#[test]
fn record_view_borrows_the_encoded_columns() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = ZirFile::parse("const fn increment(n: i64) -> i64 { n + 1 }")
            .expect("valid source");
        let bytes = blaze_format::to_bytes(&file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).expect("valid BZZIR01 record");
        assert_eq!(view.item_name_text(0), "increment");
        assert_eq!(view.item_sig_hash, &*file.item_sig_hash);
        assert!(bytes.as_ptr_range().contains(&view.tags.as_ptr()));
        assert!(bytes.as_ptr_range().contains(&view.strings.as_ptr()));
        file.drop_with(alloc);
    }
}

#[test]
fn parse_errors_own_their_messages() {
    let alloc = blaze_own::testing::heap().alloc();
    let error = with alloc = alloc { ZirFile::parse("fn broken(") };
    assert!(matches!(&error, Err(ParseError::Syntax { .. })));
    error.drop_with(alloc);
    let error = with alloc = alloc { ZirFile::parse("fn broken() { \"unterminated }") };
    assert!(matches!(&error, Err(ParseError::Syntax { .. })));
    error.drop_with(alloc);
}

#[test]
fn outlines_lower_bodies_without_changing_parent_columns() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = lower_file(b"fn value(x: i64) -> i64 { x + 1 }", Edition::CURRENT, Extensions::NONE)
            .expect("valid outline");
        assert_eq!(file.item_count(), 1);
        assert_eq!(file.item_name_text(0), "value");
        assert_ne!(file.item_flags[0] & item_flags::LAZY_BODY, 0);
        let tags = file.tags.as_ptr();
        let hash = file.item_body_hash[0];
        let body = file.lower_body(ItemIdx(0)).expect("lower body");
        assert!(body.file.tags.contains(&(ZirTag::Binary as u8)));
        assert_eq!(file.tags.as_ptr(), tags);
        assert_eq!(file.item_body_hash[0], hash);
        body.drop_with(alloc);
        file.drop_with(alloc);
    }
}

#[test]
fn sibling_hashes_ignore_trivia_and_unrelated_items() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let a = ZirFile::parse("fn value(x: i64) -> i64 { x + 1 }").expect("first source");
        let b = ZirFile::parse("fn other() {}\nfn value ( x : i64 ) -> i64 { /* comment */ x + 1 }")
            .expect("second source");
        assert_eq!(a.item_sig_hash[0], b.item_sig_hash[1]);
        assert_eq!(a.item_body_hash[0], b.item_body_hash[1]);
        assert_eq!(a.item_disambig[0], b.item_disambig[1]);
        a.drop_with(alloc);
        b.drop_with(alloc);
    }
}
