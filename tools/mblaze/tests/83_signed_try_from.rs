fn main() {
    assert!(i8::try_from(-129i32).is_err());
    assert_eq!(i8::try_from(-128i32).unwrap(), i8::MIN);
    assert_eq!(i8::try_from(127i32).unwrap(), 127i8);
    assert!(i8::try_from(128i32).is_err());
    assert!(i8::try_from(168i32).is_err());
    assert!(i8::try_from(128u16).is_err());
    assert_eq!(i8::try_from(-128i128).unwrap(), i8::MIN);
    assert!(i8::try_from(128u128).is_err());

    assert_eq!(i16::try_from(-32_768i128).unwrap(), i16::MIN);
    assert!(i16::try_from(32_768i32).is_err());
    assert_eq!(i16::try_from(255u8).unwrap(), 255i16);

    assert_eq!(i64::try_from(i128::from(i64::MIN)).unwrap(), i64::MIN);
    assert!(i64::try_from(9_223_372_036_854_775_808u64).is_err());
}
