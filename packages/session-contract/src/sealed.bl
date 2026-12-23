use super::*;
sealed struct Secret {
    token: u64,
}

#[test]
fn private_fields_are_only_counted() {
    let value = Secret { token: 123 };
    let Sample::Record { fields, private, .. } = value.describe(page()) else { panic!() };
    assert!(fields.is_empty());
    assert_eq!(private, 1);
}
