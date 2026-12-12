pub fn two() -> i32 {
    2
}

#[macro_export]
macro_rules! add_two {
    ($value:expr) => {
        $value + $crate::two()
    };
}
