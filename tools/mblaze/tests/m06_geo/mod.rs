pub struct Rect {
    pub w: i64,
    pub h: i64,
}

impl Rect {
    pub fn area(&self) -> i64 {
        self.w * self.h
    }
}
