pub const WIDTH: usize = 48;
pub const HEIGHT: usize = 16;
pub const SLOTS: usize = 32;

#[derive(Clone, Copy)]
pub struct Input {
    pub steer: i8,
}

#[derive(Clone, Copy, PartialEq, Hash)]
pub enum Kind {
    Star,
    Rock,
}

#[derive(Clone, Copy, Hash)]
pub struct World {
    pub tick: u64,
    pub rng: u64,
    pub score: i64,
    pub ship: i32,
    pub x: [i32; SLOTS],
    pub y: [usize; SLOTS],
    pub drift: [i32; SLOTS],
    pub kind: [Kind; SLOTS],
    pub life: [usize; SLOTS],
    pub cells: [[u8; WIDTH]; HEIGHT],
}

impl World {
    pub fn new(seed: u64) -> Self {
        World {
            tick: 0,
            rng: seed,
            score: 0,
            ship: (WIDTH / 2) as i32,
            x: [0; SLOTS],
            y: [0; SLOTS],
            drift: [0; SLOTS],
            kind: [Kind::Star; SLOTS],
            life: [0; SLOTS],
            cells: [[b' '; WIDTH]; HEIGHT],
        }
    }
}
