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

pub fn input(key: u8) -> Input {
    Input {
        steer: match key {
            b'a' => -1,
            b'd' => 1,
            _ => 0,
        },
    }
}

/// Each byte supplies one frame. A vertical bar marks a pause before the next frame.
pub fn replay<E>(
    frames: u64,
    seed: u64,
    script: &str,
    mut step: impl FnMut(&mut World, Option<Input>) -> Result<(), E>,
) -> Result<u64, E> {
    use std::hash::{DefaultHasher, Hash, Hasher};

    let mut world = World::new(seed);
    let mut keys = script.bytes();
    for _ in 0..frames {
        let mut key = keys.next();
        while key == Some(b'|') {
            step(&mut world, None)?;
            key = keys.next();
        }
        step(&mut world, Some(input(key.unwrap_or(b'.'))))?;
    }
    let mut hash = DefaultHasher::new();
    world.hash(&mut hash);
    Ok(hash.finish())
}
