//! twin of no_cell.rs: the cell removed, so it compiles.
use blaze_reach::{AnyCell, none};

pub struct Key {
    pub id: u64,
}

const _: () = assert!(none::<Key, AnyCell>());
