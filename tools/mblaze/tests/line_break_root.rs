// Supply the parent module's offset widening operation for the isolated leaf.
const fn wide(n: u32) -> usize {
    n as usize
}

#[path = "../../../crates/parser/src/line_break.rs"]
pub mod line_break;
