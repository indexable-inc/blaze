//! How deep source may nest, one number for every stage: what parses is never refused later for its depth.
//! Generated code is deep: cranelift's instruction selection has 170 blocks in each other, pulley a sum of 300 terms.
//! A thread that runs a stage needs work_pool.stack_bytes of stack, which `rust.nesting` checks at this depth.
/// Counted in steps of a stage: one level of source is up to four of them.
pub const limit = 4096;
