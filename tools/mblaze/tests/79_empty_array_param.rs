struct Section { size: usize }
fn count(sections: [Section; 0]) -> usize {
    sections.len()
}
fn main() {
    assert_eq!(count([]), 0usize);
}
