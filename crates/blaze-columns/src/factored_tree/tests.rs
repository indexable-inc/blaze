use super::*;
use blaze_int::Int;
use blaze_own::testing::heap;
use blaze_sim::{Config, Tape};
use core::hint::black_box;
use std::time::Instant;

crate::factored_enum! {
    enum Expr => ExprColumns, 2 {
        Lit(value: i64),
        Name(id: u32),
        Neg(child: Box<Expr>),
        Add { left: Box<Expr>, right: Box<Expr> },
    }
}

type Tree = FactoredTree<Expr, ExprColumns, 2>;
type Cursor<'a> = FactoredCursor<'a, Expr, ExprColumns, 2>;

fn boxed(value: Expr) -> Box<Expr> {
    with alloc = heap().alloc() { Box::new(value) }
}

fn release_child(#[blaze::consumes] child: Box<Expr>, cx: Alloc<'_>) {
    let expr = with alloc = cx { child.into_inner() };
    expr.drop_with(cx);
}

impl<'a> DropWith<Alloc<'a>> for Expr {
    fn drop_with(self, cx: Alloc<'a>) {
        match self {
            Expr::Lit(_) | Expr::Name(_) => {}
            Expr::Neg(child) => release_child(child, cx),
            Expr::Add { left, right } => {
                release_child(left, cx);
                release_child(right, cx);
            }
        }
    }
}

fn guarded<T: for<'a> DropWith<Alloc<'a>>>(#[blaze::consumes] value: T) -> LinearGuard<T, fn(T)> {
    LinearGuard::new(value, |value| value.drop_with(heap().alloc()))
}

fn encoded(expr: &Expr) -> LinearGuard<Tree, fn(Tree)> {
    guarded(with alloc = heap().alloc() { Tree::from_reflected(expr) }.unwrap())
}

impl PartialEq for Expr {
    fn eq(&self, other: &Expr) -> bool {
        match self {
            Expr::Lit(a) => matches!(other, Expr::Lit(b) if a == b),
            Expr::Name(a) => matches!(other, Expr::Name(b) if a == b),
            Expr::Neg(a) => matches!(other, Expr::Neg(b) if **a == **b),
            Expr::Add { left, right } => {
                matches!(other, Expr::Add { left: a, right: b } if **left == **a && **right == **b)
            }
        }
    }
}

fn decode(cursor: &mut Cursor<'_>) -> Expr {
    match cursor.peek_tag().unwrap() {
        0 => {
            let value = cursor.payload::<i64>()[0];
            assert!(cursor.step_leaf());
            Expr::Lit(value)
        }
        1 => {
            let value = cursor.payload::<u32>()[0];
            assert!(cursor.step_leaf());
            Expr::Name(value)
        }
        2 => {
            assert_eq!(cursor.step_branch(), Some(1));
            Expr::Neg(boxed(decode(cursor)))
        }
        3 => {
            assert_eq!(cursor.step_branch(), Some(2));
            Expr::Add { left: boxed(decode(cursor)), right: boxed(decode(cursor)) }
        }
        tag => panic!("unexpected expression tag {tag}"),
    }
}

fn visit(
    expr: &Expr,
    tag: &mut impl FnMut(u8, i64),
    literals: &mut impl FnMut(i64),
) {
    match expr {
        Expr::Lit(value) => {
            tag(0, *value);
            literals(*value);
        }
        Expr::Name(value) => tag(1, i64::from(*value)),
        Expr::Neg(child) => {
            tag(2, 0);
            visit(child, tag, literals);
        }
        Expr::Add { left, right } => {
            tag(3, 0);
            visit(left, tag, literals);
            visit(right, tag, literals);
        }
    }
}

fn accumulate(acc: i64, tag: u8, value: i64) -> i64 {
    acc.wrapping_mul(3).wrapping_add(i64::from(tag)).wrapping_add(value)
}

fn boxed_fold(expr: &Expr) -> i64 {
    let mut acc = 0;
    visit(expr, &mut |tag, value| acc = accumulate(acc, tag, value), &mut |_| {});
    acc
}

fn column_fold(tree: &Tree) -> i64 {
    let literals = tree.values::<i64>();
    let names = tree.values::<u32>();
    let mut literal = 0;
    let mut name = 0;
    tree.fold_preorder(0, |acc, tag| {
        let value = match tag {
            0 => {
                let value = literals[literal];
                literal += 1;
                value
            }
            1 => {
                let value = names[name];
                name += 1;
                i64::from(value)
            }
            _ => 0,
        };
        accumulate(acc, tag, value)
    })
}

fn position(cursor: Cursor<'_>) -> (usize, usize, [u32; 2]) {
    (cursor.node_index(), cursor.branch_index(), cursor.column_indices())
}

// Compute subtree ends from the boxed structure, independently of factored skip data.
fn check_skips(expr: &Expr, tree: &Tree) -> bool {
    fn walk(
        expr: &Expr,
        cursor: &mut Cursor<'_>,
        expected: &mut (usize, usize, [u32; 2]),
    ) -> bool {
        let start = *cursor;
        expected.0 += 1;
        let matches = match expr {
            Expr::Lit(_) => {
                expected.2[0] += 1;
                cursor.peek_tag() == Some(0) && cursor.step_leaf()
            }
            Expr::Name(_) => {
                expected.2[1] += 1;
                cursor.peek_tag() == Some(1) && cursor.step_leaf()
            }
            Expr::Neg(child) => {
                expected.1 += 1;
                cursor.peek_tag() == Some(2) && cursor.step_branch() == Some(1)
                    && walk(child, cursor, expected)
            }
            Expr::Add { left, right } => {
                expected.1 += 1;
                cursor.peek_tag() == Some(3) && cursor.step_branch() == Some(2)
                    && walk(left, cursor, expected) && walk(right, cursor, expected)
            }
        };
        if !matches {
            return false;
        }
        let mut skipped = start;
        skipped.skip_subtree();
        position(skipped) == *expected && position(*cursor) == *expected
    }
    let mut cursor = tree.cursor();
    walk(expr, &mut cursor, &mut (0, 0, [0; 2])) && cursor.is_at_end()
}

fn transform(value: i64) -> i64 {
    value.wrapping_mul(3).wrapping_add(1)
}

fn check_expr(expr: &Expr) {
    let tree = encoded(expr);
    let mut cursor = tree.cursor();
    assert!(&*guarded(decode(&mut cursor)) == expr);
    assert!(cursor.is_at_end());
    assert!(check_skips(expr, &tree));
    assert_eq!(column_fold(&tree), boxed_fold(expr));
    let mut expected = guarded(Vec::new());
    visit(expr, &mut |_, _| {}, &mut |value| with alloc = heap().alloc() { expected.push(transform(value)) });
    let mut output = guarded(with alloc = heap().alloc() { Vec::from_elem(0, expected.len()) });
    tree.map_leaves(output.as_mut_slice(), transform);
    assert_eq!(output.as_slice(), expected.as_slice());
}

#[test]
fn factored_construction_and_append_release_partial_buffers() {
    let value = guarded(Expr::Add { left: boxed(Expr::Lit(7)), right: boxed(Expr::Name(3)) });
    let events = blaze_own::testing::every_failure(&heap().alloc(), |allocator| -> Result<(), TreeError> {
        let erased = blaze_own::Erased::new(allocator);
        let cx = erased.handle();
        let tree = with alloc = cx {
            Tree::from_reflected(&value)?.encode_reflected(&value)?
        };
        tree.drop_with(cx);
        Ok(())
    }).unwrap();
    assert!(events >= 4);
}

#[test]
fn factored_counts_reject_overflow_before_appending() {
    let mut shape = Shape { children: u32::MAX, scalars: [u32::MAX, 0] };
    assert_eq!(shape.add_child(), Err(TreeError::Children));
    let mut tree = encoded(&Expr::Lit(1));
    let result = with alloc = heap().alloc() { tree.push_scalar(&mut shape, 2i64) };
    assert_eq!(result, Err(TreeError::Scalars { slot: 0 }));
    assert_eq!(tree.values::<i64>(), &[1]);
    assert_eq!(tree.positions, [1, 0]);
}

#[test]
fn factored_reflected_expr() {
    let value = guarded(Expr::Add {
        left: boxed(Expr::Name(7)),
        right: boxed(Expr::Neg(boxed(Expr::Lit(5)))),
    });
    let tree = encoded(&value);
    assert_eq!(variant_count::<Expr>(), 4);
    assert_eq!(variant_name::<Expr>(3), Some("Add"));
    assert_eq!(variant_name::<Expr>(4), None);
    assert_eq!(Expr::NAMES, &["Lit", "Name", "Neg", "Add"]);
    assert_eq!(tree.tags(), &[3, 1, 2, 0]);
    assert!(tree.iter_tags().eq([3, 1, 2, 0]));
    assert_eq!(tree.values::<u32>(), &[7]);
    assert_eq!(tree.values::<i64>(), &[5]);
    let mut cursor = tree.cursor();
    assert_eq!(cursor.step_branch(), Some(2));
    cursor.skip_subtree();
    assert_eq!(cursor.column_indices(), [0, 1]);
    cursor.skip_subtree();
    assert!(cursor.is_at_end());
    assert_eq!(cursor.column_indices(), [1, 1]);
    check_expr(&value);
}

#[test]
fn factored_sim_round_trip_and_skips() {
    fn draw(tape: &Tape, depth: usize) -> Expr {
        match tape.below(if depth == 0 { 2 } else { 4 }, "variant") {
            0 => Expr::Lit(i64::from(tape.int_in(-100..=100, "literal"))),
            1 => Expr::Name(u32::try_from(tape.below(1_000, "name")).unwrap()),
            2 => Expr::Neg(boxed(draw(tape, depth - 1))),
            _ => Expr::Add { left: boxed(draw(tape, depth - 1)), right: boxed(draw(tape, depth - 1)) },
        }
    }
    blaze_sim::check(Config::cases(256), |tape| {
        let depth = usize::try_from(tape.below(10, "maximum depth")).unwrap();
        check_expr(&guarded(draw(tape, depth)));
    });

    let mut unary = Expr::Lit(0);
    for _ in 0..128 {
        unary = Expr::Neg(boxed(unary));
    }
    let unary = guarded(unary);
    check_expr(&unary);
    check_expr(&guarded(balanced(8, &mut 1)));

    let mut corrupt = encoded(&unary);
    assert!(check_skips(&unary, &corrupt));
    corrupt.skips[0].nodes -= 1;
    assert!(!check_skips(&unary, &corrupt));
}

#[test]
fn factored_wide_skips_across_appended_roots() {
    let value = guarded(balanced(18, &mut 1));
    let tree = encoded(&value);
    let nodes = tree.node_count();
    assert!(nodes > usize::from(u16::MAX));
    assert!(!tree.wide_skips.is_empty());
    assert!(check_skips(&value, &tree));

    let end = tree.positions;
    let branches = tree.skips.len();
    let mut tree = guarded(with alloc = heap().alloc() {
        LinearGuard::dismiss(tree).encode_reflected(&value)
    }.unwrap());
    with alloc = heap().alloc() { tree.shrink_to_fit() }.unwrap();
    assert_eq!(tree.heap_bytes(), tree.payload_bytes());
    let mut cursor = tree.cursor();
    cursor.skip_subtree();
    assert_eq!(position(cursor), (nodes, branches, end));
    cursor.skip_subtree();
    assert_eq!(position(cursor), (nodes * 2, branches * 2, end.map(|count| count * 2)));
    assert!(cursor.is_at_end());
}

fn balanced(depth: u32, seed: &mut u64) -> Expr {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    let sample = u32::try_from(*seed >> 32).unwrap();
    if depth == 0 {
        return if sample & 3 == 0 { Expr::Name(sample) } else { Expr::Lit(i64::from(sample)) };
    }
    if sample & 7 == 0 {
        return Expr::Neg(boxed(balanced(depth - 1, seed)));
    }
    Expr::Add {
        left: boxed(balanced(depth - 1, seed)),
        right: boxed(balanced(depth - 1, seed)),
    }
}

#[test]
fn factored_reflected_boolean_tree() {
    crate::factored_enum! {
        enum Predicate<'a> => Flags, 1 {
            Const(value: bool),
            Not(child: RecursiveChild<'a, Predicate<'a>>),
            And { left: RecursiveChild<'a, Predicate<'a>>, enabled: bool, right: RecursiveChild<'a, Predicate<'a>> },
        }
    }

    struct Flags(Vec<bool>);

    impl<'a> DropWith<Alloc<'a>> for Flags {
        fn drop_with(self, alloc: Alloc<'a>) { self.0.drop_with(alloc); }
    }

    impl FactoredColumns<1> for Flags {
        fn new() -> Self { Self(Vec::new()) }
        fn payload_bytes(&self) -> usize { self.0.len() }
        fn heap_bytes(&self) -> usize { self.0.capacity() }
        fn shrink_to_fit(&mut self) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
            compact(&mut self.0)
        }
    }

    impl ColumnSlot<bool> for Flags {
        const SLOT: usize = 0;
        fn column(&self) -> &Vec<bool> { &self.0 }
        fn column_mut(&mut self) -> &mut Vec<bool> { &mut self.0 }
    }

    let yes = Predicate::Const(true);
    let no = Predicate::Const(false);
    let not = Predicate::Not(RecursiveChild(&no));
    let and = Predicate::And { left: RecursiveChild(&yes), enabled: false, right: RecursiveChild(&not) };
    let tree = guarded(with alloc = heap().alloc() {
        FactoredTree::<_, Flags, 1>::from_reflected(&and)
    }.unwrap());
    assert_eq!(tree.tags(), &[2, 0, 1, 0]);
    assert_eq!(tree.values::<bool>(), &[false, true, false]);
    assert_eq!(tree.cursor().payload::<bool>(), &[false]);
    let mut mapped = [false; 2];
    tree.map_leaves(&mut mapped, |value: bool| !value);
    assert_eq!(mapped, [false, true]);
    assert_eq!(variant_count::<Predicate<'_>>(), 3);
    assert_eq!(variant_name::<Predicate<'_>>(1), Some("Not"));
    let mut cursor = tree.cursor();
    cursor.skip_subtree();
    assert_eq!(cursor.node_index(), 4);
    assert_eq!(cursor.branch_index(), 2);
    assert_eq!(cursor.column_indices(), [3]);
}

fn time_runs(mut boxed: impl FnMut(), mut factored: impl FnMut()) -> (f64, f64) {
    for _ in 0..3 {
        boxed();
        factored();
    }
    fn batch(pass: &mut impl FnMut()) -> f64 {
        let start = Instant::now();
        for _ in 0..5 {
            pass();
        }
        start.elapsed().as_secs_f64()
    }
    let mut boxed_seconds = 0.0;
    let mut factored_seconds = 0.0;
    for _ in 0..3 {
        boxed_seconds += batch(&mut boxed);
        factored_seconds += batch(&mut factored);
        factored_seconds += batch(&mut factored);
        boxed_seconds += batch(&mut boxed);
    }
    (boxed_seconds / 30.0, factored_seconds / 30.0)
}

#[test]
fn factored_tree_bench_vs_boxed() {
    let Some(path) = std::env::var_os("SOCAL_BENCH_OUT") else { return };
    let started = Instant::now();
    let root = LinearGuard::new(boxed(balanced(17, &mut 1)), |root| release_child(root, heap().alloc()));
    let tree = encoded(&root);
    let nodes = tree.node_count();
    assert!((50_000..=100_000).contains(&nodes), "benchmark built {nodes} nodes");
    let boxed_bytes = nodes * size_of::<Expr>();
    let factored_bytes = tree.heap_bytes();
    let payload_bytes = tree.payload_bytes();
    assert_eq!(boxed_fold(&root), column_fold(&tree));

    let mut output = guarded(with alloc = heap().alloc() { Vec::from_elem(0, tree.values::<i64>().len()) });
    let mut boxed_output = guarded(with alloc = heap().alloc() { Vec::with_capacity(output.len()) });
    visit(&root, &mut |_, _| {}, &mut |value| with alloc = heap().alloc() { boxed_output.push(transform(value)) });
    tree.map_leaves(output.as_mut_slice(), transform);
    assert_eq!(output.as_slice(), boxed_output.as_slice());

    let (boxed_fold_time, column_fold_time) = time_runs(
        || { black_box(boxed_fold(black_box(&root))); },
        || { black_box(column_fold(black_box(&tree))); },
    );
    let (boxed_map_time, column_map_time) = time_runs(|| {
        let mut i = 0;
        visit(black_box(&root), &mut |_, _| {}, &mut |value| {
            boxed_output[i] = transform(value);
            i += 1;
        });
        black_box(boxed_output.as_slice());
    }, || {
        black_box(&tree).map_leaves(black_box(output.as_mut_slice()), transform);
        black_box(output.as_slice());
    });
    let mut boxed_tag_sum = 0u64;
    visit(&root, &mut |tag, _| boxed_tag_sum += u64::from(tag), &mut |_| {});
    assert_eq!(boxed_tag_sum, tree.iter_tags().map(u64::from).sum());
    let (boxed_tags_time, column_tags_time) = time_runs(|| {
        let mut sum = 0u64;
        visit(black_box(&root), &mut |tag, _| sum += u64::from(tag), &mut |_| {});
        black_box(sum);
    }, || {
        black_box(black_box(&tree).iter_tags().map(u64::from).sum::<u64>());
    });

    let ratio = crate::rounded_f64(boxed_bytes.widen_to::<u64>())
        / crate::rounded_f64(factored_bytes.widen_to::<u64>());
    let reduction = 100.0 * (1.0 - 1.0 / ratio);
    let branch_count = tree.skips.len();
    let skip_bytes = core::mem::size_of_val(tree.skips.as_slice())
        + core::mem::size_of_val(tree.wide_skips.as_slice());
    let scalar_bytes = tree.columns.payload_bytes();
    assert_eq!(payload_bytes, nodes + skip_bytes + scalar_bytes);
    let elapsed = started.elapsed().as_secs_f64();
    let report = std::format!(
        "{nodes} nodes, {branch_count} branches, 30 measured passes per operation after 3 warmups\n\
         Boxed heap: {boxed_bytes} bytes (node allocations, excluding allocator overhead)\n\
         Factored payload: {payload_bytes} bytes (occupied heap entries)\n\
         Breakdown: {nodes} tag bytes, {scalar_bytes} scalar bytes, {skip_bytes} skip bytes\n\
         Factored heap: {factored_bytes} bytes (allocated capacity, excluding allocator overhead)\n\
         Memory ratio: {ratio:.6}x, reduction: {reduction:.6}%\n\
         Preorder fold: boxed {:.9} s, factored {:.9} s, {:.6}x speedup\n\
         Literal map: boxed {:.9} s, factored {:.9} s, {:.6}x speedup\n\
         Tag sum: boxed {:.9} s, factored {:.9} s, {:.6}x speedup\n\
         Benchmark elapsed: {elapsed:.3} s before writing the report\n",
        boxed_fold_time, column_fold_time, boxed_fold_time / column_fold_time,
        boxed_map_time, column_map_time, boxed_map_time / column_map_time,
        boxed_tags_time, column_tags_time, boxed_tags_time / column_tags_time,
    );
    std::fs::write(path, report.as_bytes()).unwrap();
    assert_eq!(factored_bytes, payload_bytes);
    assert!(factored_bytes <= boxed_bytes / 2, "{report}");
    assert!(started.elapsed().as_secs_f64() < 3.0, "{report}");
}
