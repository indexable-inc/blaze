//! Sparse multiplication over packed Boolean relations and distributive gen/kill transfers.
#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, LinearGuard, cap::Vec};
use crate::{Bound, guarded};

/// A read-only row-major Boolean matrix. Unused bits in each row's last word are zero.
#[derive(Clone, Copy)]
pub struct BitMatrixView<'a> {
    rows: usize,
    cols: usize,
    row_words: usize,
    data: &'a [u64],
}

impl<'a> BitMatrixView<'a> {
    /// Checks the storage length and that unused bits in every row are zero.
    pub fn new(rows: usize, cols: usize, data: &'a [u64]) -> Result<Self, Bound> {
        if data.len() != bit_matrix_words(rows, cols) {
            return Err(Bound::InvalidFlow { table: "matrix storage length" });
        }
        let row_words = crate::bits::words_for(cols);
        if cols % 64 != 0 {
            let unused = u64::MAX << (cols % 64);
            for row in data.chunks_exact(row_words) {
                if row[row_words - 1] & unused != 0 {
                    return Err(Bound::InvalidFlow { table: "matrix padding bits" });
                }
            }
        }
        Ok(Self { rows, cols, row_words, data })
    }

    pub fn row(&self, row: usize) -> Result<&'a [u64], Bound> {
        if row >= self.rows {
            return Err(Bound::InvalidFlow { table: "matrix row" });
        }
        Ok(self.valid_row(row))
    }

    // Internal loops iterate over the dimensions of this validated matrix.
    fn valid_row(&self, row: usize) -> &'a [u64] {
        let start = row * self.row_words;
        &self.data[start..start + self.row_words]
    }
}

/// A mutable row-major Boolean matrix borrowing its backing storage.
pub struct BitMatrixMut<'a> {
    rows: usize,
    cols: usize,
    row_words: usize,
    data: &'a mut [u64],
}

impl<'a> BitMatrixMut<'a> {
    /// Checks the storage length and that unused bits in every row are zero.
    pub fn new(rows: usize, cols: usize, data: &'a mut [u64]) -> Result<Self, Bound> {
        let row_words = BitMatrixView::new(rows, cols, data)?.row_words;
        Ok(Self { rows, cols, row_words, data })
    }

    pub fn as_view(&self) -> BitMatrixView<'_> {
        BitMatrixView {
            rows: self.rows,
            cols: self.cols,
            row_words: self.row_words,
            data: self.data,
        }
    }

    pub fn set(&mut self, row: usize, col: usize) -> Result<(), Bound> {
        if row >= self.rows || col >= self.cols {
            return Err(Bound::InvalidFlow { table: "matrix bit coordinates" });
        }
        self.set_valid(row, col);
        Ok(())
    }

    fn set_valid(&mut self, row: usize, col: usize) {
        self.data[row * self.row_words + col / 64] |= 1u64 << (col % 64);
    }
}

/// Number of packed words required by a row-major Boolean matrix, saturating
/// at `usize::MAX`. No slice of `u64` can have that length.
pub fn bit_matrix_words(rows: usize, cols: usize) -> usize {
    rows.saturating_mul(crate::bits::words_for(cols))
}

/// Allocates zeroed backing storage without storing an allocator in a matrix view.
pub fn alloc_bit_matrix(rows: usize, cols: usize) -> Result<Vec<u64>, Bound> using alloc: Alloc<'_> {
    scratch_words(bit_matrix_words(rows, cols))
}

pub(crate) fn scratch_words(count: usize) -> Result<Vec<u64>, Bound> using alloc: Alloc<'_> {
    Vec::try_from_elem(0, count).map_err(allocation_bound)
}

fn allocation_bound(cause: AllocFailure) -> Bound {
    let table = match cause {
        AllocFailure::CapacityOverflow { .. } => "matrix allocation size",
        AllocFailure::Refused { .. } => "matrix allocation refused",
    };
    Bound::InvalidFlow { table }
}

fn set_columns(row: &[u64], mut visit: impl FnMut(usize)) {
    for (word, &packed) in row.iter().enumerate() {
        let mut bits = packed;
        while bits != 0 {
            let col = word * 64 + crate::wide(bits.trailing_zeros());
            visit(col);
            bits &= bits - 1;
        }
    }
}

fn multiply_rows(
    a: BitMatrixView<'_>,
    rows: &[u64],
    row_words: usize,
    result: &mut [u64],
) {
    for i in 0..a.rows {
        let out = &mut result[i * row_words..(i + 1) * row_words];
        out.fill(0);
        set_columns(a.valid_row(i), |k| {
            let source = &rows[k * row_words..(k + 1) * row_words];
            for (dst, src) in out.iter_mut().zip(source) {
                *dst |= *src;
            }
        });
    }
}

/// Computes Boolean matrix multiplication by visiting only set bits in each left row.
pub fn spgemm(
    a: BitMatrixView<'_>,
    b: BitMatrixView<'_>,
) -> Result<Vec<u64>, Bound> using alloc: Alloc<'_> {
    if a.cols != b.rows {
        return Err(Bound::InvalidFlow { table: "matrix product dimensions" });
    }
    let mut result = alloc_bit_matrix(a.rows, b.cols)?;
    multiply_rows(a, b.data, b.row_words, &mut result);
    Ok(result)
}

#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SquaringStats {
    /// Maximum number of squaring stages taken by any packed word or relation.
    pub squaring_steps: usize,
}

fn squaring_limit(n: usize) -> usize {
    crate::wide(usize::BITS) - crate::wide(n.saturating_sub(1).leading_zeros())
}

/// Squares the reflexive adjacency relation until stable. Once the exponent reaches
/// the number of vertices, every reachable pair already has a simple path within it.
pub fn reflexive_transitive_closure(
    adj: BitMatrixView<'_>,
) -> Result<(Vec<u64>, SquaringStats), Bound> using alloc: Alloc<'_> {
    let n = adj.rows;
    if n != adj.cols {
        return Err(Bound::InvalidFlow { table: "square adjacency matrix" });
    }
    let mut matrix = guarded(alloc_bit_matrix(n, n)?);
    matrix.copy_from_slice(adj.data);
    {
        let mut view = BitMatrixMut::new(n, n, &mut matrix)?;
        for row in 0..n {
            view.set_valid(row, row);
        }
    }

    let mut squaring_steps = 0;
    for _ in 0..squaring_limit(n) {
        let view = BitMatrixView::new(n, n, &matrix)?;
        let next = guarded(spgemm(view, view)?);
        squaring_steps += 1;
        if matrix.as_slice() == next.as_slice() {
            break;
        }
        matrix = next;
    }
    Ok((LinearGuard::dismiss(matrix), SquaringStats { squaring_steps }))
}

/// Applies a relation to a flat array of equally sized fact rows, OR-ing reachable rows.
pub fn apply_closure_to_rows(
    closure: BitMatrixView<'_>,
    rows: &[u64],
    row_words: usize,
) -> Result<Vec<u64>, Bound> using alloc: Alloc<'_> {
    if closure.cols.checked_mul(row_words) != Some(rows.len()) {
        return Err(Bound::InvalidFlow { table: "closure fact dimensions" });
    }
    let mut result = scratch_words(closure.rows.saturating_mul(row_words))?;
    multiply_rows(closure, rows, row_words, &mut result);
    Ok(result)
}

/// Solves `x[b] = gen[b] | (trans[b] & OR(x[s]))` for dependencies `(b, s)`.
/// Matrices are reused across packed words, bounding scratch to two words per vertex pair.
pub fn solve_gen_kill_squaring(
    n: usize,
    edges: &[(usize, usize)],
    gen_words: &[u64],
    trans_words: &[u64],
    fact_words: usize,
) -> Result<(Vec<u64>, SquaringStats), Bound> using alloc: Alloc<'_> {
    if n.checked_mul(fact_words) != Some(gen_words.len()) || trans_words.len() != gen_words.len() {
        return Err(Bound::InvalidFlow { table: "gen/kill matrix dimensions" });
    }
    if edges.iter().any(|&(b, s)| b >= n || s >= n) {
        return Err(Bound::InvalidFlow { table: "gen/kill edge endpoint" });
    }
    let mut facts = guarded(Vec::try_from_slice(gen_words).map_err(allocation_bound)?);
    let limit = squaring_limit(n);
    let mut squaring_steps = 0;
    if limit == 0 || !gen_words.iter().any(|&word| word != 0) {
        return Ok((LinearGuard::dismiss(facts), SquaringStats { squaring_steps }));
    }

    let pairs = n.saturating_mul(n);
    let mut transfers = guarded(scratch_words(pairs)?);
    let mut next_transfers = guarded(scratch_words(pairs)?);
    let mut active_data = guarded(scratch_words(bit_matrix_words(n, n))?);
    let mut next_active_data = guarded(scratch_words(bit_matrix_words(n, n))?);
    let mut active = BitMatrixMut::new(n, n, &mut active_data)?;
    let mut next_active = BitMatrixMut::new(n, n, &mut next_active_data)?;
    let mut generated = guarded(scratch_words(n)?);
    let mut next_generated = guarded(scratch_words(n)?);
    for word in 0..fact_words {
        for b in 0..n {
            generated[b] = gen_words[b * fact_words + word];
        }
        if !generated.iter().any(|&bits| bits != 0) {
            continue;
        }
        transfers.fill(0);
        active.data.fill(0);
        for b in 0..n {
            transfers[b * n + b] = u64::MAX;
            active.set_valid(b, b);
        }
        for &(b, s) in edges {
            let mask = trans_words[b * fact_words + word];
            if mask != 0 {
                transfers[b * n + s] |= mask;
                active.set_valid(b, s);
            }
        }

        // After step k, gen contains paths of length at most 2^k - 1.
        // The identity lets the square include all shorter paths. Each fact
        // follows Boolean reachability through its own transmitting blocks,
        // so n - 1 edges suffice even when there are cycles and kills.
        for step in 1..=limit {
            for b in 0..n {
                let mut bits = 0;
                set_columns(active.as_view().valid_row(b), |s| {
                    bits |= transfers[b * n + s] & generated[s];
                });
                next_generated[b] = bits;
            }
            squaring_steps = squaring_steps.max(step);
            if generated.as_slice() == next_generated.as_slice() {
                break;
            }
            core::mem::swap(&mut generated, &mut next_generated);
            if step == limit {
                break;
            }
            next_transfers.fill(0);
            next_active.data.fill(0);
            for b in 0..n {
                let dest = &mut next_transfers[b * n..(b + 1) * n];
                set_columns(active.as_view().valid_row(b), |k| {
                    let left = transfers[b * n + k];
                    set_columns(active.as_view().valid_row(k), |s| {
                        let contribution = left & transfers[k * n + s];
                        if contribution != 0 {
                            dest[s] |= contribution;
                            next_active.set_valid(b, s);
                        }
                    });
                });
            }
            core::mem::swap(&mut transfers, &mut next_transfers);
            core::mem::swap(&mut active, &mut next_active);
        }
        for b in 0..n {
            facts[b * fact_words + word] = generated[b];
        }
    }
    Ok((LinearGuard::dismiss(facts), SquaringStats { squaring_steps }))
}

#[cfg(test)]
mod tests {
    use super::{
        BitMatrixMut, BitMatrixView, alloc_bit_matrix, apply_closure_to_rows, guarded,
        reflexive_transitive_closure, solve_gen_kill_squaring, squaring_limit,
    };
    use crate::test_alloc;
    use std::{vec, vec::Vec as TestVec};

    // Each worklist round processes precisely the rows scheduled by the preceding round.
    // Start from bottom, so the first round discovers generation and the last changing
    // round on a cycle discovers the bit at the furthest vertex.
    fn worklist(
        n: usize,
        edges: &[(usize, usize)],
        seeds: &[u64],
        trans: &[u64],
        words: usize,
    ) -> (TestVec<u64>, usize) {
        let mut dependencies = vec![TestVec::new(); n];
        let mut dependents = vec![TestVec::new(); n];
        for &(b, s) in edges {
            dependencies[b].push(s);
            dependents[s].push(b);
        }
        let mut facts = vec![0; n * words];
        let mut pending = vec![true; n];
        let mut rounds = 0;
        loop {
            let mut next = facts.clone();
            let mut next_pending = vec![false; n];
            for b in 0..n {
                if !pending[b] {
                    continue;
                }
                for w in 0..words {
                    let mut joined = 0;
                    for &s in &dependencies[b] {
                        joined |= facts[s * words + w];
                    }
                    let i = b * words + w;
                    next[i] = seeds[i] | (trans[i] & joined);
                }
                let row = b * words..(b + 1) * words;
                if facts[row.clone()] != next[row] {
                    for &dependent in &dependents[b] {
                        next_pending[dependent] = true;
                    }
                }
            }
            if facts == next {
                return (facts, rounds);
            }
            facts = next;
            pending = next_pending;
            rounds += 1;
        }
    }

    #[test]
    fn invalid_matrices_are_refused_before_solving() {
        assert!(BitMatrixView::new(1, 1, &[]).is_err());
        assert!(BitMatrixView::new(1, 1, &[2]).is_err());
        let mut data = [0];
        let mut matrix = crate::must_ok(BitMatrixMut::new(1, 1, &mut data), "one bit");
        assert!(matrix.set(0, 1).is_err());
        assert!(matrix.as_view().row(1).is_err());
        with alloc = test_alloc() {
            assert!(alloc_bit_matrix(usize::MAX, 64).map(|words| guarded(words)).is_err());
            assert!(solve_gen_kill_squaring(1, &[(0, 1)], &[0], &[0], 1)
                .map(|(words, _)| guarded(words)).is_err());
        }
    }

    fn check_reachability(n: usize, edges: &[(usize, usize)]) {
        let alloc = test_alloc();
        let mut adj_data = with alloc = alloc {
            guarded(crate::must_ok(alloc_bit_matrix(n, n), "bounded test graph"))
        };
        let mut adj = crate::must_ok(BitMatrixMut::new(n, n, &mut adj_data), "zeroed adjacency");
        for &(b, s) in edges {
            crate::must_ok(adj.set(b, s), "valid graph edge");
        }
        let (closure, stats) = crate::must_ok(
            with alloc = alloc { reflexive_transitive_closure(adj.as_view()) },
            "valid test graph",
        );
        let closure = with alloc = alloc { guarded(closure) };
        assert!(stats.squaring_steps <= squaring_limit(n));

        let words = crate::bits::words_for(n);
        let mut seeds = vec![0; n * words];
        for b in 0..n {
            seeds[b * words + b / 64] = 1u64 << (b % 64);
        }
        let (expected, _) = worklist(n, edges, &seeds, &vec![u64::MAX; seeds.len()], words);
        let actual = with alloc = alloc {
            let view = crate::must_ok(BitMatrixView::new(n, n, &closure), "square closure");
            guarded(crate::must_ok(apply_closure_to_rows(view, &seeds, words), "one seed row per vertex"))
        };
        assert_eq!(actual.as_slice(), expected.as_slice());
    }

    fn check_cycle_rounds(n: usize, edges: &[(usize, usize)], expected_steps: usize) {
        check_reachability(n, edges);
        let mut seeds = vec![0; n];
        seeds[n - 1] = 1;
        let trans = vec![u64::MAX; n];
        let (expected, rounds) = worklist(n, edges, &seeds, &trans, 1);
        let alloc = test_alloc();
        let (actual, stats) = crate::must_ok(
            with alloc = alloc { solve_gen_kill_squaring(n, edges, &seeds, &trans, 1) },
            "valid test graph",
        );
        let actual = with alloc = alloc { guarded(actual) };
        let steps = stats.squaring_steps;
        assert_eq!(actual.as_slice(), expected.as_slice());
        assert_eq!((rounds, steps), (n, expected_steps), "{n} nodes: worklist {rounds}, squaring {steps}");
        std::println!("{n} nodes: worklist {rounds} rounds, transfer squaring {steps} steps");
    }

    #[test]
    fn cyclic_transfer_squares_bound_worklist_propagation() {
        for (n, steps) in [(64, 6), (128, 7)] {
            let cycle: TestVec<_> = (0..n).map(|b| (b, (b + 1) % n)).collect();
            check_cycle_rounds(n, &cycle, steps);

            let mut scc_chain: TestVec<_> = (0..n - 1).map(|b| (b, b + 1)).collect();
            for b in (0..n).step_by(2) {
                scc_chain.push((b + 1, b));
            }
            check_cycle_rounds(n, &scc_chain, steps);
        }
    }

    fn check_transfer(n: usize, edges: &[(usize, usize)], seeds: &[u64], trans: &[u64]) {
        let words = seeds.len() / n;
        let (expected, _) = worklist(n, edges, seeds, trans, words);
        let alloc = test_alloc();
        let (result, stats) = crate::must_ok(
            with alloc = alloc { solve_gen_kill_squaring(n, edges, seeds, trans, words) },
            "valid test graph",
        );
        let result = with alloc = alloc { guarded(result) };
        assert_eq!(result.as_slice(), expected.as_slice());
        assert!(stats.squaring_steps <= squaring_limit(n));
    }

    #[test]
    fn four_nested_loops_keep_kills_and_generation_local() {
        let n = 16;
        let mut edges: TestVec<_> = (0..n - 1).map(|b| (b, b + 1)).collect();
        edges.extend_from_slice(&[(8, 6), (10, 4), (12, 2), (14, 0), (8, 6), (4, 4)]);
        check_reachability(n, &edges);
        let mut seeds = vec![0; n * 2];
        let mut trans = vec![u64::MAX; n * 2];
        seeds[15 * 2] = 1;
        seeds[8 * 2] = 2;
        seeds[6 * 2 + 1] = 1u64 << 63;
        trans[4 * 2] &= !1;
        trans[8 * 2] &= !2;
        trans[7 * 2 + 1] = 0;
        check_transfer(n, &edges, &seeds, &trans);
    }

    #[test]
    fn randomized_cyclic_relations_match_word_parallel_reference() {
        let mut state = 0x489c_c051_bd15_8c7bu64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let index = crate::Cast::<u64, usize>::truncate;
        for case in 0..24 {
            let n = 3 + index(next()) % 70;
            let mut edges = vec![(0, 1), (1, 0), (1, 1), (0, 1)];
            for _ in 0..n * 3 {
                edges.push((index(next()) % n, index(next()) % n));
            }
            check_reachability(n, &edges);

            let mut seeds = vec![0; n * 2];
            let mut trans = vec![0; n * 2];
            for i in 0..n * 2 {
                seeds[i] = next() & next() & next();
                trans[i] = next() | next();
            }
            if case % 2 == 0 {
                for b in 0..n {
                    seeds[b * 2 + 1] = 0;
                }
            }
            check_transfer(n, &edges, &seeds, &trans);
        }
    }
}
