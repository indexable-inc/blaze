use blaze_ids::ContentId;
use blaze_own::{Alloc, Vec, cap};
use blaze_sim::{Config, Tape};

use super::{
    Batch, CodedSymbol, Decoder, Difference, Digest, Encoder, Error, Reconciler, batch_len,
    encode_batch,
};
use crate::{must_err, must_ok};

fn test_alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn keys(start: u32, count: u32, salt: u32) -> cap::Vec<Digest> using alloc: Alloc<'_> {
    let mut keys = cap::Vec::with_capacity(blaze_int::idx(count));
    for i in start..start + count {
        let word = (u64::from(salt) << 32) | u64::from(i);
        let digest = ContentId::of("blaze rateless IBLT test digest", &word.to_le_bytes()).0;
        keys.push(digest);
    }
    keys
}

fn same_keys(got: &[Digest], want: &[Digest]) {
    with alloc = test_alloc() {
        let mut sorted = cap::Vec::from_slice(want);
        sorted.sort_unstable();
        assert_eq!(got, sorted.as_slice());
    }
}

fn exchange(
    local: &[Digest],
    remote: &[Digest],
    delta: usize,
    chunk: impl Fn() -> usize,
) -> Difference<'static> {
    let mut sender = must_ok(Encoder::new(remote, test_alloc()), "create encoder");
    let mut receiver = must_ok(Reconciler::new(local, test_alloc()), "create reconciler");
    let mut sent = 0;
    with alloc = test_alloc() {
        let mut symbols = cap::Vec::new();
        let mut bytes = Vec::new_in(test_alloc());
        while !receiver.is_complete() {
            let n = chunk();
            assert!(sent < (delta + 1) * 10);
            symbols.clear();
            bytes.clear();
            for _ in 0..n {
                symbols.push(must_ok(sender.next_symbol(), "encode symbol"));
            }
            must_ok(encode_batch(&symbols, &mut bytes), "encode batch");
            let batch = must_ok(Batch::decode(&bytes, n), "decode batch");
            for symbol in batch.symbols() {
                must_ok(receiver.push(symbol), "accept symbol");
            }
            sent += n;
        }
        let diff = must_ok(receiver.finish(), "finish exchange");
        assert_eq!(diff.metrics.symbols_exchanged, sent);
        assert_eq!(diff.metrics.local_only_count, diff.local_only.len());
        assert_eq!(diff.metrics.remote_only_count, diff.remote_only.len());
        diff
    }
}

#[test]
fn iblt_exact_difference_and_symbol_overhead() {
    with alloc = test_alloc() {
        for delta in [0u32, 1, 5, 100, 5_000] {
            let overlap = 1000;
            let local_only = delta / 2;
            let remote_only = delta - local_only;
            let mut local = keys(0, overlap + local_only, 0);
            let mut remote = keys(0, overlap, 0);
            let remote_tail = keys(overlap + local_only, remote_only, 0);
            remote.extend_from_slice(&remote_tail);
            local.reverse();
            let result = exchange(&local, &remote, blaze_int::idx(delta), || 1);
            same_keys(&result.local_only, &local[..blaze_int::idx(local_only)]);
            same_keys(&result.remote_only, &remote_tail);
            let symbols = result.metrics.symbols_exchanged;
            println!("iblt delta={delta} symbols={symbols}");
            if delta <= 1 {
                assert_eq!(symbols, 1);
            } else {
                let delta = blaze_int::idx(delta);
                assert!(symbols >= delta);
                let max_ratio_percent = if delta < 100 { 250 } else if delta < 5_000 { 200 } else { 172 };
                assert!(100 * symbols <= max_ratio_percent * delta, "delta {delta} needed {symbols} symbols");
            }
        }
    }
}

#[test]
fn iblt_disjoint_and_both_one_sided_differences() {
    with alloc = test_alloc() {
        let local = keys(0, 64, 1);
        let remote = keys(64, 64, 1);
        for (a, b) in [(local.as_slice(), remote.as_slice()), (&[], remote.as_slice()), (local.as_slice(), &[])] {
            let diff = exchange(a, b, a.len() + b.len(), || 9);
            same_keys(&diff.local_only, a);
            same_keys(&diff.remote_only, b);
        }
        let zero = [[0; 32]];
        let diff = exchange(&[], &zero, 1, || 5);
        assert_eq!(diff.remote_only.as_slice(), &zero);
        let diff = exchange(&[[0; 32]; 3], &zero, 0, || 2);
        assert!(diff.local_only.is_empty() && diff.remote_only.is_empty());
    }
}

#[test]
fn iblt_nonempty_cell_can_have_zero_key_xor() {
    let remote = [[1; 32], [2; 32], [3; 32]];
    let mut sender = must_ok(Encoder::new(&remote, test_alloc()), "create encoder");
    let first = must_ok(sender.next_symbol(), "encode first symbol");
    assert_eq!(first.key_sum, [0; 32]);
    assert_ne!(first.hash_sum, 0);
    let diff = exchange(&[], &remote, remote.len(), || 1);
    same_keys(&diff.remote_only, &remote);
}

#[test]
fn iblt_set_difference_ignores_input_order_and_duplicates() {
    with alloc = test_alloc() {
        let universe = [[0; 32], [1; 32], [2; 32], [3; 32]];
        for local_mask in 0u32..16 {
            for remote_mask in 0u32..16 {
                // Each local key is deliberately inserted twice.
                let mut local = cap::Vec::with_capacity(2 * universe.len());
                let mut remote = cap::Vec::with_capacity(universe.len());
                let mut local_only = cap::Vec::with_capacity(universe.len());
                let mut remote_only = cap::Vec::with_capacity(universe.len());
                for (index, key) in universe.iter().copied().enumerate() {
                    let bit = 1 << index;
                    let in_local = local_mask & bit != 0;
                    let in_remote = remote_mask & bit != 0;
                    if in_local {
                        local.push(key);
                        local.push(key);
                    }
                    if in_remote {
                        remote.push(key);
                    }
                    match (in_local, in_remote) {
                        (true, false) => local_only.push(key),
                        (false, true) => remote_only.push(key),
                        (true, true) | (false, false) => {}
                    }
                }
                local.reverse();
                let delta = local_only.len() + remote_only.len();
                let diff = exchange(&local, &remote, delta, || 3);
                assert_eq!(diff.local_only.as_slice(), local_only.as_slice());
                assert_eq!(diff.remote_only.as_slice(), remote_only.as_slice());
            }
        }
    }
}

#[test]
fn iblt_corrupt_symbol_and_truncated_stream_are_refused() {
    with alloc = test_alloc() {
        let remote = keys(0, 1, 2);
        let mut sender = must_ok(Encoder::new(&remote, test_alloc()), "create encoder");
        let first = must_ok(sender.next_symbol(), "encode first symbol");
        for flip in 0..3 {
            let mut symbol = first;
            match flip {
                0 => symbol.key_sum[6] ^= 0x40,
                1 => symbol.hash_sum ^= 0x4000,
                _ => symbol.count ^= 2,
            }
            let mut receiver = must_ok(Reconciler::new(&[], test_alloc()), "create reconciler");
            must_ok(receiver.push(symbol), "accept symbol");
            assert_eq!(must_err(receiver.finish(), "reject invalid stream"), Error::Incomplete);
        }

        let mut decoder = must_ok(Decoder::new(test_alloc()), "create decoder");
        must_ok(decoder.push(CodedSymbol::default()), "accept symbol");
        let trailing = CodedSymbol { count: 1, key_sum: remote[0], hash_sum: first.hash_sum };
        assert_eq!(decoder.push(trailing), Err(Error::Corrupt));
        assert_eq!(must_err(decoder.finish(), "reject invalid stream"), Error::Corrupt);

        let mut receiver = must_ok(Reconciler::new(&[], test_alloc()), "create reconciler");
        assert_eq!(receiver.push(CodedSymbol { hash_sum: 1, ..CodedSymbol::default() }), Err(Error::Corrupt));
        assert_eq!(must_err(receiver.finish(), "reject invalid stream"), Error::Corrupt);

        let many = keys(1, 10, 2);
        let mut sender = must_ok(Encoder::new(&many, test_alloc()), "create encoder");
        let first = must_ok(sender.next_symbol(), "encode first symbol");
        let mut receiver = must_ok(Reconciler::new(&[], test_alloc()), "create reconciler");
        must_ok(receiver.push(first), "accept symbol");
        assert_eq!(must_err(receiver.finish(), "reject invalid stream"), Error::Incomplete);
        let empty = must_ok(Decoder::new(test_alloc()), "create decoder");
        assert_eq!(must_err(empty.finish(), "empty stream"), Error::Incomplete);
    }
}

#[test]
fn iblt_wire_exact_layout_and_sizing() {
    let symbol = CodedSymbol {
        count: -2,
        key_sum: [0x5c; 32],
        hash_sum: 0x1234_5678_aabb_ccdd,
    };
    let mut out = Vec::new_in(test_alloc());
    must_ok(encode_batch(&[symbol, CodedSymbol::default()], &mut out), "encode batch");
    assert_eq!(out.len(), must_ok(batch_len(2), "size batch"));
    assert_eq!(&out[..12], b"BRIB\x01\x00\x00\x00\x02\x00\x00\x00");
    assert_eq!(&out[12..20], &(-2i64).to_le_bytes());
    assert_eq!(&out[20..52], &[0x5c; 32]);
    assert_eq!(&out[52..60], &symbol.hash_sum.to_le_bytes());
    {
        let batch = must_ok(Batch::decode(&out, 2), "decode batch");
        let mut decoded = batch.symbols();
        assert_eq!(decoded.next(), Some(symbol));
        assert_eq!(decoded.next(), Some(CodedSymbol::default()));
        assert_eq!(decoded.next(), None);
    }
    assert_eq!(must_err(Batch::decode(&out, 1), "reject invalid batch"), Error::Frame);
    for cut in 0..out.len() {
        assert_eq!(must_err(Batch::decode(&out[..cut], 2), "reject invalid batch"), Error::Frame);
    }
    for at in 0..out.len() {
        out[at] ^= 1;
        assert_eq!(must_err(Batch::decode(&out, 2), "reject invalid batch"), Error::Frame);
        out[at] ^= 1;
    }
}

#[test]
fn iblt_simulated_overlap_chunking_and_faults() {
    blaze_sim::check(Config::cases(128), |tape: &Tape| -> Result<(), blaze_sim::Broke> {
        let salt = tape.int_in(0..=u32::MAX, "digest seed");
        let overlap = tape.int_in(0..=128u32, "common digests");
        let deleted = tape.int_in(0..=64u32, "local-only digests");
        let added = tape.int_in(0..=64u32, "remote-only digests");
        with alloc = test_alloc() {
            let local = keys(0, overlap + deleted, salt);
            let mut remote = keys(0, overlap, salt);
            let remote_tail = keys(overlap + deleted, added, salt);
            remote.extend_from_slice(&remote_tail);
            let diff = exchange(&local, &remote, blaze_int::idx(added + deleted), || tape.int_in(1..=16usize, "stream batch size"));
            same_keys(&diff.local_only, &local[blaze_int::idx(overlap)..]);
            same_keys(&diff.remote_only, &remote_tail);

            let mut sender = must_ok(Encoder::new(&remote, test_alloc()), "create encoder");
            let first = must_ok(sender.next_symbol(), "encode symbol");
            let second = must_ok(sender.next_symbol(), "encode symbol");
            let mut bytes = Vec::new_in(test_alloc());
            must_ok(encode_batch(&[first, second], &mut bytes), "encode batch");
            let at = tape.int_in(0..=bytes.len() - 1, "damaged byte");
            if tape.coin("cut frame") {
                bytes.truncate(at);
            } else {
                let bit = tape.int_in(0..=7u32, "damaged bit");
                bytes[at] ^= 1 << bit;
            }
            assert_eq!(must_err(Batch::decode(&bytes, 2), "reject invalid batch"), Error::Frame);
            Ok(())
        }
    });
}
