//! Reuse the thread-local token ledger for per-instance clone/drop accounting.
//! `panics` catches each injection with catch_unwind and AssertUnwindSafe.

use super::require_success;
use crate::{
    BrandedAlloc, BucketCounts, DropWith, Erased, LinearGuard, cap,
    testing::{Counting, TestHeap},
    tests::{Token, panics, tokens},
};

#[test]
fn vec_keeps_the_initialized_prefix_and_unvisited_suffix() {
    tokens::fresh();
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let cx = erased.handle();
    let mut values = cap::SmallVec::new();
    require_success(panics(|| {
        with alloc = cx {
            values.extend_from_iter((0..10).map(|i| {
                assert_ne!(i, 8, "iterator panic");
                Token::new(i)
            }));
        }
    }));
    assert!(values.iter().map(|t| t.value).eq(0u64..8));
    require_success(tokens::check(8));

    require_success(panics(|| {
        values.retain_mut(|t| {
            assert_ne!(t.value, 4, "predicate panic");
            t.value % 2 == 0
        });
    }));
    assert!(values.iter().map(|t| t.value).eq([0u64, 2, 4, 5, 6, 7]));
    require_success(tokens::check(6));

    tokens::panic_on_drop(5);
    require_success(panics(|| values.retain_mut(|t| t.value % 2 == 0 && t.value != 0)));
    assert!(values.iter().map(|t| t.value).eq([2u64, 4, 6, 7]));
    require_success(tokens::check(4));

    tokens::panic_on_drop(6);
    require_success(panics(|| values.truncate(1)));
    assert!(values.iter().map(|t| t.value).eq([2u64]));
    require_success(tokens::check(1));
    tokens::panic_on_drop(2);
    require_success(panics(|| values.clear()));
    assert!(values.is_empty());
    values.drop_with(cx);
    require_success(tokens::check(0));
    counting.assert_empty();
}

#[test]
fn clone_unwind_commits_only_successful_clones() {
    tokens::fresh();
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let cx = erased.handle();
    let source = [Token::new(1), Token::new(2), Token::new(3)];
    let mut values = with alloc = cx { cap::Vec::from_slice(&source) };
    tokens::panic_on_clone(3);
    require_success(panics(|| {
        with alloc = cx {
            values.clone_in().free();
        }
    }));
    assert_eq!(counting.live(), 1);
    require_success(tokens::check(6));

    tokens::panic_on_clone(3);
    require_success(panics(|| {
        with alloc = cx {
            require_success(values.try_extend_from_slice(&source));
        }
    }));
    assert!(values.iter().map(|t| t.value).eq([1u64, 2, 3, 1, 2]));
    require_success(tokens::check(8));
    tokens::panic_on_clone(4);
    require_success(panics(|| {
        with alloc = cx {
            values.resize(10, Token::new(4));
        }
    }));
    assert_eq!(values.len(), 5);
    require_success(tokens::check(8));
    values.drop_with(cx);
    tokens::panic_on_clone(5);
    require_success(panics(|| {
        with alloc = cx {
            cap::Vec::from_elem(Token::new(5), 4).free();
        }
    }));
    require_success(tokens::check(3));
    counting.assert_empty();
    BrandedAlloc::scope(&counting, |brand| {
        tokens::panic_on_clone(2);
        require_success(panics(|| cap::BrandedVec::from_slice_in(brand, &source).free(brand)));
    });
    drop(source);
    require_success(tokens::check(0));
    counting.assert_empty();
}

#[test]
fn soa_unwind_drops_partial_rows_and_restores_the_compacted_tail() {
    tokens::fresh();
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let cx = erased.handle();
    let mut rows = with alloc = cx {
        let mut rows = cap::Soa::new();
        for i in 0..5 {
            rows.push((Token::new(i), i, Token::new(10 + i)));
        }
        rows
    };
    // Two complete rows and the first field of the third have been cloned.
    tokens::panic_on_clone(12);
    require_success(panics(|| {
        with alloc = cx {
            rows.clone_in().free();
        }
    }));
    require_success(tokens::check(10));
    assert_eq!(counting.live(), 1);
    require_success(panics(|| {
        with alloc = cx {
            rows.retain(|_, i| {
                assert_ne!(i, 3, "predicate panic");
                i % 2 == 1
            });
        }
    }));
    assert_eq!(rows.column::<1>(), &[0, 1, 2, 3, 4]);
    assert_eq!(counting.live(), 1);

    tokens::panic_on_drop(2);
    require_success(panics(|| {
        with alloc = cx {
            rows.retain(|_, i| i % 2 == 1);
        }
    }));
    assert_eq!(rows.column::<1>(), &[1, 3, 4]);
    require_success(tokens::check(6));
    tokens::panic_on_drop(13);
    require_success(panics(|| rows.clear_with(drop)));
    assert!(rows.is_empty());
    rows.drop_with(cx);
    require_success(tokens::check(0));
    counting.assert_empty();
}

#[test]
fn row_rollback_and_scatter_abort_drop_only_written_items() {
    tokens::fresh();
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let cx = erased.handle();
    let mut lists = with alloc = cx {
        let mut lists = cap::Lists::new();
        lists.push_row([Token::new(0)]);
        lists
    };
    require_success(panics(|| {
        with alloc = cx {
            lists.push_row((1..6).map(|i| {
                assert_ne!(i, 4, "iterator panic");
                Token::new(i)
            }));
        }
    }));
    assert_eq!(lists.ends(), &[1]);
    require_success(tokens::check(1));
    tokens::panic_on_drop(2);
    require_success(panics(|| {
        with alloc = cx {
            let mut row = lists.open_row();
            for i in 1..4 {
                row.push(Token::new(i));
            }
            drop(row);
        }
    }));
    assert!(lists.items().iter().map(|t| t.value).eq([0u64]));
    require_success(tokens::check(1));
    tokens::panic_on_drop(0);
    require_success(panics(|| lists.drop_with(cx)));
    require_success(tokens::check(0));
    counting.assert_empty();

    let mut writer = with alloc = cx {
        cap::BucketWriter::begin(BucketCounts::from_array([3, 2, 3]))
    };
    writer.push(2, Token::new(8));
    writer.push(0, Token::new(1));
    writer.push(0, Token::new(2));
    tokens::panic_on_drop(1);
    require_success(panics(|| writer.drop_with(cx)));
    require_success(tokens::check(0));
    counting.assert_empty();

    let pairs = [(2, Token::new(0)), (0, Token::new(1)), (1, Token::new(2))];
    tokens::panic_on_clone(2);
    require_success(panics(|| {
        with alloc = cx {
            cap::Buckets::<Token, 3>::from_tagged_slice(&pairs).free();
        }
    }));
    require_success(tokens::check(3));
    drop(pairs);
    require_success(tokens::check(0));
    counting.assert_empty();
}

#[test]
fn linear_guard_disarms_once_and_nested_drop_with_resumes() {
    tokens::fresh();
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let cx = erased.handle();
    let owner = with alloc = cx { cap::Box::new(Token::new(0)) };
    let guard = LinearGuard::new(owner, |owner| owner.drop_with(cx));
    let owner = LinearGuard::dismiss(guard);
    assert_eq!(counting.live(), 1);
    require_success(tokens::check(1));
    require_success(panics(|| {
        let _guard = LinearGuard::new(owner, |owner| owner.drop_with(cx));
        panic!("unwind while armed");
    }));
    require_success(tokens::check(0));
    counting.assert_empty();

    let mut pairs = cap::Vec::new();
    with alloc = cx {
        for i in 0..4 {
            pairs.push((cap::Box::new(Token::new(i)), cap::Box::new(Token::new(10 + i))));
        }
    };
    tokens::panic_on_drop(2);
    require_success(panics(|| pairs.drop_with_alloc_elems(cx)));
    require_success(tokens::check(0));
    counting.assert_empty();

    BrandedAlloc::scope(&counting, |brand| {
        let mut owners = cap::BrandedVec::new();
        for i in 0..4 {
            owners.push(brand, cap::BrandedBox::new(brand, Token::new(i)));
        }
        tokens::panic_on_drop(2);
        require_success(panics(|| owners.drop_with_each(brand, brand)));
    });
    require_success(tokens::check(0));
    counting.assert_empty();
}
