use alloc::alloc::Global;

use blaze_sim::{Broke, Config, Tape};

use crate::compiled_world::{
    ChunkItem, DagBuilder, NodeId, PriorityMode, ScheduleMode, SchedulerError,
    split_top_level_chunks,
};

const BAD_DISPATCH: &str = "dispatch disagrees with completed dependencies or priority";

// The oracle stores a predecessor bitset per node and scans every node at dispatch.
// Numbering is deliberately unrelated to topological order.
fn exercise_dag(tape: &Tape, omit_edge: bool) -> Result<(), Broke> {
    let n = tape.int_in(4usize..=32, "nodes");
    let width = tape.tiny_cap(1usize, 8, "workers");
    let shape = tape.index(5, "shape");
    let critical = tape.coin("critical path");
    let mut dag = DagBuilder::new_in(Global);
    let mut order = Vec::new_in(Global);
    let mut priority = [0u64; 32];
    let mut deps = [0u32; 32];
    for (i, weight) in priority[..n].iter_mut().enumerate() {
        *weight = tape.below(8, "weight");
        assert_eq!(crate::u32_to_usize(dag.add_node(*weight).0), i);
        order.push(i);
    }
    tape.shuffle(&mut order, "topological order");
    for i in (0..n).rev() {
        let from = order[i];
        let mut tail = 0;
        for j in i + 1..n {
            let edge = match shape {
                0 => j == i + 1,
                1 => i == 0 || j == n - 1,
                2 => matches!((i, j), (0, 1 | 2) | (1 | 2, 3)),
                3 => false,
                _ => tape.one_in(4, "edge"),
            };
            if edge {
                let to = order[j];
                deps[to] |= 1 << from;
                tail = tail.max(priority[to]);
                if !(omit_edge && i == 0 && j == 1) {
                    let (Ok(from), Ok(to)) = (u32::try_from(from), u32::try_from(to)) else {
                        panic!("DAG node index exceeds u32");
                    };
                    assert_eq!(dag.add_edge(NodeId(from), NodeId(to)), Ok(()));
                }
            }
        }
        if critical {
            priority[from] += tail;
        }
    }
    let mode = if critical { PriorityMode::CriticalPathLpt } else { PriorityMode::Lpt };
    let mut scheduler = match dag.build_scheduler(mode) {
        Ok(scheduler) => scheduler,
        Err(err) => panic!("failed to schedule DAG: {err:?}"),
    };
    assert_eq!(scheduler.total_nodes(), n);
    let mut running = Vec::new_in(Global);
    let mut started = 0u32;
    let mut done = 0u32;
    for step in 0..n {
        assert!(!scheduler.is_finished());
        assert_eq!(scheduler.completed_count(), step);
        while running.len() < width {
            let mut best: Option<usize> = None;
            let mut count = 0;
            for node in 0..n {
                if started & (1 << node) == 0 && deps[node] & !done == 0 {
                    count += 1;
                    if best.map_or(true, |old| priority[node] > priority[old]) {
                        best = Some(node);
                    }
                }
            }
            let ready = scheduler.ready_count();
            let next = scheduler.poll_ready();
            if ready != count || next.map(|id| crate::u32_to_usize(id.0)) != best {
                return Err(Broke::Oracle(format!(
                    "{BAD_DISPATCH} at step {step}: expected {best:?} of {count}, got {next:?} of {ready}"
                )));
            }
            let Some(id) = next else { break };
            started |= 1 << id.0;
            running.push(id);
        }
        assert_eq!(scheduler.check_progress(), Ok(()));
        assert_eq!(scheduler.in_flight_count(), running.len());
        assert!(!running.is_empty(), "stalled at step {step}");
        let id = running.swap_remove(tape.index(running.len(), "finish"));
        done |= 1 << id.0;
        let ready = scheduler.ready_count();
        let report = match scheduler.complete(id) {
            Ok(report) => report,
            Err(err) => panic!("failed to complete {id:?}: {err:?}"),
        };
        assert_eq!(scheduler.ready_count(), ready + report.newly_ready);
    }
    assert_eq!(crate::u32_to_usize(done.count_ones()), n);
    assert!(scheduler.is_finished());
    assert_eq!(scheduler.completed_count(), n);
    assert_eq!(scheduler.in_flight_count(), 0);
    assert_eq!(scheduler.poll_ready(), None);
    assert_eq!(scheduler.check_progress(), Ok(()));
    Ok(())
}

/// The invariant: each dispatch takes the highest priority unstarted node whose
/// prerequisites have all completed. Every node completes exactly once.
#[test]
fn randomized_dags_match_predecessor_scan() {
    blaze_sim::check(Config::cases(256), |tape: &Tape| exercise_dag(tape, false));
}

#[test]
fn the_oracle_catches_a_missing_dependency() {
    blaze_sim::control(Config::cases(64), false, true, BAD_DISPATCH, exercise_dag);
}

#[test]
fn reachable_spine_precedes_heavier_cold_work_only_in_demand_mode() -> Result<(), SchedulerError> {
    for all in [true, false] {
        let mut dag = DagBuilder::new_in(Global);
        let root = dag.add_node(2);
        let cold = dag.add_node(100);
        let middle = dag.add_node(3);
        let leaf = dag.add_node(1);
        dag.add_edge(leaf, middle)?;
        dag.add_edge(middle, root)?;
        let roots = [root, middle, root];
        let mode = if all {
            ScheduleMode::All
        } else {
            ScheduleMode::ReachableFirst { roots: &roots }
        };
        let mut scheduler = dag.build_scheduler_with_mode(PriorityMode::Lpt, mode)?;
        assert_eq!(scheduler.is_reachable(cold), all);
        assert_eq!(scheduler.reachable_remaining(), if all { 4 } else { 3 });
        let order = if all { [cold, leaf, middle, root] } else { [leaf, middle, root, cold] };
        for id in order {
            assert_eq!(scheduler.poll_ready(), Some(id));
            scheduler.complete(id)?;
            if id == root {
                assert_eq!(scheduler.reachable_remaining(), 0);
            }
        }
        assert!(scheduler.is_finished());
    }
    Ok(())
}

#[test]
fn promotion_reorders_ready_work_and_counts_unfinished_prerequisites_once()
    -> Result<(), SchedulerError>
{
    let mut dag = DagBuilder::new_in(Global);
    let done = dag.add_node(100);
    let running = dag.add_node(90);
    let cold = dag.add_node(80);
    let ready = dag.add_node(1);
    let root = dag.add_node(2);
    for dep in [done, running, ready, ready] {
        dag.add_edge(dep, root)?;
    }
    let mut scheduler = dag
        .build_scheduler_with_mode(
            PriorityMode::CriticalPathLpt,
            ScheduleMode::ReachableFirst { roots: &[] },
        )?;
    assert_eq!(scheduler.poll_ready(), Some(done));
    scheduler.complete(done)?;
    assert_eq!(scheduler.poll_ready(), Some(running));
    assert_eq!(scheduler.promote_demand_root(root), Ok(3));
    assert_eq!(scheduler.promote_demand_root(root), Ok(0));
    let unknown = NodeId(5);
    assert_eq!(scheduler.promote_demand_root(unknown), Err(SchedulerError::UnknownNode(unknown)));
    assert_eq!(scheduler.reachable_remaining(), 3);
    assert!(!scheduler.is_reachable(done));
    assert!(scheduler.is_reachable(running));
    assert_eq!(scheduler.poll_ready(), Some(ready));
    scheduler.complete(ready)?;
    scheduler.complete(running)?;
    assert_eq!(scheduler.poll_ready(), Some(root));
    scheduler.complete(root)?;
    assert_eq!(scheduler.reachable_remaining(), 0);
    assert_eq!(scheduler.poll_ready(), Some(cold));
    scheduler.complete(cold)?;
    assert!(scheduler.is_finished());
    Ok(())
}

#[test]
fn admission_reopens_finished_work_and_waits_only_for_unfinished_dependencies()
    -> Result<(), SchedulerError>
{
    let mut scheduler = DagBuilder::new_in(Global).build_scheduler(PriorityMode::Lpt)?;
    let done = scheduler.add_node_with_deps(1, &[], false)?;
    assert_eq!(scheduler.poll_ready(), Some(done));
    scheduler.complete(done)?;
    assert!(scheduler.is_finished());

    let first = scheduler.add_node_with_deps(2, &[done, done], false)?;
    assert!(!scheduler.is_finished());
    assert_eq!(scheduler.ready_count(), 1);
    assert_eq!(scheduler.poll_ready(), Some(first));
    let second = scheduler.add_node_with_deps(1, &[], false)?;
    let join = scheduler.add_node_with_deps(9, &[first, done, second, first], false)?;
    assert_eq!(scheduler.total_nodes(), 4);
    assert_eq!(scheduler.completed_count(), 1);
    assert_eq!(scheduler.in_flight_count(), 1);
    assert_eq!(scheduler.reachable_remaining(), 3);
    assert_eq!(scheduler.ready_count(), 1);
    assert_eq!(scheduler.poll_ready(), Some(second));
    assert_eq!(scheduler.complete(first)?.newly_ready, 0);
    assert_eq!(scheduler.poll_ready(), None);
    scheduler.check_progress()?;
    assert_eq!(scheduler.complete(second)?.newly_ready, 1);
    assert_eq!(scheduler.poll_ready(), Some(join));
    scheduler.complete(join)?;
    assert_eq!(scheduler.completed_count(), 4);
    assert_eq!(scheduler.in_flight_count(), 0);
    assert_eq!(scheduler.reachable_remaining(), 0);
    assert!(scheduler.is_finished());
    scheduler.check_progress()?;
    Ok(())
}

#[test]
fn admitted_demand_promotes_only_unfinished_ancestors_across_new_edges()
    -> Result<(), SchedulerError>
{
    let mut dag = DagBuilder::new_in(Global);
    let done = dag.add_node(100);
    let running = dag.add_node(90);
    let cold = dag.add_node(80);
    let ready = dag.add_node(1);
    let mut scheduler = dag
        .build_scheduler_with_mode(PriorityMode::Lpt, ScheduleMode::ReachableFirst { roots: &[] })?;
    assert_eq!(scheduler.poll_ready(), Some(done));
    scheduler.complete(done)?;
    assert_eq!(scheduler.poll_ready(), Some(running));
    let middle = scheduler.add_node_with_deps(2, &[ready, running], false)?;
    assert_eq!(scheduler.reachable_remaining(), 0);
    let root = scheduler.add_node_with_deps(3, &[done, middle, running], true)?;
    assert_eq!(scheduler.reachable_remaining(), 4);
    assert!(!scheduler.is_reachable(done));
    assert!(!scheduler.is_reachable(cold));
    assert_eq!(scheduler.promote_demand_root(root), Ok(0));
    scheduler.complete(running)?;
    for id in [ready, middle, root] {
        assert_eq!(scheduler.poll_ready(), Some(id));
        scheduler.complete(id)?;
    }
    assert_eq!(scheduler.reachable_remaining(), 0);
    assert_eq!(scheduler.poll_ready(), Some(cold));
    scheduler.complete(cold)?;
    assert!(scheduler.is_finished());
    Ok(())
}

#[test]
fn admission_extends_the_longest_path_once_across_a_diamond() -> Result<(), SchedulerError> {
    for mode in [PriorityMode::CriticalPathLpt, PriorityMode::Lpt] {
        let mut dag = DagBuilder::new_in(Global);
        let ten = dag.add_node(10);
        let left = dag.add_node(2);
        let nine = dag.add_node(9);
        let start = dag.add_node(1);
        dag.add_edge(start, left)?;
        let mut scheduler = dag.build_scheduler(mode)?;
        let right = scheduler.add_node_with_deps(3, &[start], false)?;
        let join = scheduler.add_node_with_deps(6, &[left, right], false)?;
        // Critical paths tie start with ten and right with nine. Lower IDs win both ties.
        let order = match mode {
            PriorityMode::CriticalPathLpt => [ten, start, nine, right, left, join],
            PriorityMode::Lpt => [ten, nine, start, right, left, join],
        };
        for id in order {
            assert_eq!(scheduler.poll_ready(), Some(id));
            scheduler.complete(id)?;
        }
        assert!(scheduler.is_finished());
    }
    Ok(())
}

#[test]
fn failed_admission_preserves_ids_edges_demand_and_priorities() -> Result<(), SchedulerError> {
    let mut dag = DagBuilder::new_in(Global);
    let start = dag.add_node(u64::MAX - 4);
    let middle = dag.add_node(2);
    let peer = dag.add_node(3);
    dag.add_edge(start, middle)?;
    let mut scheduler = dag
        .build_scheduler_with_mode(
            PriorityMode::CriticalPathLpt,
            ScheduleMode::ReachableFirst { roots: &[] },
        )?;
    let next = NodeId(3);
    assert_eq!(
        scheduler.add_node_with_deps(1, &[peer, next], true),
        Err(SchedulerError::UnknownNode(next))
    );
    assert_eq!(
        scheduler.add_node_with_deps(3, &[middle], true),
        Err(SchedulerError::CriticalPathOverflow(start))
    );
    assert_eq!(scheduler.total_nodes(), 3);
    assert_eq!(scheduler.ready_count(), 2);
    assert_eq!(scheduler.reachable_remaining(), 0);
    assert_eq!(scheduler.add_node_with_deps(0, &[middle], false), Ok(next));
    for id in [start, peer, middle, next] {
        assert_eq!(scheduler.poll_ready(), Some(id));
        scheduler.complete(id)?;
    }
    assert!(scheduler.is_finished());
    Ok(())
}

#[test]
fn fast_branch_wakes_while_slow_branch_is_running() -> Result<(), SchedulerError> {
    let mut dag = DagBuilder::new_in(Global);
    let slow = dag.add_node(100);
    let fast = dag.add_node(1);
    let next = dag.add_node(2);
    dag.add_edge(fast, next)?;
    let mut scheduler = dag.build_scheduler(PriorityMode::Lpt)?;
    assert!(scheduler.complete(fast).is_err());
    assert_eq!(scheduler.poll_ready(), Some(slow));
    assert_eq!(scheduler.poll_ready(), Some(fast));
    assert_eq!(scheduler.poll_ready(), None);
    scheduler.check_progress()?;
    assert_eq!(scheduler.complete(fast)?.newly_ready, 1);
    assert!(scheduler.complete(fast).is_err());
    assert_eq!(scheduler.poll_ready(), Some(next));
    assert_eq!(scheduler.in_flight_count(), 2);
    assert_eq!(scheduler.complete(next)?.newly_ready, 0);
    assert_eq!(scheduler.complete(slow)?.newly_ready, 0);
    assert!(scheduler.is_finished());
    Ok(())
}

#[test]
fn empty_graph_is_finished_and_overflowing_critical_path_is_refused() -> Result<(), SchedulerError> {
    let mut empty = DagBuilder::new_in(Global).build_scheduler(PriorityMode::Lpt)?;
    assert!(empty.is_finished());
    assert_eq!(empty.poll_ready(), None);
    empty.check_progress()?;

    let mut dag = DagBuilder::new_in(Global);
    let start = dag.add_node(u64::MAX);
    let end = dag.add_node(1);
    dag.add_edge(start, end)?;
    assert!(matches!(
        dag.build_scheduler(PriorityMode::CriticalPathLpt),
        Err(SchedulerError::CriticalPathOverflow(node)) if node == start
    ));
    Ok(())
}

#[test]
fn cycles_refused_even_with_an_independent_ready_node() -> Result<(), SchedulerError> {
    for mode in [PriorityMode::Lpt, PriorityMode::CriticalPathLpt] {
        let mut dag = DagBuilder::new_in(Global);
        let a = dag.add_node(1);
        let b = dag.add_node(2);
        let _independent = dag.add_node(3);
        dag.add_edge(a, b)?;
        dag.add_edge(b, a)?;
        assert!(matches!(dag.build_scheduler(mode), Err(SchedulerError::CycleDetected)));
    }
    Ok(())
}

// With no edges the worker finishing earliest can take the next job immediately.
// Use the same event clock for FIFO and LPT, including simultaneous completions.
fn simulate_eight_workers(lpt: bool) -> (u64, u64) {
    let mut dag = DagBuilder::new_in(Global);
    let mut weights = [50u64; 201];
    weights[200] = 14_000;
    for weight in weights {
        dag.add_node(weight);
    }
    let mut scheduler = match dag.build_scheduler(PriorityMode::Lpt) {
        Ok(scheduler) => scheduler,
        Err(err) => panic!("failed to schedule workers: {err:?}"),
    };
    let mut workers = [(0u64, None); 8];
    let mut giant_start = None;
    for fifo in 0..weights.len() {
        let Some((time, previous)) = workers.iter_mut().min_by_key(|worker| worker.0) else {
            panic!("expected a worker");
        };
        let job = if lpt {
            if let Some(node) = previous.take() {
                assert_eq!(scheduler.complete(node).map(|report| report.newly_ready), Ok(0));
            }
            let Some(node) = scheduler.poll_ready() else {
                panic!("expected a ready job");
            };
            *previous = Some(node);
            crate::u32_to_usize(node.0)
        } else {
            fifo
        };
        if job == 200 {
            giant_start = Some(*time);
        }
        *time += weights[job];
    }
    let mut finish = 0;
    for (time, previous) in workers {
        if let Some(node) = previous {
            assert_eq!(scheduler.complete(node).map(|report| report.newly_ready), Ok(0));
        }
        finish = finish.max(time);
    }
    assert!(!lpt || scheduler.is_finished());
    let Some(start) = giant_start else {
        panic!("giant job never started");
    };
    (start, finish)
}

#[test]
fn lpt_meets_the_giant_item_lower_bound() {
    assert_eq!(simulate_eight_workers(false), (1_250, 15_250));
    assert_eq!(simulate_eight_workers(true), (0, 14_000));
}

#[test]
fn chunks_include_enclosing_spans_even_when_the_final_item_is_empty() {
    let items = [
        ChunkItem { item_id: 0, byte_start: 1, byte_len: 2, weight: 1 },
        ChunkItem { item_id: 1, byte_start: 3, byte_len: u32::MAX - 3, weight: 1 },
        ChunkItem { item_id: 2, byte_start: 4, byte_len: 0, weight: 1 },
    ];
    let chunks = split_top_level_chunks(&items, 3, 3, Global);
    assert_eq!(chunks.len(), 1);
    assert_eq!((chunks[0].byte_start, chunks[0].byte_end), (1, u32::MAX));
}

#[test]
fn chunks_cover_gapped_source_spans_and_isolate_giant_items() {
    assert!(split_top_level_chunks(&[], 6, 4, Global).is_empty());
    let mut items = Vec::new_in(Global);
    for i in 0..25 {
        items.push(ChunkItem {
            item_id: 100 + i,
            byte_start: i * 13,
            byte_len: 5 + i % 7,
            weight: if i == 12 { 14_000 } else { 2 },
        });
    }
    for (target, cap, balanced) in [(6, 4, 3), (100, 4, 4)] {
        let chunks = split_top_level_chunks(&items, target, cap, Global);
        let mut cursor = 0;
        for chunk in chunks {
            assert_eq!(chunk.first_item_idx, cursor);
            assert_eq!(chunk.byte_start, items[crate::u32_to_usize(cursor)].byte_start);
            if cursor == 12 {
                assert_eq!((chunk.item_count, chunk.total_weight), (1, 14_000));
            } else {
                assert_eq!(chunk.item_count, balanced);
                assert_eq!(chunk.total_weight, 2 * u64::from(balanced));
            }
            cursor += chunk.item_count;
            let last = &items[crate::u32_to_usize(cursor) - 1];
            assert_eq!(chunk.byte_end, last.byte_start + last.byte_len);
        }
        assert_eq!(crate::u32_to_usize(cursor), items.len());
    }
}
