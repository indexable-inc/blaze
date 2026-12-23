---
status: current
summary: Snapshot of Rust compiler invariants, refinements and reference models, with their tests and planted bugs.
---
# Invariants

This snapshot is no longer generated. Check the source for later changes.

What blaze's code promises, stated once, beside the test that checks it. Each is a doc comment
opening `/// The invariant:`, `/// The refinement:` or `/// The reference model:`; an invariant or a
refinement counts only with a control in its file, a test that plants a bug its oracle must
catch.

301 invariants, 50 refinements, 13 reference models.
By level: 238 tested, 96 simulated, 1 model-checked, 16 proved.

## Invariants

### blaze-ask

- **`late_needs_are_made_once_and_nothing_starts_over`** *tested* (`crates/blaze-ask/src/sim_tests.rs`): late needs are made once under any interleaving of askers, no running fact is read without waiting, every cycle is named, and no parked body restarts from the top.
  Controls: `a_done_fact_made_again`, `a_running_fact_read_without_a_wait`, `a_cycle_named_by_one_need`, `the_restart_path`.

### blaze-audit

- **`the_report_does_not_depend_on_the_lock_order`** *tested* (`crates/blaze-audit/src/tests.rs`): the report, as JSON and as text, does not depend on the order of the lock's packages.
  Controls: `a_caret_that_keeps_only_the_major`.

### blaze-cap

- **`monotone_attenuation_holds_across_256_seeds`** *tested* (`crates/blaze-cap/src/tests.rs`): for EVERY random `(parent, child, probe)` across 256 seeds, `parent.attenuate(&child)` NEVER grants any FS, Net, Env, or Proc request denied by `parent` or `child`, equals their exact set-theoretic intersection, monotonically bounds `ResourceLimits`, commutes on all probes, and survives `.blzcap` encode/decode round-trip.
  Controls: `attenuate_union_instead_of_intersection`, `fs_prefix_without_segment_boundary`, `skipped_metadata_ip_deny`, `corrupted_blzcap_blake3_trailer`.

### blaze-cas

- **`the_shared_arena_reads_every_put_before_the_take_and_a_kill_keeps_whole_commits`** *simulated* (`crates/blaze-cas/src/plain/arena_tests.rs`): under `Visibility::InArena`, every snapshot reads exactly what was put before its take, the `Lent` reads every put (an own one in place), and a kill at any point leaves a prefix of whole commits whose every record reads its exact bytes.
  Controls: `every_arena_plant`, `an_open_that_keeps_a_root_with_a_hole`.
- **`a_thousand_commands_keep_what_roots_reach_wait_on_no_cleanup_and_hold_twice_the_live_bytes`** *simulated* (`crates/blaze-cas/src/plain/cleanup_tests.rs`): concurrent commands folding cleanup slices without a lock keep every record reached by an unexpired root, never wait on cleanup, expire dead holders' leases, and keep segment bytes bounded. Prints `cleanup: 1000 commands, 3 at a time: S slices folded into commits, 0 waits on cleanup, C records carried forward under a slice, 0 refused; segments B bytes for L live (ratio X, N segments); every rooted record read back; the dead holder's lease and records gone; the short root gone`.
  Controls: `a_skipped_root_a_lease_that_never_expires_and_cleanup_under_the_lock`.
- **`concurrent_writers_compaction_and_crashes_keep_every_rooted_record`** *simulated* (`crates/blaze-cas/src/plain/concurrent_compact_tests.rs`): under concurrent multi-writer indexed-root updates, stale openers, concurrent compaction slices, clock-boundary fate rescues, brand-new tier-0 merges, monotonic root unions, and crashes, EVERY key transitively reachable from EVERY unexpired root in the active manifest reads back byte-for-byte intact from an active non-retired segment (0 dangling pointers ever), brand-new `< WINDOW` segments are never pruned by under-budget tier merges, and concurrent `root_through_union` writers never silently drop each other's indexes.
  Controls: `every_concurrent_compact_plant`.
- **`enospc_mid_commit_and_crashes_never_leave_dangling_answer_roots`** *simulated* (`crates/blaze-cas/src/plain/enospc_gc_tests.rs`): ENOSPC (`Sim::fill`) and power cuts at any commit step never leave a dangling answer root, dangling index, missing record, or split fate group after recovery.
  Controls: `enospc_writing_root_before_segment`, `renew_dropping_evicted_root`, `gc_ignoring_foreign_root`, `holed_roots_splitting_fate_group`, `renew_clobbering_newer_root`, `spurious_pointer_swept_under`.
- **`concurrent_and_cross_version_gc_never_leaves_dangling_answer_roots`** *simulated* (`crates/blaze-cas/src/plain/enospc_gc_tests.rs`): concurrent over-budget GC evicting a fate group while a lazy/eager writer renews unchanged shards via `renew_root` / `set_root`, and cross-version GC encountering foreign-tagged roots, NEVER leaves a dangling answer root, split fate group, or deleted foreign record.
  Controls: `enospc_writing_root_before_segment`, `renew_dropping_evicted_root`, `gc_ignoring_foreign_root`, `holed_roots_splitting_fate_group`, `renew_clobbering_newer_root`, `spurious_pointer_swept_under`.
- **`power_cut_holed_roots_drops_entire_fate_group`** *simulated* (`crates/blaze-cas/src/plain/enospc_gc_tests.rs`): when a power cut tears a segment reached by a child shard of a fate group (`engine.power.reach.01`), reboot recovery drops the ENTIRE fate group atomically so no sibling head (`engine.power`) survives with missing reach shards.
  Controls: `enospc_writing_root_before_segment`, `renew_dropping_evicted_root`, `gc_ignoring_foreign_root`, `holed_roots_splitting_fate_group`, `renew_clobbering_newer_root`, `spurious_pointer_swept_under`.
- **`an_expansion_record_is_not_followed_as_an_index`** *simulated* (`crates/blaze-cas/src/plain/reserved_tag_tests.rs`): a record of the expansion's tag whose bytes look like sorted keys, named where an index belongs, is not followed by the reach walk: the store refuses it by name. Prints "reserved tags: an expansion named as an index is refused".
  Controls: `an_expansion_under_the_index_tag`.
- **`segment_cap_rotation_handles_oversized_commits_and_carry`** *simulated* (`crates/blaze-cas/src/plain/segment_cap_recovery_tests.rs`): oversized commits (streamed + non-streamed) and oversized `carry()` rounds rotate seamlessly across multiple segments `<= segment_most()`, survive crashes, and still refuse single records larger than the segment cap.
  Controls: `commit_no_split_plant`, `poison_on_dangling_root_plant`, `missing_leaf_recheck_falling_through`, `recheck_ignoring_commit_keys`, `phase_commit_dropping_relied_reads`.
- **`missing_index_segment_recovers_cleanly_without_poisoning_store`** *simulated* (`crates/blaze-cas/src/plain/segment_cap_recovery_tests.rs`): missing index/root segments never poison the store: segment loss on open/scrub prunes affected fate groups atomically, and pre-existing dangling roots on disk neither block unrelated commits nor block `plan_gc`/`compact`, which self-heal cleanly.
  Controls: `commit_no_split_plant`, `poison_on_dangling_root_plant`, `missing_leaf_recheck_falling_through`, `recheck_ignoring_commit_keys`, `phase_commit_dropping_relied_reads`.
- **`lent_record_and_batch_commits_survive_concurrent_root_edits_without_segment_zero_swept_under`** *simulated* (`crates/blaze-cas/src/plain/segment_cap_recovery_tests.rs`): records committed via external `LentRecord`s or `Batch`es (direct or indexed roots) never spuriously fail with `StoreError::SweptUnder { segment: 0 }` when a concurrent writer or background GC edits or removes an unrelated root before the flip lock.
  Controls: `commit_no_split_plant`, `poison_on_dangling_root_plant`, `missing_leaf_recheck_falling_through`, `recheck_ignoring_commit_keys`, `phase_commit_dropping_relied_reads`.
- **`phase_commit_carries_relied_cratescope_and_owned_child_across_concurrent_gc`** *simulated* (`crates/blaze-cas/src/plain/segment_cap_recovery_tests.rs`): immutable `LOCAL` records (`CrateScope` and its owned expansion/sidecar children) relied on via `find_read` or `Put::Same`/`SkipSame` by a running command survive mid-command phase commits even when concurrent GC sweeps their pre-existing unrooted segment.
  Controls: `commit_no_split_plant`, `poison_on_dangling_root_plant`, `missing_leaf_recheck_falling_through`, `recheck_ignoring_commit_keys`, `phase_commit_dropping_relied_reads`.
- **`already_named_never_resurrects_unlinked_segment`** *simulated* (`crates/blaze-cas/src/plain/segment_resurrect_tests.rs`): an `already_named` commit (`start_write_par`, including `carry()` and `Pointer` re-commits) or compaction copy (`named_copy`) NEVER resurrects a segment whose file was retired and unlinked on disk — even when `now_ns - started_ns == 0`. Every fresh reader opens cleanly and reads every committed record byte-for-byte.
  Controls: `already_named_resurrection`, `direct_canonical_segment_write`, `rematerialize_and_unsynced_rename_ordering_bugs`.
- **`large_segment_crash_never_leaves_partial_canonical_segment`** *simulated* (`crates/blaze-cas/src/plain/segment_resurrect_tests.rs`): multi-piece large segment writes (`> SMALL_SEGMENT_COALESCE_BYTES` or `> commit_piece_bytes`) stage into a unique temporary file, barrier it when durable, and only atomically rename to canonical `seg-<id>` once all pieces complete — so a crash or SIGKILL at any step NEVER leaves a 0-byte, partial, or torn canonical `seg-<id>` on disk.
  Controls: `already_named_resurrection`, `direct_canonical_segment_write`, `rematerialize_and_unsynced_rename_ordering_bugs`.
- **`rematerialize_and_unsynced_rename_survive_crashes_and_sync_failures`** *simulated* (`crates/blaze-cas/src/plain/segment_resurrect_tests.rs`): stale-writer rematerialization (`start_materialize` / `MapCopyStream`) survives sync failures and crashes (power cut or SIGKILL) at any step, and staged `RenameUnsynced` onto canonical `seg-<id>` ALWAYS barriers its temporary file independently of commit durability so an `Unsynced` compaction copy never corrupts an existing durable segment on power loss.
  Controls: `already_named_resurrection`, `direct_canonical_segment_write`, `rematerialize_and_unsynced_rename_ordering_bugs`.
- **`a_snapshot_reads_what_was_committed_before_it_through_commits_compactions_and_crashes`** *simulated* (`crates/blaze-cas/src/plain/snapshot_tests.rs`): through commits, compactions that replace the segments a live snapshot lists, process deaths and power cuts (one inside a commit), every key committed before a snapshot reads its exact bytes through it and every other key is absent; a new snapshot after a commit and a compaction reads everything committed.
  Controls: `every_snapshot_plant`.
- **`two_writers_and_power_cuts_keep_every_committed_record_or_say_so`** *simulated* (`crates/blaze-cas/src/plain/tests.rs`): two writers interleaved over three namespaces, power cut anywhere, effects failing: every committed record reads back byte for byte under its namespace or is reported lost by name; nothing put and not committed is half there; nothing never put is found; no lookup finds a record of a namespace it did not ask; nothing corrupt is returned.
  Controls: `a_skipped_directory_sync`, `an_append_to_a_lost_log`, `a_skipped_segment_sync`, `a_lookup_that_ignores_the_namespace`, `a_flip_before_the_sync`, `an_index_off_by_one`, `a_flip_on_a_stale_base`, `a_mark_cleared_in_the_flip_that_sets_it`, `a_segment_of_an_earlier_boot_read_unchecked`, `a_full_check_made_twice_in_one_boot`, `a_seal_before_its_barrier`, `a_segment_marked_scrubbed_before_its_walk_ends`, `a_lane_commit_flipped_before_its_bytes_are_durable`.
- **`a_traced_scenario_is_the_untraced_one`** *simulated* (`crates/blaze-cas/src/plain/tests.rs`): the trace only observes. A traced scenario is the untraced one: for each case (the regression seeds above, and cuts early, late and none, with and without injected failures, plain and durable) both return the same result and hand their stores the same number of completions.
  Controls: `a_skipped_directory_sync`, `an_append_to_a_lost_log`, `a_skipped_segment_sync`, `a_lookup_that_ignores_the_namespace`, `a_flip_before_the_sync`, `an_index_off_by_one`, `a_flip_on_a_stale_base`, `a_mark_cleared_in_the_flip_that_sets_it`, `a_segment_of_an_earlier_boot_read_unchecked`, `a_full_check_made_twice_in_one_boot`, `a_seal_before_its_barrier`, `a_segment_marked_scrubbed_before_its_walk_ends`, `a_lane_commit_flipped_before_its_bytes_are_durable`.
- **`check_segment_accepts_exactly_what_seal_segment_sealed`** *simulated* (`crates/blaze-cas/src/plain/tests.rs`): [`check_segment`] accepts what [`seal_segment`] wrote and describes exactly the records sealed: their namespace and count, each distinct key once with the tag and payload of its first record given (a later duplicate dropped), no key that was not given, and the same records sealed twice are the same bytes. Zero records is a valid segment.
  Controls: `a_skipped_directory_sync`, `an_append_to_a_lost_log`, `a_skipped_segment_sync`, `a_lookup_that_ignores_the_namespace`, `a_flip_before_the_sync`, `an_index_off_by_one`, `a_flip_on_a_stale_base`, `a_mark_cleared_in_the_flip_that_sets_it`, `a_segment_of_an_earlier_boot_read_unchecked`, `a_full_check_made_twice_in_one_boot`, `a_seal_before_its_barrier`, `a_segment_marked_scrubbed_before_its_walk_ends`, `a_lane_commit_flipped_before_its_bytes_are_durable`.

### blaze-cli

- **`worker_order_preserves_answer_bytes`** *tested* (`crates/blaze-cli/src/engine_answer_rows.rs`): rows-answer bytes are independent of worker completion arrival order.
  Controls: `arrival_order_ids`.
- **`a_gc_never_removes_a_live_or_unread_run_entry`** *tested* (`crates/blaze-cli/src/gc_tests.rs`): a gc of `v2/runs/` interleaved with runs starting, writing their `.meta`, ending and crashing, under failing listings, stats, reads and removes and pid probes answering unknown, never removes a live run's file; removes a dead or unowned run's file only past its keep age, and a summary only expired or ranked past the newest `BUILDS_KEEP_MOST`; never removes an entry in the sweep that failed to read it, and counts each failed call once in `AuxSummary::unread`; and ends within five calls per listed file. The controls (`RunsPlant`): a failed stat judged as modified at 0 (`runs_stamp`, the line before c9159d8762), an owner not known alive judged dead (`runs_should_sweep`), and an unread entry not counted (`runs_unread`). Expected: `test gc::tests::runs_dst::a_gc_never_removes_a_live_or_unread_run_entry ... ok`
  Controls: `runs_plant_bugs`.
- **`every_command_is_told_every_change_since_its_place_by_the_helper_or_its_own_replay`** *simulated* (`crates/blaze-cli-journal/src/journal_wire/helper.rs`): every command learns every change since its saved place (via the helper or journal replay) respecting flush cookies, event-id barriers, binary changes, queue caps, and deadlines.
  Controls: `a_helper_that_answers_before_its_flush_cookie`, `an_event_id_barrier_answered_before_the_pending_batch`, `a_helper_that_survives_a_binary_change`, `a_cap_that_drops_names_silently`, `a_helper_that_vouches_past_dropped_events`, `an_ask_with_no_deadline`.
- **`the_helper_names_every_change_since_a_place_or_cannot_vouch`** *tested* (`crates/blaze-cli-journal/src/journal_wire/since.rs`): the change watcher names every change since a valid saved place after a flush barrier or refuses to vouch on overflow, dead instance, or forgotten place.
  Controls: `an_answer_with_no_flush`, `an_ask_joined_to_an_earlier_flush`, `an_overflow_taken_as_whole`, `a_place_of_a_dead_instance_accepted`, `names_dropped_without_forgetting_their_places`.
- **`a_replaced_binary_is_dead_and_an_installed_one_lives`** *tested* (`crates/blaze-cli-journal/src/roster/tests.rs`): binary liveness is determined by build id and last-run window, never by path alone. A rebuild that replaces the running binary's file makes its entry dead at once (`Replaced`), while an installed second binary (`blaze-old`) that ran within the window stays live; a missing binary is `Gone` and one past the window `Stale`. Expected: `test roster::tests::a_replaced_binary_is_dead_and_an_installed_one_lives ... ok`
  Controls: `liveness_by_path_only`.
- **`a_crash_at_any_point_reads_whole_old_whole_new_or_absent`** *tested* (`crates/blaze-cli/src/seal.rs`): a sealed pointer record interrupted or torn at any point reads back whole old, whole new, or absent, and never accepts bytes whose header check fails.
  Controls: `an_ignored_check`.
- **`the_sweep_removes_exactly_the_expired_other_forms`** *tested* (`crates/blaze-cli/src/store/forms_tests.rs`): sweeping other store forms removes only expired foreign forms, leaves this blaze's folder and cache tag intact, and respects each form's last use.
  Controls: `a_sweep_that_takes_its_own_folder`, `a_sweep_blind_to_the_last_use`, `a_legacy_removal_that_takes_the_tag`.
- **`a_publish_stopped_anywhere_leaves_the_old_set_whole_or_the_new`** *tested* (`crates/blaze-cli/src/store/published_e2e_tests.rs`): publishing a set interrupted at any point leaves either the old published set whole or the new one, never writing a head before its payloads.
  Controls: `a_publish_that_writes_its_head_first`.
- **`a_take_stopped_anywhere_leaves_no_root_or_the_whole_set_and_the_next_command_finishes_it`** *tested* (`crates/blaze-cli/src/store/take_tests.rs`): taking a published set verifies every record digest, maps existing segments before fetching the prefix (surviving interleaved concurrent generation flips, compaction, grace-window expiry, and unlinks), never names the root before the set is whole, and leaves either no root or the whole set after any interruption or sync failure.
  Controls: `a_take_that_checks_no_digest`, `a_take_that_names_the_root_before_the_set_is_whole`, `a_take_that_maps_after_prefix`.
- **`the_sweep_follows_what_was_read_and_nothing_else`** *simulated* (`crates/blaze-cli/src/sweep.rs`): the sweep checks every file, manifest, absent probe, and directory listing recorded in the leaf table without trusting racy timestamps.
  Controls: `a_racy_stamp_trusted`, `a_forgotten_absent_probe`.
- **`every_acknowledged_row_payload_is_reachable_after_a_cut`** *tested* (`crates/blaze-cli/src/tests/engine_answer_rows_tests.rs`): every acknowledged row payload and carried payload is pinned and reachable after a cut at any point of a rows-answer write.
  Controls: `an_unpinned_carried_payload`.
- **`a_widening_panic_fails_one_body_and_reenters_it`** *tested* (`crates/blaze-cli/src/tests/engine_body_memory_tests.rs`): a body that fails or panics is not left standing and is re-entered on the next request.
  Controls: `a_failed_body_marked_owed`, `a_dropped_refusal_read`, `a_computed_data_read_left_unfollowed`.
- **`a_failed_fact_read_replays_until_its_input_changes`** *tested* (`crates/blaze-cli/src/tests/engine_body_memory_tests.rs`): a failed fact read keeps its refusal read list and replays until its input changes.
  Controls: `a_failed_body_marked_owed`, `a_dropped_refusal_read`, `a_computed_data_read_left_unfollowed`.
- **`a_computed_data_read_is_followed_as_a_checkout_read`** *tested* (`crates/blaze-cli/src/tests/engine_body_memory_tests.rs`): a computed data read is recorded and followed as a checkout read so edits invalidate it.
  Controls: `a_failed_body_marked_owed`, `a_dropped_refusal_read`, `a_computed_data_read_left_unfollowed`.
- **`a_closed_dependency_head_is_frozen_once_a_machine_and_found_by_key`** *tested* (`crates/blaze-cli/src/tests/engine_heads_found_tests.rs`): a closed dependency head is frozen once per key (including its features), never treated as stored before commit, and found by key across interleavings and crashes. Expected: passes over every interleaving, crash and change of features the tape draws.
  Controls: `a_head_taken_as_stored_before_its_commit`, `a_key_that_omits_the_features`.
- **`the_results_come_back_in_task_order_under_both_schedules`** *tested* (`crates/blaze-cli/src/tests/engine_pool_tests.rs`): whatever claimer ran whatever chunk, the buffers read in order hold every task's results in task order, under both schedules: so the merge reads one list, the one a static split made (rule 25).
  Controls: `results_left_in_claimer_order`.
- **`the_rows_looked_at_cover_every_change_and_no_more_when_nothing_moved`** *simulated* (`crates/blaze-cli/src/tests/journal_sweep_tests.rs`): the journal sweep inspects every row affected by a change, folder event, lost subtree, or untrusted journal continuation, and inspects no checkout row when nothing moved.
  Controls: `a_lost_subtree_ignored`, `a_folder_name_not_reaching_beneath_it`, `a_reset_or_a_future_id_trusted`.

### blaze-columns

- **`integer_columns_decode_to_their_values`** *tested* (`crates/blaze-columns/src/enc/tests.rs`): every encoded integer, string, and id column decodes back to its exact values, vector unpack equals scalar at every alignment, and corrupt bytes are refused or read in bounds.
  Controls: `a_pack_that_drops_a_bit`, `a_delta_get_one_short`, `a_run_search_one_left`, `a_dictionary_code_one_off`, `a_lane_shifted_short`, `an_escape_without_its_byte`, `an_id_code_one_off`.

### blaze-core

- **`next_is_bounded`** *proved* (`crates/blaze-core/lean/BlazeCore/Busy.lean`) (`crates/blaze-core/src/busy.rs`): from any state, the wait [`next`] gives is [`bounded`]. So every wait of an exec is positive and never passes what is left of [`MOST_NS`]: the waits of [`while_busy`] end, on the bound exactly, in at most `MOST_NS / FIRST_NS + 1` tries from wherever they are (rule bounded-progress), and no arithmetic of [`next`] overflows or panics. Proved for every `tried` and `waited`, where the test it stands beside followed one run from the start. Its control is `the_oracle_catches_a_last_wait_not_cut`.
  Controls: `a_last_wait_not_cut`, `a_doubling_never_capped`.
- **`claims_waits_and_cycles_hold_on_drawn_schedules`** *tested* (`crates/blaze-core/src/claim_table.rs`): concurrent claims, waiter handoffs, and cycle detection hold on every drawn schedule without lost reservations, missed wakes, or undetected cycles. Drawn schedules of all three pairs hold their oracles.
  Controls: `a_reservation_by_store`, `a_close_by_load`, `a_walk_before_the_edge`.
- **`hung_claims_match_the_model_on_drawn_schedules`** *tested* (`crates/blaze-core/src/claim_watch.rs`): on every drawn schedule, hung claims reported by `ClaimWatch` match the reference model (held at least the deadline, unpublished, and named once). Drawn schedules on the virtual clock: up to 6 owners of two kinds, each claiming at a drawn millisecond and publishing later or never, ticks at drawn milliseconds; a model says which claims each tick must name (held at least the deadline, unpublished, not named before), sorted by (kind, slot); the watch must name exactly those. Also: one claim past `cap` is `Full`, a publish of an unknown slot is `NotWatched`.
  Controls: `forget_on_publish_of_another`.
- **`the_table_keeps_its_invariant_on_drawn_interleavings`** *tested* (`crates/blaze-core/src/descriptors/tests.rs`): outside an operation, at most `bound` descriptors are kept, both halves hold the same count, every open descriptor is kept, held by a read or opened by a read not yet kept, a read's descriptor is open while it holds it, a read finds the descriptor of the key it asked (a read's and a write's of one file are two), and no descriptor of either access whose open began before a forget of its name is kept after that forget.
  Controls: `a_descriptor_kept_after_a_forget`, `a_table_past_its_bound`, `an_evicted_descriptor_left_open`.
- **`wrote_all`** *tested* (`crates/blaze-core/src/fs/linux.rs`): after a write effect that reported done, the file holds every byte asked for, where it was asked for. The oracle is `std::fs::read`.
  Controls: `a_short_write_not_continued`, `an_errno_mapped_to_the_wrong_error`.
- **`missing_is_not_found`** *tested* (`crates/blaze-core/src/fs/linux.rs`): a file that is not there is `NotFound`, which is what makes a parent directory (`making_parent`) and what an empty `ReadAll` reads. The oracle is `std::fs`'s error for the same path.
  Controls: `a_short_write_not_continued`, `an_errno_mapped_to_the_wrong_error`.
- **`drawn_resume`** *simulated* (`crates/blaze-core/src/fsevents.rs`): an FSEvents journal resume from a saved place tells nothing from before the command's flush and every change under the watched directory after it. A case the tape draws, beside the three the real side runs too: writes of the judged names, the first `seen` of them before the place; told, those under `src` written after it. Run on the model alone (each real run waits on fseventsd's store, seconds), and on the same runner as the fixed cases.
  Controls: `a_resume_that_tells_the_chunk_before_its_place`, `a_place_taken_before_the_last_write_was_heard`.
- **`run_handle_table_dst`** *simulated* (`crates/blaze-core/src/handle.rs`): across arbitrary interleaved opens, reads, closes, and task cancellations over 4 concurrent tasks, every live handle resolves to its exact value, every closed or reclaimed handle is rejected as stale, sibling tasks' handles are never disturbed on cancellation, and a normal exit with unclosed handles fails with `LeakedHandles`.
  Controls: `generation_wraparound`, `reclaim_touching_reused_slot`.
- **`no_hand_back_is_missed_where_it_is_run`** *proved* (`crates/blaze-core/lean/BlazeCore/Handoff.lean`) (`crates/blaze-core/src/handoff/tests.rs`): no hand-back is missed, in the weak memory; [`no_hand_back_is_missed`] holds on drawn schedules, picks and flags, reached with both orders of the two swaps.
  Controls: `a_flag_swapped_relaxed`.
- **`the_turn_loop_never_waits_behind_a_stalled_holder`** *simulated* (`crates/blaze-core/src/lock_tests.rs`): with the state published through an atomic, a stalled holder never holds up a turn, every turn reads the latest state, and every wait among the workers is recorded once, behind the holder it waited for.
  Controls: `a_hot_lock_on_the_turn_loop`, `an_oldest_that_follows_the_row_order`.
- **`analyze_is_the_same_for_every_order_of_the_rows`** *simulated* (`crates/blaze-core/src/lock_tests.rs`): analyze's answer is the same for every order of the snapshot's rows. The rows in a drawn order give what they give sorted by thread, and that answer is the deadlock from its least thread, then the convoy whose oldest is thread 2, the lesser of the two queued at the same instant.
  Controls: `a_hot_lock_on_the_turn_loop`, `an_oldest_that_follows_the_row_order`.
- **`a_convoys_oldest_is_the_same_whatever_order_its_rows_came_in`** *simulated* (`crates/blaze-core/src/lock_tests.rs`): a convoy's oldest wait does not depend on the order its rows were taken in (rule 25). Two waiters that began at one instant, given in either order, name the lower thread. The control is in the assertion's other half: the two orders are different inputs (the first rows differ), so a tie broken by arrival would name two different threads.
  Controls: `a_hot_lock_on_the_turn_loop`, `an_oldest_that_follows_the_row_order`.
- **`run_durability_dst`** *simulated* (`crates/blaze-core/src/request/tests.rs`): every committed `AtomicWrite` survives any subsequent `Sim::crash()` intact (byte-for-byte equal to the committed payload), and every failed or crashed uncommitted write leaves either the previous durable payload or absent—never torn bytes, and zero leaked handles on normal exit.
  Controls: `unflushed_rename_on_crash`.
- **`a_crash_keeps_no_write_made_after_a_barrier_without_what_the_barrier_covers`** *simulated* (`crates/blaze-core/src/sim.rs`): what a barrier covers is ordered before every write asked for after it completed. A commit record appended only after its data's barrier never survives a crash that lost or tore the data it names, though nothing was synced: on every seed, at every crash point.
  Controls: `a_commit_ordered_by_a_write_back`, `a_rename_kept_without_the_bytes_its_barrier_ordered`.
- **`a_rename_after_a_barrier_keeps_the_bytes_it_orders`** *simulated* (`crates/blaze-core/src/sim.rs`): a barrier orders what it covers before every write asked for after it completed, a change of a name included ([`Effect::Barrier`]: "the bytes ordered before the name"). So a table written beside its name, barriered and renamed over it, none of it synced, is after any crash the old table or the whole new one under its name, never a tear: on every seed. Both outcomes are reached, or the test judged nothing. Prints `test sim::tests::a_rename_after_a_barrier_keeps_the_bytes_it_orders ... ok`.
  Controls: `a_commit_ordered_by_a_write_back`, `a_rename_kept_without_the_bytes_its_barrier_ordered`.
- **`a_link_is_a_second_name_of_one_inode`** *simulated* (`crates/blaze-core/src/sim.rs`): a hard link is a second name of one inode: both names' looks give the same `ino`, mtime and change time, the link moved the change time and not the mtime, and a rename of either name moves the change time both looks see. The control: a clone of the same file is an inode of its own.
  Controls: `a_commit_ordered_by_a_write_back`, `a_rename_kept_without_the_bytes_its_barrier_ordered`.
- **`a_sync_of_a_sealed_file_succeeds_and_a_write_of_it_is_refused`** *simulated* (`crates/blaze-core/src/sim.rs`): a sync, a barrier and a write-back of a file sealed read-only succeed in the simulation, as on the real file system (`fs::assert_syncs_a_sealed_file`), and a sync of a missing file makes it; what opens the sealed file for writing (an append, a write at an offset, a cut) fails with permission denied, as the kernel refuses a user who is not root, and changes nothing; a whole-file write, a new file renamed over it, does not. The control, the cause removed: the same file made writable again takes the same append. On every seed.
  Controls: `a_commit_ordered_by_a_write_back`, `a_rename_kept_without_the_bytes_its_barrier_ordered`.
- **`a_journal_of_the_root_names_every_change_since_its_place`** *simulated* (`crates/blaze-core/src/sim/journal.rs`): a journal of the root names every change since its place, at the root's own level as beneath it.
  Controls: `a_root_journal_that_misses_the_roots_own_level`.
- **`pages_read_back_what_was_put_after_any_crash`** *simulated* (`crates/blaze-core/src/sim/pages.rs`): whatever the faults, wherever the power goes out, a read hands back the bytes put or a refusal the disk's rot explains, the open finds what completed, and every load ends.
  Controls: `a_page_loaded_as_its_read_is_asked`, `a_failed_load_kept`, `a_load_with_no_check`, `an_eviction_of_a_page_the_commit_pinned`, `a_head_written_before_the_data_s_sync`.
- **`the_ledger_passes_every_default_seed`** *simulated* (`crates/blaze-core/src/sim/seeds/tests.rs`): every record the ledger committed is in its log, whole, at every start, after any failed effect and any power cut of any default seed. (c): the correct ledger passes all 256, and the seeds did inject: effects failed, power was cut, the program was started again.
  Controls: `a_commit_before_its_sync`, `a_failed_sync_ignored`.
- **`a_wake_ends_the_poll_wherever_it_lands`** *simulated* (`crates/blaze-core/src/sim/wake.rs`): by the rule on [`crate::Driver::waker`], as the simulation keeps it, a message another thread posts and wakes the driver for is read by the loop at the virtual time it was posted, wherever the wake lands (before the poll looks, between its look and its park, or while it is parked), with timers completing beside it; and with nothing in flight a poll parks to its deadline.
  Controls: `a_wake_lost_while_parked`.
- **`a_rename_asked_behind_barriers_waits_for_none_of_them`** *tested* (`crates/blaze-core/src/threads/lanes.rs`): fast-lane effects never wait behind device-lane barriers, and each lane's backlog stays within its configured caps. Expected: passes. N barriers of 100 ms fill the device lane; a rename asked after them is taken at once and ends in its own time.
  Controls: `a_device_effect_in_the_fast_lane`, `an_unbounded_backlog`.
- **`a_wake_ends_a_wait_parked_in_the_kernel`** *simulated* (`crates/blaze-core/src/uring.rs`): a [`crate::Waker`]'s wake ends the poll under way while the ring's thread is parked in the kernel with no work off the ring, first with nothing in flight (a poll then waits for the wake, to its deadline, rather than returning at once and spinning its caller), then with a timer far past the deadline in flight. Each wake comes once the thread has parked and had time to enter the kernel, so it is the eventfd's write, not the `asked` look before the enter, that ends the wait. Its control is the driver before the fix, where the eventfd was read only while work off the ring was out (`Uring::offloaded`): the first poll returned at once and never parked (the waking thread times out waiting for it), and with that skipped the second slept to its deadline. That lost wake is why blaze-http's driver thread on Linux slept to an old deadline with a request in its inbox (the registry client's `requests_reuse_a_pooled_connection_and_a_refused_one_says_where`, "no answer ... in 10s").
  Controls: `a_write_at_an_offset_opened_around_the_cache`.
- **`a_write_at_an_offset_goes_through_the_page_cache`** *simulated* (`crates/blaze-core/src/uring.rs`): a write at an offset goes through the page cache whatever its size and alignment, so it completes without waiting for a device. Writes of 8 MiB at multiples of 8 MiB (a linked image's runs, as an edit's output is placed) and one unaligned: the open of each asks for no `O_DIRECT`, each is one buffered write on its slot, and each reads back as written. Its control is `the_oracle_catches_a_write_at_an_offset_opened_around_the_cache`.
  Controls: `a_write_at_an_offset_opened_around_the_cache`.
- **`a_sync_of_a_sealed_file_succeeds_on_uring_driver`** *simulated* (`crates/blaze-core/src/uring.rs`): a sync and a barrier of a file sealed read-only succeed through the ring and through the threads driver, and of a missing file make it ([`crate::fs::assert_syncs_a_sealed_file`], with its control); on the ring a file a sync kept read-only (`Kept::read_only`) is let go by the append after it, which writes through a descriptor of its own.
  Controls: `a_write_at_an_offset_opened_around_the_cache`.
- **`every_public_wait_ends_in_a_sandboxed_process`** *tested* (`crates/blaze-core/src/wait/filtered.rs`): in a process the sandbox launcher marked, under a filter that refuses io_uring as the sandbox's does, every wait `blaze_core::wait` gives ends, on the direct driver, and no ring is asked for.
  Controls: `a_sandboxed_process_waiting_on_the_ring`.
- **`no_unpark_is_lost`** *proved* (`crates/blaze-core/lean/BlazeCore/Wait/Parking.lean`) (`crates/blaze-core/src/wait/parking.rs`): no unpark is lost, on any interleaving. For every schedule of a park and an unpark of one word as two threads, one atomic operation at a time, every choice of the kernel's (a wait returned for nothing, or told its time ran out where the park has a deadline), every reading of a clock that stands still and every deadline or none: once the unpark has returned the park is never asleep with no wake coming; where both returned, the token was taken once and the word is empty, or the park had left before the token came and it is there for the next; and a park with no deadline never says one passed ([`parks`]). The simulation test this replaced ran each unpark whole between two of the park's atomics; here a park's step may come between the unpark's swap and its wake, and the proof is of every such run: the park's eight kinds of program point and the unpark's three, 26 reachable states, each thread's step with any choice of the kernel's keeps them. What that test said of a clock that moves is the three theorems below. Its control is `the_oracle_catches_a_lost_wakeup_in_a_schedule`.
  Controls: `a_lost_wakeup_in_a_schedule`, `a_lost_wakeup_in_a_drawn_schedule`, `a_deadline_said_early`, `a_park_asleep_past_its_deadline`, `a_token_that_is_not_there`, `a_park_ready_with_no_token`, `a_park_that_spins`.
- **`a_park_keeps_its_deadline`** *proved* (`crates/blaze-core/lean/BlazeCore/Wait/ParkingDeadline.lean`) (`crates/blaze-core/src/wait/parking.rs`): a park keeps its deadline. For every schedule of a park and an unpark of one word, every script of the clock's readings, every choice of the kernel's and every deadline or none, on a kernel whose wait has the deadline ([`Timed`]) and the world's clock: a park that says its deadline passed has one and the clock is at or past it (never early); and with the clock at or past the deadline no schedule ends with the park asleep ([`keeps`]). Run on drawn schedules and readings below too. Its controls are `the_oracle_catches_a_deadline_said_early` and `the_oracle_catches_a_park_asleep_past_its_deadline`.
  Controls: `a_lost_wakeup_in_a_schedule`, `a_lost_wakeup_in_a_drawn_schedule`, `a_deadline_said_early`, `a_park_asleep_past_its_deadline`, `a_token_that_is_not_there`, `a_park_ready_with_no_token`, `a_park_that_spins`.
- **`a_park_left_alone_returns_or_sleeps`** *proved* (`crates/blaze-core/lean/BlazeCore/Wait/ParkingTime.lean`) (`crates/blaze-core/src/wait/parking.rs`): a park left alone returns or sleeps. From every state a schedule of a park and an unpark reaches (the word empty or holding a token, any script of readings, any deadline), [`ALONE`] more steps of the park with the kernel quiet leave it returned or asleep ([`settles`]): it does not spin. The proof's count of the longest such run is six: two compares, the reading, a wait told at once that its time ran out, the compare after it and the swap it leaves with. With [`no_unpark_is_lost`] (not asleep once the unpark returned) and [`a_park_keeps_its_deadline`] (not asleep past its deadline), that is the simulation test's "promptly" and "by its deadline", in steps. Run on drawn schedules below too. Its control is `the_oracle_catches_a_park_that_spins`.
  Controls: `a_lost_wakeup_in_a_schedule`, `a_lost_wakeup_in_a_drawn_schedule`, `a_deadline_said_early`, `a_park_asleep_past_its_deadline`, `a_token_that_is_not_there`, `a_park_ready_with_no_token`, `a_park_that_spins`.
- **`a_park_is_ready_exactly_for_a_token`** *proved* (`crates/blaze-core/lean/BlazeCore/Wait/ParkingToken.lean`) (`crates/blaze-core/src/wait/parking.rs`): a park says `Ready` exactly for a token. For every schedule of a park and an unpark of one word, every script of the clock's readings, every choice of the kernel's and every deadline or none: a token waiting as the park begins is taken (the park is never asleep and never says its deadline passed or fails), and a park with no token and no unpark never says `Ready`, whatever returns for nothing the kernel makes ([`answers`]). With [`no_unpark_is_lost`], that is what the simulation test called "no token is lost" and "it woke with no unpark". Run on drawn schedules below too. Its controls are `the_oracle_catches_a_token_that_is_not_there` and `the_oracle_catches_a_park_ready_with_no_token`.
  Controls: `a_lost_wakeup_in_a_schedule`, `a_lost_wakeup_in_a_drawn_schedule`, `a_deadline_said_early`, `a_park_asleep_past_its_deadline`, `a_token_that_is_not_there`, `a_park_ready_with_no_token`, `a_park_that_spins`.
- **`a_reaped_child_is_reported`** *proved* (`crates/blaze-core/lean/BlazeCore/Wait/Reaping.lean`) (`crates/blaze-core/src/wait/reaping.rs`): every child reaped is reported with its status, by the one call that reaps it; a reap that ends at its deadline leaves the child for the next reap; and a child's reap never fails (no wait reaps it and leaves the reap after it `ECHILD`, its exit unreported). For every life the child starts with (running, or exited with any status), every moment its exit comes relative to the reap's calls (before the first look, between it and the wait, during the wait, or never), every choice of the kernel's (told the exit or the deadline, where both come in one wait) and every deadline or none, the real [`reap`] against one child's world ([`Script`], `crate::world::children`) ends as [`reaps`] says. Its control is `the_oracle_catches_a_child_reaped_in_the_wait`.
  Controls: `a_child_reaped_in_the_wait`.
- **`a_retry_waits_what_is_left`** *proved* (`crates/blaze-core/lean/BlazeCore/Wait/Retry.lean`) (`crates/blaze-core/src/wait/retry.rs`): a retry waits what is left. From every state of a wait (any deadline or none, any last reading, any count below [`FUEL`]) and every reading of the clock after a call that was not ready: the wait ends exactly when its deadline has passed at that reading, and where it goes on the next call is given what is left of the deadline at that reading, never the time left at an earlier one, so no interruption restarts a wait ([`steps`]). Proved of one step for every state, where the simulation test in `wait/tests.rs` follows drawn runs of the loop. Its control is `the_oracle_catches_a_retry_given_its_first_timeout_again`.
  Controls: `a_retry_given_its_first_timeout_again`, `a_wait_that_never_gives_up`, `a_wait_given_its_first_timeout_again`.
- **`a_stopped_clock_ends_the_wait`** *proved* (`crates/blaze-core/lean/BlazeCore/Wait/Retry.lean`) (`crates/blaze-core/src/wait/retry.rs`): a stopped clock ends the wait (rule bounded-progress). From every state of a wait, [`FUEL`] calls in a row that return not ready with the clock at or before the wait's last reading do not all say "again": the deadline passes or the wait fails, naming the clock ([`ends`]). Its control is `the_oracle_catches_a_wait_that_never_gives_up`.
  Controls: `a_retry_given_its_first_timeout_again`, `a_wait_that_never_gives_up`, `a_wait_given_its_first_timeout_again`.
- **`a_wait_ends_by_its_deadline`** *proved* (`crates/blaze-core/lean/BlazeCore/Wait/Retry.lean`) (`crates/blaze-core/src/wait/retry.rs`): whatever interrupts it, every wait ends by its deadline, never says it passed before it did, and is ready whenever its event came first. For every start, deadline or none, event or none, lateness and list of answers: where each answer is one the blocking call's world allows the call it answers ([`Blocking::allows`]: interrupted, woken for nothing or timed out early, at any moment before the event, and read up to `late` after), the real loop ([`drive`]) does not fail and does not panic, ends at most `late` past its deadline, says [`Waited::Deadline`] only at a reading that has passed it and never where the event came `late` or more before it, and with no deadline ends only [`Waited::Ready`] ([`waits`]). Proved of every run, where the simulation test this replaced followed drawn ones. Its control is `the_oracle_catches_a_wait_given_its_first_timeout_again`.
  Controls: `a_retry_given_its_first_timeout_again`, `a_wait_that_never_gives_up`, `a_wait_given_its_first_timeout_again`.
- **`no_unpark_is_lost_through_the_direct_driver`** *simulated* (`crates/blaze-core/src/wait/tests.rs`): on the direct driver (a futex wait to an absolute time on the kernel's clock, made anew for every call), whatever interrupts it and whenever its unpark comes, no wakeup is lost and every park ends by its deadline.
  Controls: `a_lost_wakeup_through_the_direct_driver`, `a_reaped_child_never_reported_through_the_direct_driver`.
- **`every_reaped_child_is_reported_through_the_direct_driver`** *simulated* (`crates/blaze-core/src/wait/tests.rs`): on the direct driver (a look with `waitid`, a poll of the child's pidfd, the look again, then the reap), whatever interrupts the wait and whenever the child exits, every child is reaped once and its exit reported, by the reap's deadline or after it.
  Controls: `a_lost_wakeup_through_the_direct_driver`, `a_reaped_child_never_reported_through_the_direct_driver`.
- **`block_on_ends_a_woken_future_and_times_out_one_never_woken`** *simulated* (`crates/blaze-core/src/wait/tests.rs`): [`super::block_on`] gives a future's output once a wake from another thread lets it end, and a future that never ends is [`super::Unfinished::TimedOut`] at its bound, naming what it waited for. The control: the same never-ready future given the wake ends.
  Controls: `a_lost_wakeup_through_the_direct_driver`, `a_reaped_child_never_reported_through_the_direct_driver`.
- **`a_synced_append_survives_a_crash`** *proved* (`crates/blaze-core/lean/BlazeCore/World/Asks.lean`) (`crates/blaze-core/src/world/asks.rs`): what was appended before a sync was asked survives every crash after the sync is told. From every well-formed disk within the bounds with nothing in flight: bytes are appended to a file and told done, a sync of the file is asked, and while it is in flight more is appended to the file (done, or failed part way) and other syncs of it are asked and told, in any order; whatever the kernel says each covered, within what the world allows ([`World::allows`]: a sync covers at least what it owes, and what it owes is lowered only by what another made durable). Once the first sync is told, after every crash the world allows ([`World::allows_crash`]) the file is there and begins with everything it read as when that sync was asked ([`survives`]): the bytes appended before it and all before them. So a core that waits for its sync's answer before it says "written" never says it of bytes a crash can take, whatever else it has in flight to that file. Its control is `the_oracle_catches_an_append_lost_before_its_sync_was_told`.
  Controls: `an_append_lost_before_its_sync_was_told`.
- **`a_timer_never_fires_early`** *proved* (`crates/blaze-core/lean/BlazeCore/World/Clock.lean`) (`crates/blaze-core/src/world/clock.rs`): a timer the clock allows fired did not fire early, and the clock after it has not run back: for every clock, wait and reading, if a timer set now for `after` may be told fired at `reading`, then `reading` is at least `after` past now (or the sum did not fit and the reading is the last one there is), and after the reading the clock allows no reading before it; and no arithmetic of the clock's overflows or panics. Its control is `the_oracle_catches_a_timer_fired_before_its_deadline`.
  Controls: `a_timer_fired_before_its_deadline`.
- **`a_crash_keeps_a_synced_file`** *proved* (`crates/blaze-core/lean/BlazeCore/World/Disk.lean`) (`crates/blaze-core/src/world/disk.rs`): a crash keeps a synced file. From every well-formed disk within the bounds, for a file whose name no change not synced touches (its directory was synced since it was made, written whole or renamed there), once a sync of `file` that covers all its changes has completed, whatever a crash is allowed to do, `file` is there after it and reads as it did before ([`kept`]): no change of it is lost or torn, no change of another name that is undone takes its name, and nothing here overflows or panics. A file's sync alone keeps its bytes, not its name. Its controls are `the_oracle_catches_a_file_that_lost_what_was_not_synced` and `a_synced_file_whose_name_was_not_synced_may_be_gone`.
  Controls: `a_file_that_lost_what_was_not_synced`, `a_file_that_lost_what_was_synced`, `a_later_append_kept_without_what_was_ordered`.
- **`a_crash_keeps_what_a_barrier_ordered`** *proved* (`crates/blaze-core/lean/BlazeCore/World/Disk.lean`) (`crates/blaze-core/src/world/disk.rs`): a barrier orders. From every well-formed disk within the bounds, once a barrier of `file` that covers all its changes has completed and `bytes` were then appended to `later` (any file, `file` itself too), a cut a crash is allowed to make that keeps any part of that append keeps whole every change the barrier covered. So a commit record appended after a barrier of the data it names is on the disk after a crash only if the data is, without a sync between them. Its control is `the_oracle_catches_a_later_append_kept_without_what_was_ordered`.
  Controls: `a_file_that_lost_what_was_not_synced`, `a_file_that_lost_what_was_synced`, `a_later_append_kept_without_what_was_ordered`.
- **`no_unpark_is_lost_on_any_schedule`** *tested* (`crates/blaze-core/src/world/threads.rs`): on every schedule of a park and an unpark of one word, no unpark is lost: where the unparker returned the parker is not asleep with no wake coming; where both returned, the park took the token and the word is `EMPTY`, or it timed out without one and the token waits in the word; and a park with no time limit returns only with a token. The statement of `no_unpark_is_lost` (Tests/ThreadsPark.lean), run on drawn schedules. Its control is `the_oracle_catches_a_lost_wakeup_in_a_drawn_schedule`.
  Controls: `a_lost_wakeup_in_a_drawn_schedule`.

### blaze-data

- **`property_pointer_round_trip_and_merge_patch_null_deletion`** *tested* (`crates/blaze-data/src/pointer.rs`): escaping any map key into an RFC 6901 JSON Pointer round-trips through set and get with exact unescape order, and RFC 7396 null merge patches always delete the targeted key without disturbing siblings.
  Controls: `unescape_order_bug`.

### blaze-ecs

- **`property_world_matches_reference_model_and_bijection`** *tested* (`crates/blaze-ecs/src/tests.rs`): any sequence of spawns, despawns, component sets/removals, exclusive `ChildOf` reparenting, and `IsA` inheritance links preserves exact entity liveness, direct and inherited component values, `ChildOf` exclusivity, and table-row bijection against the reference model.
  Controls: `stale_entity_row_update`.

### blaze-engine

- **`reused_child_slots_up_to_64_handle_concurrent_spawns_late_answers_and_churn`** *simulated* (`crates/blaze-engine/src/code_pool_relay_sim.rs`): up to 64 bounded child slots reused across sequential & concurrent incarnations with interleaved in-flight makes, early exits, and `Late` timeouts never fail with `ExitedChild`, never leak slots, and deliver every live child's exact serial answer.
  Controls: `missing_reopen_on_slot_reuse`.
- **`a_crash_at_any_point_of_a_write_leaves_the_last_committed_answer_whole`** *simulated* (`crates/blaze-engine/src/pages_sim.rs`): a crash at any point of a page-backed answer write leaves the last committed answer whole, pins every live page, and never trusts a segment proof from an earlier boot.
  Controls: `pages_not_pinned`, `the_boot_ignored`.

### blaze-fetch

- **`remote_cas_256_seed_workspace_streaming_and_pipelined_dst`** *tested* (`crates/blaze-fetch/src/remote_cas.rs`): across 256 deterministic seeds of a 10,000-record workspace with 5..=20-key PR edits, the streaming Remote CAS core guarantees 0% Bloom false negatives, monotone join-semilattice union laws, strict PublicOss/OrgPrivate isolation, overlapped boot+pull+ compile+background-push execution, >98% fewer bytes transferred than full-store tarballs, and zero leaked allocations.
  Controls: `remote_cas_skip_record_digest_check`, `remote_cas_leak_private_key_to_public_cdn`, `remote_cas_skip_bloom_delta_filter`, `remote_cas_skip_bloom_trailer_verify`.
- **`stream_exec_256_seed_dst`** *tested* (`crates/blaze-fetch/src/stream_exec.rs`): Across 256 randomized monorepo streaming schedules with chunk reorderings, cold lazy-slot faults, local-store pre-population, and tampering: (a) `LaunchMainNow` NEVER fires before verified header + 100% of `StartupSpine` chunks are Merkle-verified and mapped; (b) ZERO unverified chunks are ever mapped; (c) Every faulted lazy slot resolves via sequential stream or deduplicated `PriorityRangeFetch`; (d) Monorepo sibling bytes downloaded == 0; (e) `Counting::assert_empty()` holds on every seed.
  Controls: `stream_exec_skip_merkle_proof_check`, `stream_exec_launch_before_startup_spine_complete`, `stream_exec_download_sibling_monorepo_packages`, `stream_exec_skip_header_attestation_check`.
- **`auth_required_sparse_index_attaches_authorization_and_catches_dropped_auth`** *tested* (`crates/blaze-fetch/src/tests/auth.rs`): authenticated sparse-index batches attach `Authorization` whenever credentials are required or configured for a private registry, redact secrets in Debug/errors, and surface typed `IndexWhy::Unauthorized` naming the registry and credential source on HTTP 401.
  Controls: `dropped_sparse_index_authorization`, `dropped_crate_fetch_authorization`.
- **`auth_required_crate_fetch_attaches_authorization_and_catches_dropped_auth`** *tested* (`crates/blaze-fetch/src/tests/auth.rs`): authenticated `.crate` downloads expand the registry's `dl` template, attach `Authorization` via `drive::step` -> `FetchIo::send`, never broadcast private hashes to LAN peers, store identical content-addressed records, and report secret-free `UnauthorizedInfo` on HTTP 401.
  Controls: `dropped_sparse_index_authorization`, `dropped_crate_fetch_authorization`.
- **`the_index_reads_each_file_once_cold_and_downloads_nothing_warm`** *tested* (`crates/blaze-fetch/src/tests/index.rs`): the sparse-index machine reads each crate index once cold, sends cached validators when warm, and downloads nothing when unchanged. A clean machine passes 300 cases; a failure prints the oracle's words and the tape, e.g. "asked again: se/rd/serde asked 2 times, not 1".
  Controls: `a_request_sent_without_its_validator`.
- **`a_fetch_stores_only_verified_records_and_ends_whatever_the_origin_does`** *tested* (`crates/blaze-fetch/src/tests/sim.rs`): a fetch stores only checksum- and path-verified records within allocation bounds, never trusts an unverified commit or wire size, and terminates under any origin fault or crash.
  Controls: `a_pack_stored_before_its_checksum`, `an_entry_outside_its_folder`, `a_commit_taken_from_the_server`, `a_size_from_the_wire_allocated_unchecked`, `a_dropped_submodule`.

### blaze-formal

- **`dst_256_octagon_galois_soundness_and_widening`** *tested* (`crates/blaze-formal/src/tests.rs`): for every random state and octagonal transfer sequence, concrete execution stays inside `gamma(oct)`, every closed octagon satisfies tight strengthening, and every emitted `BoundsCheckElidedProof` holds concretely.
  Controls: `all_four_planted_formal_bugs`.
- **`dst_256_sct_termination_soundness`** *tested* (`crates/blaze-formal/src/tests.rs`): every call graph accepted by `verify_termination` terminates on adversarial concrete non-negative integer executions.
  Controls: `all_four_planted_formal_bugs`.
- **`the_oracle_catches_all_four_planted_formal_bugs`** *tested* (`crates/blaze-formal/src/tests.rs`): every planted bug (skipped Octagon strengthening, skipped SCT idempotent check, skipped TV UB check, skipped Rely-Guarantee inclusion) is caught by the verification oracle while the clean `NoPlant` build passes all 256 seeds.
  Controls: `all_four_planted_formal_bugs`.

### blaze-git

- **`run_slab_roundtrip_and_corruption`** *tested* (`crates/blaze-git/src/engine_tests.rs`): every object written into a `BGOB` slab (Raw or AutoZstd) and indexed by `BGIX` round-trips byte-for-byte with CRC-32 protection, and any single-byte corruption is refused.
  Controls: `skip_slab_crc_check`, `skip_three_way_conflict`, `skip_cas_old_oid_check`, `corrupt_pack_trailer`.
- **`run_blob_merge_oracle`** *tested* (`crates/blaze-git/src/engine_tests.rs`): non-overlapping edits merge cleanly and commute; overlapping differing edits ALWAYS report a conflict with markers.
  Controls: `skip_slab_crc_check`, `skip_three_way_conflict`, `skip_cas_old_oid_check`, `corrupt_pack_trailer`.
- **`run_bijective_dag_roundtrip`** *tested* (`crates/blaze-git/src/merkle_tests.rs`): every Git DAG (blobs, nested trees with tricky Git sort pairs `a`/`a-b`/`a/x`, executables, symlinks, submodules, merge commits, signed/extra-header commits, annotated tags) survives PACK v2 -> 2-pass `DualObjectStore` ingest -> `MerkleVfs` edits + linear `VfsTx` signed commits -> zero-rehash PACK v2 export with exact SHA-1 bijection, canonical Git tree ordering, verbatim commit/tag headers, and Blaze `FILE_DOMAIN` leaf BLAKE3 equality.
  Controls: `wrong_tree_sort_order`, `drop_commit_extra_headers`, `skip_sha1_recompute_on_tree_edit`, `skip_diff_when_mode_changed`, `skip_wal_crc_check`, `update_superblock_before_wal_sync`.
- **`run_wal_crash_recovery_dst`** *tested* (`crates/blaze-git/src/merkle_tests.rs`): crashing and tearing unsynced bytes at any boundary between `BGWL` v1 WAL appends, `BGWS` v1 atomic superblock flips, and `BGOB` v2 / `BGIX` v2 compactions ALWAYS recovers cleanly to either the exact pre-op or post-op state with zero corrupt/missing objects, and any single-bit corruption inside a committed WAL record is refused by CRC-32.
  Controls: `wrong_tree_sort_order`, `drop_commit_extra_headers`, `skip_sha1_recompute_on_tree_edit`, `skip_diff_when_mode_changed`, `skip_wal_crc_check`, `update_superblock_before_wal_sync`.
- **`worktree_and_index_counts_match_oracle`** *tested* (`crates/blaze-git/src/tests.rs`): racy edits, deletions, staged changes, and conflicts are counted identically to the reference construction across random working-tree states.
  Controls: `skip_merge_second_parent`, `skip_racy_hash_check`, `skip_conflict_count`, `skip_staged_diff`, `ignore_negation`.

### blaze-h2

- **`back_to_back_delivers_every_byte_once`** *tested* (`crates/blaze-h2/src/tests/conn_props.rs`): back-to-back HTTP/2 connections deliver every request and response body byte exactly once and in order under arbitrary framing and chunk splits while keeping all flow-control windows valid.
  Controls: `a_window_update_on_the_wrong_stream`.
- **`round_trip_is_the_identity`** *tested* (`crates/blaze-h2/src/tests/hpack_props.rs`): HPACK encode followed by decode is the identity across arbitrary header lists and dynamic table resizes, and encoder and decoder dynamic tables stay identical after every block.
  Controls: `an_eviction_off_by_one`.

### blaze-hex

- **`property_round_trip`** *tested* (`crates/blaze-hex/src/tests.rs`): encoding matches `{:02x}` and decoding reads it back, in either case.
  Controls: `swapped_nibbles`.

### blaze-http

- **`every_request_ends_once_by_its_deadline_with_the_servers_bytes`** *simulated* (`crates/blaze-http/src/driver/tests.rs`): every request ends in exactly one outcome, within its deadline on the virtual clock; one the server answered and that is done delivers exactly the bytes the server sent; with no fault drawn, every answered request is done and the one never answered fails by its timeout.
  Controls: `a_dropped_completion`, `a_deadline_never_armed`, `a_wake_lost_while_the_driver_is_parked`, `a_request_timed_from_a_clock_set_before_the_wait`, `a_wait_with_no_deadline`.
- **`a_request_asked_after_a_long_wait_is_timed_from_its_start`** *simulated* (`crates/blaze-http/src/driver/tests.rs`): a request is timed from the step that starts it, wherever the client's clock stood when it was asked. Here the driver's clock moves past a whole timeout with no step of the loop's (as `serve`'s thread waits to a deadline, then reads its inbox), then a request is asked of a port nothing listens on: it ends at once in the refused connect, naming the address, the port and the step, and never in a timeout spent before it began. This is the registry client's test on Linux (`requests_reuse_a_pooled_connection_and_a_ refused_one_says_where`), which failed with "no answer ... in 10s" when the driver's thread slept to its old deadline: `Loop::ask` started the request on the client's clock as the last step left it, so it was late by the whole wait. The control is the same run with the start moved back into `Loop::ask`: the request then ends in `Kind::NoAnswer` at its first step.
  Controls: `a_dropped_completion`, `a_deadline_never_armed`, `a_wake_lost_while_the_driver_is_parked`, `a_request_timed_from_a_clock_set_before_the_wait`, `a_wait_with_no_deadline`.
- **`every_request_posted_to_serve_ends_by_its_timeout_wherever_its_wake_lands`** *simulated* (`crates/blaze-http/src/driver/tests.rs`): every request posted to `serve`'s inbox at virtual time t, with a wake of its driver, ends by t plus its timeout, with the server's bytes or the refusal of its connect, whatever the seed places each wake at (before the poll looks, between its look and its park, or while it is parked) and however long the loop was idle before it. `serve` runs as on its thread, on the simulation's waker (`blaze_core::sim::Sim::give_wakers`), the server a second process on the machine.
  Controls: `a_dropped_completion`, `a_deadline_never_armed`, `a_wake_lost_while_the_driver_is_parked`, `a_request_timed_from_a_clock_set_before_the_wait`, `a_wait_with_no_deadline`.
- **`every_stream_ends_once_by_its_bound_with_the_servers_bytes`** *simulated* (`crates/blaze-http/src/h3/driver/tests.rs`): every stream the client opens ends exactly once, within its bound on the virtual clock, finished with exactly the bytes the server sent on it, whether the network is clean or loses, duplicates and reorders datagrams.
  Controls: `a_dropped_completion`, `a_deadline_never_armed`.
- **`a_stream_is_acknowledged_once_the_peer_has_its_fin_and_never_before`** *tested* (`crates/blaze-http/src/h3/tests.rs`): a finished stream's [`Event::StreamAcked`] comes exactly once, after its [`Event::StreamSent`], only once the peer's endpoint has read every byte of it and its FIN and its acknowledgement came back: never while the bytes are still here or the peer's acknowledgement is not.
  Controls: `an_ack_told_at_sent`.
- **`requests_over_a_lossy_network_end_once_with_their_bytes`** *simulated* (`crates/blaze-http/src/h3/tests/requests.rs`): every completed read returns exactly the asked bytes of the asked object, and no request is handed a byte past what it asked; every request ends in exactly one outcome, within its deadline on the virtual clock; and no request other than a GET or a HEAD is ever carried in early data.
  Controls: `a_body_delivered_past_its_asked_length`, `a_request_left_without_an_outcome_when_its_connection_closes`, `a_non_idempotent_request_sent_early`.

### blaze-keyed

- **`the_driver_builds_what_a_fresh_build_builds`** *simulated* (`crates/blaze-keyed/src/tests.rs`): under `RecordsOnly`, for any edits, restarts and kills in any order of the host's answers, every unit's manifest a finished request names holds what a from-scratch build by value makes, the store holds all it names, no check follows a proof, at most `max(workers, 1)` tasks run, and a request after an answer with no edit is certified.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`a_resident_driver_builds_what_a_fresh_build_builds`** *simulated* (`crates/blaze-keyed/src/tests.rs`): the same under `Resident`, a memo kept across requests of one process.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`audit_never_faults_without_a_plant`** *simulated* (`crates/blaze-keyed/src/tests.rs`): `Audit`, which redoes every hit and compares bytes, never faults without a plant: every record found at an address is the one its work makes again.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`the_driver_refuses_a_fact_a_body_may_not_make`** *simulated* (`crates/blaze-keyed/src/tests.rs`): a body that makes a fact it may not make (a row of its unit's surface) fails the request by name, never has the row dropped. Control: the planted body is refused as `NotMade`.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`an_item_the_surface_does_not_name_gets_no_body_task`** *simulated* (`crates/blaze-keyed/src/tests.rs`): a keyed item its surface does not name (text only an unused arm reaches) gets no body task, and its unit is checked clean with it filed silent, cold, after an edit of it (its key moves, so it is examined again) and after an edit of a neighbour in its file. Control: the driver asks a body of every keyed item, and the host is asked the one the front end does not have.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`the_oracle_catches_a_demanded_makers_fact_answered_absent`** *simulated* (`crates/blaze-keyed/src/tests.rs`): a reader of a fact a unit not asked makes is answered its maker's value, the maker demanded (and a maker it reads, demanded in turn), and that unit's manifest files no made row. Control: the driver demands no maker, and unit 2's const read unit 1's as `absent`: not what a fresh build files.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`the_oracle_catches_a_demanded_makers_rows_filed_in_its_unit`** *simulated* (`crates/blaze-keyed/src/tests.rs`): going from asked to not asked files the made table a fresh build without bodies files, empty, never the last manifest's rows (the stale rows of the failing tape: `REQUEST`, unit 1 not asked, `REQUEST`). Control: the driver keeps the last rows of a maker the unit no longer checks, a demanded maker's rows filed in its unit's manifest.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`the_oracle_catches_a_run_before_its_units_lookups`** *simulated* (`crates/blaze-keyed/src/tests.rs`): an item whose lookups missed runs only once no item of its unit is looking up, so the runs and their answers are the same whether the store answers late or a resident memo at once. The tape is the one `resident_refines_records_only` shrank to: unit 1 not asked (its const, demanded by unit 2, run and kept in the resident memo), then asked: none of its items has a shape but the const's, whose record a lookup finds; item 2 reads it. Control: a run starts while a lookup is in flight, item 2 runs before the const is found under records-only (and is redone), after it under the resident memo.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`the_oracle_catches_a_cold_run_before_the_request_is_quiet`** *simulated* (`crates/blaze-keyed/src/tests.rs`): a cold run waits for the request to be quiet, so whether a maker it reads was settled first does not depend on answer order. Two cases: - Within a unit, the ops `resident_refines_records_only` shrank to at seed 12 (before unit 3 was added): units 0 and 1 not asked (unit 2's reader demands unit 1's const, which demands unit 0's), then unit 1 asked: its const's record is found, its probe gated on unit 0's const (maker rows read, then the demanded lookup); item 2 reads the const. - Across units, the case the hold per unit left open: unit 0 not asked, its const read by units 1 and 3, which are examined at once. Unit 1's const is edited and undone, so the last request demands unit 0's const for it (its dictionary's row, its last shape); unit 3 was not asked the request before, so its dictionary names no made row and gates nothing, and its const, edited to a body never built, is cold: it reads unit 0's const as `absent` or its value by whether unit 1's demand settled first. Control: the held runs start whenever nothing is ready, effects still out: under records-only the reader runs before the maker settles (and is redone), under the resident memo after.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`a_wave_that_never_starts_ends_stalled`** *simulated* (`crates/blaze-keyed/src/tests.rs`): a driver that stops making progress ends with a typed outcome, never a hang. Control: the wave never starts, so the first request's held runs wait forever; the driver's stall bound ends it `Stalled`, which the oracle refuses by name.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`programs_build_what_a_fresh_build_builds`** *simulated* (`crates/blaze-keyed/src/tests.rs`): with both programs built, for any edits (bodies, signatures, layouts, late reads, bodies not asked), restarts and kills in any order of the host's answers, under either memo, every program's kept manifest a finished request names holds the rows a from-scratch build makes (instance, item, plan address and result, code, callees), the store holds each plan and code it names, every read it keeps is true now, and the linker's state is the image of the fresh rows; and a request after an answer with no edit is certified.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`a_failure_stops_only_what_depends_on_it`** *simulated* (`crates/blaze-keyed/src/tests.rs`): a failed task fails what depends on it and nothing else; every independent task goes on, and the request's end carries every failure. Control: the first failure ends the request.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`a_comment_edit_runs_span_tasks_and_one_link_and_no_plan_or_code`** *simulated* (`crates/blaze-keyed/src/tests.rs`): a comment edit costs its owners' span tasks and one link step, and nothing of a plan or code. Control: code keyed by its item's line, so the edit reruns it.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`an_address_is_its_key_and_its_answers`** *simulated* (`crates/blaze-keyed/src/tests.rs`): a record's address is its key and the answers to its shape: equal answers give the address back (an undo), a moved answer or an added read gives another.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`a_fact_routes_by_its_owner_and_kind`** *simulated* (`crates/blaze-keyed/src/tests.rs`): every fact id routes to the one table that answers it, from its bytes.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`a_segment_ref_round_trips`** *simulated* (`crates/blaze-keyed/src/tests.rs`): a segment reference [`crate::store::SegmentRef::new`] made decodes from its row to itself; a row of another length, with its padding not zero, or naming an index off [`crate::store::ALIGN`], is refused.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`a_statement_round_trips`** *simulated* (`crates/blaze-keyed/src/tests.rs`): a statement decodes from its 200 bytes to itself; bytes cut short or extended, a tier byte that names no tier, or padding not zero, are refused.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.
- **`an_untrusted_machine_files_everything_locally`** *simulated* (`crates/blaze-keyed/src/tests.rs`): on a machine that is no trusted writer every package is filed in the machine's own namespace, whatever its origin: a fully local private build names no shared namespace. On a trusted writer, registry and toolchain packages are public and the rest the organisation's.
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.

### blaze-kit

- **`timer_wheel_matches_a_list_of_deadlines`** *tested* (`crates/blaze-kit/src/tests/heaps.rs`): every timer fired by the wheel matches a plain list of deadlines, with no missed or late cascade and zero leaked slots.
  Controls: `a_cascade_that_skips_slots`.

### blaze-launch

- **`no_schedule_breaks_what_observe_promises`** *simulated* (`crates/blaze-launch/src/tests/observe.rs`): under every interleaving of the control thread and program threads, observe stubs keep observed slots on their stubs, publish body words before stubs, and never execute stale or inlined observed callees.
  Controls: `a_publish_that_moves_an_observed_slot_off_its_stub`, `a_publish_that_skips_the_body_word`, `skip_deopt_when_an_inlined_callee_is_observed`, `promoting_while_an_inlined_callee_is_observed`.
- **`every_record_is_deterministic_cbor_and_reads_back`** *tested* (`crates/blaze-launch/src/tests/record.rs`): a record is written as one item in the core deterministic encoding (so one record has one encoding, and its hash is its id), and reads back as the record it was; any cut of it is refused, never read as a shorter record.
  Controls: `a_record_of_another_layout_and_an_index_past_its_list`.
- **`no_schedule_breaks_what_the_core_promises`** *simulated* (`crates/blaze-launch/src/tests/sim.rs`): under any schedule of the control thread's stores against the threads' calls, reports, births and ends, no thread is ever in freed code, no word leads to code that was not written or bound, no thread sees an edit's functions new and then old, an abort changes no word, no offset is handed out twice, no page with live code is given back, and once every thread has left all code everything unlinked is freed.
  Controls: `an_edit_stored_without_its_gate`, `an_epoch_published_before_the_unlinking_stores`, `a_batch_freed_before_its_threads_cleared_it`, `a_return_address_at_a_bodys_end_taken_for_outside_it`.
- **`every_message_is_deterministic_cbor_and_reads_back`** *tested* (`crates/blaze-launch/src/tests/wire.rs`): every message is written as one frame whose item is in the core deterministic encoding (so one message has one encoding), and reads back, with its id, as the message it was; two frames on one stream split where the first ends.
  Controls: `a_longer_head_and_keys_out_of_order`.
- **`a_hello_round_trips_with_and_without_what_it_holds`** *tested* (`crates/blaze-launch/src/tests/wire.rs`): a `Hello` reads back as itself with a start image's check word and without one, running or not, in the deterministic encoding, its seven keys in the order of their encodings. The control: a check word of 31 bytes is refused by name, never read as `None`.
  Controls: `a_longer_head_and_keys_out_of_order`.
- **`a_hello_of_five_fields_holds_nothing_and_is_not_running`** *tested* (`crates/blaze-launch/src/tests/wire.rs`): a `Hello` of the five fields a launcher said before `holds` and `running` is read as holding nothing and not running, so a daemon answers it as it answered every launcher before. The control: a map of 6 is neither, and is refused.
  Controls: `a_longer_head_and_keys_out_of_order`.

### blaze-launch-rt

- **`a_static_is_placed_before_the_record_that_names_it`** *simulated* (`crates/blaze-launch-rt/src/run_mode/statics_tests.rs`): statics, writable data, vtables, and thread-local descriptors are placed and initialized with valid addresses and function words before any record that names them. Steps 1 and 2: `S` (plain bytes) and `T` (its value `S`'s address, its own byte 8's, and `f`'s thunk) are placed before `f`, together; `f`'s load reads `S`'s word; each word of `T` holds what it names. Controls: `f` published with no `Data` is refused naming `S`; the same static sent twice is refused. Prints "run mode: 2 statics placed before the record naming them; its load reads S's word; T holds S, itself and f; 2 controls refused".
  Controls: `a_wrong_instance_and_a_zero_function_word`.
- **`mpsc_ring_delivers_whole_events_with_exact_drop_accounting`** *tested* (`crates/blaze-launch-rt/src/telemetry.rs`): the lock-free MPSC telemetry ring delivers whole events without tearing or out-of-turn reads and accounts for every dropped event exactly.
  Controls: `skip_turn_check`.

### blaze-machine

- **`durable_journal_hibernate_drop_restore_replay_matches_uninterrupted_run`** *tested* (`crates/blaze-machine/src/durable.rs`): running a `#![blaze::sans_io]` Machine for N steps, serializing its `DurableJournal` to canonical CBOR, dropping the machine completely (scale-to-zero / crash), restoring from bytes, replaying via `DurableReplayHandler`, and continuing to completion produces bit-for-bit identical output AND identical final CBOR journal bytes to an uninterrupted run — with zero duplicate calls to the live handler for steps `0..N`.
  Controls: `corrupted_journal_bytes_and_planted_bugs`.
- **`run_task_frame_dma_dst`** *tested* (`crates/blaze-machine/src/tests/task_frame.rs`): a `TaskFrame` arena is NEVER reset while any submitted or cancelled DMA buffer remains in flight; once every `DmaTicket` drains, reset succeeds cleanly.
  Controls: `frame_reset_with_in_flight_dma`.

### blaze-mem

- **`chunk_bump_dst_zero_leaks_zero_uaf_and_immediate_reclaim`** *tested* (`crates/blaze-mem/src/chunk_bump.rs`): under randomized alloc/dealloc/grow/shrink sequences across ZST, small, medium, and oversized layouts, `ChunkBump` preserves every live byte with zero overlap, zero UAF, zero leaks, and immediate 2 MiB chunk reclamation when drained.
  Controls: `skipped_sub_chunk_reclaim`.
- **`frames_after_a_build_hold_at_most_the_warm_shelf_a_worker`** *tested* (`crates/blaze-mem/src/tests.rs`): once a build's tasks have all ended, the frame memory each of its worker threads still holds is at most [`frame::WARM`], whatever the tasks held, however they nested and in whatever order they ran; nothing else of the frames outlives them. What does outlive a build is a named owner's (here a [`Frame`] of the test's, standing for a cache), and its bytes are its own count, unchanged by the tasks. A build-shaped run: four workers, each a seeded sequence of tasks of the sizes a build's are, nested up to three deep, then one of twice the bound. The control: the same reading sees the memory while it is held (each worker's measured peak is at least its largest task's scratch, far past the bound), so a bound that holds after is not a reading that sees nothing. The directed case: twelve tasks nested, each holding a span of 8 MiB at once, more spans than a shelf keeps and 96 MiB together; the thread still ends within the bound.
  Controls: `a_shelf_that_keeps_what_its_task_held`.

### blaze-pg

- **`every_round_ends_once_with_its_own_rows`** *tested* (`crates/blaze-pg/src/tests/sim.rs`): every prepare and query the connection took ends in exactly one outcome (`Prepared` or `PrepareFailed`; `Done` or `Failed`); a round whose whole answer arrived ends as the server answered it, a query with exactly its own rows in order (so after a failed round the next one's rows are its own); a round not answered whole fails, with only a prefix of its own rows; a statement whose description differs is never executed: the scripted server sees no `Bind` for it, and a query on it, or on one still preparing, is refused by name; nothing is said after `Close`, which an honest server causes only by closing or by a deadline passing; and no round outlives its deadline. `BLAZE_SIM_SEEDS` runs it over more seeds.
  Controls: `a_core_that_does_not_skip_to_ready`.

### blaze-proc-macro

- **`a_crash_or_failure_anywhere_keeps_each_record_whole_or_absent`** *simulated* (`crates/blaze-proc-macro/src/record_tests.rs`): after any crash or I/O failure during proc-macro expansion persistence, every record read back is whole and sealed or absent.
  Controls: `a_read_that_skips_the_seal`.
- **`a_crash_or_failure_anywhere_keeps_each_table_whole_or_absent`** *tested* (`crates/blaze-proc-macro/src/table_tests.rs`): under power cuts, failures, and concurrent writers, every opened proc-macro results table is sealed and whole or absent, and never published before its bytes are whole.
  Controls: `a_read_that_skips_the_tables_seal`, `a_name_given_before_the_bytes_are_whole`.

### blaze-regex

- **`property_literals_match_substring_search_and_split_reconstructs`** *tested* (`crates/blaze-regex/src/tests.rs`): compiled literal patterns match substring search and split reconstructs the exact input.
  Controls: `inverted_greediness`, `ignored_case_flag`.

### blaze-remote

- **`published_records_are_true_bytes_or_typed_refusals_in_three_waves`** *tested* (`crates/blaze-remote/src/published/tests.rs`): published remote reads return only verified true bytes of public settled records or typed refusals within configured index limits.
  Controls: `a_second_range_answered_unverified`, `a_private_record_admitted`, `an_index_length_taken_past_its_limit`.
- **`the_read_path_answers_true_bytes_or_a_typed_miss_never_wrong_never_a_hang`** *simulated* (`crates/blaze-remote/src/read/tests.rs`): the remote read path verifies head signatures, wire sizes, byte ranges, and payload digests, returning only true bytes or typed misses and never hanging.
  Controls: `a_payload_used_before_its_digest`, `a_head_taken_unsigned`, `a_size_from_the_wire_asked_unchecked`, `a_range_off_by_one`.
- **`a_crash_at_any_step_leaves_the_bucket_readable`** *tested* (`crates/blaze-remote/src/tests.rs`): a crash at any request leaves the bucket readable at its last root, and the next push completes it.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`slow_and_failing_requests_never_break_the_bucket`** *tested* (`crates/blaze-remote/src/tests.rs`): under slow, failing, ambiguous and timed-out requests, a push ends (never retrying), the bucket stays readable, and a later clean push completes it.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`two_pushers_at_once_both_land_or_say_they_lost`** *tested* (`crates/blaze-remote/src/tests.rs`): with compare-and-swap, two pushers at once both land; without it, a pusher whose root lost says so (never success with its run unindexed).
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`a_flipped_byte_in_any_object_is_refused`** *tested* (`crates/blaze-remote/src/tests.rs`): a byte flipped anywhere in any object a pull reads is refused.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`an_unknown_signer_is_refused`** *tested* (`crates/blaze-remote/src/tests.rs`): objects signed by a key no anchor listed are refused.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`a_signature_not_by_its_named_signer_is_refused`** *tested* (`crates/blaze-remote/src/tests.rs`): objects naming a trusted signer but not signed by it are refused; the planted unchecked signature is caught.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`an_organisations_objects_moved_to_public_are_refused`** *tested* (`crates/blaze-remote/src/tests.rs`): an organisation's objects moved under public are refused, though one builder signs for both; the planted unchecked namespace is caught.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`a_private_segment_is_never_pushed_to_public`** *tested* (`crates/blaze-remote/src/tests.rs`): a segment of an organisation's namespace is never pushed to public; the planted privacy hole is caught by the oracle's scan of the bucket.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`a_different_value_under_a_pushed_key_is_refused`** *tested* (`crates/blaze-remote/src/tests.rs`): a second builder's different value under a key already in the bucket is refused before its root moves, naming the key.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`an_index_entry_outside_its_segment_is_refused`** *tested* (`crates/blaze-remote/src/tests.rs`): an index entry places its payload inside its segment's payloads. One that does not cannot be made, and a shard naming one (written by hand) is refused.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`nothing_past_a_limit_can_be_built`** *tested* (`crates/blaze-remote/src/tests.rs`): every limited field is limited by its type, so nothing past a limit can be built, and so nothing built is refused by its own decoder (the failing bundle round trip of round 1: a length of 4 GiB + 1 encoded, then refused). The segment's length and reference are the shared ones (blaze-keyed's store), held to the same bounds.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`rlnc_iblt_bundle_is_pulled_whole_and_checked_once`** *tested* (`crates/blaze-remote/src/tests.rs`): a bundle pulled ahead is every segment it names, each checked once, equal to what was pushed; the store's seam serves those bytes and statements unchanged.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`a_verifier_bound_to_one_namespace_refuses_another`** *tested* (`crates/blaze-remote/src/tests.rs`): a verifier is bound to one namespace. A statement of namespace B, signed by a builder both namespaces trust and naming the segment exactly, is refused by the verifier of namespace A as of another namespace; the verifier of B takes it. The planted unchecked namespace is caught.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`a_find_never_answers_from_a_namespace_not_asked`** *tested* (`crates/blaze-remote/src/tests.rs`): a `Source::find` answer is only ever of the namespace asked. Records pushed to an organisation's namespace are found there, and found nowhere (every slot `None`) when the public namespace is asked, though one builder signs both and the keys are the same.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`no_cache_or_a_disabled_one_contacts_nothing`** *tested* (`crates/blaze-remote/src/tests.rs`): with no cache configured, or the cache disabled, no command makes a bucket and nothing is asked of one.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`a_push_from_a_machine_that_is_not_a_trusted_writer_sends_nothing`** *tested* (`crates/blaze-remote/src/tests.rs`): on a machine that is not a trusted writer (the store's default settings), a push with every cache setting present sends nothing and makes no bucket: its store holds nothing but namespace local, by construction, and the refusal says `trusted_writer` is off. No real or example secret: each value is derived from a constant label.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`sigv4_signs_as_the_algorithm_defines`** *tested* (`crates/blaze-remote/src/tests.rs`): a SigV4 signature is the one the published algorithm gives, recomputed here from its definition (canonical request, string to sign, the four-step key chain) on an independent HMAC-SHA256, itself held to RFC 4231's first case. No real or example secret: the secret is derived from a constant label. And every signed input moves the signature.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`a_large_segment_goes_up_in_parts`** *tested* (`crates/blaze-remote/src/tests.rs`): a segment past the multipart size goes up in parts and lands whole, pulled back byte for byte; the part size lowered by the machine's test-only parameter.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`a_machine_that_is_not_a_trusted_writer_writes_only_local`** *tested* (`crates/blaze-remote/src/tests.rs`): on a machine that is not a trusted writer every record is local, whatever its inputs and whatever organisation is set: a fully local, private build names no shared namespace.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`a_remote_action_is_byte_identical_to_a_local_one`** *tested* (`crates/blaze-remote/src/tests.rs`): an action run remotely, from its batch as sent and only its inputs, makes the same bytes as the same action run locally; a read of anything else is refused.
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.
- **`statements_round_trip`** *tested* (`crates/blaze-remote/src/tests.rs`): a statement signed as a push signs it decodes to itself by the one layout and is taken by its namespace's verifier; a byte flipped anywhere in it is refused, by the layout or by the verifier (every byte of it is bound).
  Controls: `a_root_put_before_its_shards`, `a_root_put_without_its_compare_and_swap`, `a_segment_taken_without_its_digest`.

### blaze-run

- **`a_hot_function_is_tiered_exactly_once`** *tested* (`crates/blaze-run/src/sim/heat_tier.rs`): a hot function is queued for optimization exactly once when its heat reaches the threshold, and an optimized record is used only when its inlined callees still match.
  Controls: `a_function_queued_twice`, `an_optimized_record_trusted_unchecked`.
- **`one_compile_one_answer_and_failures_fail_only_their_callers`** *tested* (`crates/blaze-run/src/sim/parent.rs`): at most one compile per function is in flight, a compile resumes only after all lacking records are ready, and a single compile failure fails only its own callers.
  Controls: `a_second_compile_of_one_function`, `a_run_stopped_by_one_failure`, `a_compile_entered_before_what_it_lacked`.
- **`a_kept_pass_is_exactly_a_pass_a_run_now_would_give`** *simulated* (`crates/blaze-run/src/sim/plan.rs`): see the module's documentation.
  Controls: `candidates_from_the_first_moved_ask_only`, `a_failure_kept_as_a_pass`, `a_run_never_killed`, `fail_fast_starting_more_tests`.
- **`fail_fast_stops_starting_queued_tests_and_lets_inflight_finish`** *simulated* (`crates/blaze-run/src/sim/plan.rs`): under `--fail-fast`, once any test fails (panic or signal), zero additional queued tests are started while already in-flight tests finish cleanly; under `--no-fail-fast` (default, Rule 20), all sibling tests still run.
  Controls: `candidates_from_the_first_moved_ask_only`, `a_failure_kept_as_a_pass`, `a_run_never_killed`, `fail_fast_starting_more_tests`.
- **`a_sampled_hot_function_is_promoted_once_into_the_hot_region`** *simulated* (`crates/blaze-run/src/sim/promote.rs`): a sampled hot slot is promoted into the hot region at most once, with aligned non-overlapping placement inside the region. Prints `test sim::promote::a_sampled_hot_function_is_promoted_once_into_the_hot_region ... ok`.
  Controls: `a_slot_promoted_twice`.
- **`a_read_never_lists_a_dead_run`** *tested* (`crates/blaze-run/src/sim/registry.rs`): reading the run registry never lists a dead process's run even under PID reuse.
  Controls: `a_pid_taken_for_its_run`.
- **`no_schedule_reaches_unplaced_or_freed_code_or_loses_a_store`** *tested* (`crates/blaze-run/src/sim/slots.rs`): under any interleaving of control-thread writes and running threads, no call reaches unplaced or freed code and no publish overwrites an active stub.
  Controls: `a_body_freed_early`, `a_word_stored_before_its_code`, `a_publish_stored_over_a_stub`.
- **`a_toggle_changes_only_the_hooks_and_compiles_nothing`** *tested* (`crates/blaze-run/src/sim/toggle.rs`): toggling hooks compiles and looks up nothing and leaves every slot's active hooks equal to the exact set currently turned on.
  Controls: `a_slot_left_hooked_after_off`.
- **`each_row_ends_once_with_the_result_its_child_gives`** *simulated* (`crates/blaze-run/src/sim/zygote.rs`): every test row finishes once with its child's verified report digest or typed non-pass outcome, never counting a killed or corrupt child as passed.
  Controls: `a_report_taken_without_its_digest`, `a_killed_child_counted_as_passed`.

### blaze-sfi-verify

- **`adversarial_dst_256_seeds_rejects_100_percent_of_attacks`** *proved* (`tools/lean/BlazeAarch64/BinaryVerifier.lean`) (`crates/blaze-sfi-verify/src/lib.rs`): `verifyAarch64Blob_sound` — across 256 deterministic seeds, valid SFI blobs pass under all policies, and EVERY SINGLE adversarial mutation (SVC, MRS, MSR SPSel, unmasked LDR/STR, unguarded BLR, BR, BL, non-LR RET, missing BTI c, missing MSR SSBS #0, missing CSDB, guard-interior branch, unmetered loop, pinned ABI reg clobber, unchecked x27 write) is rejected loudly with the exact typed error!
  Controls: `empty_and_out_of_bounds_blobs`.

### blaze-sim

- **`every_draw_is_calm_on_the_calm_tape`** *tested* (`crates/blaze-sim/src/draw/tests.rs`): on the calm tape every draw here gives its simplest value: `bool` false, `option` `None`, `one_of` the first item, `array` zeros, `bytes` the least size of zeros, `char` a space, `text` the least size of spaces, `text_from` the least size of the alphabet's first letter, every float 0.0 or its range's start, `u128` and `i128` 0, `weighted` the first alternative with a weight, `btree_map` the least size (keys and values calm).
  Controls: `an_option_that_is_some_when_calm`, `a_draw_that_reads_outside_its_tape`, `a_finite_draw_that_lets_nan_through`, `a_range_draw_that_never_reaches_its_end`.
- **`every_draw_replays`** *tested* (`crates/blaze-sim/src/draw/tests.rs`): every draw replays: a mix of them on a recorded seeded tape, run again on `Tape::replay` of its record, gives equal results (floats by bits) and the same choices, with nothing clamped and nothing unused.
  Controls: `an_option_that_is_some_when_calm`, `a_draw_that_reads_outside_its_tape`, `a_finite_draw_that_lets_nan_through`, `a_range_draw_that_never_reaches_its_end`.
- **`floats_stay_finite_and_in_range`** *tested* (`crates/blaze-sim/src/draw/tests.rs`): `f64_finite` and `f32_finite` are finite, and `f64_in` and `f32_in` stay in their range (any finite one) and reach both ends within 2,000 seeded draws.
  Controls: `an_option_that_is_some_when_calm`, `a_draw_that_reads_outside_its_tape`, `a_finite_draw_that_lets_nan_through`, `a_range_draw_that_never_reaches_its_end`.
- **`the_draws_keep_their_promises`** *tested* (`crates/blaze-sim/src/edge_text/tests.rs`): with edge-first enabled, every `blaze-sim` generator respects its size, range, UTF-8, and alphabet bounds without leaking characters outside `text_from`'s alphabet. (b) Over drawn sizes, alphabets and ranges, the draws keep their promises with the edges on: `bytes`, `text`, `name` and `text_from` give a size in `sizes` (counted in characters for text); `text_from` only its alphabet's characters; `char` no surrogate; `f64_finite` and `f32_finite` no NaN and no infinity; `f64_in` and `f32_in` a finite value inside the range. Prints nothing of its own; passes as `test edge_text::tests::the_draws_keep_their_promises ... ok`.
  Controls: `a_text_from_leaking_past_its_alphabet`.
- **`calm_delivers_in_the_order_asked`** *simulated* (`crates/blaze-sim/src/flight/tests.rs`): on a calm tape the answers are delivered in the order they were asked.
  Controls: `a_deliver_that_swap_removes`.
- **`dpor_five_independent_threads_explore_one_trace`** *tested* (`crates/blaze-sim/src/formal/tests.rs`): 5 independent threads (naive interleavings = 113,400 for 2 steps each, > 120!) collapse to exactly **1** explored trace under Optimal Source-DPOR with zero leaks.
  Controls: `dpor_planted_lost_update_in_minimal_traces`, `linearizability_planted_stale_read`, `quorum_planted_split_brain_and_byzantine_violations`.
- **`linearizability_concurrent_register_passes_and_proof_audits`** *tested* (`crates/blaze-sim/src/formal/tests.rs`): concurrent atomic register history (including a pending write observed by a concurrent read!) is linearizable and passes independent proof auditing with zero leaks.
  Controls: `dpor_planted_lost_update_in_minimal_traces`, `linearizability_planted_stale_read`, `quorum_planted_split_brain_and_byzantine_violations`.
- **`quorum_majority_grid_and_byzantine_verify`** *tested* (`crates/blaze-sim/src/formal/tests.rs`): majority (`n = 3, 5, 7`), grid (`3x3`, `4x4`), and Byzantine (`n = 4, f = 1`; `n = 7, f = 2`) quorum systems all produce verified proofs with exact minimum overlaps.
  Controls: `dpor_planted_lost_update_in_minimal_traces`, `linearizability_planted_stale_read`, `quorum_planted_split_brain_and_byzantine_violations`.
- **`a_kept_line_reads_back_as_written`** *tested* (`crates/blaze-sim/src/kept/tests.rs`): every kept failure line written by `write_line` round-trips through the kept-file parser as a single line without splitting on its reason text. (b) A property of the engine itself: for drawn test paths, versions, tapes and whys, the line [`write_line`] writes reads back through the file's reader as exactly that line: text -> line -> parse -> tape is the identity (the tape's trailing zeros cut, as a tape's text always is). Prints: `blaze-sim: kept::tests::a_kept_line_reads_back_as_written: 300 cases, <n> choices`
  Controls: `a_why_written_whole`.
- **`linear_passes_on`** *tested* (`crates/blaze-sim/src/scaling/tests.rs`): linear work satisfies `O(N)` scaling on both time and space axes.
  Controls: `planted_quadratic_under_on`, `n_log_n_under_on`, `quadratic_under_onlogn`, `linear_under_ologn`, `linear_space_under_o1`, `zero_to_nonzero_spill`.
- **`a_search_ends_on_the_least_failing_tape`** *tested* (`crates/blaze-sim/src/tests/search.rs`): a search over a body with a known least failing tape ends on exactly that tape.
  Controls: `a_shrinker_that_keeps_a_passing_candidate`, `a_shrinker_that_keeps_a_record_that_is_not_simpler`, `a_verdict_that_depends_on_a_counter`, `a_search_that_reports_the_candidate_as_proposed`, `a_search_that_skips_the_final_run`, `a_simpler_that_counts_trailing_zeros`.
- **`one_configuration_gives_one_verdict`** *tested* (`crates/blaze-sim/src/tests/search.rs`): one configuration gives one verdict (the same search twice gives equal verdicts, for failing and passing bodies).
  Controls: `a_shrinker_that_keeps_a_passing_candidate`, `a_shrinker_that_keeps_a_record_that_is_not_simpler`, `a_verdict_that_depends_on_a_counter`, `a_search_that_reports_the_candidate_as_proposed`, `a_search_that_skips_the_final_run`, `a_simpler_that_counts_trailing_zeros`.
- **`the_least_tape_replays_exactly`** *tested* (`crates/blaze-sim/src/tests/search.rs`): the least tape of a `Verdict::Failed` verdict, given back as `Given.tape`, fails with the same origin and an equal record (replay is exact).
  Controls: `a_shrinker_that_keeps_a_passing_candidate`, `a_shrinker_that_keeps_a_record_that_is_not_simpler`, `a_verdict_that_depends_on_a_counter`, `a_search_that_reports_the_candidate_as_proposed`, `a_search_that_skips_the_final_run`, `a_simpler_that_counts_trailing_zeros`.
- **`a_body_that_reads_outside_its_tape_is_not_a_function`** *tested* (`crates/blaze-sim/src/tests/search.rs`): a body whose failure depends on something outside its tape ends `Verdict::NotAFunction`.
  Controls: `a_shrinker_that_keeps_a_passing_candidate`, `a_shrinker_that_keeps_a_record_that_is_not_simpler`, `a_verdict_that_depends_on_a_counter`, `a_search_that_reports_the_candidate_as_proposed`, `a_search_that_skips_the_final_run`, `a_simpler_that_counts_trailing_zeros`.
- **`simpler_is_a_strict_order_blind_to_trailing_zeros`** *tested* (`crates/blaze-sim/src/tests/search.rs`): `simpler` is irreflexive and transitive on drawn triples, and trailing zeros do not change it.
  Controls: `a_shrinker_that_keeps_a_passing_candidate`, `a_shrinker_that_keeps_a_record_that_is_not_simpler`, `a_verdict_that_depends_on_a_counter`, `a_search_that_reports_the_candidate_as_proposed`, `a_search_that_skips_the_final_run`, `a_simpler_that_counts_trailing_zeros`.
- **`a_recorded_tape_replays_to_itself`** *tested* (`crates/blaze-sim/src/tests/tape.rs`): a recorded tape's values, replayed, give the same results and an equal list of choices, with nothing lowered and nothing left over.
  Controls: `a_one_in_that_draws_at_zero`, `a_shuffle_that_walks_from_the_front`, `a_replay_that_flips_flags`, `a_shuffle_that_swaps_with_its_value`.
- **`the_calm_tape_is_calm_everywhere`** *tested* (`crates/blaze-sim/src/tests/tape.rs`): on the calm tape every method gives its calm answer: 0, the start, false, the first item, zeros, the order left alone, a list of the least size, an integer of 0.
  Controls: `a_one_in_that_draws_at_zero`, `a_shuffle_that_walks_from_the_front`, `a_replay_that_flips_flags`, `a_shuffle_that_swaps_with_its_value`.
- **`print_then_parse_is_the_values_cut`** *tested* (`crates/blaze-sim/src/tests/text.rs`): `parse(print(values))` is `values` with its trailing zeros cut.
  Controls: `a_print_that_writes_a_lone_zero_as_a_run`.

### blaze-solve

- **`canonical_keys_are_equal_exactly_up_to_renaming`** *tested* (`crates/blaze-solve/src/tests/canon_keys.rs`): `Canon::term`'s keys of two terms are equal exactly when the terms are equal up to a one-to-one renaming of their inference variables. Prints `blaze-sim: <this file>:<line>: 400 cases, <n> choices`.
  Controls: `a_canon_not_cleared_between_forms`.

### blaze-spawn

- **`sentry_256_seed_host_variation_determinism_dst`** *tested* (`crates/blaze-spawn/src/sentry_tests.rs`): across 256 deterministic seeds, wildly different simulated hosts (different host timestamps, host PIDs, host inodes, host root paths, and host-shuffled directory orderings) produce bit-for-bit identical guest replies, `ReadLog` digests, output hashes, and RPC replies for every workload.
  Controls: `planted_host_leak`.

### blaze-sql

- **`a_compared_parameter_takes_its_columns_type`** *tested* (`crates/blaze-sql/src/tests/infer.rs`): a parameter compared with a column takes the column's storage and Rust type (its newtype, not the plain type), non-null for `=` and nullable for `is`.
  Controls: `a_parameter_given_the_plain_type`, `a_left_join_that_keeps_non_null`, `a_skipped_placeholder`.
- **`a_left_joins_right_columns_are_nullable`** *tested* (`crates/blaze-sql/src/tests/infer.rs`): every column of a `left join`'s right side is nullable, and the left side's columns keep their own nullability.
  Controls: `a_parameter_given_the_plain_type`, `a_left_join_that_keeps_non_null`, `a_skipped_placeholder`.
- **`placeholders_are_numbered_in_order`** *tested* (`crates/blaze-sql/src/tests/infer.rs`): placeholders are numbered from 1 in the order they first appear, each with one slot; a SQLite list of length n is n `ListItem` slots, a Postgres list one `Array`.
  Controls: `a_parameter_given_the_plain_type`, `a_left_join_that_keeps_non_null`, `a_skipped_placeholder`.
- **`inferring_and_rendering_at_the_bound_use_at_most_the_stack_bound`** *tested* (`crates/blaze-sql/src/tests/infer.rs`): checking (parse and inference) and rendering for each engine a statement at [`crate::parse::MAX_DEPTH`] each use at most [`crate::parse::STACK_MOST`] bytes of stack, as `tests::stack` measures from the recursive functions' `touch` calls. It runs on a 32 MiB thread so a wrong bound fails this test, naming each measurement over it, instead of aborting the process. Prints `name phase bytes bytes_per_level` per measurement.
  Controls: `a_parameter_given_the_plain_type`, `a_left_join_that_keeps_non_null`, `a_skipped_placeholder`.
- **`a_printed_tree_parses_back_to_itself`** *tested* (`crates/blaze-sql/src/tests/syntax.rs`): for every tree of the subset (every statement form and every expression kind, four deep), `same(parse(print(s)), s)`; the reparsed tree prints to the same text; and every name of the reparsed tree has a span that slices the text to the name as written. `BLAZE_SIM_SEEDS=<n>` runs it longer.
  Controls: `a_printer_that_drops_parentheses`.
- **`a_tree_at_the_bound_uses_at_most_stack_most`** *tested* (`crates/blaze-sql/src/tests/syntax.rs`): parsing, printing, reparsing and comparing ([`same`]) each statement at [`MAX_DEPTH`], and each long chain, use at most [`STACK_MOST`] bytes of stack, as the probe in `tests::stack` measures from the recursive functions' `touch` calls. It runs on a 32 MiB thread so a wrong bound fails this test, naming each phase over it, instead of aborting the process. Prints `name phase bytes bytes_per_level` per measurement. Dropping a tree is not measured by the probe (drop glue calls no `touch`); the drops run on the same big thread, so they are exercised but not bounded here.
  Controls: `a_printer_that_drops_parentheses`.

### blaze-sqlite

- **`any_value_binds_and_reads_back_equal`** *tested* (`crates/blaze-sqlite/src/tests/driver.rs`): any `i64`, finite `f64`, string (NUL and all) and byte string, bound and stored in a STRICT table, reads back equal through `column`.
  Controls: `a_truncated_bind`.
- **`a_parameter_is_data_whatever_its_bytes`** *tested* (`crates/blaze-sqlite/src/tests/injection.rs`): whatever bytes a text or blob parameter carries, the statement executed is the one written: after every insert, update, select and delete the table's rows equal a model's that treats each value as data, the table still exists with its schema, and each value read back is byte-equal to the one bound.
  Controls: `a_value_spliced_into_the_text`.

### blaze-std

- **`property_strip_inverts_styled_and_preserves_width`** *tested* (`crates/blaze-std/src/ansi.rs`): stripping ANSI styling recovers the original text and preserves visible width.
  Controls: `unstripped_osc`.
- **`storage_engine_survives_torn_512b_power_cuts`** *tested* (`crates/blaze-std/src/block/storage_tests.rs`): under arbitrary sequences of WAL appends, slab writes, compactions, alternating superblock flips, and mid-operation 512-byte-torn power cuts, recovery always opens a valid superblock, never loses an acknowledged commit or synced WAL record, and never exposes torn or corrupted slab/WAL bytes.
  Controls: `all_four_storage_plants`.
- **`property_prefix_map_longest_match_matches_oracle`** *tested* (`crates/blaze-std/src/cidr.rs`): PrefixMap longest-prefix lookup always matches a linear brute-force scan over all inserted IPv4 and IPv6 prefixes.
  Controls: `short_prefix_override`.
- **`property_random_argv_never_panics_and_double_dash_preserves_tail`** *tested* (`crates/blaze-std/src/cli/mod.rs`): random argv never panics and every token after `--` is preserved verbatim as a positional argument.
  Controls: `broken_double_dash_separator`.
- **`property_next_after_is_strictly_minimal_match`** *tested* (`crates/blaze-std/src/cron.rs`): `next_after` returns the strictly earliest future timestamp matching the schedule under Vixie DOM/DOW semantics.
  Controls: `skipped_dom_dow_or_rule`.
- **`property_aead_round_trip_and_single_bit_tamper_rejection`** *tested* (`crates/blaze-std/src/crypto.rs`): AEAD seal/open round-trips arbitrary plaintext and rejects any single-bit tamper in ciphertext or AAD.
  Controls: `unauthenticated_aad`.
- **`property_csv_round_trip`** *tested* (`crates/blaze-std/src/csv.rs`): CSV formatting and parsing round-trip arbitrary cell values without loss.
  Controls: `unescaped_quotes`.
- **`property_patch_and_text_diffs_round_trip`** *tested* (`crates/blaze-std/src/diff/tests.rs`): unified diff patches and text diffs reconstruct the exact original and target texts.
  Controls: `skipped_no_newline_marker`, `off_by_one_hunk_count`.
- **`property_dns_round_trip_and_fuzz`** *tested* (`crates/blaze-std/src/dns.rs`): Every valid DNS message round-trips losslessly through wire encoding and decoding, and hostile or cyclic-pointer packets are refused without panicking.
  Controls: `pointer_loop_miss`.
- **`property_dotenv_round_trip`** *tested* (`crates/blaze-std/src/dotenv.rs`): dotenv formatting and parsing round-trip arbitrary keys and escaped values without loss.
  Controls: `skipped_escapes`.
- **`multi_fs_256_seed_property_invariants`** *tested* (`crates/blaze-std/src/fs/opts.rs`): across 256 deterministic seeds of random filesystems, block sizes, offsets, and lengths, every planner upholds exact alignment, bounded chunk sizes, Rule-51 read selection, Phase-2 full durability, and zero silent fallbacks.
  Controls: `silent_reflink_fallback`, `partial_sector_trim`, `weak_superblock_sync`, `silent_direct_io_fallback`.
- **`property_escape_round_trip_and_sanitizer_never_leaks_xss`** *tested* (`crates/blaze-std/src/html.rs`): HTML entity escaping round-trips arbitrary UTF-8 and `sanitize_html_in` never emits `<script`, `onerror=`, or `javascript:`.
  Controls: `bypassed_javascript_url_check`.
- **`hw_floor_256_seed_planner_and_rdma_batch_dst`** *tested* (`crates/blaze-std/src/hw.rs`): across 256 deterministic seeds of random workloads, message sizes, block sizes, and hardware profiles: 1. ConnectX-7 selects `RdmaVerbs`, routes `<= rdma_inline_max` to `SendInline` and larger messages to DMA, amortizes `IBV_SEND_SIGNALED` to 1 per doorbell batch, and sets `gpudirect = true` iff both NIC & GPU support GPUDirect RDMA; 2. `BypassPolicy::RequireKernelBypass` never falls back on a non-bypass NIC (Rule 3); 3. `RWF_ATOMIC` strictly enforces `[min, max]`, power-of-2 length, and natural alignment; 4. `NumaPinPlan` matches `nic.numa_node == block.numa_node` with zero cross-socket traffic when colocated and assigns a physical core inside that NUMA socket; 5. Pure-Rust 64 B `NvmeSqe` & 16 B `NvmeCqe` batching round-trips bit-for-bit behind 1 MMIO doorbell write.
  Controls: `rdma_double_signal_and_mmio_split`.
- **`property_lz4_round_trip_and_hostile_bytes_never_panic`** *tested* (`crates/blaze-std/src/lz4.rs`): LZ4 raw blocks and v1.6.4 frames round-trip with verified XXH32 checksums and hostile bytes never panic.
  Controls: `skipped_frame_checksum`.
- **`property_hostile_markdown_obeys_limits_escapes_script_and_strips_ansi`** *tested* (`crates/blaze-std/src/markdown/tests.rs`): hostile markdown respects depth/size limits, escapes HTML script tags, and strips ANSI escapes.
  Controls: `unescaped_html_script_tag`.
- **`property_base32_round_trip`** *tested* (`crates/blaze-std/src/otp.rs`): RFC 4648 and Crockford Base32 encoding and decoding round-trip arbitrary byte slices.
  Controls: `missing_msb_mask`.
- **`property_pem_round_trip`** *tested* (`crates/blaze-std/src/otp.rs`): RFC 7468 PEM armor encoding and parsing round-trip arbitrary DER payloads and valid labels.
  Controls: `missing_msb_mask`.
- **`property_totp_generate_and_verify`** *tested* (`crates/blaze-std/src/otp.rs`): TOTP codes generated by `totp` verify within any covering skew window and respect RFC 4226 dynamic truncation.
  Controls: `missing_msb_mask`.
- **`property_query_round_trip`** *tested* (`crates/blaze-std/src/query.rs`): `format_query_in` and `parse_query_in` round-trip arbitrary key/value pairs including spaces encoded as `+`.
  Controls: `missing_plus_to_space`, `skipped_boundary_collision_check`.
- **`property_gcra_window_bound_and_exact_retry`** *tested* (`crates/blaze-std/src/rate.rs`): GCRA never admits more than burst plus floor(window / emission_interval) requests over any non-decreasing timestamp sequence, and retrying a limited request at now + retry_after_ns always succeeds.
  Controls: `gcra_burst_overflow`.
- **`property_router_matches_linear_oracle`** *tested* (`crates/blaze-std/src/router.rs`): iterative trie routing matches the linear brute-force static-over-param-over-wildcard precedence oracle on every route table and request path.
  Controls: `wrong_precedence`.
- **`property_snappy_round_trip_and_hostile_bytes_never_panic`** *tested* (`crates/blaze-std/src/snappy.rs`): Snappy raw blocks and framed streams round-trip with verified masked CRC-32C and hostile bytes never panic.
  Controls: `skipped_crc32c`.
- **`property_sse_chunked_round_trip`** *tested* (`crates/blaze-std/src/sse.rs`): chunked SSE parsing matches whole-buffer parsing and strips leading event field spaces.
  Controls: `missing_space_strip`.
- **`property_natural_cmp_strict_total_order`** *tested* (`crates/blaze-std/src/strx.rs`): `natural_cmp` is a strict total order (reflexive, antisymmetric, transitive) and orders embedded decimal integers numerically.
  Controls: `lexicographic_digit_bug`.
- **`property_truncate_width_respects_bound`** *tested* (`crates/blaze-std/src/strx.rs`): `truncate_width_in` always produces a string with `visible_width <= max_width` and closes any ANSI style emitted before truncating.
  Controls: `lexicographic_digit_bug`.
- **`property_wrap_ansi_matches_plain_and_respects_width`** *tested* (`crates/blaze-std/src/table.rs`): ANSI-styled line wrapping matches plain wrapping and respects visible column width.
  Controls: `byte_len_table_misalignment_and_lost_wrap_style`.
- **`model_lazy_pool_runs_every_task_and_stops_after_every_start`** *model-checked* (`crates/blaze-std/src/task/idle.rs`): the lazy pool idle protocol starts each worker thread at most once, counts starts before threads exit, loses no wake-up including for unstarted workers, and runs every spawned task.
  Controls: `a_wake_that_skips_an_unstarted_worker`, `a_start_counted_after_its_thread`.
- **`property_xss_safety_escaped_var`** *tested* (`crates/blaze-std/src/template.rs`): escaped template interpolation `{{var}}` never emits unescaped `<script` into rendered output.
  Controls: `skipped_html_escape`.
- **`ancestors_are_the_granted_folders_and_only_read`** *simulated* (`crates/blaze-std/src/tests/ancestors.rs`): exactly the granted folders above, each reading what is there; a step past the top and a name back into the start are typed refusals.
  Controls: `an_unbounded_top`.
- **`an_arena_never_hands_out_more_than_its_limit`** *tested* (`crates/blaze-std/src/tests/arena.rs`): an arena never hands out more than its limit. Whatever appends are made to bytes in a named arena, its use stays within its limit, an append past it is `Stopped::OutOfMemory` naming the arena and changes nothing, and the bytes are exactly the appends that were taken.
  Controls: `an_arena_with_no_limit`.
- **`the_named_atomics_mean_what_they_say`** *tested* (`crates/blaze-std/src/tests/atomics.rs`): each named atomic means what its doc says.
  Controls: `a_publish_once_that_overwrites`.
- **`a_net_never_passes_its_byte_limit`** *tested* (`crates/blaze-std/src/tests/budget.rs`): a `Net` with a byte limit never passes it and spends it exactly. What the peer was sent and what was received from it, counted outside bstd, fit the limit; a send that does not fit is a typed `Over` and moves nothing.
  Controls: `a_limit_checked_after_the_send`, `a_quota_checked_after_the_write`.
- **`a_directory_never_passes_its_quota`** *tested* (`crates/blaze-std/src/tests/budget.rs`): a `Dir` with a quota never passes it and spends it exactly. The lengths of the files on the simulated disk fit the quota; a write that does not fit is a typed `Over` and writes nothing.
  Controls: `a_limit_checked_after_the_send`, `a_quota_checked_after_the_write`.
- **`cancelling_a_scope_ends_its_waits_with_cancelled`** *tested* (`crates/blaze-std/src/tests/cancel.rs`): cancelling a scope ends its waits with `Stopped::Cancelled`. Once a task of a scope fails or panics, or the scope is cancelled, every wait of its later tasks ends with `Cancelled`, the ones before it ended as they would have, and the scope returns its first failure, naming the task.
  Controls: `a_wait_that_ignores_cancellation`.
- **`a_chan_is_bounded_and_in_order`** *tested* (`crates/blaze-std/src/tests/chan.rs`): bounded, in order, each once, and closed after what is left.
  Controls: `a_chan_past_its_capacity`, `a_ring_whose_back_forgets_its_front`.
- **`closing_a_file_syncs_it_or_says_why_not`** *simulated* (`crates/blaze-std/src/tests/close.rs`): a `File::close_synced` that returned `Ok` has made the file and every append durable (a crash right after keeps them all), and one whose flush the disk fails returns that failure, op `Close`, never `Ok`.
  Controls: `a_close_that_skips_its_sync`.
- **`a_child_context_never_has_a_later_deadline`** *tested* (`crates/blaze-std/src/tests/contexts.rs`): a child `Cx` never has a later deadline than its parent. Whatever tree of `until`, `span`, scopes and tasks grows from the root, each context's deadline is at or before the one it was made from.
  Controls: `until_that_widens`.
- **`write_then_read_round_trips_through_crashes`** *simulated* (`crates/blaze-std/src/tests/crash.rs`): write then read round-trips through crashes. Before a crash a read is everything written; after one it is everything a returned flush or synced publish made durable, followed by a prefix of what came after it, never less and never anything else.
  Controls: `a_sync_that_skips_the_disk`.
- **`a_udp_socket_keeps_its_nets_reach_and_limit`** *simulated* (`crates/blaze-std/src/tests/datagrams.rs`): a `Net` narrowed to one bind address and one peer, with a byte limit, gives a UDP socket that binds and sends nowhere else and never passes the limit, its sends and receives spending it exactly, counted at the peers outside bstd's count. Prints "datagrams: narrowing and the byte limit held over 150 plans".
  Controls: `a_datagram_limit_checked_after_the_send`.
- **`a_deadline_always_ends_a_wait`** *simulated* (`crates/blaze-std/src/tests/deadlines.rs`): a deadline always ends a wait. Under `cx.until(d)` no call returns with the driver's clock past `d` (unless it was past already), a call that stopped with `Stopped::Deadline` did so once `d` had passed, and a call that cannot finish ends with `Stopped::Deadline`, not later and not otherwise.
  Controls: `a_wait_that_ignores_its_deadline`.
- **`files_keep_what_their_calls_said_through_crashes`** *simulated* (`crates/blaze-std/src/tests/durable.rs`): a file call's durability is what its caller said and nothing else. A read after a publish or a remove returned gives what it said; a crash keeps exactly what was synced, and of what was not, the last synced state or an unsynced change cut short; a clone of a `Flushed` forces no writeback; nothing told `No` or `Started` waits for the device; and `Started` keeps through a crash no more than `No` does.
  Controls: `a_publish_that_reports_done_before_its_rename`, `a_durable_yes_that_skipped_the_directory_sync`, `a_flushed_handed_out_before_the_flush_completed`.
- **`env_only_never_widens`** *tested* (`crates/blaze-std/src/tests/env.rs`): `Env::only` never widens. After any chain of narrowings a variable reads only if every narrowing in the chain named it, and then reads as the world set it.
  Controls: `only_that_replaces`.
- **`a_call_gives_the_points_own_value`** *tested* (`crates/blaze-std/src/tests/eval.rs`): `Eval` gives a memo point's own value. Under `direct` and `memo`, every call gives what the plain function gives and what the same call gave before, for two points called with the same arguments.
  Controls: `a_key_that_ignores_an_argument`, `two_points_sharing_entries`, `a_memo_that_never_evicts`, `calls_put_under_the_grandparent`.
- **`a_memo_stays_within_its_limit`** *tested* (`crates/blaze-std/src/tests/eval.rs`): a memo never holds more entries or bytes than its limit, and until it has dropped or refused an entry each distinct call's body runs at most once.
  Controls: `a_key_that_ignores_an_argument`, `two_points_sharing_entries`, `a_memo_that_never_evicts`, `calls_put_under_the_grandparent`.
- **`provenance_records_the_calls_made`** *tested* (`crates/blaze-std/src/tests/eval.rs`): the graph `Provenance` writes holds exactly the calls made, each under the call whose body made it, in order.
  Controls: `a_key_that_ignores_an_argument`, `two_points_sharing_entries`, `a_memo_that_never_evicts`, `calls_put_under_the_grandparent`.
- **`stale_clone_forces_nothing`** *simulated* (`crates/blaze-std/src/tests/explicit.rs`): no clone made through a `Flushed` forces writeback, whatever was written behind it. The oracle is the simulated disk's ledger. `plant` is the bug planted.
  Controls: `a_stale_flushed_cloned`.
- **`a_flight_computes_a_key_once_at_a_time`** *simulated* (`crates/blaze-std/src/tests/flight.rs`): a key is computed at most once at a time, and the table stays in its bound.
  Controls: `a_flight_that_computes_twice`.
- **`a_frozen_value_is_shared_and_dropped_once`** *tested* (`crates/blaze-std/src/tests/freeze.rs`): one value, read the same through every handle, dropped once with the last.
  Controls: `a_freeze_that_leaks`.
- **`a_hostile_programs_calls_are_each_refused_with_a_typed_answer`** *tested* (`crates/blaze-std/src/tests/guest.rs`): the hosted world refuses every hostile guest call (including unknown streams, out-of-bounds ranges, and invalid escapes) with a typed error without corrupting host state.
  Controls: `a_host_that_takes_an_unknown_stream`.
- **`a_recorded_plan_replays_equal_and_a_changed_one_stops_where_it_changed`** *tested* (`crates/blaze-std/src/tests/hold.rs`): recording captures every hosted call and answer bytes intact, and replay returns identical answers without touching the host while stopping at the first diverging call.
  Controls: `a_replay_that_does_not_compare_the_call`, `a_recorder_that_drops_an_answers_bytes`.
- **`a_finished_op_never_lands_later`** *simulated* (`crates/blaze-std/src/tests/inflight.rs`): an op in flight is finished. Once `Pending::wait` or `Pending::cancel` has returned, the driver holds nothing of it and nothing it does happens later: the file holds what the model says then and once the world has moved on.
  Controls: `a_cancel_that_skips_its_wait`.
- **`kv_agrees_with_a_model_through_crashes`** *simulated* (`crates/blaze-std/src/tests/kv.rs`): `Kv` agrees with a model map through crashes. A get gives exactly what the model holds and a list exactly its keys; a `put_synced` or a `delete_synced` that returned is kept by a crash, whole: never a part of a value, never an older one.
  Controls: `a_put_without_a_sync`.
- **`a_dry_run_changes_nothing_whatever_the_program_does`** *tested* (`crates/blaze-std/src/tests/layers.rs`): dry runs leave the host world unchanged, `ask` layers obey pretend/yes/no/script decisions without leaking refused effects, and replay performs no host effects.
  Controls: `a_dry_run_that_lets_one_change_through`, `an_effect_performed_unasked`, `a_no_that_reaches_the_host`, `a_no_answered_as_a_success`, `a_replay_that_reaches_the_host`.
- **`a_local_pair_delivers_in_order_exactly_once`** *tested* (`crates/blaze-std/src/tests/local.rs`): a local pair delivers bytes in order, exactly once. Each read gives the next bytes written and not yet read, a write that stops half way says how many bytes it wrote, and once an end is finished its peer reads what was left, then 0.
  Controls: `a_dropped_chunk`.
- **`a_withheld_capability_is_missing_and_named`** *tested* (`crates/blaze-std/src/tests/missing.rs`): a capability the host withholds is missing at the root. Each root accessor of `Io` is `Some` exactly when the host offers it, and its `need_` form is `Ok` then and otherwise a `Missing` naming it, for every flag of `Offers`.
  Controls: `accessors_that_ignore_the_offers`.
- **`a_narrowed_directory_reaches_only_beneath_it`** *tested* (`crates/blaze-std/src/tests/narrowing.rs`): narrowing never widens. Every file a call through `top/sub` names is beneath `top/sub`, and a call through its read-only narrowing changes nothing.
  Controls: `a_subdir_that_keeps_its_parent`, `a_read_only_open_that_creates`.
- **`par_gives_the_sequential_result_in_every_order`** *tested* (`crates/blaze-std/src/tests/par.rs`): `par`'s results are the sequential ones in every order the halves ran.
  Controls: `a_reduce_that_joins_in_run_order`.
- **`a_path_never_escapes_its_directory`** *tested* (`crates/blaze-std/src/tests/paths.rs`): a `Path` never escapes its `Dir`. Whatever text a path is made of, what `Path::new` takes is plain and relative, and a write through `jail/in` of it names a file beneath `jail/in`.
  Controls: `a_parent_resolved_by_text`.
- **`a_started_task_never_changes_its_worker`** *tested* (`crates/blaze-std/src/tests/placement.rs`): a started task resumes from each wait on the worker it started on.
  Controls: `a_task_that_migrates`.
- **`a_task_has_one_lock_order_token`** *tested* (`crates/blaze-std/src/tests/ranks.rs`): one token a task, back when dropped, and ranked locks hold what was written.
  Controls: `a_second_token`.
- **`a_ranged_get_takes_only_the_bytes_asked`** *tested* (`crates/blaze-std/src/tests/requests_servers.rs`): a ranged HTTP GET validates `Content-Range` and length, returning only the exact byte range requested or a typed refusal without forwarding unverified bytes. Every server: the honest one's bytes are exactly the range asked; each other one is refused by the name of what it did, its bytes not handed on.
  Controls: `a_range_unchecked`.
- **`a_scopes_tasks_have_all_ended_when_it_joins`** *tested* (`crates/blaze-std/src/tests/scopes.rs`): when `Scope::join` returns its tasks have all ended. Nothing a task started is still in flight in the driver, each `Task::join` gives exactly what its closure did, and the scope's own join gives the first failure, naming the task.
  Controls: `a_join_that_drops_a_failure`.
- **`the_counter_keeps_what_it_committed`** *simulated* (`crates/blaze-std/src/tests/simtest.rs`): at every start the counter's value is its committed count or one past it, and both files are whole, after any failed effect and any power cut of any default seed. (c), through the attribute: the test is the program, names the folder it writes, and names no seed and no fault.
  Controls: `a_value_published_unsynced`, `a_failed_publish_ignored`.
- **`a_swap_frees_a_value_only_after_its_readers`** *tested* (`crates/blaze-std/src/tests/swap.rs`): readers see the last publish, a replaced value outlives the tasks that could read it, and every value is dropped once.
  Controls: `a_swap_that_frees_at_once`.
- **`each_call_asks_the_device_for_exactly_what_its_durability_says`** *simulated* (`crates/blaze-std/src/tests/syncs.rs`): an unsynced call asks nothing of the device (`Started` only begins a write-back and a name sync), and a synced one asks exactly its contract's syncs, in order.
  Controls: `an_unsynced_rename_that_syncs`, `a_synced_call_that_skips_the_directory_sync`.
- **`writers_in_several_processes_never_break_one_another`** *simulated* (`crates/blaze-std/src/tests/writers.rs`): processes publishing at once into one folder never fail one another; a commit's name reads back whole once it returned; a reader sees each content-named file absent or whole and the mutable one as one writer's whole content; and a durable publish that returned survives a power cut whole.
  Controls: `a_temporary_shared_across_processes`, `a_publish_that_replaces`.
- **`property_datetime_epoch_and_rfc3339_round_trip`** *tested* (`crates/blaze-std/src/time.rs`): datetime epoch and RFC3339 conversions round-trip accurately including century leap-year rules.
  Controls: `missing_century_leap_rule`.
- **`property_uuid_v7_round_trip_and_monotonic_time`** *tested* (`crates/blaze-std/src/uuid.rs`): UUID v7 encoding, parsing, and version/variant bits round-trip and preserve timestamp ordering.
  Controls: `bad_v7_version`.
- **`property_ws_chunked_round_trip`** *tested* (`crates/blaze-std/src/ws.rs`): chunked WebSocket frame encode/decode round-trips masked and unmasked frames accurately.
  Controls: `unmasked_decode_bug`.
- **`property_xml_round_trip_and_hostile_fuzz`** *tested* (`crates/blaze-std/src/xml.rs`): Valid XML trees round-trip losslessly through XmlWriter and XmlReader with strict nesting validation, and hostile XML inputs never panic.
  Controls: `mismatched_end_tag`.
- **`property_yaml_round_trip`** *tested* (`crates/blaze-std/src/yaml.rs`): YAML serialization and parsing round-trip structured values including quoted keyword strings.
  Controls: `unquoted_keyword_strings`.
- **`property_zip_round_trip_and_hostile_bytes_never_panic`** *tested* (`crates/blaze-std/src/zip.rs`): Store and Deflate ZIP archives round-trip with verified CRC-32 and hostile archive bytes never panic.
  Controls: `skipped_crc_verification`.

### blaze-surface

- **`a_scope_is_its_bindings_in_any_order`** *tested* (`crates/blaze-surface/src/tests/scope_records.rs`): a scope's bytes are a function of its bindings, not of their order, and each binding is found by its namespace and name.
  Controls: `an_unsorted_scope`.

### blaze-trace

- **`spans_nest_as_the_thread_entered_them`** *simulated* (`crates/blaze-trace/src/tests.rs`): a span or event is inside the span the thread entered last and has not left, in its time and by its parent; `parent: None` is a root.
  Controls: `a_sink_that_never_leaves_a_span`, `fields_evaluated_for_a_sink`, `edges_left_out_of_order`.
- **`no_sink_evaluates_no_field`** *simulated* (`crates/blaze-trace/src/tests.rs`): a site no sink wants evaluates none of its fields and formats nothing, with no sink at all or with a sink that wants nothing; its span is none.
  Controls: `a_sink_that_never_leaves_a_span`, `fields_evaluated_for_a_sink`, `edges_left_out_of_order`.

### blaze-typeck

- **`an_answer_not_read_changes_nothing`** *tested* (`crates/blaze-typeck/src/tests.rs`): type checking is deterministic and changing any world answer not recorded in the read list changes nothing in the resulting record.
  Controls: `an_unrecorded_read`.

### blaze-verify

- **`check_boxed_soundness_and_completeness_oracle`** *tested* (`crates/blaze-verify/src/tests.rs`): for EVERY 3-variable difference-logic + disequality formula over boxed integer sorts `[-3, 3]`, `prove_pred` is BOTH sound (never proves a falsifiable formula) AND complete (proves every valid formula), and every counterexample genuinely falsifies the formula.
  Controls: `planted_skip_negative_cycle_check`, `planted_ignore_disequality`, `planted_drop_loop_inductive_step_and_skip_congruence`.
- **`sim_unbounded_soundness_oracle_256_cases`** *tested* (`crates/blaze-verify/src/tests.rs`): for 256 randomized UNBOUNDED (`IntSort::Int`) difference-logic + disequality formulas, whenever `prove_pred` returns `Verdict::Proved`, NO random assignment in `[-100, 100]` ever falsifies the formula.
  Controls: `planted_skip_negative_cycle_check`, `planted_ignore_disequality`, `planted_drop_loop_inductive_step_and_skip_congruence`.

### blaze-vt

- **`snapshot_round_trip_preserves_terminal_state`** *tested* (`crates/blaze-vt/src/snapshot_tests.rs`): for any drawn VT stream, `snapshot_vt` -> `restore_vt_snapshot` produces a terminal whose screens, scrollback, styles, graphemes, hyperlinks, soft-wraps, cursor, modes, margins, colors, title, cwd, and subsequent resize reflow match the original.
  Controls: `every_snapshot_plant`.

### blaze-zir

- **`resplit_equals_split_after_random_edits`** *tested* (`crates/blaze-zir/src/split/tests.rs`): a resplit after any edit is the split of the new text, digests and all.
  Controls: `a_suffix_kept_unsynced`.

### blaze-zstd

- **`property_zstd_round_trip_and_hostile_bytes_never_panic`** *tested* (`crates/blaze-zstd/src/tests.rs`): RFC 8878 Zstandard compression and decompression round-trip across arbitrary inputs and hostile bytes never panic.
  Controls: `skipped_checksum`.

### front2_consts_macros

- **`macro_written_bodies_resolve_by_their_marks`** *tested* (`crates/blaze-ladder/tests/front2_consts_macros/front2_token_mark_bodies.rs`): macro-written item bodies resolve paths by their tokens' hygiene marks identically over solved names and over stored records. (i) and (ii) over the solved names, then over the records of the same solve. Prints `front2_token_mark_bodies names: in_body: clean; by_item: clean; by_item_stmt: clean`, the same line for `records`, and `test macro_written_bodies_resolve_by_their_marks ... ok`.
  Controls: `the_callers_measure_and_the_module_input`.

### harness

- **`every_event_reaches_the_newest_live_listener_or_is_refused`** *tested* (`crates/harness/harness/src/ui_feed.rs`): every event reaches only the newest live listener of its REPL, or is refused when no listener is live.
  Controls: `a_hang_up_that_forgets_the_newer_listener`.

### harness-browser

- **`every_cdp_answer_reaches_only_its_asker_once_and_every_live_request_is_answered`** *tested* (`crates/harness/harness-browser/src/cdp_ids/dst.rs`): every CDP answer reaches only its asker once, every live request is answered, and a dropped connection's ids are never freed prematurely.
  Controls: `a_dropped_connections_ids_freed_at_once`.
- **`the_host_never_writes_a_slot_the_app_may_sample_and_the_app_ends_on_the_newest_picture`** *tested* (`crates/harness/harness-browser/src/slots/tests.rs`): the host never writes a slot the app may sample, and the app ends on the newest published picture.
  Controls: `the_old_neither_latched_nor_newest_rule`, `a_latch_that_frees_frames_sent_after_it`, `a_dropped_paint_never_asked_again`.

### harness-chat-library

- **`a_failed_source_does_not_hide_other_chats_or_serve_stale_text`** *tested* (`crates/harness/harness-chat-library/src/index/tests.rs`): one unreadable source is reported and loses its old searchable contents, while other source updates commit and remain searchable. The schedule chooses which source fails; all IO is injected.
  Controls: `a_failed_source_answered_from_stale_text`, `a_removed_source_kept_in_the_index`.
- **`incremental_refresh_and_reopen_equal_a_fresh_index`** *tested* (`crates/harness/harness-chat-library/src/index/tests.rs`): a committed source replacement is visible exactly once, a failed transaction changes nothing, disappeared sources leave no matches, and restoring a committed SQLite image returns exactly the same sessions and rankings as a fresh index of the source snapshot. SQLite's transaction/serialization boundary is trusted; this simulation tests our replacement/deletion decisions without filesystem, sleeps or an OS process.
  Controls: `a_failed_source_answered_from_stale_text`, `a_removed_source_kept_in_the_index`.

### harness-native

- **`cues_after`** *tested* (`crates/harness/harness-native/src/app/emotion.rs`): only entering a distinct negative state signals; repeating a mood, including with a new reason, is silent.
  Controls: `a_sound_on_every_negative_report`.
- **`completion_tracks_sessions_through_navigation_and_disappearance`** *tested* (`crates/harness/harness-native/src/audio/completion.rs`): only an observed busy-to-idle transition of the same present session emits a cue; pane changes, first snapshots, repeated snapshots and disappearance do not. Concurrent endings coalesce with failure priority.
  Controls: `focus_based_completion`.

### parser

- **`every_written_form_reads_back_with_its_range`** *tested* (`crates/parser/src/unescape/tests.rs`): every valid Rust escape sequence and line continuation unescapes back to its written value with its exact byte range.
  Controls: `a_reader_with_one_byte_ranges`.

### target-features

- **`the_selected_clone_is_supported_and_the_best`** *tested* (`crates/target-features/src/multiversion.rs`): the clone selected is supported by the CPU (every feature it adds to the unit is present), and no supported clone is declared after it; the baseline is selected only when no clone is supported.
  Controls: `a_clone_the_cpu_lacks`, `the_baseline_chosen_over_a_supported_clone`, `two_clones_of_one_set`.
- **`clones_never_share_a_feature_set`** *tested* (`crates/target-features/src/multiversion.rs`): no two clones of a plan have one feature set, and none has the unit's, so the baseline and the clones are compiled with pairwise different sets and (their feature names being part of an instance's shape) never share a code identity.
  Controls: `a_clone_the_cpu_lacks`, `the_baseline_chosen_over_a_supported_clone`, `two_clones_of_one_set`.

### test-utils

- **`an_updated_literal_reads_back_as_the_actual_text`** *tested* (`crates/test-utils/src/expect.rs`): the literal an update writes reads back, through `expect!`'s trimming, as the text it was written for.
  Controls: `too_few_hashes`.

### tests

- **`a_carried_table_is_a_list_of_pairs_under_any_operations`** *tested* (`crates/blaze-id/tests/identity.rs`): after any inserts, removes, lookups and retains, a carried table holds the entries a list of pairs under the same operations holds, and each operation gives back what the list's does.
  Controls: `a_remove_forgotten`.
- **`an_outline_is_a_function_of_the_text`** *tested* (`crates/blaze-zir/tests/outline.rs`): an outline is a function of the text.
  Controls: `a_hash_of_file_positions`.
- **`a_body_edit_changes_only_its_own_items_hashes`** *tested* (`crates/blaze-zir/tests/outline.rs`): editing one function's body changes that entry's whole hash and no other entry's hashes or disambiguators, but the whole hash of the module it is in.
  Controls: `a_hash_of_file_positions`.
- **`inserting_at_the_top_changes_no_hash_or_disambiguator`** *tested* (`crates/blaze-zir/tests/outline.rs`): a blank line or a comment inserted at the top of a file changes no entry's hash, signature hash or disambiguator, and every item-relative range stays as it was.
  Controls: `a_hash_of_file_positions`.

## Refinements

### blaze-answer

- **`histories_match_the_model`** *tested* (`crates/blaze-answer/src/sim.rs`): after every simulated request, compaction, or crash between segments and root, the views over the stored bytes equal the in-memory model for rows, cells, readers, plans, findings, owed tasks, and owed cells.
  Controls: `prefix_padding`, `a_missing_last_reader_removal`.

### blaze-audit

- **`the_matcher_agrees_with_the_model`** *tested* (`crates/blaze-audit/src/tests.rs`): for every set of `patched` ranges of one or two comparators of every operator, with one, two or three parts, and every version with parts up to [`MOST_PART`] + 1, [`affected`] says what the part-by-part model of cargo's comparators says.
  Controls: `a_caret_that_keeps_only_the_major`.

### blaze-bitflags

- **`case`** *tested* (`crates/blaze-bitflags/src/tests.rs`): each operation on two drawn sets is the model's on their bits.
  Controls: `a_complement_that_keeps_undeclared_bits`.

### blaze-core

- **`next_is_the_doubling_schedule`** *proved* (`crates/blaze-core/lean/BlazeCore/Busy.lean`) (`crates/blaze-core/src/busy.rs`): [`next`] is [`doubling`], for every number of tries (past the shift's limit of 20 too) and every time waited (past the bound too). Its control is `the_oracle_catches_a_doubling_never_capped`.
  Controls: `a_last_wait_not_cut`, `a_doubling_never_capped`.
- **`the_simulation_s_disk_is_the_world_s`** *simulated* (`crates/blaze-core/src/sim/world.rs`): the simulation's file system is the disk world's. Whatever effects a run draws, in whatever order the simulation completes them, with whichever of them fail, after every poll each file of the simulation's is the world's file (the same durable bytes, the same changes not synced in the same epochs, the same barriers, the same write or rename a crash may undo, the same bytes read); and at every crash, in flight or not, the cut the simulation drew is one `Disk::allows`, and the disk it leaves is `Disk::crash`'s.
  Controls: `a_crash_that_keeps_a_later_change_without_what_a_barrier_covers`, `a_rename_whose_flush_misses_its_own_file`, `a_file_put_back_with_the_barriers_of_what_it_lost`, `a_sync_that_makes_less_durable_than_it_owes`, `a_file_sync_that_keeps_its_name`, `a_sync_answer_that_covers_less_than_it_owes`, `a_crash_that_lands_what_no_write_in_flight_has`.

### blaze-engine

- **`cold_demands_match_serial_execution`** *simulated* (`crates/blaze-engine/src/code_pool_sim.rs`): all replies of a concurrent cold request agree with serial demand execution, including slot, recipient, order and refusal. Every make has one owner.
  Controls: `double_ownership`, `publication_in_completion_order`, `a_speculative_entry`, `a_lost_refused_waiter`, `uncancelled_speculation`.
- **`the_header_index_answers_as_the_pages_across_both_writers`** *simulated* (`crates/blaze-engine/src/headers_sim.rs`): across both phase and ready commits and crashes, the producer header index answers identically to reading the pages directly and never serves stale shards. Expected: "test headers_sim::the_header_index_answers_as_the_pages_across_both_writers ... ok".
  Controls: `a_ready_commit_that_keeps_the_shards`.

### blaze-flow

- **`sparse_and_filtered_inits_match_dense_oracle`** *tested* (`crates/blaze-flow/src/tests.rs`): cross-block filtered + delta-from-default `inits` (both adaptive dense mode and forced-sparse `BlockBits` mode) and `check_moves_with_inits` match the dense statement-level reference oracle bit-for-bit across randomized CFGs (branches, loops, entry back-edges, unreachable blocks, partial field moves, overwrites, drops, `StorageLive`/`StorageDead`, and multi-word > 64 place counts).
  Controls: `sparse_moves_intersect`.

### blaze-format-core

- **`open_refuses_every_buffer_an_unchecked_read_would_misread`** *tested* (`crates/blaze-format-core/src/verified_tests.rs`): `Verified::open` refuses every buffer the byte-by-byte reference reader refuses (including out-of-bounds references and invalid UTF-8), and every unchecked read agrees with the reference.
  Controls: `a_reference_past_its_field`, `text_that_is_not_utf8`.

### blaze-git

- **`run_merkle_diff_oracle`** *tested* (`crates/blaze-git/src/merkle_tests.rs`): `MerkleVfs::diff_trees(A, B)` equals the naive full-tree flatten diff over arbitrary random edits, mode flips, deletes, renames, and file<->dir swaps.
  Controls: `wrong_tree_sort_order`, `drop_commit_extra_headers`, `skip_sha1_recompute_on_tree_edit`, `skip_diff_when_mode_changed`, `skip_wal_crc_check`, `update_superblock_before_wal_sync`.
- **`ahead_behind_matches_reference_model`** *tested* (`crates/blaze-git/src/tests.rs`): ahead/behind computed by [`StatusMachine`] (both via `CGPH` commit-graph and via loose objects) equals [`ref_ahead_behind`] on every random DAG including merges.
  Controls: `skip_merge_second_parent`, `skip_racy_hash_check`, `skip_conflict_count`, `skip_staged_diff`, `ignore_negation`.

### blaze-hash

- **`frame_map_matches_a_btree_map`** *tested* (`crates/blaze-hash/src/frame_map.rs`): `FrameMap` matches a `BTreeMap` on the tree's hasher and on one that crowds every key into two groups with one tag, and never calls the arena back.
  Controls: `a_removal_that_leaves_a_full_group_empty`, `a_clone_that_leaves_the_dead_slots_out`, `an_entry_that_misses_a_held_key`.
- **`frame_map_entries_match_a_btree_map`** *tested* (`crates/blaze-hash/src/frame_map.rs`): the entry API matches `BTreeMap`'s on a hasher that crowds keys together.
  Controls: `a_removal_that_leaves_a_full_group_empty`, `a_clone_that_leaves_the_dead_slots_out`, `an_entry_that_misses_a_held_key`.

### blaze-ids

- **`a_keyed_set_kept_by_edits_is_the_set_made_whole`** *tested* (`crates/blaze-ids/src/keyed.rs`): after any sequence of sets and removals, the root kept by hashing only the edited entries' paths is the root of the same entries hashed whole, and so are the nodes kept.
  Controls: `a_removed_entry_left_in_the_root`.

### blaze-keyed

- **`resident_refines_records_only`** *simulated* (`crates/blaze-keyed/src/tests.rs`): `Resident` is observationally equal to `RecordsOnly`: the same outcomes (what ran and the check counters included) and the same records written, for any edits and restarts. The invariant: a run (an item with no shape to try, or whose candidate shapes all missed) starts only when the request is quiet: no work is out but held runs, so no item of any unit is still looking up and no demanded maker is unsettled with work out. The held runs then start together as a wave, each reading the made facts as they stood when it started; when the request is quiet again, what the wave made stale is redone in the next. So what runs, what it reads and what is filed do not depend on the order answers arrive in, and a memo that answers at once and the store that answers late agree. Controls: `the_oracle_catches_a_run_before_its_units_lookups` (no hold), `the_oracle_catches_a_cold_run_before_the_request_is_quiet` (a wave started while work is out) and `a_wave_that_never_starts_ends_stalled` (the stall bound).
  Controls: `a_manifest_key_that_leaves_out_late_inputs`, `a_dropped_read`, `a_dropped_absence`, `a_shared_cache_hit_that_does_not_replay_its_reads`, `a_made_fact_not_asked`, `a_dictionary_that_misses_a_fact`, `a_maker_settled_after_its_reader`, `an_overcommitted_pool`, `a_manifest_filed_before_its_records`, `a_stale_resident_entry`, `a_lookup_under_a_held_mark`, `a_late_table_of_another_unit`, `a_body_of_a_unit_not_asked`, `a_demanded_makers_fact_answered_absent`, `a_demanded_makers_rows_filed_in_its_unit`, `a_run_before_its_units_lookups`, `a_cold_run_before_the_request_is_quiet`, `kept_rows_trusting_a_mark_after_a_kill`, `a_kept_manifest_filed_again_with_no_row_moved`, `a_place_before_the_kept_manifest`, `a_certified_answer_that_does_not_place`, `an_image_named_by_its_content`, `a_plan_kept_after_a_layout_it_read_moved`, `code_found_after_a_body_it_took_in_moved`, `a_link_step_not_given_a_row_that_moved`, `a_demanded_body_not_rerun_when_its_text_moved`, `a_plan_served_a_body_made_before_its_text_moved`, `a_span_table_found_after_its_files_bases_moved`, `a_link_step_skipped_when_only_span_tables_moved`.

### blaze-kit

- **`delta_column_round_trips`** *tested* (`crates/blaze-kit/src/tests/codec.rs`): delta columns, LEB128 codecs, and `Dict` match their specifications and reference lists without dropping bytes or reusing codes.
  Controls: `a_dropped_last_byte`, `a_reused_code`.
- **`inline_vec_matches_a_vec`** *tested* (`crates/blaze-kit/src/tests/inline_vec.rs`): `InlineVec` matches `Vec` under any sequence of operations including spilling from inline to heap storage.
  Controls: `a_spill_that_drops_the_last`.
- **`static_search_matches_partition_point`** *tested* (`crates/blaze-kit/src/tests/search.rs`): `StaticSearch` returns the exact index `partition_point` returns on every sorted key slice and probe.
  Controls: `a_descent_one_child_left`.
- **`sparse_set_matches_an_ordered_vec`** *tested* (`crates/blaze-kit/src/tests/sets.rs`): `SparseSet` matches an ordered `Vec`, and `IntervalSet` and `ChunkedBitSet` match `BTreeSet` under any sequence of operations.
  Controls: `a_stale_position_after_compaction`, `touching_ranges_left_apart`, `a_write_into_a_shared_chunk`.
- **`table_matches_a_vec`** *tested* (`crates/blaze-kit/src/tests/table.rs`): `Table`, `TableSet`, and `TableMap` match `Vec`, `BTreeSet`, and `BTreeMap` under any sequence of operations and reject out-of-bounds indices.
  Controls: `get_past_the_end`.
- **`union_find_matches_a_parent_array`** *tested* (`crates/blaze-kit/src/tests/union_find.rs`): `UnionFind` with ranks, path halving, and rollback snapshots matches a plain parent array cloned at every snapshot.
  Controls: `halving_left_out_of_the_log`.

### blaze-launch

- **`an_image_rebased_is_the_placement`** *tested* (`crates/blaze-launch/src/tests/image.rs`): an image rebased is the placement. The image the daemon keeps, made against the addresses of no process, written, read back and rebased to a process's mappings and symbols, holds in its code and its data exactly the bytes that placing the same records at those addresses gives.
  Controls: `an_image_that_leaves_a_fix_out`.
- **`shadow_stack_refines_model_under_calls_tail_calls_and_unwinds`** *tested* (`crates/blaze-launch/src/tests/telemetry.rs`): `ShadowStack` refines the sequential reference model across nested calls, tail calls at equal stack pointer, unwinds, and unique span ids.
  Controls: `heal_on_equal_sp_breaking_tail_calls`, `reused_span_ids`.

### blaze-lex

- **`every_file_of_the_trees_lexes_validates_and_skips_as_the_references_do`** *tested* (`crates/blaze-lex/src/tests.rs`): every lexer, skipper, UTF-8 validator, and byte classifier SIMD/scalar path agrees with `rustc_lexer::tokenize`, `core::str::from_utf8`, and the scalar predicates across all boundaries.
  Controls: `an_escaped_quote_at_a_block_boundary_taken_as_a_string_end`, `an_escaped_quote_at_a_block_boundary_taken_as_a_string_end_by_the_skipper`, `a_lifetime_taken_as_a_char_literal_start`.

### blaze-lir

- **`every_tier_agrees_with_the_evaluator`** *tested* (`crates/blaze-lir/src/tiers.rs`): every LIR tier produces the exact same outcome as the reference LIR evaluator on generated well-formed programs.
  Controls: `a_miscompiled_sub`.

### blaze-memchr

- **`case`** *tested* (`crates/blaze-memchr/src/tests.rs`): each search on the vector `L` equals its byte-at-a-time model.
  Controls: `a_word_mask_that_drops_the_last_lane`, `a_native_mask_that_drops_the_last_lane`.

### blaze-own

- **`vec_matches_std`** *tested* (`crates/blaze-own/src/tests.rs`): blaze-own collections match std collections under random operation sequences, free every allocation with its matching layout, and run every drop on truncate, retain, clone, growth, and merge.
  Controls: `truncate_forgetting_drops`, `retain_forgetting_drops`, `a_clone_that_skips_the_count`, `growth_that_keeps_the_wrap`, `growth_that_skips_a_column`, `a_merge_that_forgets_a_child`.
- **`frame_vec_matches_std`** *tested* (`crates/blaze-own/src/tests/arena.rs`): `FrameVec`'s insert, remove, retain, dedup, extend, drain, sorted insert, resize, owning iterator, clone, append, split, replace_range, spare capacity, extend_from_within and freeze match std's `Vec`, run every drop once, and never call the arena back.
  Controls: `a_remove_that_swaps`, `a_replace_range_that_appends`, `an_extension_without_the_top_check`, `a_truncate_that_cuts_nothing`, `a_string_extend_that_trusts_the_hint`, `a_deque_growth_that_keeps_the_wrap`, `a_deque_extend_that_wraps_to_the_front`, `a_pop_row_that_keeps_its_items`, `a_sorted_insert_that_appends`.
- **`two_vectors_in_two_arenas_grow_in_place_only_at_the_top`** *tested* (`crates/blaze-own/src/tests/arena.rs`): growth is in place exactly for the newest block of the arena grown through.
  Controls: `a_remove_that_swaps`, `a_replace_range_that_appends`, `an_extension_without_the_top_check`, `a_truncate_that_cuts_nothing`, `a_string_extend_that_trusts_the_hint`, `a_deque_growth_that_keeps_the_wrap`, `a_deque_extend_that_wraps_to_the_front`, `a_pop_row_that_keeps_its_items`, `a_sorted_insert_that_appends`.
- **`frame_string_matches_std`** *tested* (`crates/blaze-own/src/tests/arena.rs`): `FrameString` matches std's `String` (multibyte text, cuts at boundaries, a `sink`'s writes, `extend` of chars, `&char`s and `&str`s past their size hints, a clone into this arena and another) and never calls the arena back.
  Controls: `a_remove_that_swaps`, `a_replace_range_that_appends`, `an_extension_without_the_top_check`, `a_truncate_that_cuts_nothing`, `a_string_extend_that_trusts_the_hint`, `a_deque_growth_that_keeps_the_wrap`, `a_deque_extend_that_wraps_to_the_front`, `a_pop_row_that_keeps_its_items`, `a_sorted_insert_that_appends`.
- **`frame_deque_matches_std`** *tested* (`crates/blaze-own/src/tests/arena.rs`): `FrameDeque` matches std's `VecDeque` through wraps and growth (an `extend` across the wrap, and one that grows part way), runs every drop once, and never calls the arena back.
  Controls: `a_remove_that_swaps`, `a_replace_range_that_appends`, `an_extension_without_the_top_check`, `a_truncate_that_cuts_nothing`, `a_string_extend_that_trusts_the_hint`, `a_deque_growth_that_keeps_the_wrap`, `a_deque_extend_that_wraps_to_the_front`, `a_pop_row_that_keeps_its_items`, `a_sorted_insert_that_appends`.
- **`vec_matches_std_through_a_handle`** *tested* (`crates/blaze-own/src/tests/handle.rs`): blaze-own collections through an `Alloc` handle match std collections and grow in place when the underlying allocator supports it.
  Controls: `a_handle_whose_grow_allocates`.
- **`heap4_matches_a_sorted_vec`** *tested* (`crates/blaze-own/src/tests/heap4.rs`): `Heap4` matches a sorted `Vec` under random operations and frees every allocation through the counting allocator.
  Controls: `a_sift_that_skips_the_fourth_child`.

### blaze-proc-macro

- **`inproc_parity_sim_case`** *tested* (`crates/blaze-proc-macro/src/comptime_script_tests.rs`): `InprocTransport` (`run_traced_inproc_fn_planted`) and out-of-process `Pipe` transport (`pump_sys_host`) produce identical `ScriptRun` outputs, reads, and refusals on every drawn operation sequence, and both enforce completeness & symlink-escape isolation.
  Controls: `inproc_comptime_plants`.
- **`inproc_and_pipe_transports_match_dst`** *tested* (`crates/blaze-proc-macro/src/comptime_script_tests.rs`): in-process `InprocTransport` and out-of-process `Pipe` transport produce identical outputs, read lists, and refusals on every drawn build-script trace.
  Controls: `inproc_comptime_plants`.

### blaze-run

- **`offers_match_the_plain_greedy`** *simulated* (`crates/blaze-run/src/offer_tests.rs`): `offer` matches the plain O(n^2) greedy reference on random call graphs while respecting per-member, total-size, and depth bounds.
  Controls: `an_offer_over_the_total`.
- **`affected_is_exactly_the_tests_that_entered_a_changed_body`** *tested* (`crates/blaze-run/src/sim/suite.rs`): `Tests::affected` equals a naive scan of each test's latest entered-body record without keeping stale postings from earlier records.
  Controls: `postings_kept_from_an_old_record`.

### blaze-sh

- **`pmap_refines_btreemap_across_forks`** *tested* (`crates/blaze-sh/src/persist_tests.rs`): persistent `PMap` with O(1) CoW forks matches `BTreeMap` across every branch.
  Controls: `pmap_fork_leak`, `pvec_fork_leak`.
- **`pvec_refines_vec_across_forks`** *tested* (`crates/blaze-sh/src/persist_tests.rs`): persistent `PVec` with O(1) CoW forks matches `Vec` across every branch.
  Controls: `pmap_fork_leak`, `pvec_fork_leak`.

### blaze-sim

- **`a_seeded_tape_is_splitmix64`** *tested* (`crates/blaze-sim/src/tests/tape.rs`): a seeded tape, recorded or not, gives what `SplitMix64` of its seed gives on any sequence of calls, and leaves the stream where `SplitMix64` leaves it.
  Controls: `a_one_in_that_draws_at_zero`, `a_shuffle_that_walks_from_the_front`, `a_replay_that_flips_flags`, `a_shuffle_that_swaps_with_its_value`.

### blaze-sort

- **`every_kernel_equals_the_standard_form`** *tested* (`crates/blaze-sort/src/tests.rs`): every sort kernel, stable sort-by-key, and SIMD find/mismatch routine equals the standard library's ordering and scalar twins across all input shapes, lengths, and alignments.
  Controls: `a_skipped_digit`, `an_unflipped_sign`, `merged_zeros`, `an_unstable_sort_by_key`, `a_short_lower_bound`, `a_misordered_find`, `a_skipped_mismatch_vector`.

### blaze-sqlite

- **`every_row_sqlite_returns_is_admitted_by_the_description`** *tested* (`crates/blaze-sqlite/src/tests/refine.rs`): for a generated schema, generated rows and generated statements of the subset that the checker accepts, real SQLite prepares each statement as its description says (placeholders, result width and names), and every value of every row it returns is admitted by the description: null only where nullable, otherwise of the described storage.
  Controls: `a_left_join_kept_non_null`.

### blaze-std

- **`facts_equal_a_stat_of_each_path_by_every_strategy`** *tested* (`crates/blaze-std/src/tests/looks.rs`): batched `Dir::looks` under every strategy returns the exact same metadata as per-path `Dir::stat` for every queried path without skipping folder boundaries. (i) and (ii): for random simulated trees (beneath the root or a folder, with a folder that vanished) and random sorted paths in many folders, missing ones and folders among them, every strategy's rows equal a stat of each path, and so each other. Prints `facts: every strategy's rows equal a stat of each path and each other`.
  Controls: `a_merge_that_skips_a_folders_last_name`.
- **`a_handler_and_a_net_answer_alike`** *tested* (`crates/blaze-std/src/tests/requests.rs`): `Http::handler` over a function and `Http::over` a `Net` whose peer runs the same function behind HTTP/1.1 give the same answer to the same request (status and body), and narrowed to one origin both refuse a request to the other, the same way.
  Controls: `an_only_that_is_ignored`.
- **`a_walk_hands_over_every_file_in_order_and_lists_nothing_declined`** *tested* (`crates/blaze-std/src/tests/walk.rs`): `Dir::walk` yields every file in the stated order matching the reference walk and never enters or lists declined folders. (i) and (ii): on random trees, a walk entering every folder hands over exactly the files published, in the stated order, as a reference walk over `entries` finds them; a walk declining `target` lists exactly the folders outside one, in pre-order, and asks nothing else. Prints nothing; 200 cases pass.
  Controls: `a_walk_that_enters_a_declined_folder`.

### blaze-typeck

- **`an_overlay_reads_as_the_copy`** *tested* (`crates/blaze-typeck/src/overlay_tests.rs`): a body type table overlay answers every read identically to a full copy of the base table and never reads IDs added to the base after the overlay was created.
  Controls: `a_later_base_id`.

### parser

- **`crlf_lexes_as_its_lf_form`** *tested* (`crates/parser/src/line_break/tests.rs`): any source with CRLF line breaks (including line continuations and block doc comments) lexes to the exact same tokens, errors, and values as its LF form with mapped offsets.
  Controls: `a_continuation_that_takes_only_lf`, `a_block_doc_comment_that_keeps_its_crs`.

### tests

- **`rules_and_their_errors_agree`** *tested* (`crates/blaze-expand/tests/rules_diff.rs`): `macro_rules!` expansions, hygiene marks, and diagnostics agree token-for-token with the recorded reference expansions.
  Controls: `planted_differences`.
- **`the_record_answers_what_the_outline_answers`** *tested* (`crates/blaze-zir/tests/outline.rs`): an outline's record answers what the outline answers, on the fixture of every form, the file with syntax errors, and drawn files.
  Controls: `a_hash_of_file_positions`.
- **`skipping_bodies_outlines_as_parsing_them`** *tested* (`crates/blaze-zir/tests/outline.rs`): skipping `fn` bodies changes no entry, attribute or hash, on the fixtures, drawn files, and every file of library/core.
  Controls: `a_hash_of_file_positions`.

## Reference models

### blaze-cli

- **`Home`** (`crates/blaze-cli/src/gc_tests.rs`): the runs of a home, the virtual clock, and whether a viewer holds its lock (it changes only between gcs: the sweep reads it once, at its start).

### blaze-core

- **`doubling`** (`crates/blaze-core/src/busy.rs`): the schedule as the loop its words describe, the first wait doubled once for each wait made, kept to the cap each time, and cut to what is left of the bound. [`next`] is this with the doubling done by one shift.
- **`Model`** (`crates/blaze-core/src/wheel.rs`): every timer with its deadline and insertion number, fired by sorting.
- **`Blocking`** (`crates/blaze-core/src/world/blocking.rs`): the kernel of one wait, as the clock at the caller's last reading, when the awaited event comes, and how late a call is read.
- **`Clock`** (`crates/blaze-core/src/world/clock.rs`): a monotonic clock, as the last reading a core was given, in nanoseconds since the clock's start.
- **`Disk`** (`crates/blaze-core/src/world/disk.rs`): every file of a disk, the changes of names no sync of the directory has covered, and how many barriers have completed.

### blaze-engine

- **`Serial`** (`crates/blaze-engine/src/code_pool_sim.rs`): give each child's first demand of a key its next slot, execute only that key synchronously and remember its result. Exit withdraws unanswered receipts. The order is each child's own (D194): a child's replies keep its demand order, and no child's reply waits on another's.

### blaze-git

- **`FlatRow`** (`crates/blaze-git/src/merkle_tests.rs`): flattens a `B3Tree` completely into sorted `(path, mode, b3)` rows.
- **`ref_ahead_behind`** (`crates/blaze-git/src/tests.rs`): pure sequential symmetric difference on an in-memory DAG.

### blaze-memchr

- **`naive_find`** (`crates/blaze-memchr/src/tests.rs`): the first byte of `haystack` in `needles`, one byte at a time.
- **`naive_find_bytes`** (`crates/blaze-memchr/src/tests.rs`): the first start of `needle`, compared at every start.

### blaze-std

- **`Model`** (`crates/blaze-std/src/block/storage_tests.rs`): tracks durable and in-flight slab entries, WAL records, and generations.

### tests

- **`Model`** (`crates/blaze-id/tests/identity.rs`): a list of pairs, at most one per key.

## Claims

Every promise of a doc comment or an effect attribute and how it is held
(docs/plan/design/claims.md): an item of `# Guarantees` or `# Invariants` ending in
`Evidence:` or `Unverified:`, an effect attribute, a `# Safety` obligation, a proved contract.
A checked attribute and an obligation are counted, not listed.

6386 claims. By level: 33 none, 481 unverified, 430 obligation, 5420 checked, 4 tested, 2 simulated, 0 model-checked, 16 proved.

### Totals

| crate | none | unverified | obligation | checked | tested | simulated | model-checked | proved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| blaze-blake3 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| blaze-build | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| blaze-bytes | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| blaze-c | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| blaze-cas | 0 | 0 | 1 | 0 | 0 | 2 | 0 | 0 |
| blaze-check | 0 | 0 | 9 | 0 | 0 | 0 | 0 | 0 |
| blaze-comptime-sys | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| blaze-core | 0 | 0 | 41 | 0 | 0 | 0 | 0 | 16 |
| blaze-env | 0 | 0 | 0 | 11 | 0 | 0 | 0 | 0 |
| blaze-expand | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| blaze-fixed | 0 | 8 | 1 | 8 | 0 | 0 | 0 | 0 |
| blaze-format-core | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 0 |
| blaze-hash | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 0 |
| blaze-ids | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 |
| blaze-int | 0 | 0 | 0 | 17 | 0 | 0 | 0 | 0 |
| blaze-kit | 5 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| blaze-ladder | 1 | 0 | 4 | 1 | 0 | 0 | 0 | 0 |
| blaze-launch-rt | 0 | 0 | 26 | 0 | 0 | 0 | 0 | 0 |
| blaze-launcher | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| blaze-lex | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| blaze-mem | 0 | 0 | 30 | 0 | 0 | 0 | 0 | 0 |
| blaze-own | 20 | 22 | 84 | 143 | 7 | 0 | 0 | 0 |
| blaze-pg | 0 | 0 | 0 | 185 | 0 | 0 | 0 | 0 |
| blaze-proc-macro | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 0 |
| blaze-queue | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| blaze-radix | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| blaze-scope | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| blaze-sha256 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| blaze-silicon | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| blaze-sim | 0 | 17 | 0 | 842 | 0 | 0 | 0 | 0 |
| blaze-sort | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 0 |
| blaze-sql | 0 | 0 | 0 | 179 | 0 | 0 | 0 | 0 |
| blaze-sqlite | 4 | 0 | 1 | 6 | 0 | 0 | 0 | 0 |
| blaze-std | 0 | 70 | 19 | 1631 | 0 | 0 | 0 | 0 |
| blaze-surface | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| blaze-sys | 0 | 359 | 112 | 2339 | 0 | 0 | 0 | 0 |
| blaze-text | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| blaze-trace | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 0 |
| blaze-url | 0 | 5 | 0 | 53 | 0 | 0 | 0 | 0 |
| front2_borrowck | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 |
| gpu | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| harness-browser | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| harness-mach | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| harness-native-api | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| harness-native-flecs | 0 | 0 | 12 | 0 | 0 | 0 | 0 | 0 |
| hyperion-ecs | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 0 |
| intern | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| parser | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 0 |
| syntax-tree | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| x1-waker-01 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |

### Listed

- **`blaze-cas::plain::snapshot::Snapshot#1`** *simulated* evidenced (`crates/blaze-cas/src/plain/snapshot.rs:188`): Every key committed before the take reads its exact bytes for as long as the snapshot lives; every other key is absent. Evidence: `tests::a_snapshot_reads_what_was_committed_before_it_through_commits_compactions_and_crashes`.
- **`blaze-cas::plain::snapshot::Snapshot#2`** *simulated* evidenced (`crates/blaze-cas/src/plain/snapshot.rs:191`): Read from many threads at once, it answers as from one. Evidence: `tests::a_snapshot_is_read_from_eight_threads_at_once`.
- **`blaze-core::busy::next_is_bounded#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function next_is_bounded holds of its model: for every number of tries and every time waited, busy::next does not panic and its wait is positive, at most the cap and at most what is left of the bound (so the waits of an exec that met ETXTBSY end, on the bound exactly). Evidence: Lean blaze_core.busy.next_is_bounded.spec.proof.
- **`blaze-core::busy::next_is_the_doubling_schedule#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function next_is_the_doubling_schedule holds of its model: for every number of tries and every time waited, busy::next (one shift) gives the wait of busy::doubling (the loop that doubles and caps), which returns. Evidence: Lean blaze_core.busy.next_is_the_doubling_schedule.spec.proof.
- **`blaze-core::handoff::no_hand_back_is_missed#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from the theorem function no_hand_back_is_missed holds of the models of the real Wake::wake and Wake::drain in the weak-memory world (Prog.valueWeak): a sender's relaxed store of its slot and its wake, the driver's drain and its relaxed read of the slot, as two threads on every schedule and with every value each read may see under its ordering: where both returned, the driver saw the slot or the sender was told to wake it. The first theorem of blaze's code against weak memory. Evidence: Lean blaze_core.handoff.no_hand_back_is_missed.spec.proof.
- **`blaze-core::wait::parking::a_park_is_ready_exactly_for_a_token#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from the theorem function a_park_is_ready_exactly_for_a_token holds of the models of the real park and unpark on the timed kernel and the world's clock: for every schedule, script of clock readings, choice of the kernel's and deadline, a token waiting as the park begins is taken (the park is never asleep, and where it returned it said Ready), and a park with no token and no step of the unpark's never says Ready. Evidence: Lean blaze_core.wait.parking.a_park_is_ready_exactly_for_a_token.spec.proof.
- **`blaze-core::wait::parking::a_park_keeps_its_deadline#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from the theorem function a_park_keeps_its_deadline holds of the models of the real park and unpark on the kernel whose wait has a deadline and the world's clock: for every schedule, every script of clock readings, every choice of the kernel's and every deadline or none, a park that says its deadline passed has one and the clock when the schedule ends is at or past it, and a park asleep when the schedule ends has a deadline the clock has not reached. Evidence: Lean blaze_core.wait.parking.a_park_keeps_its_deadline.spec.proof.
- **`blaze-core::wait::parking::a_park_left_alone_returns_or_sleeps#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from the theorem function a_park_left_alone_returns_or_sleeps holds of the models of the real park and unpark on the kernel whose wait has a deadline and the world's clock: after every schedule of the two over one word (empty or holding a token), every script of clock readings, every choice of the kernel's and every deadline or none, eight more steps of the park alone with the kernel quiet leave it returned or asleep, never running (31 reachable states; the longest run alone is six steps). Evidence: Lean blaze_core.wait.parking.a_park_left_alone_returns_or_sleeps.spec.proof.
- **`blaze-core::wait::parking::no_unpark_is_lost#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function no_unpark_is_lost holds of its model, the real park and unpark of wait/parking.rs as programs over shared cells: for every schedule of the two as two threads one atomic operation at a time, every choice of the kernel's (a wait returned for nothing, or told its time ran out where the park has a deadline), every reading of a clock that stands still and every deadline or none, no run ends with the unpark returned and the park asleep with no wake coming; where both returned the park took the token and the word is empty, or it left without it (at its deadline, or because its clock stood still) before the token came and the token is still there; a park says its deadline passed only where it has one; and nothing panics. Evidence: Lean blaze_core.wait.parking.no_unpark_is_lost.spec.proof.
- **`blaze-core::wait::reaping::a_reaped_child_is_reported#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function a_reaped_child_is_reported holds of its model: for a child that runs or has exited with any status, every moment its exit comes relative to the reap's calls (between the first look and the wait, during the wait, or never), the kernel told the exit or the deadline where both come in one wait, and every deadline or none, the real reap against the children's world never fails, reports a child it reaped with the status it exited with and leaves it reaped, and where it ends at its deadline there was one, the child is not reaped and had not exited when the wait began. Evidence: Lean blaze_core.wait.reaping.a_reaped_child_is_reported.spec.proof.
- **`blaze-core::wait::retry::a_retry_waits_what_is_left#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function a_retry_waits_what_is_left holds of its model: from every state of a blocking wait and every reading of the clock after a call that was not ready, the wait ends exactly when its deadline has passed at that reading, and where it goes on the next call is given what is left of the deadline at that reading, never an earlier timeout; and nothing panics. Evidence: Lean blaze_core.wait.retry.a_retry_waits_what_is_left.spec.proof.
- **`blaze-core::wait::retry::a_stopped_clock_ends_the_wait#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function a_stopped_clock_ends_the_wait holds of its model: from every state of a blocking wait, 65,536 calls in a row that return not ready with the clock at or before the wait's last reading do not all say again: the deadline passes or the wait fails, naming the clock. Evidence: Lean blaze_core.wait.retry.a_stopped_clock_ends_the_wait.spec.proof.
- **`blaze-core::wait::retry::a_wait_ends_by_its_deadline#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function a_wait_ends_by_its_deadline holds of its model: for every start, deadline or none, event or none, lateness and list of answers, the real retry loop (drive), its calls answered from the list, each answer one the blocking call's world allows (interrupted, woken for nothing or timed out early at any moment before the event, read up to the lateness after), does not fail or panic, ends at most the lateness past its deadline, says the deadline passed only at a reading that has passed it and never where the event came the lateness or more before it, and with no deadline ends only ready. Evidence: Lean blaze_core.wait.retry.a_wait_ends_by_its_deadline.spec.proof.
- **`blaze-core::world::asks::a_synced_append_survives_a_crash#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function a_synced_append_survives_a_crash holds of its model, the disk world with effects in flight: from every well-formed disk within the bounds with nothing in flight, bytes are appended to a file and told done, a sync of the file is asked, and while it is in flight more is appended to the file (done or failed part way) and other syncs of it are asked and told, in any order and with any answers the world allows; once the first sync is told, after every crash the world allows the file is there and begins with everything it read as when that sync was asked; and nothing panics or fails to end. Evidence: Lean blaze_core.world.asks.a_synced_append_survives_a_crash.spec.proof.
- **`blaze-core::world::clock::a_timer_never_fires_early#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function a_timer_never_fires_early holds of its model: for every clock, wait and reading, a timer the clock world allows fired waited at least its time (or its deadline did not fit a u64 and the reading is the last there is), the clock after the reading allows none before it, and nothing overflows or panics. Evidence: Lean blaze_core.world.clock.a_timer_never_fires_early.spec.proof.
- **`blaze-core::world::disk::a_crash_cuts_an_appended_file_to_a_prefix#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function a_crash_cuts_an_appended_file_to_a_prefix holds of its model: from every well-formed disk within the bounds, a file whose changes not synced are all appends and that no crash may undo is, after every cut a crash is allowed to make, still there, begins with all its durable bytes and is a prefix of what it read as; and nothing panics or fails to end. Evidence: Lean blaze_core.world.disk.a_crash_cuts_an_appended_file_to_a_prefix.spec.proof.
- **`blaze-core::world::disk::a_crash_keeps_a_synced_file#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function a_crash_keeps_a_synced_file holds of its model: from every well-formed disk within the bounds, once a sync of a file that covers all its changes has completed, after every cut a crash is allowed to make the file is there and reads as it did, whatever undone writes and renames of other files are put back; and nothing panics or fails to end. Evidence: Lean blaze_core.world.disk.a_crash_keeps_a_synced_file.spec.proof.
- **`blaze-core::world::disk::a_crash_keeps_what_a_barrier_ordered#1`** *proved* proved (`tools/lean/theorems.json`): The statement generated from blaze-core's theorem function a_crash_keeps_what_a_barrier_ordered holds of its model: from every well-formed disk within the bounds, after a barrier of a file that covers all its changes and then an append to any file, a cut a crash is allowed to make that keeps any part of that append keeps whole every change the barrier covered; and nothing panics or fails to end. Evidence: Lean blaze_core.world.disk.a_crash_keeps_what_a_barrier_ordered.spec.proof.
- **`blaze-fixed::planted::has#13`** *unverified* trusted (`crates/blaze-fixed/src/planted.rs:62`): `has` is pure Unverified: Plant wraps a plain Copy + Eq unit enum.
- **`blaze-fixed::planted::has#14`** *unverified* trusted (`crates/blaze-fixed/src/planted.rs:62`): `has` is nopanic Unverified: Plant wraps a plain Copy + Eq unit enum.
- **`blaze-fixed::planted::has#15`** *unverified* trusted (`crates/blaze-fixed/src/planted.rs:62`): `has` is noalloc Unverified: Plant wraps a plain Copy + Eq unit enum.
- **`blaze-fixed::planted::has#16`** *unverified* trusted (`crates/blaze-fixed/src/planted.rs:62`): `has` is nonblocking Unverified: Plant wraps a plain Copy + Eq unit enum.
- **`blaze-fixed::planted::has#5`** *unverified* trusted (`crates/blaze-fixed/src/planted.rs:31`): `has` is pure Unverified: Plants impls are plain Copy + Eq unit enums.
- **`blaze-fixed::planted::has#6`** *unverified* trusted (`crates/blaze-fixed/src/planted.rs:31`): `has` is nopanic Unverified: Plants impls are plain Copy + Eq unit enums.
- **`blaze-fixed::planted::has#7`** *unverified* trusted (`crates/blaze-fixed/src/planted.rs:31`): `has` is noalloc Unverified: Plants impls are plain Copy + Eq unit enums.
- **`blaze-fixed::planted::has#8`** *unverified* trusted (`crates/blaze-fixed/src/planted.rs:31`): `has` is nonblocking Unverified: Plants impls are plain Copy + Eq unit enums.
- **`blaze-kit::chunked::Block#1`** *none* none (`crates/blaze-kit/src/chunked.rs:63`): `refs` is the number of chunk words (in any set) that point here, at least 1.
- **`blaze-kit::chunked::Block#2`** *none* none (`crates/blaze-kit/src/chunked.rs:64`): `count` is the number of bits set in `words`, strictly between 0 and the chunk's bits.
- **`blaze-kit::chunked::Block#3`** *none* none (`crates/blaze-kit/src/chunked.rs:65`): Bits past the domain (in a set's last chunk) are 0.
- **`blaze-kit::chunked::Block#4`** *none* none (`crates/blaze-kit/src/chunked.rs:66`): `alloc` made this block, for `Layout::new::<Block<A>>()`, and frees it.
- **`blaze-kit::chunked::Block#5`** *none* none (`crates/blaze-kit/src/chunked.rs:67`): `next` links the block into a list of spare blocks while a combine holds it, else null.
- **`blaze-ladder::argv::Argv#1`** *none* none (`crates/blaze-ladder/src/argv.rs:33`): 1. `text` holds `name` and each of `rest`, in order, each followed by one NUL byte, and none holds a NUL of its own ([`Argv::new_in`] refuses one). 2. `pointers` holds `1 + rest.len()` pointers, the `i`th to the first byte of argument `i` in `text`, then one null pointer: C's `argv` with `argv[argc] == NULL` (C17 5.1.2.2.1: "argv[argc] shall be a null pointer"). 3. Neither vector grows after `new_in` returns, so the pointers stay where they point until the `Argv` is dropped (moving the `Argv` moves no heap bytes). 4. `1 + rest.len() <= i32::MAX`: `argc` is a C `int`.
- **`blaze-own::alloc_ref::allocate#1`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:566`): `allocate` is pure Unverified: erased Allocator vtable entry never blocks, suspends, or mutates ambient state.
- **`blaze-own::alloc_ref::allocate_zeroed#1`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:573`): `allocate_zeroed` is pure Unverified: erased Allocator vtable entry never blocks, suspends, or mutates ambient state.
- **`blaze-own::alloc_ref::deallocate#1`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:581`): `deallocate` is pure Unverified: erased Allocator vtable entry never blocks, suspends, or mutates ambient state.
- **`blaze-own::alloc_ref::deallocate#2`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:581`): `deallocate` is noalloc Unverified: erased Allocator::deallocate vtable entry never allocates.
- **`blaze-own::alloc_ref::extend_top#2`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:633`): `extend_top` is pure Unverified: erased ExtendTop vtable entry never blocks, suspends, or mutates ambient state.
- **`blaze-own::alloc_ref::grow#1`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:588`): `grow` is pure Unverified: erased Allocator vtable entry never blocks, suspends, or mutates ambient state.
- **`blaze-own::alloc_ref::grow_zeroed#1`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:595`): `grow_zeroed` is pure Unverified: erased Allocator vtable entry never blocks, suspends, or mutates ambient state.
- **`blaze-own::alloc_ref::refusal#1`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:614`): `refusal` is pure Unverified: erased Describe vtable entry only reads allocator metadata.
- **`blaze-own::alloc_ref::refusal#2`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:614`): `refusal` is noalloc Unverified: erased Describe vtable entry never allocates.
- **`blaze-own::alloc_ref::shrink#1`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:602`): `shrink` is pure Unverified: erased Allocator vtable entry never blocks, suspends, or mutates ambient state.
- **`blaze-own::alloc_ref::who#1`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:622`): `who` is pure Unverified: erased Describe vtable entry only reads allocator metadata.
- **`blaze-own::alloc_ref::who#2`** *unverified* trusted (`crates/blaze-own/src/alloc_ref.rs:622`): `who` is noalloc Unverified: erased Describe vtable entry never allocates.
- **`blaze-own::arc::Arc#1`** *none* none (`crates/blaze-own/src/arc.rs:63`): `ptr` points to a block `alloc` (or an equivalent clone) returned for `Layout::for_value(&*ptr)`, whose `strong` count includes this owner, so `value` is live.
- **`blaze-own::arc::Weak#1`** *none* none (`crates/blaze-own/src/arc.rs:77`): `ptr` points to a block as `Arc`'s whose `weak` count includes this reference, so the block, though maybe not the value, is live.
- **`blaze-own::boxed::Box#1`** *none* none (`crates/blaze-own/src/boxed.rs:41`): `ptr` points to a live `T`. When `Layout::for_value` of it has a size, the block is one `alloc` returned for that layout; when the size is 0 nothing is allocated and `ptr` is dangling and aligned.
- **`blaze-own::btree::Leaf#1`** *none* none (`crates/blaze-own/src/btree.rs:117`): `keys[..len]` and `vals[..len]` are written, the keys strictly increasing; `parent` is the internal node whose edge `parent_idx` this is, `None` for the root.
- **`blaze-own::deque::Drain#1`** *none* none (`crates/blaze-own/src/deque.rs:499`): The ring's length is `start` and its head unchanged; indices `front..back` hold the values not yet given out, `end..len` the values after the range.
- **`blaze-own::deque::VecDeque#1`** *none* none (`crates/blaze-own/src/deque.rs:35`): `head < capacity` (or 0 when nothing is allocated); the `len` values are in the slots `head, head + 1, ..` taken modulo the capacity; `len <= capacity`.
- **`blaze-own::disjoint_ranges::DisjointRanges#1`** *tested* evidenced (`crates/blaze-own/src/disjoint_ranges.rs:15`): Every entry `(start, end)` satisfies `start <= end`. Evidence: `tests::try_from_sorted_disjoint_validates_invariants`.
- **`blaze-own::disjoint_ranges::DisjointRanges#2`** *tested* evidenced (`crates/blaze-own/src/disjoint_ranges.rs:16`): Every adjacent pair `(s0, e0), (s1, e1)` satisfies `e0 < s1` (strictly ascending and disjoint). Evidence: `tests::try_from_sorted_disjoint_validates_invariants`.
- **`blaze-own::disjoint_ranges::DisjointRanges#3`** *none* none (`crates/blaze-own/src/disjoint_ranges.rs:18`): Zero allocation, `#![no_std]`, zero `unsafe`.
- **`blaze-own::error::fail#1`** *unverified* trusted (`crates/blaze-own/src/error.rs:52`): `fail` is pure Unverified: formatting AllocFailure in panic! never blocks, suspends, or mutates ambient state.
- **`blaze-own::error::fail_in#1`** *unverified* trusted (`crates/blaze-own/src/error.rs:63`): `fail_in` is pure Unverified: Describe::refusal only reads allocator refusal metadata before panicking; never blocks, suspends, or mutates ambient state.
- **`blaze-own::indexed_vec::RawParts#1`** *tested* evidenced (`crates/blaze-own/src/indexed_vec.rs:178`): For zero-sized `T`: `cap == I::MAX`, `ptr` is dangling and aligned, and nothing is ever allocated. Evidence: `tests::frame_vec_zst_and_small_index_overflow`.
- **`blaze-own::indexed_vec::RawParts#2`** *tested* evidenced (`crates/blaze-own/src/indexed_vec.rs:180`): For non-ZST `T` with `cap == 0`: `len == 0`, `ptr` is dangling and aligned, and nothing is allocated. Evidence: `tests::layout_sizes_and_niches`.
- **`blaze-own::indexed_vec::RawParts#3`** *tested* evidenced (`crates/blaze-own/src/indexed_vec.rs:182`): Otherwise `ptr` points to a block allocated by the matching branded allocator/arena for `Layout::array::<T>(cap.to_usize())`, `len <= cap`, and slots `0..len` hold initialized `T`s. Evidence: `tests::unmanaged_vec_every_failure_preserves_contents_and_zero_leaks`.
- **`blaze-own::os_str::strip_byte_prefix#1`** *unverified* trusted (`crates/blaze-own/src/os_str.rs:188`): `strip_byte_prefix` is pure Unverified: split_at_checked returns sub-slices without mutating state.
- **`blaze-own::os_str::strip_byte_suffix#1`** *unverified* trusted (`crates/blaze-own/src/os_str.rs:197`): `strip_byte_suffix` is pure Unverified: split_at_checked returns sub-slices without mutating state.
- **`blaze-own::os_str::to_str#2`** *unverified* trusted (`crates/blaze-own/src/os_str.rs:87`): `to_str` is nopanic Unverified: core::str::from_utf8 returns Err on invalid UTF-8 and never panics.
- **`blaze-own::raw::RawBuf#1`** *none* none (`crates/blaze-own/src/raw.rs:19`): `T` sized 0: `cap` is `usize::MAX` and nothing is ever allocated; `ptr` is dangling, aligned.
- **`blaze-own::raw::RawBuf#2`** *none* none (`crates/blaze-own/src/raw.rs:21`): `cap` 0: `ptr` is dangling, aligned, and nothing is allocated.
- **`blaze-own::raw::RawBuf#3`** *none* none (`crates/blaze-own/src/raw.rs:22`): Otherwise `ptr` is a block `alloc` returned for `Layout::array::<T>(cap)` (at least that size; the excess is not used), which this value frees when dropped.
- **`blaze-own::raw::RawBuf#4`** *none* none (`crates/blaze-own/src/raw.rs:25`): Dropping it frees the block and drops no `T`: which slots hold values is the owner's to know.
- **`blaze-own::raw_soa::RawSoa#1`** *none* none (`crates/blaze-own/src/raw_soa.rs:53`): When `C::ROW_SIZE == 0`: `cap == u32::MAX`, `base == dangling_for::<C>()`, and nothing is allocated.
- **`blaze-own::raw_soa::RawSoa#2`** *none* none (`crates/blaze-own/src/raw_soa.rs:55`): When `C::ROW_SIZE != 0 && cap == 0`: `len == 0`, `base == dangling_for::<C>()`, and nothing is allocated.
- **`blaze-own::raw_soa::RawSoa#3`** *none* none (`crates/blaze-own/src/raw_soa.rs:57`): Otherwise `base` is a live block allocated for `layout_for::<C>(cap as usize)` by the matching branded allocator/arena, column `field` starts at `col_start_in::<C>(base, cap as usize, field)`, `len <= cap`, and rows `0..len` of every column hold initialized values.
- **`blaze-own::rc::Rc#1`** *none* none (`crates/blaze-own/src/rc.rs:45`): As `Arc`'s: `ptr` is a block of `alloc` (or an equivalent clone) for `Layout::for_value` of it, whose `strong` count includes this owner.
- **`blaze-own::soa::Soa#1`** *none* none (`crates/blaze-own/src/soa.rs:584`): `base` is a block of `alloc` for `Soa::layout(cap)` when `cap != 0` and rows are not sized 0, else dangling aligned to `C::ALIGN`; column `field` starts at `base + C::PREFIX[field] * cap`; rows `0..len` of every column hold values; `len <= cap`; `cap` is `usize::MAX` when rows are sized 0.
- **`blaze-own::thin_arc::ThinArc#1`** *tested* evidenced (`crates/blaze-own/src/thin_arc.rs:115`): For every public constructor of `ThinArc`, `ptr` points to a live block allocated by `alloc` with `block_layout::<H, T, A>(len)`, with full-block provenance; its `HeaderPrefix`, `alloc`, `header`, and `len` trailing `T` values at `data_offset::<H, T, A>()` are initialized, and `strong` accounts for this handle (or is immortal). Evidence: `tests::drop_counts_no_leaks_no_double_drops`.
- **`blaze-own::thin_arc::ThinArc#2`** *tested* evidenced (`crates/blaze-own/src/thin_arc.rs:119`): For the private empty-string sentinel used exclusively by [`ThinStr`], `ptr` points to [`EMPTY_STR`] (`strong == u32::MAX`, `len == 0`) and only `HeaderPrefix` is ever read. Evidence: `tests::thin_str_roundtrip_eq_hash_and_empty_zero_alloc`.
- **`blaze-own::vec::Drain#1`** *none* none (`crates/blaze-own/src/vec.rs:1320`): The vector's length is the range's start; slots `front..back` hold the values not yet given out, `tail_start..tail_start + tail_len` the values after the range, which the drop moves down to the length.
- **`blaze-own::vec::IntoIter#1`** *none* none (`crates/blaze-own/src/vec.rs:1232`): Slots `front..back` of `buf` hold the values not yet given out.
- **`blaze-own::vec::Vec#1`** *none* none (`crates/blaze-own/src/vec.rs:36`): The first `len` slots of `buf` hold values; `len <= buf.capacity()`.
- **`blaze-own::vec::as_slice#1`** *unverified* trusted (`crates/blaze-own/src/vec.rs:167`): `as_slice` is pure Unverified: core::slice::raw::from_raw_parts constructs a shared slice without mutating state.
- **`blaze-own::vec::index#1`** *unverified* trusted (`crates/blaze-own/src/vec.rs:955`): `index` is pure Unverified: core::slice::SliceIndex is sealed; slice indexing never blocks, suspends, or mutates ambient state.
- **`blaze-own::vec::index#2`** *unverified* trusted (`crates/blaze-own/src/vec.rs:955`): `index` is noalloc Unverified: core::slice::SliceIndex is sealed; slice indexing never allocates.
- **`blaze-own::vec::index_mut#1`** *unverified* trusted (`crates/blaze-own/src/vec.rs:964`): `index_mut` is pure Unverified: core::slice::SliceIndex is sealed; slice indexing never blocks, suspends, or mutates ambient state.
- **`blaze-own::vec::index_mut#2`** *unverified* trusted (`crates/blaze-own/src/vec.rs:964`): `index_mut` is noalloc Unverified: core::slice::SliceIndex is sealed; slice indexing never allocates.
- **`blaze-sim::check::ended#10`** *unverified* trusted (`crates/blaze-sim/src/check.rs:79`): `ended` is nonblocking Unverified: error Display impls do not block.
- **`blaze-sim::check::ended#9`** *unverified* trusted (`crates/blaze-sim/src/check.rs:79`): `ended` is pure Unverified: error Display impls format values without external state or blocking.
- **`blaze-sim::check::report#1`** *unverified* trusted (`crates/blaze-sim/src/check.rs:991`): `report` is pure Unverified: formatting Verdict and Location into String never blocks, suspends, or mutates ambient state.
- **`blaze-sim::check::report#2`** *unverified* trusted (`crates/blaze-sim/src/check.rs:991`): `report` is nonblocking Unverified: formatting Verdict and Location into String never blocks.
- **`blaze-sim::flight::kill#2`** *unverified* trusted (`crates/blaze-sim/src/flight.rs:135`): `kill` is nopanic Unverified: Vec::clear truncates to 0 without underflow; in-flight elements do not panic on drop.
- **`blaze-sim::kind::of_test#2`** *unverified* trusted (`crates/blaze-sim/src/kind.rs:64`): `of_test` is nopanic Unverified: str::get(start..) returns Option and core::str::is_char_boundary's internal check never panics.
- **`blaze-sim::shrink::new_in#1`** *unverified* trusted (`crates/blaze-sim/src/shrink.rs:231`): `new_in` is pure Unverified: Allocator::clone copies an allocator handle without side effects.
- **`blaze-sim::shrink::new_in#2`** *unverified* trusted (`crates/blaze-sim/src/shrink.rs:231`): `new_in` is nonblocking Unverified: Allocator::clone copies an allocator handle without blocking.
- **`blaze-sim::shrink::take_spans#1`** *unverified* trusted (`crates/blaze-sim/src/shrink.rs:434`): `take_spans` is pure Unverified: slice::sort_unstable_by on Span with a pure comparator never blocks, suspends, or mutates ambient state.
- **`blaze-sim::tape::int#1`** *unverified* trusted (`crates/blaze-sim/src/tape.rs:809`): `int` is nopanic Unverified: Int is sealed to primitive integers whose draw_int never panics.
- **`blaze-sim::tape::int#2`** *unverified* trusted (`crates/blaze-sim/src/tape.rs:809`): `int` is noalloc Unverified: Int is sealed to primitive integers whose draw_int never allocates.
- **`blaze-sim::tape::int#3`** *unverified* trusted (`crates/blaze-sim/src/tape.rs:809`): `int` is nonblocking Unverified: Int is sealed to primitive integers whose draw_int never blocks.
- **`blaze-sim::tape::new_in#1`** *unverified* trusted (`crates/blaze-sim/src/tape.rs:109`): `new_in` is pure Unverified: Allocator::clone copies an allocator handle without side effects.
- **`blaze-sim::tape::new_in#2`** *unverified* trusted (`crates/blaze-sim/src/tape.rs:109`): `new_in` is nopanic Unverified: Allocator::clone copies an allocator handle without panicking.
- **`blaze-sim::tape::new_in#3`** *unverified* trusted (`crates/blaze-sim/src/tape.rs:109`): `new_in` is nonblocking Unverified: Allocator::clone copies an allocator handle without blocking.
- **`blaze-sim::text::print_runs#1`** *unverified* trusted (`crates/blaze-sim/src/text.rs:132`): `print_runs` is pure Unverified: fmt::write of u64/usize into &mut String never blocks, suspends, or mutates ambient state.
- **`blaze-sim::text::print_runs#2`** *unverified* trusted (`crates/blaze-sim/src/text.rs:132`): `print_runs` is nonblocking Unverified: fmt::write of u64/usize into &mut String never blocks.
- **`blaze-sqlite::CText#1`** *none* none (`crates/blaze-sqlite/src/lib.rs:534`): `CText::bytes` ends in a NUL and holds no other. Upheld by `nul_terminated`, its one constructor.
- **`blaze-sqlite::Connection#1`** *none* none (`crates/blaze-sqlite/src/lib.rs:450`): `Connection::db` is an open `sqlite3` handle from when the connection is made until its drop, which alone closes it. Upheld by `Connection::open_named`, the one constructor, and `Connection::drop`.
- **`blaze-sqlite::Raw#1`** *none* none (`crates/blaze-sqlite/src/lib.rs:522`): `Raw::stmt` is a live statement prepared on `Raw::connection`, finalized by the raw's drop and by nothing else. Upheld by `Raw::prepare`, the one constructor, and `Raw::drop`.
- **`blaze-sqlite::Text#1`** *none* none (`crates/blaze-sqlite/src/lib.rs:98`): `Text::bytes` is UTF-8. Upheld by its constructors (`Text::of`, `Text::empty`, `Text::lossy`, `Text::from_utf8`) and by `Text::push_str`, the one way it grows, which appends a whole `str`.
- **`blaze-std::block::superblock::superblock_digest#1`** *unverified* trusted (`crates/blaze-std/src/block/superblock.rs:87`): `superblock_digest` is noalloc Unverified: BLAKE3 hashes in fixed stack state with zero heap allocation.
- **`blaze-std::block::superblock::superblock_digest#2`** *unverified* trusted (`crates/blaze-std/src/block/superblock.rs:87`): `superblock_digest` is nopanic Unverified: BLAKE3 update/finalize operates on bounded stack chunks and never panics.
- **`blaze-std::clock::checked_add#2`** *unverified* trusted (`crates/blaze-std/src/clock.rs:54`): `checked_add` is nopanic Unverified: core::time::Duration::checked_add returns None on overflow and never panics.
- **`blaze-std::clock::checked_sub#2`** *unverified* trusted (`crates/blaze-std/src/clock.rs:64`): `checked_sub` is nopanic Unverified: core::time::Duration::checked_sub returns None on underflow and never panics.
- **`blaze-std::cx::stopped#1`** *unverified* trusted (`crates/blaze-std/src/cx.rs:1121`): `stopped` is noalloc Unverified: Io::now reads the monotonic clock without allocating.
- **`blaze-std::cx::stopped#2`** *unverified* trusted (`crates/blaze-std/src/cx.rs:1121`): `stopped` is nonblocking Unverified: Io::now reads the monotonic clock without blocking.
- **`blaze-std::env::new#1`** *unverified* trusted (`crates/blaze-std/src/env.rs:90`): `new` is pure Unverified: Arc::from(raw) allocates a fresh immutable Arc<str> and never mutates ambient state.
- **`blaze-std::eval::code_id_of#1`** *unverified* trusted (`crates/blaze-std/src/eval.rs:136`): `code_id_of` is pure Unverified: hashes static TypeInfo metadata under a fixed domain key.
- **`blaze-std::eval::code_id_of#2`** *unverified* trusted (`crates/blaze-std/src/eval.rs:136`): `code_id_of` is nopanic Unverified: Feed::write_str is infallible and POINT_DOMAIN fits DOMAIN_SLOTS.
- **`blaze-std::eval::code_id_of#3`** *unverified* trusted (`crates/blaze-std/src/eval.rs:136`): `code_id_of` is noalloc Unverified: hashes into a fixed-size stack BLAKE3 state.
- **`blaze-std::eval::code_id_of#4`** *unverified* trusted (`crates/blaze-std/src/eval.rs:136`): `code_id_of` is nonblocking Unverified: reads the static domain key cache without blocking.
- **`blaze-std::eval::new_in#1`** *unverified* trusted (`crates/blaze-std/src/eval.rs:1072`): `new_in` is noalloc Unverified: capacity is None (0), so Map::new creates an empty table without calling Frame::allocate.
- **`blaze-std::eval::new_in#2`** *unverified* trusted (`crates/blaze-std/src/eval.rs:1072`): `new_in` is nonblocking Unverified: capacity is None (0), so Map::new never grows or locks Region.
- **`blaze-std::guest::current#1`** *unverified* trusted (`crates/blaze-std/src/guest.rs:187`): `current` is nopanic Unverified: hosted Cx is only valid inside its bstd_hosted_start run.
- **`blaze-std::guest::current#2`** *unverified* trusted (`crates/blaze-std/src/guest.rs:187`): `current` is noalloc Unverified: reads the thread-local current run pointer without allocating.
- **`blaze-std::guest::current#3`** *unverified* trusted (`crates/blaze-std/src/guest.rs:187`): `current` is nonblocking Unverified: reads the thread-local current run pointer without blocking.
- **`blaze-std::image::png::decode#1`** *unverified* trusted (`crates/blaze-std/src/image/png.rs:172`): `decode` is pure Unverified: blaze_deflate::ZlibInto::feed is deterministic pure inflation; only Huffman::build's Iterator::sum lacks an expect row.
- **`blaze-std::image::png::encode#1`** *unverified* trusted (`crates/blaze-std/src/image/png.rs:347`): `encode` is pure Unverified: Allocator::clone copies an allocator handle without side effects.
- **`blaze-std::image::png::encode#2`** *unverified* trusted (`crates/blaze-std/src/image/png.rs:347`): `encode` is nonblocking Unverified: Allocator::clone copies an allocator handle without blocking.
- **`blaze-std::io::clone#1`** *unverified* trusted (`crates/blaze-std/src/io.rs:375`): `clone` is nopanic Unverified: Arc::clone only aborts on isize::MAX refcount overflow.
- **`blaze-std::kv::of#2`** *unverified* trusted (`crates/blaze-std/src/kv.rs:68`): `of` is nopanic Unverified: str::get(..cut) returns Option and core::str::is_char_boundary's internal check never panics.
- **`blaze-std::mem::alloc_slice_copy#1`** *unverified* trusted (`crates/blaze-std/src/mem.rs:440`): `alloc_slice_copy` is nonblocking Unverified: Frame bump allocation only takes Region's short internal mutex (and one-time Mutex::init), never performs blocking I/O.
- **`blaze-std::mem::alloc_str#1`** *unverified* trusted (`crates/blaze-std/src/mem.rs:434`): `alloc_str` is nonblocking Unverified: Frame bump allocation only takes Region's short internal mutex (and one-time Mutex::init), never performs blocking I/O.
- **`blaze-std::mem::as_slice#1`** *unverified* trusted (`crates/blaze-std/src/mem.rs:299`): `as_slice` is pure Unverified: borrows the backing byte slice via from_raw_parts without mutating ambient state.
- **`blaze-std::mem::clear#1`** *unverified* trusted (`crates/blaze-std/src/mem.rs:320`): `clear` is nopanic Unverified: Vec<u8>::clear truncates to 0 without underflow or Drop panics.
- **`blaze-std::mem::grow_zeroed#1`** *unverified* trusted (`crates/blaze-std/src/mem.rs:280`): `grow_zeroed` is noalloc Unverified: allocates only from caller's explicit Frame, never ambient global heap (ignoring pthread Mutex::init OnceBox in Region::grow).
- **`blaze-std::mem::grow_zeroed#2`** *unverified* trusted (`crates/blaze-std/src/mem.rs:280`): `grow_zeroed` is nonblocking Unverified: Frame bump allocation only takes Region's short internal mutex (and one-time Mutex::init), never performs blocking I/O.
- **`blaze-std::mem::truncate#1`** *unverified* trusted (`crates/blaze-std/src/mem.rs:291`): `truncate` is nopanic Unverified: blaze_own::Vec::truncate only shrinks len and never panics for u8.
- **`blaze-std::mem::try_extend#1`** *unverified* trusted (`crates/blaze-std/src/mem.rs:260`): `try_extend` is noalloc Unverified: allocates only from caller's explicit Frame, never ambient global heap (ignoring pthread Mutex::init OnceBox in Region::grow).
- **`blaze-std::mem::try_extend#2`** *unverified* trusted (`crates/blaze-std/src/mem.rs:260`): `try_extend` is nonblocking Unverified: Frame bump allocation only takes Region's short internal mutex (and one-time Mutex::init), never performs blocking I/O.
- **`blaze-std::mem::try_reserve#1`** *unverified* trusted (`crates/blaze-std/src/mem.rs:269`): `try_reserve` is noalloc Unverified: allocates only from caller's explicit Frame, never ambient global heap (ignoring pthread Mutex::init OnceBox in Region::grow).
- **`blaze-std::mem::try_reserve#2`** *unverified* trusted (`crates/blaze-std/src/mem.rs:269`): `try_reserve` is nonblocking Unverified: Frame bump allocation only takes Region's short internal mutex (and one-time Mutex::init), never performs blocking I/O.
- **`blaze-std::narrow::allows#1`** *unverified* trusted (`crates/blaze-std/src/narrow.rs:28`): `allows` is nopanic Unverified: capability key PartialEq impls never panic.
- **`blaze-std::narrow::allows#2`** *unverified* trusted (`crates/blaze-std/src/narrow.rs:28`): `allows` is noalloc Unverified: capability key PartialEq impls never allocate.
- **`blaze-std::narrow::allows#3`** *unverified* trusted (`crates/blaze-std/src/narrow.rs:28`): `allows` is nonblocking Unverified: capability key PartialEq impls never block.
- **`blaze-std::narrow::nothing#1`** *unverified* trusted (`crates/blaze-std/src/narrow.rs:20`): `nothing` is pure Unverified: empty Arc<[T]> allocation never blocks, suspends, or mutates ambient state.
- **`blaze-std::narrow::nothing#2`** *unverified* trusted (`crates/blaze-std/src/narrow.rs:20`): `nothing` is nonblocking Unverified: empty Arc<[T]> allocation never blocks.
- **`blaze-std::narrow::only#1`** *unverified* trusted (`crates/blaze-std/src/narrow.rs:46`): `only` is nonblocking Unverified: capability key Clone impls and Arc<[T]> allocation never block.
- **`blaze-std::net::datagrams::reaches#1`** *unverified* trusted (`crates/blaze-std/src/net/datagrams.rs:46`): `reaches` is nopanic Unverified: HostPort::socket_addr only calls str::strip_prefix(char) whose char::encode_utf8 into [u8; 4] never panics.
- **`blaze-std::own::raw::text#1`** *unverified* trusted (`crates/blaze-std/src/own/raw.rs:211`): `text` is pure Unverified: from_raw_parts constructs a read-only subslice of bytes without mutating ambient state.
- **`blaze-std::own::shares::plain::new#1`** *unverified* trusted (`crates/blaze-std/src/own/shares/plain.rs:35`): `new` is pure Unverified: Box::new allocates a fresh heap slot owned by Shares and never mutates ambient state.
- **`blaze-std::path::extension#1`** *unverified* trusted (`crates/blaze-std/src/path.rs:190`): `extension` is nopanic Unverified: str::get returns Option and core::str::is_char_boundary's internal check never panics.
- **`blaze-std::path::file_name#1`** *unverified* trusted (`crates/blaze-std/src/path.rs:165`): `file_name` is nopanic Unverified: str::get returns Option and core::str::is_char_boundary's internal check never panics.
- **`blaze-std::path::file_stem#1`** *unverified* trusted (`crates/blaze-std/src/path.rs:202`): `file_stem` is nopanic Unverified: str::get returns Option and core::str::is_char_boundary's internal check never panics.
- **`blaze-std::path::join#1`** *unverified* trusted (`crates/blaze-std/src/path.rs:146`): `join` is nonblocking Unverified: formatting into a String and blaze_core::FileName::new never block.
- **`blaze-std::path::new#1`** *unverified* trusted (`crates/blaze-std/src/path.rs:116`): `new` is pure Unverified: blaze_core::FileName::new only validates UTF-8 bytes and allocates; never blocks, suspends, or mutates ambient state.
- **`blaze-std::path::new#2`** *unverified* trusted (`crates/blaze-std/src/path.rs:116`): `new` is nonblocking Unverified: blaze_core::FileName::new never blocks.
- **`blaze-std::path::parent_str#1`** *unverified* trusted (`crates/blaze-std/src/path.rs:180`): `parent_str` is nopanic Unverified: str::get returns Option and core::str::is_char_boundary's internal check never panics.
- **`blaze-std::path::parts#1`** *unverified* trusted (`crates/blaze-std/src/path.rs:157`): `parts` is nopanic Unverified: char::encode_utf8 uses a 4-byte stack buffer for ASCII '/' and never panics.
- **`blaze-std::path::strip_prefix#1`** *unverified* trusted (`crates/blaze-std/src/path.rs:216`): `strip_prefix` is nopanic Unverified: str::get returns Option and core::str::is_char_boundary's internal check never panics.
- **`blaze-std::requests::handler#1`** *unverified* trusted (`crates/blaze-std/src/requests.rs:403`): `handler` is pure Unverified: allocates the handler once in the caller's SharedAlloc.
- **`blaze-std::requests::handler#2`** *unverified* trusted (`crates/blaze-std/src/requests.rs:403`): `handler` is nonblocking Unverified: SharedAlloc::allocate is non-blocking.
- **`blaze-std::requests::new#1`** *unverified* trusted (`crates/blaze-std/src/requests.rs:166`): `new` is nopanic Unverified: blaze_h1::check_header only scans name/value bytes via Iterator::all/any without panicking.
- **`blaze-std::requests::new#2`** *unverified* trusted (`crates/blaze-std/src/requests.rs:166`): `new` is noalloc Unverified: blaze_h1::check_header only scans name/value bytes without allocating.
- **`blaze-std::requests::new#3`** *unverified* trusted (`crates/blaze-std/src/requests.rs:166`): `new` is nonblocking Unverified: blaze_h1::check_header only scans name/value bytes without blocking.
- **`blaze-std::rng::fill#1`** *unverified* trusted (`crates/blaze-std/src/rng.rs:59`): `fill` is pure Unverified: SplitMix64::fill writes little-endian u64 draws into out without blocking, suspending, or ambient state.
- **`blaze-std::rng::fill#2`** *unverified* trusted (`crates/blaze-std/src/rng.rs:59`): `fill` is noalloc Unverified: SplitMix64::fill writes directly into out and never allocates.
- **`blaze-std::rng::fill#3`** *unverified* trusted (`crates/blaze-std/src/rng.rs:59`): `fill` is nonblocking Unverified: SplitMix64::fill is in-memory PRNG arithmetic and never blocks.
- **`blaze-std::rt::panicking#1`** *unverified* trusted (`crates/blaze-std/src/rt.rs:1141`): `panicking` is nopanic Unverified: std::thread::panicking reads the per-thread panic counter without panicking.
- **`blaze-std::rt::panicking#2`** *unverified* trusted (`crates/blaze-std/src/rt.rs:1141`): `panicking` is noalloc Unverified: std::thread::panicking reads the per-thread panic counter without allocating.
- **`blaze-std::rt::panicking#3`** *unverified* trusted (`crates/blaze-std/src/rt.rs:1141`): `panicking` is nonblocking Unverified: std::thread::panicking reads the per-thread panic counter without blocking.
- **`blaze-std::streams::handler#1`** *unverified* trusted (`crates/blaze-std/src/streams.rs:94`): `handler` is pure Unverified: Arc::new allocates a fresh Arc for the handler and never mutates ambient state.
- **`blaze-std::task::said#1`** *unverified* trusted (`crates/blaze-std/src/task.rs:859`): `said` is nopanic Unverified: Any::type_id is a compiler-generated constant TypeId read.
- **`blaze-std::task::said#2`** *unverified* trusted (`crates/blaze-std/src/task.rs:859`): `said` is noalloc Unverified: Any::type_id allocates nothing.
- **`blaze-std::task::said#3`** *unverified* trusted (`crates/blaze-std/src/task.rs:859`): `said` is nonblocking Unverified: Any::type_id never blocks.
- **`blaze-std::task::worker::thread_name#1`** *unverified* trusted (`crates/blaze-std/src/task/worker.rs:51`): `thread_name` is nopanic Unverified: FixedString<NAME_MOST> holds THREAD_PREFIX plus up to 10 u32 digits; copy_from_slice only copies equal-length slices.
- **`blaze-std::task::worker::thread_name#2`** *unverified* trusted (`crates/blaze-std/src/task/worker.rs:51`): `thread_name` is noalloc Unverified: FixedString<NAME_MOST> writes inline to a stack buffer without allocating.
- **`blaze-std::task::worker::thread_name#3`** *unverified* trusted (`crates/blaze-std/src/task/worker.rs:51`): `thread_name` is nonblocking Unverified: FixedString<NAME_MOST> writes inline to a stack buffer without blocking.
- **`blaze-std::workers::charge_wait#1`** *unverified* trusted (`crates/blaze-std/src/workers.rs:357`): `charge_wait` is noalloc Unverified: Planted::has and blaze_meter::Tally::waited update a fixed inline array without allocating.
- **`blaze-std::workers::charge_wait#2`** *unverified* trusted (`crates/blaze-std/src/workers.rs:357`): `charge_wait` is nonblocking Unverified: Planted::has and blaze_meter::Tally::waited update a fixed inline array without blocking.
- **`blaze-sys::backtrace::registers#1`** *unverified* trusted (`crates/blaze-sys/src/backtrace.rs:41`): `registers` is noalloc Unverified: inline register read touches no memory and never allocates.
- **`blaze-sys::backtrace::registers#2`** *unverified* trusted (`crates/blaze-sys/src/backtrace.rs:41`): `registers` is nopanic Unverified: inline register read never panics.
- **`blaze-sys::backtrace::registers#3`** *unverified* trusted (`crates/blaze-sys/src/backtrace.rs:41`): `registers` is nonblocking Unverified: inline register read never blocks.
- **`blaze-sys::cpu::cpuid#1`** *unverified* trusted (`crates/blaze-sys/src/cpu.rs:442`): `cpuid` is noalloc Unverified: CPUID/XGETBV read-only hardware feature queries: inline assembly never allocates.
- **`blaze-sys::cpu::cpuid#2`** *unverified* trusted (`crates/blaze-sys/src/cpu.rs:442`): `cpuid` is nopanic Unverified: CPUID/XGETBV read-only hardware feature queries: inline assembly never panics.
- **`blaze-sys::linux::wait::clock_gettime_vdso#1`** *unverified* trusted (`crates/blaze-sys/src/linux/wait.rs:320`): `clock_gettime_vdso` is noalloc Unverified: the vDSO's clock_gettime is the kernel's code: it reads the clock page and, for a clock it cannot read there, makes the system call; it calls no code of this process, so no allocator runs.
- **`blaze-sys::linux::wait::clock_gettime_vdso#2`** *unverified* trusted (`crates/blaze-sys/src/linux/wait.rs:320`): `clock_gettime_vdso` is nopanic Unverified: the vDSO's clock_gettime is the kernel's code: it reads the clock page or makes the system call and returns an integer, never unwinding or panicking.
- **`blaze-sys::macos::__error#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:220`): `__error` is noalloc Unverified: libSystem thread-local errno pointer.
- **`blaze-sys::macos::__error#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:220`): `__error` is nopanic Unverified: libSystem thread-local errno pointer.
- **`blaze-sys::macos::__error#3`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:220`): `__error` is nonblocking Unverified: libSystem thread-local errno pointer never blocks.
- **`blaze-sys::macos::__ulock_wait#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:143`): `__ulock_wait` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::__ulock_wait#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:143`): `__ulock_wait` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::__ulock_wait2#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:140`): `__ulock_wait2` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::__ulock_wait2#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:140`): `__ulock_wait2` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::__ulock_wake#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:146`): `__ulock_wake` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::__ulock_wake#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:146`): `__ulock_wake` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::clonefile#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:190`): `clonefile` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::clonefile#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:190`): `clonefile` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::dlopen#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:223`): `dlopen` is noalloc Unverified: libSystem C dyld lookup.
- **`blaze-sys::macos::dlopen#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:223`): `dlopen` is nopanic Unverified: libSystem C dyld lookup.
- **`blaze-sys::macos::dlsym#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:226`): `dlsym` is noalloc Unverified: libSystem C dyld lookup.
- **`blaze-sys::macos::dlsym#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:226`): `dlsym` is nopanic Unverified: libSystem C dyld lookup.
- **`blaze-sys::macos::fclonefileat#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:193`): `fclonefileat` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::fclonefileat#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:193`): `fclonefileat` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::fcntl#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:199`): `fcntl` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::fcntl#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:199`): `fcntl` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::fcopyfile#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:196`): `fcopyfile` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::fcopyfile#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:196`): `fcopyfile` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::getentropy#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:216`): `getentropy` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::getentropy#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:216`): `getentropy` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::getpid#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:453`): `getpid` is nonblocking Unverified: getpid is a non-blocking process id query.
- **`blaze-sys::macos::ioctl#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:205`): `ioctl` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::ioctl#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:205`): `ioctl` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::kevent_id#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:161`): `kevent_id` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::kevent_id#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:161`): `kevent_id` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::kevent_qos#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:149`): `kevent_qos` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::kevent_qos#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:149`): `kevent_qos` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::mach_absolute_time#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:209`): `mach_absolute_time` is noalloc Unverified: libSystem commpage clock read.
- **`blaze-sys::macos::mach_absolute_time#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:209`): `mach_absolute_time` is nopanic Unverified: libSystem commpage clock read.
- **`blaze-sys::macos::mach_absolute_time#3`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:209`): `mach_absolute_time` is nonblocking Unverified: libSystem commpage clock read never blocks.
- **`blaze-sys::macos::mach_continuous_time#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:213`): `mach_continuous_time` is noalloc Unverified: libSystem commpage clock read.
- **`blaze-sys::macos::mach_continuous_time#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:213`): `mach_continuous_time` is nopanic Unverified: libSystem commpage clock read.
- **`blaze-sys::macos::mach_continuous_time#3`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:213`): `mach_continuous_time` is nonblocking Unverified: libSystem commpage clock read never blocks.
- **`blaze-sys::macos::memorystatus_control#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:173`): `memorystatus_control` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::memorystatus_control#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:173`): `memorystatus_control` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::openat#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:202`): `openat` is noalloc Unverified: libSystem C syscall.
- **`blaze-sys::macos::openat#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:202`): `openat` is nopanic Unverified: libSystem C syscall.
- **`blaze-sys::macos::os_unfair_lock_lock#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:179`): `os_unfair_lock_lock` is noalloc Unverified: libSystem C lock.
- **`blaze-sys::macos::os_unfair_lock_lock#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:179`): `os_unfair_lock_lock` is nopanic Unverified: libSystem C lock.
- **`blaze-sys::macos::os_unfair_lock_lock_with_options#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:176`): `os_unfair_lock_lock_with_options` is noalloc Unverified: libSystem C lock.
- **`blaze-sys::macos::os_unfair_lock_lock_with_options#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:176`): `os_unfair_lock_lock_with_options` is nopanic Unverified: libSystem C lock.
- **`blaze-sys::macos::os_unfair_lock_trylock#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:183`): `os_unfair_lock_trylock` is noalloc Unverified: libSystem C trylock.
- **`blaze-sys::macos::os_unfair_lock_trylock#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:183`): `os_unfair_lock_trylock` is nopanic Unverified: libSystem C trylock.
- **`blaze-sys::macos::os_unfair_lock_trylock#3`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:183`): `os_unfair_lock_trylock` is nonblocking Unverified: libSystem C trylock never blocks.
- **`blaze-sys::macos::os_unfair_lock_unlock#1`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:187`): `os_unfair_lock_unlock` is noalloc Unverified: libSystem C unlock.
- **`blaze-sys::macos::os_unfair_lock_unlock#2`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:187`): `os_unfair_lock_unlock` is nopanic Unverified: libSystem C unlock.
- **`blaze-sys::macos::os_unfair_lock_unlock#3`** *unverified* trusted (`crates/blaze-sys/src/macos.rs:187`): `os_unfair_lock_unlock` is nonblocking Unverified: libSystem C unlock never blocks.
- **`blaze-sys::macos_kernel::close#3`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:598`): `close` is noalloc Unverified: libsystem_kernel close_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::close#4`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:598`): `close` is nopanic Unverified: libsystem_kernel close_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::getpid#3`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:556`): `getpid` is noalloc Unverified: libsystem_kernel __getpid C fn pointer.
- **`blaze-sys::macos_kernel::getpid#4`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:556`): `getpid` is nopanic Unverified: libsystem_kernel __getpid C fn pointer.
- **`blaze-sys::macos_kernel::now_ns#3`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:622`): `now_ns` is noalloc Unverified: libsystem_kernel mach_continuous_time C fn pointer.
- **`blaze-sys::macos_kernel::now_ns#4`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:622`): `now_ns` is nopanic Unverified: libsystem_kernel mach_continuous_time C fn pointer.
- **`blaze-sys::macos_kernel::open#3`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:588`): `open` is noalloc Unverified: libsystem_kernel open_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::open#4`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:588`): `open` is nopanic Unverified: libsystem_kernel open_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::pread#3`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:571`): `pread` is noalloc Unverified: libsystem_kernel pread_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::pread#4`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:571`): `pread` is nopanic Unverified: libsystem_kernel pread_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::read#3`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:563`): `read` is noalloc Unverified: libsystem_kernel read_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::read#4`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:563`): `read` is nopanic Unverified: libsystem_kernel read_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::status_flags#3`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:614`): `status_flags` is noalloc Unverified: libsystem_kernel fcntl_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::status_flags#4`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:614`): `status_flags` is nopanic Unverified: libsystem_kernel fcntl_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::trap#1`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:705`): `trap` is noalloc Unverified: raw svc #0x80 kernel syscall trap never allocates.
- **`blaze-sys::macos_kernel::trap#2`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:705`): `trap` is nopanic Unverified: raw svc #0x80 kernel syscall trap never panics.
- **`blaze-sys::macos_kernel::wait#3`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:629`): `wait` is noalloc Unverified: libsystem_kernel __ulock_wait2 C fn pointer.
- **`blaze-sys::macos_kernel::wait#4`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:629`): `wait` is nopanic Unverified: libsystem_kernel __ulock_wait2 C fn pointer.
- **`blaze-sys::macos_kernel::wake#3`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:647`): `wake` is noalloc Unverified: libsystem_kernel __ulock_wake C fn pointer.
- **`blaze-sys::macos_kernel::wake#4`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:647`): `wake` is nopanic Unverified: libsystem_kernel __ulock_wake C fn pointer.
- **`blaze-sys::macos_kernel::write#3`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:581`): `write` is noalloc Unverified: libsystem_kernel write_nocancel C fn pointer.
- **`blaze-sys::macos_kernel::write#4`** *unverified* trusted (`crates/blaze-sys/src/macos_kernel.rs:581`): `write` is nopanic Unverified: libsystem_kernel write_nocancel C fn pointer.
- **`blaze-sys::macos_proc::host_page_size#1`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:320`): `host_page_size` is noalloc Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::host_page_size#2`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:320`): `host_page_size` is nopanic Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::host_processor_info#1`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:325`): `host_processor_info` is noalloc Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::host_processor_info#2`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:325`): `host_processor_info` is nopanic Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::host_statistics64#1`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:335`): `host_statistics64` is noalloc Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::host_statistics64#2`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:335`): `host_statistics64` is nopanic Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::mach_host_self#1`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:312`): `mach_host_self` is noalloc Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::mach_host_self#2`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:312`): `mach_host_self` is nopanic Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::mach_port_deallocate#1`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:316`): `mach_port_deallocate` is noalloc Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::mach_port_deallocate#2`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:316`): `mach_port_deallocate` is nopanic Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::proc_listallpids#1`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:348`): `proc_listallpids` is noalloc Unverified: libproc C syscall.
- **`blaze-sys::macos_proc::proc_listallpids#2`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:348`): `proc_listallpids` is nopanic Unverified: libproc C syscall.
- **`blaze-sys::macos_proc::proc_pidpath#1`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:352`): `proc_pidpath` is noalloc Unverified: libproc C syscall.
- **`blaze-sys::macos_proc::proc_pidpath#2`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:352`): `proc_pidpath` is nopanic Unverified: libproc C syscall.
- **`blaze-sys::macos_proc::sysctl#1`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:356`): `sysctl` is noalloc Unverified: libSystem sysctl C syscall.
- **`blaze-sys::macos_proc::sysctl#2`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:356`): `sysctl` is nopanic Unverified: libSystem sysctl C syscall.
- **`blaze-sys::macos_proc::vm_deallocate#1`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:344`): `vm_deallocate` is noalloc Unverified: Mach C syscall.
- **`blaze-sys::macos_proc::vm_deallocate#2`** *unverified* trusted (`crates/blaze-sys/src/macos_proc.rs:344`): `vm_deallocate` is nopanic Unverified: Mach C syscall.
- **`blaze-sys::macos_sample::_dyld_get_image_vmaddr_slide#1`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:79`): `_dyld_get_image_vmaddr_slide` is noalloc Unverified: libSystem dyld query.
- **`blaze-sys::macos_sample::_dyld_get_image_vmaddr_slide#2`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:79`): `_dyld_get_image_vmaddr_slide` is nopanic Unverified: libSystem dyld query.
- **`blaze-sys::macos_sample::mach_port_mod_refs#1`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:67`): `mach_port_mod_refs` is noalloc Unverified: Mach C syscall.
- **`blaze-sys::macos_sample::mach_port_mod_refs#2`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:67`): `mach_port_mod_refs` is nopanic Unverified: Mach C syscall.
- **`blaze-sys::macos_sample::pthread_get_stackaddr_np#1`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:61`): `pthread_get_stackaddr_np` is noalloc Unverified: libSystem C query.
- **`blaze-sys::macos_sample::pthread_get_stackaddr_np#2`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:61`): `pthread_get_stackaddr_np` is nopanic Unverified: libSystem C query.
- **`blaze-sys::macos_sample::pthread_get_stacksize_np#1`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:64`): `pthread_get_stacksize_np` is noalloc Unverified: libSystem C query.
- **`blaze-sys::macos_sample::pthread_get_stacksize_np#2`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:64`): `pthread_get_stacksize_np` is nopanic Unverified: libSystem C query.
- **`blaze-sys::macos_sample::pthread_mach_thread_np#1`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:58`): `pthread_mach_thread_np` is noalloc Unverified: libSystem C query.
- **`blaze-sys::macos_sample::pthread_mach_thread_np#2`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:58`): `pthread_mach_thread_np` is nopanic Unverified: libSystem C query.
- **`blaze-sys::macos_sample::pthread_self#1`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:55`): `pthread_self` is noalloc Unverified: libSystem C query.
- **`blaze-sys::macos_sample::pthread_self#2`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:55`): `pthread_self` is nopanic Unverified: libSystem C query.
- **`blaze-sys::macos_sample::thread_get_state#1`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:76`): `thread_get_state` is noalloc Unverified: Mach C syscall.
- **`blaze-sys::macos_sample::thread_get_state#2`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:76`): `thread_get_state` is nopanic Unverified: Mach C syscall.
- **`blaze-sys::macos_sample::thread_resume#1`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:73`): `thread_resume` is noalloc Unverified: Mach C syscall.
- **`blaze-sys::macos_sample::thread_resume#2`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:73`): `thread_resume` is nopanic Unverified: Mach C syscall.
- **`blaze-sys::macos_sample::thread_suspend#1`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:70`): `thread_suspend` is noalloc Unverified: Mach C syscall.
- **`blaze-sys::macos_sample::thread_suspend#2`** *unverified* trusted (`crates/blaze-sys/src/macos_sample.rs:70`): `thread_suspend` is nopanic Unverified: Mach C syscall.
- **`blaze-sys::posix::io::event::poll#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/event.rs:87`): `poll` is noalloc Unverified: POSIX poll C syscall.
- **`blaze-sys::posix::io::event::poll#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/event.rs:87`): `poll` is nopanic Unverified: POSIX poll C syscall.
- **`blaze-sys::posix::io::fd::close#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:149`): `close` is noalloc Unverified: POSIX close C syscall.
- **`blaze-sys::posix::io::fd::close#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:149`): `close` is nopanic Unverified: POSIX close C syscall.
- **`blaze-sys::posix::io::fd::dup#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:157`): `dup` is noalloc Unverified: POSIX dup C syscall.
- **`blaze-sys::posix::io::fd::dup#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:157`): `dup` is nopanic Unverified: POSIX dup C syscall.
- **`blaze-sys::posix::io::fd::dup2#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:161`): `dup2` is noalloc Unverified: POSIX dup2 C syscall.
- **`blaze-sys::posix::io::fd::dup2#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:161`): `dup2` is nopanic Unverified: POSIX dup2 C syscall.
- **`blaze-sys::posix::io::fd::fflush#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:1044`): `fflush` is noalloc Unverified: POSIX fflush C stdio flush.
- **`blaze-sys::posix::io::fd::fflush#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:1044`): `fflush` is nopanic Unverified: POSIX fflush C stdio flush.
- **`blaze-sys::posix::io::fd::pipe#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:165`): `pipe` is noalloc Unverified: POSIX pipe C syscall.
- **`blaze-sys::posix::io::fd::pipe#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:165`): `pipe` is nopanic Unverified: POSIX pipe C syscall.
- **`blaze-sys::posix::io::fd::write#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:153`): `write` is noalloc Unverified: POSIX write C syscall.
- **`blaze-sys::posix::io::fd::write#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/fd.rs:153`): `write` is nopanic Unverified: POSIX write C syscall.
- **`blaze-sys::posix::io::mem::mapped#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/mem.rs:182`): `mapped` is nopanic Unverified: NonNull::new aborts only in new_unchecked's check that the pointer is not null, which new itself tests before it calls it.
- **`blaze-sys::posix::io::mem::mmap#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/mem.rs:79`): `mmap` is noalloc Unverified: POSIX mmap C syscall.
- **`blaze-sys::posix::io::mem::mmap#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/mem.rs:79`): `mmap` is nopanic Unverified: POSIX mmap C syscall.
- **`blaze-sys::posix::io::mem::mprotect#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/mem.rs:87`): `mprotect` is noalloc Unverified: POSIX mprotect C syscall.
- **`blaze-sys::posix::io::mem::mprotect#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/mem.rs:87`): `mprotect` is nopanic Unverified: POSIX mprotect C syscall.
- **`blaze-sys::posix::io::mem::msync#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/mem.rs:91`): `msync` is noalloc Unverified: POSIX msync C syscall.
- **`blaze-sys::posix::io::mem::msync#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/mem.rs:91`): `msync` is nopanic Unverified: POSIX msync C syscall.
- **`blaze-sys::posix::io::mem::munmap#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/mem.rs:83`): `munmap` is noalloc Unverified: POSIX munmap C syscall.
- **`blaze-sys::posix::io::mem::munmap#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/mem.rs:83`): `munmap` is nopanic Unverified: POSIX munmap C syscall.
- **`blaze-sys::posix::io::time::localtime_r#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/time.rs:240`): `localtime_r` is noalloc Unverified: POSIX localtime_r C call.
- **`blaze-sys::posix::io::time::localtime_r#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/time.rs:240`): `localtime_r` is nopanic Unverified: POSIX localtime_r C call.
- **`blaze-sys::posix::io::time::nanosleep#1`** *unverified* trusted (`crates/blaze-sys/src/posix/io/time.rs:236`): `nanosleep` is noalloc Unverified: POSIX nanosleep C syscall.
- **`blaze-sys::posix::io::time::nanosleep#2`** *unverified* trusted (`crates/blaze-sys/src/posix/io/time.rs:236`): `nanosleep` is nopanic Unverified: POSIX nanosleep C syscall.
- **`blaze-sys::posix::net::c::accept#1`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:53`): `accept` is noalloc Unverified: POSIX accept C syscall.
- **`blaze-sys::posix::net::c::accept#2`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:53`): `accept` is nopanic Unverified: POSIX accept C syscall.
- **`blaze-sys::posix::net::c::bind#1`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:37`): `bind` is noalloc Unverified: POSIX bind C syscall.
- **`blaze-sys::posix::net::c::bind#2`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:37`): `bind` is nopanic Unverified: POSIX bind C syscall.
- **`blaze-sys::posix::net::c::connect#1`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:43`): `connect` is noalloc Unverified: POSIX connect C syscall.
- **`blaze-sys::posix::net::c::connect#2`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:43`): `connect` is nopanic Unverified: POSIX connect C syscall.
- **`blaze-sys::posix::net::c::getpeereid#1`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:64`): `getpeereid` is noalloc Unverified: POSIX getpeereid C syscall.
- **`blaze-sys::posix::net::c::getpeereid#2`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:64`): `getpeereid` is nopanic Unverified: POSIX getpeereid C syscall.
- **`blaze-sys::posix::net::c::getsockname#1`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:59`): `getsockname` is noalloc Unverified: POSIX getsockname C syscall.
- **`blaze-sys::posix::net::c::getsockname#2`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:59`): `getsockname` is nopanic Unverified: POSIX getsockname C syscall.
- **`blaze-sys::posix::net::c::listen#1`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:48`): `listen` is noalloc Unverified: POSIX listen C syscall.
- **`blaze-sys::posix::net::c::listen#2`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:48`): `listen` is nopanic Unverified: POSIX listen C syscall.
- **`blaze-sys::posix::net::c::recvmsg#1`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:79`): `recvmsg` is noalloc Unverified: POSIX recvmsg C syscall.
- **`blaze-sys::posix::net::c::recvmsg#2`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:79`): `recvmsg` is nopanic Unverified: POSIX recvmsg C syscall.
- **`blaze-sys::posix::net::c::sendmsg#1`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:74`): `sendmsg` is noalloc Unverified: POSIX sendmsg C syscall.
- **`blaze-sys::posix::net::c::sendmsg#2`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:74`): `sendmsg` is nopanic Unverified: POSIX sendmsg C syscall.
- **`blaze-sys::posix::net::c::socket#1`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:26`): `socket` is noalloc Unverified: POSIX socket C syscall.
- **`blaze-sys::posix::net::c::socket#2`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:26`): `socket` is nopanic Unverified: POSIX socket C syscall.
- **`blaze-sys::posix::net::c::socketpair#1`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:31`): `socketpair` is noalloc Unverified: POSIX socketpair C syscall.
- **`blaze-sys::posix::net::c::socketpair#2`** *unverified* trusted (`crates/blaze-sys/src/posix/net/c.rs:31`): `socketpair` is nopanic Unverified: POSIX socketpair C syscall.
- **`blaze-sys::posix::proc::exec::chdir#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:47`): `chdir` is noalloc Unverified: POSIX chdir C syscall.
- **`blaze-sys::posix::proc::exec::chdir#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:47`): `chdir` is nopanic Unverified: POSIX chdir C syscall.
- **`blaze-sys::posix::proc::exec::execv#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:41`): `execv` is noalloc Unverified: POSIX execv C syscall.
- **`blaze-sys::posix::proc::exec::execv#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:41`): `execv` is nopanic Unverified: POSIX execv C syscall.
- **`blaze-sys::posix::proc::exec::execve#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:34`): `execve` is noalloc Unverified: POSIX execve C syscall.
- **`blaze-sys::posix::proc::exec::execve#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:34`): `execve` is nopanic Unverified: POSIX execve C syscall.
- **`blaze-sys::posix::proc::exec::fork#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:27`): `fork` is noalloc Unverified: POSIX fork C syscall.
- **`blaze-sys::posix::proc::exec::fork#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:27`): `fork` is nopanic Unverified: POSIX fork C syscall.
- **`blaze-sys::posix::proc::exec::getenv#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:88`): `getenv` is noalloc Unverified: POSIX getenv C query.
- **`blaze-sys::posix::proc::exec::getenv#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:88`): `getenv` is nopanic Unverified: POSIX getenv C query.
- **`blaze-sys::posix::proc::exec::pause#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:54`): `pause` is noalloc Unverified: POSIX pause C syscall.
- **`blaze-sys::posix::proc::exec::pause#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:54`): `pause` is nopanic Unverified: POSIX pause C syscall.
- **`blaze-sys::posix::proc::exec::posix_spawn#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:191`): `posix_spawn` is noalloc Unverified: POSIX posix_spawn C syscall.
- **`blaze-sys::posix::proc::exec::posix_spawn#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:191`): `posix_spawn` is nopanic Unverified: POSIX posix_spawn C syscall.
- **`blaze-sys::posix::proc::exec::posix_spawn_file_actions_adddup2#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:247`): `posix_spawn_file_actions_adddup2` is noalloc Unverified: POSIX posix_spawn_file_actions_adddup2 C call.
- **`blaze-sys::posix::proc::exec::posix_spawn_file_actions_adddup2#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:247`): `posix_spawn_file_actions_adddup2` is nopanic Unverified: POSIX posix_spawn_file_actions_adddup2 C call.
- **`blaze-sys::posix::proc::exec::posix_spawn_file_actions_destroy#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:240`): `posix_spawn_file_actions_destroy` is noalloc Unverified: POSIX posix_spawn_file_actions_destroy C call.
- **`blaze-sys::posix::proc::exec::posix_spawn_file_actions_destroy#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:240`): `posix_spawn_file_actions_destroy` is nopanic Unverified: POSIX posix_spawn_file_actions_destroy C call.
- **`blaze-sys::posix::proc::exec::posix_spawn_file_actions_init#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:234`): `posix_spawn_file_actions_init` is noalloc Unverified: POSIX posix_spawn_file_actions_init C call.
- **`blaze-sys::posix::proc::exec::posix_spawn_file_actions_init#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:234`): `posix_spawn_file_actions_init` is nopanic Unverified: POSIX posix_spawn_file_actions_init C call.
- **`blaze-sys::posix::proc::exec::posix_spawnattr_destroy#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:210`): `posix_spawnattr_destroy` is noalloc Unverified: POSIX posix_spawnattr_destroy C call.
- **`blaze-sys::posix::proc::exec::posix_spawnattr_destroy#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:210`): `posix_spawnattr_destroy` is nopanic Unverified: POSIX posix_spawnattr_destroy C call.
- **`blaze-sys::posix::proc::exec::posix_spawnattr_init#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:204`): `posix_spawnattr_init` is noalloc Unverified: POSIX posix_spawnattr_init C call.
- **`blaze-sys::posix::proc::exec::posix_spawnattr_init#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:204`): `posix_spawnattr_init` is nopanic Unverified: POSIX posix_spawnattr_init C call.
- **`blaze-sys::posix::proc::exec::posix_spawnattr_setflags#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:216`): `posix_spawnattr_setflags` is noalloc Unverified: POSIX posix_spawnattr_setflags C call.
- **`blaze-sys::posix::proc::exec::posix_spawnattr_setflags#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:216`): `posix_spawnattr_setflags` is nopanic Unverified: POSIX posix_spawnattr_setflags C call.
- **`blaze-sys::posix::proc::exec::posix_spawnattr_setsigdefault#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:222`): `posix_spawnattr_setsigdefault` is noalloc Unverified: POSIX posix_spawnattr_setsigdefault C call.
- **`blaze-sys::posix::proc::exec::posix_spawnattr_setsigdefault#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:222`): `posix_spawnattr_setsigdefault` is nopanic Unverified: POSIX posix_spawnattr_setsigdefault C call.
- **`blaze-sys::posix::proc::exec::posix_spawnattr_setsigmask#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:228`): `posix_spawnattr_setsigmask` is noalloc Unverified: POSIX posix_spawnattr_setsigmask C call.
- **`blaze-sys::posix::proc::exec::posix_spawnattr_setsigmask#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:228`): `posix_spawnattr_setsigmask` is nopanic Unverified: POSIX posix_spawnattr_setsigmask C call.
- **`blaze-sys::posix::proc::exec::unsetenv#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:96`): `unsetenv` is noalloc Unverified: POSIX unsetenv C call.
- **`blaze-sys::posix::proc::exec::unsetenv#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/exec.rs:96`): `unsetenv` is nopanic Unverified: POSIX unsetenv C call.
- **`blaze-sys::posix::proc::sched::getloadavg#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/sched.rs:58`): `getloadavg` is noalloc Unverified: POSIX getloadavg C syscall.
- **`blaze-sys::posix::proc::sched::getloadavg#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/sched.rs:58`): `getloadavg` is nopanic Unverified: POSIX getloadavg C syscall.
- **`blaze-sys::posix::proc::sched::getpriority#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/sched.rs:45`): `getpriority` is noalloc Unverified: POSIX getpriority C syscall.
- **`blaze-sys::posix::proc::sched::getpriority#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/sched.rs:45`): `getpriority` is nopanic Unverified: POSIX getpriority C syscall.
- **`blaze-sys::posix::proc::sched::setpriority#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/sched.rs:51`): `setpriority` is noalloc Unverified: POSIX setpriority C syscall.
- **`blaze-sys::posix::proc::sched::setpriority#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/sched.rs:51`): `setpriority` is nopanic Unverified: POSIX setpriority C syscall.
- **`blaze-sys::posix::proc::status::clonefile#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:868`): `clonefile` is noalloc Unverified: macOS clonefile C syscall.
- **`blaze-sys::posix::proc::status::clonefile#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:868`): `clonefile` is nopanic Unverified: macOS clonefile C syscall.
- **`blaze-sys::posix::proc::status::fchown#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:145`): `fchown` is noalloc Unverified: POSIX fchown C syscall.
- **`blaze-sys::posix::proc::status::fchown#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:145`): `fchown` is nopanic Unverified: POSIX fchown C syscall.
- **`blaze-sys::posix::proc::status::fgetxattr#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:1009`): `fgetxattr` is noalloc Unverified: macOS fgetxattr C syscall.
- **`blaze-sys::posix::proc::status::fgetxattr#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:1009`): `fgetxattr` is nopanic Unverified: macOS fgetxattr C syscall.
- **`blaze-sys::posix::proc::status::fstat#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:132`): `fstat` is noalloc Unverified: POSIX fstat C syscall.
- **`blaze-sys::posix::proc::status::fstat#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:132`): `fstat` is nopanic Unverified: POSIX fstat C syscall.
- **`blaze-sys::posix::proc::status::fstatfs#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:708`): `fstatfs` is noalloc Unverified: POSIX fstatfs C syscall.
- **`blaze-sys::posix::proc::status::fstatfs#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:708`): `fstatfs` is nopanic Unverified: POSIX fstatfs C syscall.
- **`blaze-sys::posix::proc::status::mkfifo#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:138`): `mkfifo` is noalloc Unverified: POSIX mkfifo C syscall.
- **`blaze-sys::posix::proc::status::mkfifo#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:138`): `mkfifo` is nopanic Unverified: POSIX mkfifo C syscall.
- **`blaze-sys::posix::proc::status::realpath#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:164`): `realpath` is noalloc Unverified: POSIX realpath C syscall.
- **`blaze-sys::posix::proc::status::realpath#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:164`): `realpath` is nopanic Unverified: POSIX realpath C syscall.
- **`blaze-sys::posix::proc::status::removexattr#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:1001`): `removexattr` is noalloc Unverified: macOS removexattr C syscall.
- **`blaze-sys::posix::proc::status::removexattr#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:1001`): `removexattr` is nopanic Unverified: macOS removexattr C syscall.
- **`blaze-sys::posix::proc::status::renameat#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:600`): `renameat` is noalloc Unverified: POSIX renameat C syscall.
- **`blaze-sys::posix::proc::status::renameat#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:600`): `renameat` is nopanic Unverified: POSIX renameat C syscall.
- **`blaze-sys::posix::proc::status::setxattr#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:988`): `setxattr` is noalloc Unverified: macOS setxattr C syscall.
- **`blaze-sys::posix::proc::status::setxattr#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/status.rs:988`): `setxattr` is nopanic Unverified: macOS setxattr C syscall.
- **`blaze-sys::posix::proc::wait::waitpid#1`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/wait.rs:119`): `waitpid` is noalloc Unverified: POSIX waitpid C syscall.
- **`blaze-sys::posix::proc::wait::waitpid#2`** *unverified* trusted (`crates/blaze-sys/src/posix/proc/wait.rs:119`): `waitpid` is nopanic Unverified: POSIX waitpid C syscall.
- **`blaze-sys::posix::signal::__errno_location#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1208`): `__errno_location` is noalloc Unverified: POSIX __errno_location thread-local errno pointer.
- **`blaze-sys::posix::signal::__errno_location#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1208`): `__errno_location` is nopanic Unverified: POSIX __errno_location thread-local errno pointer.
- **`blaze-sys::posix::signal::__errno_location#3`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1208`): `__errno_location` is nonblocking Unverified: POSIX __errno_location never blocks.
- **`blaze-sys::posix::signal::_exit#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1127`): `_exit` is noalloc Unverified: POSIX _exit C syscall.
- **`blaze-sys::posix::signal::_exit#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1127`): `_exit` is nopanic Unverified: POSIX _exit C syscall.
- **`blaze-sys::posix::signal::abort#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1132`): `abort` is noalloc Unverified: POSIX abort C call.
- **`blaze-sys::posix::signal::abort#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1132`): `abort` is nopanic Unverified: POSIX abort C call.
- **`blaze-sys::posix::signal::exit#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1216`): `exit` is noalloc Unverified: POSIX exit C call.
- **`blaze-sys::posix::signal::exit#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1216`): `exit` is nopanic Unverified: POSIX exit C call.
- **`blaze-sys::posix::signal::raise#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1109`): `raise` is noalloc Unverified: POSIX raise C syscall.
- **`blaze-sys::posix::signal::raise#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1109`): `raise` is nopanic Unverified: POSIX raise C syscall.
- **`blaze-sys::posix::signal::sigaction#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1069`): `sigaction` is noalloc Unverified: POSIX sigaction C syscall.
- **`blaze-sys::posix::signal::sigaction#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1069`): `sigaction` is nopanic Unverified: POSIX sigaction C syscall.
- **`blaze-sys::posix::signal::sigaddset#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1095`): `sigaddset` is noalloc Unverified: POSIX sigaddset C call.
- **`blaze-sys::posix::signal::sigaddset#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1095`): `sigaddset` is nopanic Unverified: POSIX sigaddset C call.
- **`blaze-sys::posix::signal::sigaltstack#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1076`): `sigaltstack` is noalloc Unverified: POSIX sigaltstack C syscall.
- **`blaze-sys::posix::signal::sigaltstack#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1076`): `sigaltstack` is nopanic Unverified: POSIX sigaltstack C syscall.
- **`blaze-sys::posix::signal::sigemptyset#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1082`): `sigemptyset` is noalloc Unverified: POSIX sigemptyset C call.
- **`blaze-sys::posix::signal::sigemptyset#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1082`): `sigemptyset` is nopanic Unverified: POSIX sigemptyset C call.
- **`blaze-sys::posix::signal::sigfillset#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1088`): `sigfillset` is noalloc Unverified: POSIX sigfillset C call.
- **`blaze-sys::posix::signal::sigfillset#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1088`): `sigfillset` is nopanic Unverified: POSIX sigfillset C call.
- **`blaze-sys::posix::signal::signal#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1117`): `signal` is noalloc Unverified: POSIX signal C syscall.
- **`blaze-sys::posix::signal::signal#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1117`): `signal` is nopanic Unverified: POSIX signal C syscall.
- **`blaze-sys::posix::signal::sigprocmask#1`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1102`): `sigprocmask` is noalloc Unverified: POSIX sigprocmask C syscall.
- **`blaze-sys::posix::signal::sigprocmask#2`** *unverified* trusted (`crates/blaze-sys/src/posix/signal.rs:1102`): `sigprocmask` is nopanic Unverified: POSIX sigprocmask C syscall.
- **`blaze-sys::posix::thread::dl::_dyld_get_image_header#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:347`): `_dyld_get_image_header` is noalloc Unverified: libSystem dyld query.
- **`blaze-sys::posix::thread::dl::_dyld_get_image_header#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:347`): `_dyld_get_image_header` is nopanic Unverified: libSystem dyld query.
- **`blaze-sys::posix::thread::dl::_dyld_get_image_name#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:339`): `_dyld_get_image_name` is noalloc Unverified: libSystem dyld query.
- **`blaze-sys::posix::thread::dl::_dyld_get_image_name#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:339`): `_dyld_get_image_name` is nopanic Unverified: libSystem dyld query.
- **`blaze-sys::posix::thread::dl::_dyld_get_image_vmaddr_slide#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:356`): `_dyld_get_image_vmaddr_slide` is noalloc Unverified: libSystem dyld query.
- **`blaze-sys::posix::thread::dl::_dyld_get_image_vmaddr_slide#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:356`): `_dyld_get_image_vmaddr_slide` is nopanic Unverified: libSystem dyld query.
- **`blaze-sys::posix::thread::dl::dl_iterate_phdr#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:199`): `dl_iterate_phdr` is noalloc Unverified: POSIX dl_iterate_phdr C loader walk.
- **`blaze-sys::posix::thread::dl::dl_iterate_phdr#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:199`): `dl_iterate_phdr` is nopanic Unverified: POSIX dl_iterate_phdr C loader walk.
- **`blaze-sys::posix::thread::dl::dladdr#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:190`): `dladdr` is noalloc Unverified: POSIX dladdr C loader call.
- **`blaze-sys::posix::thread::dl::dladdr#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:190`): `dladdr` is nopanic Unverified: POSIX dladdr C loader call.
- **`blaze-sys::posix::thread::dl::dladdr#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:268`): `dladdr` is noalloc Unverified: libSystem dladdr C call.
- **`blaze-sys::posix::thread::dl::dladdr#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:268`): `dladdr` is nopanic Unverified: libSystem dladdr C call.
- **`blaze-sys::posix::thread::dl::dlclose#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:181`): `dlclose` is noalloc Unverified: POSIX dlclose C loader call.
- **`blaze-sys::posix::thread::dl::dlclose#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:181`): `dlclose` is nopanic Unverified: POSIX dlclose C loader call.
- **`blaze-sys::posix::thread::dl::dlclose#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:260`): `dlclose` is noalloc Unverified: libSystem dlclose C call.
- **`blaze-sys::posix::thread::dl::dlclose#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:260`): `dlclose` is nopanic Unverified: libSystem dlclose C call.
- **`blaze-sys::posix::thread::dl::dlerror#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:172`): `dlerror` is noalloc Unverified: POSIX dlerror C loader call.
- **`blaze-sys::posix::thread::dl::dlerror#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:172`): `dlerror` is nopanic Unverified: POSIX dlerror C loader call.
- **`blaze-sys::posix::thread::dl::dlerror#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:253`): `dlerror` is noalloc Unverified: libSystem dlerror C call.
- **`blaze-sys::posix::thread::dl::dlerror#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:253`): `dlerror` is nopanic Unverified: libSystem dlerror C call.
- **`blaze-sys::posix::thread::dl::dlopen#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:163`): `dlopen` is noalloc Unverified: POSIX dlopen C loader call.
- **`blaze-sys::posix::thread::dl::dlopen#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:163`): `dlopen` is nopanic Unverified: POSIX dlopen C loader call.
- **`blaze-sys::posix::thread::dl::dlopen#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:245`): `dlopen` is noalloc Unverified: libSystem dlopen C call.
- **`blaze-sys::posix::thread::dl::dlopen#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:245`): `dlopen` is nopanic Unverified: libSystem dlopen C call.
- **`blaze-sys::posix::thread::dl::dlsym#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:154`): `dlsym` is noalloc Unverified: POSIX dlsym C loader query.
- **`blaze-sys::posix::thread::dl::dlsym#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/dl.rs:154`): `dlsym` is nopanic Unverified: POSIX dlsym C loader query.
- **`blaze-sys::posix::thread::host::getpwuid#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/host.rs:470`): `getpwuid` is noalloc Unverified: POSIX getpwuid C call.
- **`blaze-sys::posix::thread::host::getpwuid#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/host.rs:470`): `getpwuid` is nopanic Unverified: POSIX getpwuid C call.
- **`blaze-sys::posix::thread::host::getpwuid_r#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/host.rs:396`): `getpwuid_r` is noalloc Unverified: POSIX getpwuid_r C call.
- **`blaze-sys::posix::thread::host::getpwuid_r#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/host.rs:396`): `getpwuid_r` is nopanic Unverified: POSIX getpwuid_r C call.
- **`blaze-sys::posix::thread::host::getpwuid_r#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/host.rs:461`): `getpwuid_r` is noalloc Unverified: POSIX getpwuid_r C call.
- **`blaze-sys::posix::thread::host::getpwuid_r#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/host.rs:461`): `getpwuid_r` is nopanic Unverified: POSIX getpwuid_r C call.
- **`blaze-sys::posix::thread::host::uname#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/host.rs:312`): `uname` is noalloc Unverified: POSIX uname C syscall.
- **`blaze-sys::posix::thread::host::uname#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/host.rs:312`): `uname` is nopanic Unverified: POSIX uname C syscall.
- **`blaze-sys::posix::thread::mach::proc_pidfdinfo#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/mach.rs:134`): `proc_pidfdinfo` is noalloc Unverified: libproc proc_pidfdinfo C syscall.
- **`blaze-sys::posix::thread::mach::proc_pidfdinfo#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/mach.rs:134`): `proc_pidfdinfo` is nopanic Unverified: libproc proc_pidfdinfo C syscall.
- **`blaze-sys::posix::thread::mach::proc_pidinfo#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/mach.rs:126`): `proc_pidinfo` is noalloc Unverified: libproc proc_pidinfo C syscall.
- **`blaze-sys::posix::thread::mach::proc_pidinfo#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/mach.rs:126`): `proc_pidinfo` is nopanic Unverified: libproc proc_pidinfo C syscall.
- **`blaze-sys::posix::thread::mach::task_info#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/mach.rs:118`): `task_info` is noalloc Unverified: Mach task_info C syscall.
- **`blaze-sys::posix::thread::mach::task_info#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/mach.rs:118`): `task_info` is nopanic Unverified: Mach task_info C syscall.
- **`blaze-sys::posix::thread::mach::thread_info#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/mach.rs:110`): `thread_info` is noalloc Unverified: Mach thread_info C syscall.
- **`blaze-sys::posix::thread::mach::thread_info#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/mach.rs:110`): `thread_info` is nopanic Unverified: Mach thread_info C syscall.
- **`blaze-sys::posix::thread::pthread::pthread_attr_getstack#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:414`): `pthread_attr_getstack` is noalloc Unverified: POSIX pthread_attr_getstack C call.
- **`blaze-sys::posix::thread::pthread::pthread_attr_getstack#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:414`): `pthread_attr_getstack` is nopanic Unverified: POSIX pthread_attr_getstack C call.
- **`blaze-sys::posix::thread::pthread::pthread_cond_signal#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:239`): `pthread_cond_signal` is noalloc Unverified: POSIX pthread_cond_signal C call.
- **`blaze-sys::posix::thread::pthread::pthread_cond_signal#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:239`): `pthread_cond_signal` is nopanic Unverified: POSIX pthread_cond_signal C call.
- **`blaze-sys::posix::thread::pthread::pthread_cond_signal#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:398`): `pthread_cond_signal` is noalloc Unverified: POSIX pthread_cond_signal C call.
- **`blaze-sys::posix::thread::pthread::pthread_cond_signal#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:398`): `pthread_cond_signal` is nopanic Unverified: POSIX pthread_cond_signal C call.
- **`blaze-sys::posix::thread::pthread::pthread_cond_wait#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:231`): `pthread_cond_wait` is noalloc Unverified: POSIX pthread_cond_wait C call.
- **`blaze-sys::posix::thread::pthread::pthread_cond_wait#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:231`): `pthread_cond_wait` is nopanic Unverified: POSIX pthread_cond_wait C call.
- **`blaze-sys::posix::thread::pthread::pthread_cond_wait#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:406`): `pthread_cond_wait` is noalloc Unverified: POSIX pthread_cond_wait C call.
- **`blaze-sys::posix::thread::pthread::pthread_cond_wait#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:406`): `pthread_cond_wait` is nopanic Unverified: POSIX pthread_cond_wait C call.
- **`blaze-sys::posix::thread::pthread::pthread_create#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:164`): `pthread_create` is noalloc Unverified: POSIX pthread_create C call.
- **`blaze-sys::posix::thread::pthread::pthread_create#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:164`): `pthread_create` is nopanic Unverified: POSIX pthread_create C call.
- **`blaze-sys::posix::thread::pthread::pthread_from_mach_thread_np#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:462`): `pthread_from_mach_thread_np` is noalloc Unverified: macOS pthread_from_mach_thread_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_from_mach_thread_np#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:462`): `pthread_from_mach_thread_np` is nopanic Unverified: macOS pthread_from_mach_thread_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_get_qos_class_np#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:470`): `pthread_get_qos_class_np` is noalloc Unverified: macOS pthread_get_qos_class_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_get_qos_class_np#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:470`): `pthread_get_qos_class_np` is nopanic Unverified: macOS pthread_get_qos_class_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_get_stackaddr_np#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:430`): `pthread_get_stackaddr_np` is noalloc Unverified: macOS pthread_get_stackaddr_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_get_stackaddr_np#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:430`): `pthread_get_stackaddr_np` is nopanic Unverified: macOS pthread_get_stackaddr_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_get_stacksize_np#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:437`): `pthread_get_stacksize_np` is noalloc Unverified: macOS pthread_get_stacksize_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_get_stacksize_np#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:437`): `pthread_get_stacksize_np` is nopanic Unverified: macOS pthread_get_stacksize_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_getname_np#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:422`): `pthread_getname_np` is noalloc Unverified: POSIX pthread_getname_np C call.
- **`blaze-sys::posix::thread::pthread::pthread_getname_np#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:422`): `pthread_getname_np` is nopanic Unverified: POSIX pthread_getname_np C call.
- **`blaze-sys::posix::thread::pthread::pthread_getspecific#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:198`): `pthread_getspecific` is noalloc Unverified: POSIX pthread_getspecific C query.
- **`blaze-sys::posix::thread::pthread::pthread_getspecific#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:198`): `pthread_getspecific` is nopanic Unverified: POSIX pthread_getspecific C query.
- **`blaze-sys::posix::thread::pthread::pthread_getspecific#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:198`): `pthread_getspecific` is nonblocking Unverified: POSIX pthread_getspecific never blocks.
- **`blaze-sys::posix::thread::pthread::pthread_getspecific#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:370`): `pthread_getspecific` is noalloc Unverified: POSIX pthread_getspecific C query.
- **`blaze-sys::posix::thread::pthread::pthread_getspecific#5`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:370`): `pthread_getspecific` is nopanic Unverified: POSIX pthread_getspecific C query.
- **`blaze-sys::posix::thread::pthread::pthread_getspecific#6`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:370`): `pthread_getspecific` is nonblocking Unverified: POSIX pthread_getspecific never blocks.
- **`blaze-sys::posix::thread::pthread::pthread_key_create#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:179`): `pthread_key_create` is noalloc Unverified: POSIX pthread_key_create C call.
- **`blaze-sys::posix::thread::pthread::pthread_key_create#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:179`): `pthread_key_create` is nopanic Unverified: POSIX pthread_key_create C call.
- **`blaze-sys::posix::thread::pthread::pthread_key_create#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:354`): `pthread_key_create` is noalloc Unverified: POSIX pthread_key_create C call.
- **`blaze-sys::posix::thread::pthread::pthread_key_create#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:354`): `pthread_key_create` is nopanic Unverified: POSIX pthread_key_create C call.
- **`blaze-sys::posix::thread::pthread::pthread_key_delete#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:188`): `pthread_key_delete` is noalloc Unverified: POSIX pthread_key_delete C call.
- **`blaze-sys::posix::thread::pthread::pthread_key_delete#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:188`): `pthread_key_delete` is nopanic Unverified: POSIX pthread_key_delete C call.
- **`blaze-sys::posix::thread::pthread::pthread_key_delete#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:361`): `pthread_key_delete` is noalloc Unverified: POSIX pthread_key_delete C call.
- **`blaze-sys::posix::thread::pthread::pthread_key_delete#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:361`): `pthread_key_delete` is nopanic Unverified: POSIX pthread_key_delete C call.
- **`blaze-sys::posix::thread::pthread::pthread_kill#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:336`): `pthread_kill` is noalloc Unverified: POSIX pthread_kill C syscall.
- **`blaze-sys::posix::thread::pthread::pthread_kill#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:336`): `pthread_kill` is nopanic Unverified: POSIX pthread_kill C syscall.
- **`blaze-sys::posix::thread::pthread::pthread_mach_thread_np#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:454`): `pthread_mach_thread_np` is noalloc Unverified: macOS pthread_mach_thread_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_mach_thread_np#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:454`): `pthread_mach_thread_np` is nopanic Unverified: macOS pthread_mach_thread_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_mach_thread_np#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:454`): `pthread_mach_thread_np` is nonblocking Unverified: macOS pthread_mach_thread_np never blocks.
- **`blaze-sys::posix::thread::pthread::pthread_mutex_lock#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:215`): `pthread_mutex_lock` is noalloc Unverified: POSIX pthread_mutex_lock C call.
- **`blaze-sys::posix::thread::pthread::pthread_mutex_lock#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:215`): `pthread_mutex_lock` is nopanic Unverified: POSIX pthread_mutex_lock C call.
- **`blaze-sys::posix::thread::pthread::pthread_mutex_lock#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:384`): `pthread_mutex_lock` is noalloc Unverified: POSIX pthread_mutex_lock C call.
- **`blaze-sys::posix::thread::pthread::pthread_mutex_lock#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:384`): `pthread_mutex_lock` is nopanic Unverified: POSIX pthread_mutex_lock C call.
- **`blaze-sys::posix::thread::pthread::pthread_mutex_unlock#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:223`): `pthread_mutex_unlock` is noalloc Unverified: POSIX pthread_mutex_unlock C call.
- **`blaze-sys::posix::thread::pthread::pthread_mutex_unlock#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:223`): `pthread_mutex_unlock` is nopanic Unverified: POSIX pthread_mutex_unlock C call.
- **`blaze-sys::posix::thread::pthread::pthread_mutex_unlock#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:391`): `pthread_mutex_unlock` is noalloc Unverified: POSIX pthread_mutex_unlock C call.
- **`blaze-sys::posix::thread::pthread::pthread_mutex_unlock#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:391`): `pthread_mutex_unlock` is nopanic Unverified: POSIX pthread_mutex_unlock C call.
- **`blaze-sys::posix::thread::pthread::pthread_setspecific#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:207`): `pthread_setspecific` is noalloc Unverified: POSIX pthread_setspecific C call.
- **`blaze-sys::posix::thread::pthread::pthread_setspecific#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:207`): `pthread_setspecific` is nopanic Unverified: POSIX pthread_setspecific C call.
- **`blaze-sys::posix::thread::pthread::pthread_setspecific#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:377`): `pthread_setspecific` is noalloc Unverified: POSIX pthread_setspecific C call.
- **`blaze-sys::posix::thread::pthread::pthread_setspecific#4`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:377`): `pthread_setspecific` is nopanic Unverified: POSIX pthread_setspecific C call.
- **`blaze-sys::posix::thread::pthread::pthread_sigmask#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:346`): `pthread_sigmask` is noalloc Unverified: POSIX pthread_sigmask C syscall.
- **`blaze-sys::posix::thread::pthread::pthread_sigmask#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:346`): `pthread_sigmask` is nopanic Unverified: POSIX pthread_sigmask C syscall.
- **`blaze-sys::posix::thread::pthread::pthread_threadid_np#1`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:446`): `pthread_threadid_np` is noalloc Unverified: macOS pthread_threadid_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_threadid_np#2`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:446`): `pthread_threadid_np` is nopanic Unverified: macOS pthread_threadid_np C query.
- **`blaze-sys::posix::thread::pthread::pthread_threadid_np#3`** *unverified* trusted (`crates/blaze-sys/src/posix/thread/pthread.rs:446`): `pthread_threadid_np` is nonblocking Unverified: macOS pthread_threadid_np never blocks.
- **`blaze-sys::seatbelt::__error#1`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:69`): `__error` is noalloc Unverified: libSystem thread-local errno pointer.
- **`blaze-sys::seatbelt::__error#2`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:69`): `__error` is nopanic Unverified: libSystem thread-local errno pointer.
- **`blaze-sys::seatbelt::__error#3`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:69`): `__error` is nonblocking Unverified: libSystem thread-local errno pointer never blocks.
- **`blaze-sys::seatbelt::killpg#1`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:62`): `killpg` is noalloc Unverified: POSIX killpg C syscall.
- **`blaze-sys::seatbelt::killpg#2`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:62`): `killpg` is nopanic Unverified: POSIX killpg C syscall.
- **`blaze-sys::seatbelt::proc_pid_rusage#1`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:65`): `proc_pid_rusage` is noalloc Unverified: libproc C syscall.
- **`blaze-sys::seatbelt::proc_pid_rusage#2`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:65`): `proc_pid_rusage` is nopanic Unverified: libproc C syscall.
- **`blaze-sys::seatbelt::sandbox_free_error#1`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:59`): `sandbox_free_error` is noalloc Unverified: libSystem seatbelt C call.
- **`blaze-sys::seatbelt::sandbox_free_error#2`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:59`): `sandbox_free_error` is nopanic Unverified: libSystem seatbelt C call.
- **`blaze-sys::seatbelt::sandbox_init_with_parameters#1`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:51`): `sandbox_init_with_parameters` is noalloc Unverified: libSystem seatbelt C call.
- **`blaze-sys::seatbelt::sandbox_init_with_parameters#2`** *unverified* trusted (`crates/blaze-sys/src/seatbelt.rs:51`): `sandbox_init_with_parameters` is nopanic Unverified: libSystem seatbelt C call.
- **`blaze-sys::types::to_duration#2`** *unverified* trusted (`crates/blaze-sys/src/types.rs:178`): `to_duration` is nopanic Unverified: Duration::new panics only when nanos of 1_000_000_000 or more carry the seconds past u64::MAX; nsec is refused above before it is called.
- **`blaze-url::host::refused#1`** *unverified* trusted (`crates/blaze-url/src/host.rs:233`): `refused` is pure Unverified: slice::split_at returns sub-slices without mutating state.
- **`blaze-url::host::socket_addr#1`** *unverified* trusted (`crates/blaze-url/src/host.rs:311`): `socket_addr` is noalloc Unverified: core::net::IpAddr::from_str parses into a stack [u16; 8] and never allocates.
- **`blaze-url::host::socket_addr#2`** *unverified* trusted (`crates/blaze-url/src/host.rs:311`): `socket_addr` is nonblocking Unverified: core::net::IpAddr::from_str and ASCII bracket stripping never block.
- **`blaze-url::url::new#1`** *unverified* trusted (`crates/blaze-url/src/url.rs:84`): `new` is pure Unverified: alloc::sync::Arc::from(String) constructs a fresh Arc<str> without mutating ambient state.
- **`blaze-url::url::parse#1`** *unverified* trusted (`crates/blaze-url/src/url.rs:199`): `parse` is nonblocking Unverified: in-memory URL string parsing and Arc<str>/String allocation never block.
