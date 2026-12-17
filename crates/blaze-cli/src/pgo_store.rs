//! Adapt PGO profile errors and start-list updates to the CLI.

pub(crate) use blaze_cli_pgo::store::{
    PGO_OPT_PROMOTE_THRESHOLD, PGO_WARMUP_MIN_WEIGHT, PgoKeyBundle, PgoRecord, PgoStoreError,
    WITNESS_SPECIALIZATION_BUDGET, WitnessSpecializationPlanner, bpg2_ptr_key,
    build_local_portable_pgo, export_home_blzpgo, hot_symbols_in, load_bpg2, load_home_blzpgo,
    load_pgo, load_pgo_record, merge_bpg1_with_blzpgo, merge_portable_pgo_bytes, pgo_ptr_key,
    portable_pgo_error_label, project_blzpgo_body_weights, record_jit_pgo_observations,
    resolve_bpg1_with_stale, verify_pgo_record,
};
#[cfg(test)]
pub(crate) use blaze_cli_pgo::store::{
    CallContextKey, JIT_HOT_BODY_WEIGHT, merge_jit_call_counts, portable_body_key,
    record_jit_pgo_call_counts, save_bpg2,
};

impl blaze_cli_pgo::store::PgoStartListTarget for crate::start_list::Today {
    fn set_list_name(&mut self, name: crate::start_list::ListName) {
        self.name = name;
    }
}

pub(crate) fn load_external_blzpgo<'f>(
    cx: &bstd::Cx,
    fs: &bstd::fs::Fs,
    raw_path: &str,
    frame: &'f bstd::mem::Frame,
) -> Result<(bstd::mem::Bytes<'f>, [u8; 32]), crate::CliError> {
    blaze_cli_pgo::store::load_external_blzpgo(cx, fs, raw_path, frame)
        .map_err(crate::CliError::PgoProfile)
}
