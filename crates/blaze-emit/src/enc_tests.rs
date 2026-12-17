mod spectre {
    use blaze_own::{Alloc, Erased, cap, testing::TestHeap};

    use crate::{ScratchVecGuard, scratch_vec};
    use crate::aarch64_spectre::{
        BTI_C, CSDB, MSR_SSBS_0, MSR_SSBS_1, SB, emit_csdb_if_enabled, emit_indirect_target_pad,
        emit_slh_csel_barrier, emit_tenant_entry_barrier, emit_tenant_exit_barrier, encode_csel_x,
    };

    fn decode_words<'a>(bytes: &[u8]) -> ScratchVecGuard<'a, u32> using alloc: Alloc<'a> {
        assert_eq!(bytes.len() % 4, 0);
        let mut out = scratch_vec(cap::Vec::with_capacity(bytes.len() / 4));
        for chunk in bytes.chunks_exact(4) {
            out.0.push(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
        }
        out
    }

    #[test]
    fn spectre_policy_off_is_zero_overhead_and_slh_strict_emit_exact_sequences() {
        use blaze_lir::tenant_cert::SpectrePolicy;

        let heap = Erased::new(TestHeap);
        with alloc = Alloc::of(&heap) {
            // 1. SpectrePolicy::Off emits 0 barrier bytes everywhere.
            let mut off_buf = scratch_vec(cap::Vec::new());
            assert_eq!(emit_indirect_target_pad(&mut off_buf.0, SpectrePolicy::Off), 0);
            assert_eq!(emit_tenant_entry_barrier(&mut off_buf.0, SpectrePolicy::Off), 0);
            assert_eq!(emit_csdb_if_enabled(&mut off_buf.0, SpectrePolicy::Off), 0);
            assert_eq!(emit_tenant_exit_barrier(&mut off_buf.0, SpectrePolicy::Off), 0);
            assert!(off_buf.is_empty(), "SpectrePolicy::Off must emit 0 bytes");

            // 2. SpectrePolicy::Slh emits BTI c + SB at entry, CSEL + CSDB on clamp, 0 SSBS on exit.
            let mut slh_buf = scratch_vec(cap::Vec::new());
            assert_eq!(emit_tenant_entry_barrier(&mut slh_buf.0, SpectrePolicy::Slh), 8);
            assert_eq!(emit_slh_csel_barrier(&mut slh_buf.0, SpectrePolicy::Slh, 0, 1, 31, 3), 8);
            assert_eq!(emit_tenant_exit_barrier(&mut slh_buf.0, SpectrePolicy::Slh), 0);
            assert_eq!(
                decode_words(slh_buf.as_slice()).as_slice(),
                &[BTI_C, SB, encode_csel_x(0, 1, 31, 3), CSDB]
            );

            // 3. SpectrePolicy::Strict emits BTI c + MSR SSBS #0 + SB at entry, CSEL + CSDB on clamp,
            //    and MSR SSBS #1 + SB at exit.
            let mut strict_buf = scratch_vec(cap::Vec::new());
            assert_eq!(emit_tenant_entry_barrier(&mut strict_buf.0, SpectrePolicy::Strict), 12);
            assert_eq!(emit_slh_csel_barrier(&mut strict_buf.0, SpectrePolicy::Strict, 2, 3, 31, 3), 8);
            assert_eq!(emit_tenant_exit_barrier(&mut strict_buf.0, SpectrePolicy::Strict), 8);
            assert_eq!(
                decode_words(strict_buf.as_slice()).as_slice(),
                &[BTI_C, MSR_SSBS_0, SB, encode_csel_x(2, 3, 31, 3), CSDB, MSR_SSBS_1, SB]
            );
        }
    }

    #[test]
    #[cfg(feature = "sfi")]
    fn uxtw_4gib_and_monocle_and_mask_pht_cross_check_against_sfi_verifier() {
        use crate::aarch64_spectre::{
            SFI_SLICE_BASE_REG, SFI_SLICE_LEN_REG, SFI_SLICE_MASK_REG, SpectreMitigationMode,
            UxtwAccessWidth, emit_tenant_load, emit_tenant_store, encode_and_mask_pht_load,
            encode_and_mask_pht_store, encode_ldr_reg64_base, encode_ldr_uxtw_base,
            encode_ldr_uxtw_base_sized, encode_ldur_base, encode_str_uxtw_base,
            encode_str_uxtw_base_sized, encode_stur_base, push_word,
        };
        use blaze_sfi_verify::{
            SfiVerifyError, SfiVerifyPolicy,
            constants_gen::{AARCH64_RET, SLICE_BASE_REG, SLICE_LEN_REG, SLICE_MASK_REG},
            verify_aarch64_blob,
        };

        // 0. Pinned ABI registers match Lean-4 generated constants bit-for-bit.
        assert_eq!(SFI_SLICE_BASE_REG, SLICE_BASE_REG);
        assert_eq!(SFI_SLICE_MASK_REG, SLICE_MASK_REG);
        assert_eq!(SFI_SLICE_LEN_REG, SLICE_LEN_REG);
        assert_eq!(SpectreMitigationMode::CselSlh.mask_instruction_count(), 4);
        assert_eq!(SpectreMitigationMode::AndMaskPht.mask_instruction_count(), 1);
        assert_eq!(SpectreMitigationMode::Uxtw4GiB.mask_instruction_count(), 0);
        assert!(SpectreMitigationMode::AndMaskPht.requires_power_of_two_slice());
        assert!(SpectreMitigationMode::Uxtw4GiB.requires_4gib_guard_region());

        let heap = Erased::new(TestHeap);
        with alloc = Alloc::of(&heap) {
            // 1. LFI `Uxtw4GiB`: 0 extra mask instructions; all widths + `ldur`/`stur` pass verifier.
            let mut uxtw_buf = scratch_vec(cap::Vec::new());
            assert_eq!(
                emit_tenant_load(&mut uxtw_buf.0, SpectreMitigationMode::Uxtw4GiB, 1, 0, 0, 0),
                4
            );
            assert_eq!(
                emit_tenant_store(&mut uxtw_buf.0, SpectreMitigationMode::Uxtw4GiB, 1, 2, 2, 0),
                4
            );
            push_word(&mut uxtw_buf.0, encode_ldr_uxtw_base_sized(UxtwAccessWidth::B8, 3, 0));
            push_word(&mut uxtw_buf.0, encode_str_uxtw_base_sized(UxtwAccessWidth::B8, 3, 0));
            push_word(&mut uxtw_buf.0, encode_ldr_uxtw_base_sized(UxtwAccessWidth::B16, 4, 0));
            push_word(&mut uxtw_buf.0, encode_str_uxtw_base_sized(UxtwAccessWidth::B16, 4, 0));
            push_word(&mut uxtw_buf.0, encode_ldr_uxtw_base_sized(UxtwAccessWidth::B32, 5, 0));
            push_word(&mut uxtw_buf.0, encode_str_uxtw_base_sized(UxtwAccessWidth::B32, 5, 0));
            push_word(&mut uxtw_buf.0, encode_ldur_base(6, 16));
            push_word(&mut uxtw_buf.0, encode_stur_base(6, 24));
            push_word(&mut uxtw_buf.0, AARCH64_RET);
            let uxtw_words = decode_words(uxtw_buf.as_slice());
            assert_eq!(uxtw_words.as_slice()[0], encode_ldr_uxtw_base(1, 0));
            assert_eq!(uxtw_words.as_slice()[0], 0xF860_4B41);
            assert_eq!(uxtw_words.as_slice()[1], encode_str_uxtw_base(1, 2));
            assert_eq!(uxtw_words.as_slice()[1], 0xF822_4B41);
            let uxtw_proof = match verify_aarch64_blob(uxtw_words.as_slice(), SfiVerifyPolicy::Uxtw4GiB)
            {
                Ok(p) => p,
                Err(e) => panic!("emitted Uxtw4GiB sequence rejected by verifier: {}", e.reason()),
            };
            assert_eq!(uxtw_proof.tenant_mem_count(), 10);

            // Negative control: setting `S = 1` (bit 12) on emitted `uxtw` load MUST be rejected.
            let mut scaled_uxtw = [encode_ldr_uxtw_base(1, 0) | (1 << 12), AARCH64_RET];
            assert!(matches!(
                verify_aarch64_blob(&scaled_uxtw, SfiVerifyPolicy::Uxtw4GiB),
                Err(SfiVerifyError::InvalidUxtwExtension { index: 0, scaled: true, .. })
            ));
            // Negative control: flipping `option` from `UXTW` (`0b010`) to `SXTW` (`0b110`, bit 15) MUST be rejected.
            scaled_uxtw[0] = encode_ldr_uxtw_base(1, 0) | (1 << 15);
            assert!(matches!(
                verify_aarch64_blob(&scaled_uxtw, SfiVerifyPolicy::Uxtw4GiB),
                Err(SfiVerifyError::InvalidUxtwExtension { index: 0, option: 0b110, scaled: false, .. })
            ));

            // 2. Monocle `AndMaskPht`: 1-word data-flow `and` before `[x26, rm]` passes verifier without SLH.
            let mut monocle_buf = scratch_vec(cap::Vec::new());
            assert_eq!(
                emit_tenant_load(&mut monocle_buf.0, SpectreMitigationMode::AndMaskPht, 1, 0, 0, 0),
                8
            );
            assert_eq!(
                emit_tenant_store(&mut monocle_buf.0, SpectreMitigationMode::AndMaskPht, 1, 2, 3, 0),
                8
            );
            push_word(&mut monocle_buf.0, AARCH64_RET);
            let monocle_words = decode_words(monocle_buf.as_slice());
            assert_eq!(&monocle_words.as_slice()[0..2], encode_and_mask_pht_load(1, 0, 0).as_slice());
            assert_eq!(&monocle_words.as_slice()[2..4], encode_and_mask_pht_store(1, 2, 3).as_slice());
            assert!(
                monocle_words.as_slice().iter().all(|&w| w != CSDB),
                "Monocle AndMaskPht must not require CSDB"
            );
            let monocle_proof =
                match verify_aarch64_blob(monocle_words.as_slice(), SfiVerifyPolicy::AndMaskPht) {
                    Ok(p) => p,
                    Err(e) => {
                        panic!("emitted AndMaskPht sequence rejected by verifier: {}", e.reason())
                    }
                };
            assert_eq!(monocle_proof.tenant_mem_count(), 2);

            // Negative control: dropping the `and` mask leaves unmasked `ldr [x26, x0]` -> rejected!
            let unmasked = [encode_ldr_reg64_base(1, 0), AARCH64_RET];
            assert!(matches!(
                verify_aarch64_blob(&unmasked, SfiVerifyPolicy::AndMaskPht),
                Err(SfiVerifyError::UnprotectedTenantMemory { index: 0, offset_reg: 0, .. })
            ));

            // 3. `CselSlh`: 4-word `cmp; b.hs; csel; csdb` + `ldr` passes `SfiVerifyPolicy::Slh`.
            let mut slh_buf = scratch_vec(cap::Vec::new());
            push_word(&mut slh_buf.0, BTI_C); // 0: bti c
            // 1..=5: cmp x0, x24; b.hs +5 (-> 7: brk); csel x0, x0, xzr, lo; csdb; ldr x1, [x26, x0]
            assert_eq!(
                emit_tenant_load(&mut slh_buf.0, SpectreMitigationMode::CselSlh, 1, 0, 0, 5),
                20
            );
            push_word(&mut slh_buf.0, AARCH64_RET); // 6: ret x30
            push_word(&mut slh_buf.0, 0xD420_0000 | (0xFE12u32 << 5)); // 7: brk #0xfe12
            let slh_words = decode_words(slh_buf.as_slice());
            let slh_proof = match verify_aarch64_blob(slh_words.as_slice(), SfiVerifyPolicy::Slh) {
                Ok(p) => p,
                Err(e) => panic!("emitted CselSlh sequence rejected by verifier: {}", e.reason()),
            };
            assert_eq!(slh_proof.tenant_mem_count(), 1);
        }
    }
}
