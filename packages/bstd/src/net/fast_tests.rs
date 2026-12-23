use super::*;
use super::hw::{
    BypassPolicy, DmaAddr, MrKey, MrRegion, MrRegionSpec, NetWorkload, NumaNode, QpNum, RdmaFence,
    RdmaOp, RdmaReadArgs, RdmaSendArgs, RdmaSqBatch, SignaledMode, WrId,
};
use blaze_sys::linux_net_abi::{
    AF_XDP, IORING_OP_RECV_ZC, IORING_RECV_MULTISHOT, MLX5_BF_ALIGNMENT, OP_RECVMSG_MULTISHOT,
    OP_SEND_ZC, RdmaDeviceKind, SOL_UDP, UDP_SEGMENT, XDP_COPY, XDP_USE_NEED_WAKEUP, XDP_ZEROCOPY,
    XdpDesc, default_cap_for_kind,
};

#[test]
fn live_probe_fast_datapath_executes_on_host() {
    let cap = probe_fast_datapath();
    // Verify projection into `bstd::hw::NicCaps` and live datapath planning (Rule 102).
    let nic = cap.to_nic_caps(100, 1500, 8, NumaNode(0));
    let plan = nic.plan_datapath(NetWorkload::PacketDatagram, BypassPolicy::AllowKernelSocket);
    assert!(plan.is_ok(), "probed NicCaps must always produce a valid datapath plan");
    #[cfg(target_os = "macos")]
    {
        assert_eq!(cap.tier, FastDatapathTier::PosixUdp);
        assert!(!cap.is_kernel_bypass());
        assert_eq!(cap.tier_rank(), 0);
    }
}

#[test]
fn ladder_probing_ranks_every_silicon_floor_tier_in_exact_order() {
    // 1. BareMetalMlx5Dv
    let mlx5 = probe_fast_datapath_simulated(ProbeInputs {
        rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::MellanoxConnectX, true)),
        af_xdp_supported: true,
        af_xdp_hw_flow_steering: true,
        io_uring_present: true,
        io_uring_send_zc: true,
        io_uring_recv_zc: true,
        io_uring_recvmsg_multishot: true,
        io_uring_sq_poll: true,
        udp_gso: true,
        udp_gro: true,
    });
    assert_eq!(mlx5.tier, FastDatapathTier::BareMetalMlx5Dv);
    assert!(mlx5.is_kernel_bypass());

    // 2. AwsEfaSrd
    let efa = probe_fast_datapath_simulated(ProbeInputs {
        rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::AwsEfa, true)),
        af_xdp_supported: true,
        af_xdp_hw_flow_steering: true,
        io_uring_present: true,
        io_uring_send_zc: true,
        ..ProbeInputs::NONE
    });
    assert_eq!(efa.tier, FastDatapathTier::AwsEfaSrd);
    assert!(efa.is_kernel_bypass());

    // 3. AzureMlx5Sriov
    let azure = probe_fast_datapath_simulated(ProbeInputs {
        rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::AzureMlx5Sriov, true)),
        af_xdp_supported: true,
        af_xdp_hw_flow_steering: true,
        ..ProbeInputs::NONE
    });
    assert_eq!(azure.tier, FastDatapathTier::AzureMlx5Sriov);
    assert!(azure.is_kernel_bypass());

    // 4. AfXdpZeroCopy (strictly requires verified HW flow steering; reached even when RDMA
    //    exists in sysfs without uverbs access)
    let xdp = probe_fast_datapath_simulated(ProbeInputs {
        rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::MellanoxConnectX, false)),
        af_xdp_supported: true,
        af_xdp_hw_flow_steering: true,
        io_uring_present: true,
        io_uring_send_zc: true,
        ..ProbeInputs::NONE
    });
    assert_eq!(xdp.tier, FastDatapathTier::AfXdpZeroCopy);
    assert!(xdp.is_kernel_bypass());

    // 5. IoUringZeroCopy
    let uring = probe_fast_datapath_simulated(ProbeInputs {
        io_uring_present: true,
        io_uring_send_zc: true,
        io_uring_recv_zc: true,
        io_uring_recvmsg_multishot: true,
        io_uring_sq_poll: true,
        udp_gso: true,
        udp_gro: true,
        ..ProbeInputs::NONE
    });
    assert_eq!(
        uring.tier,
        FastDatapathTier::IoUringZeroCopy {
            send_zc: true,
            udp_gso: true,
            udp_gro: true,
            sq_poll: true,
            zc_rx: true,
        }
    );
    assert!(!uring.is_kernel_bypass());

    // 6. PosixUdp
    let posix = probe_fast_datapath_simulated(ProbeInputs::NONE);
    assert_eq!(posix.tier, FastDatapathTier::PosixUdp);

    // Strict monotonic ordering across the entire 6-rung ladder.
    assert!(mlx5.tier_rank() > efa.tier_rank());
    assert!(efa.tier_rank() > azure.tier_rank());
    assert!(azure.tier_rank() > xdp.tier_rank());
    assert!(xdp.tier_rank() > uring.tier_rank());
    assert!(uring.tier_rank() > posix.tier_rank());
}

#[test]
fn af_xdp_ring_wraparound_full_empty_and_need_wakeup() {
    let umem = UmemSlabSpec::try_new(0x1000_0000, 16, 4096, 256, 0, false).unwrap();
    let reg = umem.to_umem_reg();
    assert_eq!(reg.addr, 0x1000_0000);
    assert_eq!(reg.len, 16 * 4096);
    assert_eq!(reg.chunk_size, 4096);
    assert_eq!(reg.headroom, 256);

    // Start cursors 3 slots before `u32::MAX` to exercise exact 32-bit wrap-around!
    let mut ring = AfXdpRingState::<8>::try_new_at_cursor(
        umem,
        7,
        3,
        XDP_ZEROCOPY | XDP_USE_NEED_WAKEUP,
        u32::MAX - 2,
    )
    .unwrap();

    let sa = ring.sockaddr();
    assert_eq!(sa.sxdp_family, u16::try_from(AF_XDP).unwrap());
    assert_eq!(sa.sxdp_ifindex, 7);
    assert_eq!(sa.sxdp_queue_id, 3);
    assert_eq!(sa.sxdp_flags, XDP_ZEROCOPY | XDP_USE_NEED_WAKEUP);

    // Empty Fill ring triggers `RingEmpty` + sets `XDP_RING_NEED_WAKEUP`.
    assert_eq!(ring.nic_rx_deliver(64, 0), Err(FastNetError::RingEmpty));
    assert!(ring.fill_needs_wakeup());
    ring.set_fill_need_wakeup(false);
    assert!(!ring.fill_needs_wakeup());

    // Fill all 8 slots across `u32::MAX -> 0 -> 5` wrap boundary.
    for i in 0..8u32 {
        ring.fill_push(umem.frame_addr(i).unwrap()).unwrap();
    }
    assert_eq!(ring.fill_len(), 8);
    assert_eq!(ring.fill_push(umem.frame_addr(8).unwrap()), Err(FastNetError::RingFull));

    // Deliver all 8 frames across wrap boundary and verify exact FIFO order.
    for i in 0..8u32 {
        let desc = ring.nic_rx_deliver(100 + i, 0).unwrap();
        assert_eq!(desc.addr, umem.frame_addr(i).unwrap());
        assert_eq!(desc.len, 100 + i);
    }
    assert_eq!(ring.fill_len(), 0);
    assert_eq!(ring.rx_len(), 8);

    for i in 0..8u32 {
        let rx = ring.rx_pop().unwrap();
        assert_eq!(rx.addr, umem.frame_addr(i).unwrap());
        ring.tx_push(rx).unwrap();
    }
    assert!(ring.rx_pop().is_none());
    assert_eq!(ring.tx_len(), 8);

    for i in 0..8u32 {
        let done = ring.nic_tx_complete().unwrap();
        assert_eq!(done.addr, umem.frame_addr(i).unwrap());
        let reclaimed = ring.comp_pop().unwrap();
        assert_eq!(reclaimed, umem.frame_addr(i).unwrap());
    }
    // Empty TX sets `tx_needs_wakeup`.
    assert!(ring.nic_tx_complete().is_none());
    assert!(ring.tx_needs_wakeup());
}

/// Rule 43 Deterministic Simulation Test (DST): 10,000 randomized Fill/RX/TX/Completion
/// transitions starting near `u32::MAX` proving strict zero-copy UMEM frame conservation
/// (zero leaked frames, zero duplicated frames, exact 1-owner-per-frame invariant at every step).
#[test]
fn dst_af_xdp_zero_copy_frame_conservation_10k_ops() {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum FrameOwner {
        UserFree,
        InFillRing,
        InRxRing,
        UserProcessing,
        InTxRing,
        InCompRing,
    }

    const FRAMES: usize = 32;
    const RING_CAP: usize = 16;

    let umem = UmemSlabSpec::try_new(0x2000_0000, u32::try_from(FRAMES).unwrap(), 2048, 128, 0, false).unwrap();
    let mut ring = AfXdpRingState::<RING_CAP>::try_new_at_cursor(
        umem,
        1,
        0,
        XDP_ZEROCOPY | XDP_USE_NEED_WAKEUP,
        u32::MAX - 7,
    )
    .unwrap();

    let mut owner = [FrameOwner::UserFree; FRAMES];
    // Track user-held queues in fixed ring buffers (zero heap).
    let mut free_stack = [0u32; FRAMES];
    let mut free_len = FRAMES;
    for i in 0..FRAMES {
        free_stack[i] = u32::try_from(i).unwrap();
    }
    let mut proc_stack = [0u32; FRAMES];
    let mut proc_len = 0usize;

    // Deterministic xorshift64* PRNG (Rule 75: explicit seed, zero ambient RNG).
    let mut rng: u64 = 0x517c_c1b7_2722_0a95;
    let mut next_u64 = || -> u64 {
        rng ^= rng >> 12;
        rng ^= rng << 25;
        rng ^= rng >> 27;
        rng.wrapping_mul(0x2545_f491_4f6c_dd1d)
    };

    let mut total_rx = 0u64;
    let mut total_tx_comp = 0u64;

    for step in 0..10_000u32 {
        match next_u64() % 6 {
            // 0: User pushes free frame to Fill ring
            0 => {
                if free_len > 0 && ring.fill_len() < u32::try_from(RING_CAP).unwrap() {
                    let f = free_stack[free_len - 1];
                    let addr = umem.frame_addr(f).unwrap();
                    if ring.fill_push(addr).is_ok() {
                        free_len -= 1;
                        assert_eq!(owner[crate::int::idx(f)], FrameOwner::UserFree);
                        owner[crate::int::idx(f)] = FrameOwner::InFillRing;
                    }
                }
            }
            // 1: NIC DMA delivers packet from Fill -> RX
            1 => {
                let pkt_len = 64 + u32::try_from(next_u64() % 1400).unwrap();
                if let Ok(desc) = ring.nic_rx_deliver(pkt_len, 0) {
                    let f = crate::int::idx(umem.frame_index_of(desc.addr).unwrap());
                    assert_eq!(owner[f], FrameOwner::InFillRing);
                    owner[f] = FrameOwner::InRxRing;
                }
            }
            // 2: User pops RX descriptor into processing queue
            2 => {
                if let Some(desc) = ring.rx_pop() {
                    let f = umem.frame_index_of(desc.addr).unwrap();
                    assert_eq!(owner[crate::int::idx(f)], FrameOwner::InRxRing);
                    owner[crate::int::idx(f)] = FrameOwner::UserProcessing;
                    proc_stack[proc_len] = f;
                    proc_len += 1;
                    total_rx += 1;
                }
            }
            // 3: User transmits processed frame via TX ring
            3 => {
                if proc_len > 0 && ring.tx_len() < u32::try_from(RING_CAP).unwrap() {
                    let f = proc_stack[proc_len - 1];
                    let desc = XdpDesc {
                        addr: umem.frame_addr(f).unwrap(),
                        len: 64 + u32::try_from(next_u64() % 1200).unwrap(),
                        options: 0,
                    };
                    if ring.tx_push(desc).is_ok() {
                        proc_len -= 1;
                        assert_eq!(owner[crate::int::idx(f)], FrameOwner::UserProcessing);
                        owner[crate::int::idx(f)] = FrameOwner::InTxRing;
                    }
                }
            }
            // 4: NIC DMA completes TX -> Completion ring
            4 => {
                if let Some(desc) = ring.nic_tx_complete() {
                    let f = crate::int::idx(umem.frame_index_of(desc.addr).unwrap());
                    assert_eq!(owner[f], FrameOwner::InTxRing);
                    owner[f] = FrameOwner::InCompRing;
                }
            }
            // 5: User reclaims Completion ring frame -> UserFree
            _ => {
                if let Some(addr) = ring.comp_pop() {
                    let f = umem.frame_index_of(addr).unwrap();
                    assert_eq!(owner[crate::int::idx(f)], FrameOwner::InCompRing);
                    owner[crate::int::idx(f)] = FrameOwner::UserFree;
                    free_stack[free_len] = f;
                    free_len += 1;
                    total_tx_comp += 1;
                }
            }
        }

        // Conservation oracle checked every single step:
        let mut c_free = 0usize;
        let mut c_fill = 0u32;
        let mut c_rx = 0u32;
        let mut c_proc = 0usize;
        let mut c_tx = 0u32;
        let mut c_comp = 0u32;
        for &st in &owner {
            match st {
                FrameOwner::UserFree => c_free += 1,
                FrameOwner::InFillRing => c_fill += 1,
                FrameOwner::InRxRing => c_rx += 1,
                FrameOwner::UserProcessing => c_proc += 1,
                FrameOwner::InTxRing => c_tx += 1,
                FrameOwner::InCompRing => c_comp += 1,
            }
        }
        assert_eq!(c_free, free_len, "step {step}: free count mismatch");
        assert_eq!(c_fill, ring.fill_len(), "step {step}: fill ring count mismatch");
        assert_eq!(c_rx, ring.rx_len(), "step {step}: rx ring count mismatch");
        assert_eq!(c_proc, proc_len, "step {step}: processing count mismatch");
        assert_eq!(c_tx, ring.tx_len(), "step {step}: tx ring count mismatch");
        assert_eq!(c_comp, ring.comp_len(), "step {step}: comp ring count mismatch");
        assert_eq!(
            c_free + c_proc + crate::int::idx(c_fill + c_rx + c_tx + c_comp),
            FRAMES,
            "step {step}: frame conservation violated"
        );
    }

    // Assert causal progress: real RX and TX completion cycles occurred!
    assert!(total_rx > 200, "expected substantial RX cycles, got {total_rx}");
    assert!(total_tx_comp > 200, "expected substantial TX completions, got {total_tx_comp}");
}

#[test]
fn io_uring_udp_config_zcrx_and_gso_gro_batching() {
    let cap = probe_fast_datapath_simulated(ProbeInputs {
        io_uring_present: true,
        io_uring_send_zc: true,
        io_uring_recv_zc: true,
        io_uring_recvmsg_multishot: true,
        io_uring_sq_poll: true,
        udp_gso: true,
        udp_gro: true,
        ..ProbeInputs::NONE
    });
    let zc = ZcrxConfig {
        if_idx: 2,
        if_rxq: 5,
        rq_entries: 1024,
        area_addr: 0x4000_0000,
        area_len: 16 * 1024 * 1024,
        dmabuf_fd: None,
    };
    let cfg = IoUringUdpConfig::for_fast_cap(&cap, Some(zc));
    assert!(cfg.validate().is_ok());
    // SQPOLL must NEVER be combined with DEFER_TASKRUN (Linux EINVAL contract).
    let flags = cfg.setup_flags_bits();
    assert_ne!(flags & SETUP_SQ_POLL, 0);
    assert_eq!(flags & SETUP_DEFER_TASKRUN, 0);
    assert_eq!(cfg.send_opcode(), OP_SEND_ZC);
    assert_eq!(cfg.recv_opcode_and_ioprio(), (IORING_OP_RECV_ZC, 0));

    let area = cfg.build_zcrx_area_reg().unwrap();
    assert_eq!(area.addr, 0x4000_0000);
    assert_eq!(area.len, 16 * 1024 * 1024);
    assert_eq!(area.flags, 0);

    let ifq = cfg.build_zcrx_ifq_reg(0x1000, 0x2000).unwrap();
    assert_eq!(ifq.if_idx, 2);
    assert_eq!(ifq.if_rxq, 5);
    assert_eq!(ifq.rq_entries, 1024);
    assert_eq!(ifq.area_ptr, 0x1000);
    assert_eq!(ifq.region_ptr, 0x2000);

    // UDP_SEGMENT GSO batching (3 full 1200 B segments + 1 trailing 500 B segment = 4).
    let batch = cfg.plan_gso_batch(4100).unwrap();
    assert_eq!(batch.datagram_count, 4);
    assert_eq!(batch.segment_size, 1200);
    assert_eq!(batch.last_segment_bytes, 500);
    assert_eq!(batch.cmsg_level, SOL_UDP);
    assert_eq!(batch.cmsg_type, UDP_SEGMENT);
    assert!(batch.use_gso_cmsg);

    // Exceeding 64 segments is refused cleanly.
    assert_eq!(
        cfg.plan_gso_batch(65 * 1200),
        Err(FastNetError::GsoTooManySegments { segments: 65, max_segments: 64 })
    );

    // UDP_GRO zero-copy coalesced slice iteration.
    let coalesced = [0xABu8; 4100];
    let mut iter = UdpGroSliceIter::new(&coalesced, 1200);
    assert_eq!(iter.next().unwrap().len(), 1200);
    assert_eq!(iter.next().unwrap().len(), 1200);
    assert_eq!(iter.next().unwrap().len(), 1200);
    assert_eq!(iter.next().unwrap().len(), 500);
    assert!(iter.next().is_none());
}

#[test]
fn rdma_native_escape_bridges_bstd_hw_and_blueflame() {
    let cap = probe_fast_datapath_simulated(ProbeInputs {
        rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::MellanoxConnectX, true)),
        ..ProbeInputs::NONE
    });
    let Ok(escape) = RdmaNativeEscape::from_fast_cap(&cap, QpNum(42)) else {
        panic!("ConnectX cap must construct RdmaNativeEscape");
    };
    assert_eq!(escape.kind, RdmaDeviceKind::MellanoxConnectX);
    assert_eq!(escape.inline_max_bytes(), 256);
    assert!(!escape.is_unordered_srd());

    let nic = cap.to_nic_caps(400, 4200, 16, NumaNode(0));
    let Ok(mr) = MrRegion::try_new(MrRegionSpec {
        base_addr: DmaAddr(0x1000_0000),
        byte_len: 1024 * 1024,
        lkey: MrKey(0x1111),
        rkey: MrKey(0x2222),
        align_bytes: 64,
    }) else {
        panic!("valid MrRegionSpec must succeed");
    };

    let Ok(mut batch) = RdmaSqBatch::<16>::try_new(QpNum(42), &nic) else {
        panic!("ConnectX NicCaps must construct RdmaSqBatch");
    };
    let Ok(op1) = escape.stage_send(
        &mut batch,
        &mr,
        RdmaSendArgs { wr_id: WrId(1), local_offset: 0, byte_len: 128 },
    ) else {
        panic!("stage_send 128B must succeed");
    };
    assert!(op1 == RdmaOp::SendInline);

    let Ok(op2) = escape.stage_send(
        &mut batch,
        &mr,
        RdmaSendArgs { wr_id: WrId(2), local_offset: 256, byte_len: 256 },
    ) else {
        panic!("stage_send 256B must succeed");
    };
    assert!(op2 == RdmaOp::SendInline);

    let Ok(bf) = escape.seal_blueflame_doorbell(&mut batch, SignaledMode::LastInBatch) else {
        panic!("seal_blueflame_doorbell must succeed");
    };
    assert!(bf.all_inline);
    assert_eq!(bf.doorbell.wqe_count, 2);
    assert_eq!(bf.doorbell.inline_wqe_count, 2);
    assert_eq!(bf.doorbell.signaled_count, 1);
    assert_eq!(bf.doorbell.mmio_doorbell_writes, 1);
    assert_eq!(
        u32::from_le_bytes([
            bf.wqe_ctrl_bytes[0],
            bf.wqe_ctrl_bytes[1],
            bf.wqe_ctrl_bytes[2],
            bf.wqe_ctrl_bytes[3],
        ]),
        42
    );

    // One-sided RDMA_READ mode + AWS EFA SRD mode + refusal on non-RDMA host.
    let read_escape = escape.with_one_sided_read_mode();
    assert_eq!(read_escape.transport, RdmaTransportMode::Mlx5OneSidedRdmaRead);
    assert!(
        read_escape
            .stage_one_sided_read(
                &mut batch,
                &mr,
                RdmaReadArgs {
                    wr_id: WrId(3),
                    local_offset: 4096,
                    byte_len: 4096,
                    remote_addr: DmaAddr(0x8000_0000),
                    rkey: MrKey(0x9999),
                    fence: RdmaFence::Unfenced,
                },
            )
            .is_ok()
    );
    let Ok(read_bf) =
        read_escape.seal_blueflame_doorbell(&mut batch, SignaledMode::LastInBatch)
    else {
        panic!("seal_blueflame_doorbell for RDMA_READ must succeed");
    };
    assert!(!read_bf.all_inline);
    assert_eq!(read_bf.doorbell.dma_wqe_count, 1);

    let efa_cap = probe_fast_datapath_simulated(ProbeInputs {
        rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::AwsEfa, true)),
        ..ProbeInputs::NONE
    });
    let Ok(efa_escape) = RdmaNativeEscape::from_fast_cap(&efa_cap, QpNum(7)) else {
        panic!("AwsEfa cap must construct RdmaNativeEscape");
    };
    assert!(efa_escape.is_unordered_srd());

    let posix_cap = probe_fast_datapath_simulated(ProbeInputs::NONE);
    assert!(
        RdmaNativeEscape::from_fast_cap(&posix_cap, QpNum(1))
            == Err(FastNetError::RdmaUnavailable { tier: FastDatapathTier::PosixUdp })
    );
}

#[test]
fn toeplitz_rss_matches_microsoft_ndis_reference_vectors() {
    // Official Microsoft NDIS 6.0 / Intel RSS IPv4 4-tuple verification vectors (40-byte key):
    assert_eq!(
        toeplitz_rss_hash_v4(
            [66, 9, 149, 187],
            [161, 142, 100, 80],
            2794,
            1766,
            &DEFAULT_TOEPLITZ_RSS_KEY,
        ),
        0x51cc_c178
    );
    assert_eq!(
        toeplitz_rss_hash_v4(
            [199, 92, 111, 2],
            [65, 69, 140, 83],
            14230,
            4739,
            &DEFAULT_TOEPLITZ_RSS_KEY,
        ),
        0xc626_b0ea
    );
    assert_eq!(
        toeplitz_rss_hash_v4(
            [24, 19, 198, 95],
            [12, 22, 207, 184],
            12898,
            38024,
            &DEFAULT_TOEPLITZ_RSS_KEY,
        ),
        0x5c2b_394a
    );
}

#[test]
fn solve_rss_src_port_steers_exact_queue_across_1_to_64_queues_and_ecmp_stripes() {
    let src_ip = [10, 0, 1, 17];
    let dst_ip = [10, 0, 2, 42];
    let dst_port = 9000;

    // Prove exact hardware RSS queue steering across EVERY queue count 1..=64 and EVERY queue!
    for num_queues in 1u16..=64 {
        for target_q in 0..num_queues {
            let port = solve_rss_src_port_for_queue(
                src_ip,
                dst_ip,
                dst_port,
                target_q,
                num_queues,
                0,
                &DEFAULT_TOEPLITZ_RSS_KEY,
            )
            .unwrap();
            assert!(port >= EPHEMERAL_PORT_MIN);
            let hash = toeplitz_rss_hash_v4(
                src_ip,
                dst_ip,
                port,
                dst_port,
                &DEFAULT_TOEPLITZ_RSS_KEY,
            );
            assert_eq!(
                hash % u32::from(num_queues),
                u32::from(target_q),
                "queue steering mismatch for num_queues={num_queues}, target_q={target_q}"
            );
        }
    }

    // Prove 8 distinct Clos ECMP stripes produce 8 DISTINCT UDP src_ports ALL steering to
    // the exact same hardware NIC RX queue / actor shard!
    let mut stripe_ports = [0u16; 8];
    for stripe in 0..8u16 {
        let (port, q) = steer_actor_shard_port(
            src_ip,
            dst_ip,
            dst_port,
            19,
            16,
            stripe,
            &DEFAULT_TOEPLITZ_RSS_KEY,
        )
        .unwrap();
        assert_eq!(q, 3);
        let hash =
            toeplitz_rss_hash_v4(src_ip, dst_ip, port, dst_port, &DEFAULT_TOEPLITZ_RSS_KEY);
        assert_eq!(hash % 16, 3);
        stripe_ports[usize::from(stripe)] = port;
    }
    for i in 0..8 {
        for j in (i + 1)..8 {
            assert_ne!(
                stripe_ports[i], stripe_ports[j],
                "ECMP stripes {i} and {j} must yield distinct UDP src_ports"
            );
        }
    }

    // Verify `ecmp_src_port` produces distinct ephemeral ports across stripes.
    let mut sprayed = [0u16; 16];
    for s in 0..16u16 {
        sprayed[usize::from(s)] = ecmp_src_port(50_000, s, 16);
        assert!(sprayed[usize::from(s)] >= EPHEMERAL_PORT_MIN);
    }
    for i in 0..16 {
        for j in (i + 1)..16 {
            assert_ne!(sprayed[i], sprayed[j]);
        }
    }
}

#[test]
fn io_uring_path_policy_measured_1kib_and_13kib_crossovers() {
    let cap = probe_fast_datapath_simulated(ProbeInputs {
        io_uring_present: true,
        io_uring_send_zc: true,
        io_uring_recv_zc: true,
        io_uring_recvmsg_multishot: true,
        io_uring_sq_poll: true,
        udp_gso: true,
        udp_gro: true,
        ..ProbeInputs::NONE
    });
    let zc = ZcrxConfig {
        if_idx: 2,
        if_rxq: 0,
        rq_entries: 1024,
        area_addr: 0x4000_0000,
        area_len: 16 * 1024 * 1024,
        dmabuf_fd: None,
    };
    let cfg = IoUringUdpConfig::for_fast_cap(&cap, Some(zc));

    // 1. < 1 KiB (0, 64, 512, 1023 B): plain io_uring + multishot recv + DEFER_TASKRUN + NAPI
    //    (NO SQPOLL, NO SEND_ZC, NO zcrx, NO registered buffers).
    for payload in [0usize, 64, 512, IOURING_ZC_CROSSOVER_BYTES - 1] {
        let p = IoUringPathPolicy::select(payload, &cap);
        assert_eq!(p, cfg.route_payload(payload));
        assert_eq!(p.payload_tier, IoUringPayloadTier::SmallCopyDeferNapi);
        assert_eq!(p.tx_mode, IoUringTxMode::PlainSendMsg);
        assert_eq!(p.rx_mode, IoUringRxMode::MultishotRecvMsg);
        assert_eq!(p.send_opcode(), OP_SENDMSG);
        assert_eq!(p.recv_opcode_and_ioprio(), (OP_RECVMSG_MULTISHOT, IORING_RECV_MULTISHOT));
        assert!(!p.use_registered_buffers);
        assert!(p.uses_defer_taskrun());
        assert!(!p.uses_sq_poll());
        assert_eq!(p.napi_busy_poll_us(), IOURING_DEFAULT_NAPI_BUSY_POLL_US);
    }

    // 2. 1 KiB .. 13 KiB (1024, 4096, 13311 B): SEND_ZC + registered buffers + zcrx multishot.
    for payload in [
        IOURING_ZC_CROSSOVER_BYTES,
        4096,
        IOURING_ZCRX_SINGLESHOT_MIN_BYTES - 1,
    ] {
        let p = IoUringPathPolicy::select(payload, &cap);
        assert_eq!(p, cfg.route_payload(payload));
        assert_eq!(p.payload_tier, IoUringPayloadTier::MediumZeroCopyMultishot);
        assert_eq!(p.tx_mode, IoUringTxMode::SendZcRegistered);
        assert_eq!(p.rx_mode, IoUringRxMode::ZcrxMultishot);
        assert_eq!(p.send_opcode(), OP_SEND_ZC);
        assert_eq!(p.recv_opcode_and_ioprio(), (IORING_OP_RECV_ZC, IORING_RECV_MULTISHOT));
        assert!(p.use_registered_buffers);
        assert!(p.uses_defer_taskrun());
        assert!(!p.uses_sq_poll());
    }

    // 3. >= 13 KiB (13312, 32768, 65536 B): SEND_ZC + registered buffers + zcrx single-shot.
    for payload in [IOURING_ZCRX_SINGLESHOT_MIN_BYTES, 32 * 1024, 64 * 1024] {
        let p = IoUringPathPolicy::select(payload, &cap);
        assert_eq!(p, cfg.route_payload(payload));
        assert_eq!(p.payload_tier, IoUringPayloadTier::LargeZeroCopySingleShot);
        assert_eq!(p.tx_mode, IoUringTxMode::SendZcRegistered);
        assert_eq!(p.rx_mode, IoUringRxMode::ZcrxSingleShot);
        assert_eq!(p.send_opcode(), OP_SEND_ZC);
        assert_eq!(p.recv_opcode_and_ioprio(), (IORING_OP_RECV_ZC, 0));
        assert!(p.use_registered_buffers);
        assert!(p.uses_defer_taskrun());
        assert!(!p.uses_sq_poll());
    }
}

#[test]
fn af_xdp_zerocopy_requires_verified_hw_flow_steering_and_refuses_cloud_vnic_copy_mode() {
    // 1. Public-cloud vNIC: kernel supports AF_XDP sockets, but NIC lacks HW flow steering.
    //    MUST refuse AfXdpZeroCopy (no silent copy-mode fallback!) and route cleanly to IoUringZeroCopy.
    let cloud_vnic = probe_fast_datapath_simulated(ProbeInputs {
        af_xdp_supported: true,
        af_xdp_hw_flow_steering: false,
        io_uring_present: true,
        io_uring_send_zc: true,
        io_uring_recv_zc: true,
        io_uring_recvmsg_multishot: true,
        udp_gso: true,
        udp_gro: true,
        ..ProbeInputs::NONE
    });
    assert_eq!(
        cloud_vnic.tier,
        FastDatapathTier::IoUringZeroCopy {
            send_zc: true,
            udp_gso: true,
            udp_gro: true,
            sq_poll: false,
            zc_rx: true,
        }
    );
    assert!(!cloud_vnic.is_kernel_bypass());
    assert!(!cloud_vnic.to_nic_caps(100, 1500, 8, NumaNode(0)).af_xdp_zerocopy);
    assert_eq!(
        cloud_vnic.require_af_xdp_zerocopy(None),
        Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: 0 })
    );

    // Cloud vNIC with AWS EFA routes straight to AwsEfaSrd even without AF_XDP HW steering.
    let cloud_efa = probe_fast_datapath_simulated(ProbeInputs {
        rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::AwsEfa, true)),
        af_xdp_supported: true,
        af_xdp_hw_flow_steering: false,
        io_uring_present: true,
        io_uring_send_zc: true,
        ..ProbeInputs::NONE
    });
    assert_eq!(cloud_efa.tier, FastDatapathTier::AwsEfaSrd);

    // 2. HwFlowSteeringProof refuses cloud vNICs, copy-only drivers, and unsteerable NICs.
    assert_eq!(
        HwFlowSteeringProof::verify(HwFlowSteeringProbe {
            ifindex: 4,
            rx_queue_count: 16,
            ntuple_rules_supported: true,
            rss_indir_writable: true,
            native_xdp_zerocopy: true,
            is_cloud_vnic_without_hw_steering: true,
        }),
        Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: 4 })
    );
    assert_eq!(
        HwFlowSteeringProof::verify(HwFlowSteeringProbe {
            ifindex: 4,
            rx_queue_count: 16,
            ntuple_rules_supported: false,
            rss_indir_writable: false,
            native_xdp_zerocopy: true,
            is_cloud_vnic_without_hw_steering: false,
        }),
        Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: 4 })
    );
    assert_eq!(
        HwFlowSteeringProof::verify(HwFlowSteeringProbe {
            ifindex: 4,
            rx_queue_count: 16,
            ntuple_rules_supported: true,
            rss_indir_writable: true,
            native_xdp_zerocopy: false,
            is_cloud_vnic_without_hw_steering: false,
        }),
        Err(FastNetError::AfXdpFlowSteeringUnavailable { ifindex: 4 })
    );

    // 3. Verified bare-metal NIC with HW flow steering produces a proof, promotes capability
    //    to AfXdpZeroCopy, and constructs AfXdpRingState::try_new_verified while refusing XDP_COPY.
    let proof = HwFlowSteeringProof::verify(HwFlowSteeringProbe {
        ifindex: 7,
        rx_queue_count: 16,
        ntuple_rules_supported: true,
        rss_indir_writable: true,
        native_xdp_zerocopy: true,
        is_cloud_vnic_without_hw_steering: false,
    })
    .unwrap();
    let promoted = cloud_vnic.with_verified_af_xdp_steering(proof).unwrap();
    assert_eq!(promoted.tier, FastDatapathTier::AfXdpZeroCopy);
    assert!(promoted.to_nic_caps(100, 1500, 16, NumaNode(0)).af_xdp_zerocopy);
    assert_eq!(promoted.require_af_xdp_zerocopy(Some(proof)), Ok(proof));

    let umem = UmemSlabSpec::try_new(0x1000_0000, 16, 4096, 256, 0, false).unwrap();
    assert_eq!(
        AfXdpRingState::<8>::try_new_verified(umem, proof, 3, XDP_COPY),
        Err(FastNetError::AfXdpCopyModeRefused)
    );
    assert_eq!(
        AfXdpRingState::<8>::try_new_verified(umem, proof, 3, XDP_ZEROCOPY | XDP_COPY),
        Err(FastNetError::AfXdpCopyModeRefused)
    );
    assert_eq!(
        AfXdpRingState::<8>::try_new_verified(umem, proof, 3, XDP_USE_NEED_WAKEUP),
        Err(FastNetError::AfXdpCopyModeRefused)
    );
    assert_eq!(
        AfXdpRingState::<8>::try_new_verified(umem, proof, 16, XDP_ZEROCOPY),
        Err(FastNetError::InvalidRssTargetQueue { target_rx_queue: 16, num_rx_queues: 16 })
    );
    let verified_ring = AfXdpRingState::<8>::try_new_verified(
        umem,
        proof,
        3,
        XDP_ZEROCOPY | XDP_USE_NEED_WAKEUP,
    )
    .unwrap();
    assert_eq!(verified_ring.sockaddr().sxdp_ifindex, 7);
    assert_eq!(verified_ring.sockaddr().sxdp_queue_id, 3);
}

#[test]
fn mlx5_smart_policy_per_thread_doorbells_over_32_cores_and_blueflame_256b_threshold() {
    let cap = probe_fast_datapath_simulated(ProbeInputs {
        rdma_device: Some(default_cap_for_kind(RdmaDeviceKind::MellanoxConnectX, true)),
        ..ProbeInputs::NONE
    });
    let Ok(escape) = RdmaNativeEscape::from_fast_cap(&cap, QpNum(99)) else {
        panic!("ConnectX cap must construct RdmaNativeEscape");
    };

    // 1. SMART per-thread doorbell allocation for >32 cores (64 and 128 threads): every
    //    worker thread gets a unique, lock-free 64-byte aligned BlueFlame MMIO doorbell slot.
    let policy_64 = escape.smart_policy(64, SMART_DEFAULT_MAX_INFLIGHT_WQES).unwrap();
    assert_eq!(policy_64.doorbell_affinity, DoorbellAffinity::PerThread);
    assert_eq!(policy_64.worker_threads, 64);
    assert_eq!(policy_64.max_inflight_wqes, SMART_DEFAULT_MAX_INFLIGHT_WQES);
    assert_eq!(policy_64.blueflame_inline_max_bytes, BLUEFLAME_INLINE_MAX_BYTES);

    let alignment = u32::try_from(MLX5_BF_ALIGNMENT).unwrap();
    for tid in 0..64u16 {
        let slot = policy_64.doorbell_for_thread(tid).unwrap();
        assert_eq!(slot.thread_id, tid);
        assert_eq!(slot.uar_doorbell_id, tid);
        assert_eq!(slot.blueflame_reg_offset, u32::from(tid) * alignment);
        assert_eq!(slot.blueflame_reg_offset % alignment, 0);
        assert!(slot.lock_free);
    }
    assert_eq!(
        policy_64.doorbell_for_thread(64),
        Err(FastNetError::InvalidWorkerThread { thread_id: 64, worker_threads: 64 })
    );

    let policy_128 = Mlx5SmartPolicy::for_bare_metal_mlx5(128, 32).unwrap();
    assert_eq!(policy_128.doorbell_for_thread(127).unwrap().uar_doorbell_id, 127);

    // 2. Shared doorbell MUST be refused above 32 threads (SMART ASPLOS '24 74% cliff).
    assert_eq!(
        Mlx5SmartPolicy::try_new(
            DoorbellAffinity::SharedBounded,
            33,
            SMART_DEFAULT_MAX_INFLIGHT_WQES,
            BLUEFLAME_INLINE_MAX_BYTES,
        ),
        Err(FastNetError::SharedDoorbellCliff {
            worker_threads: 33,
            max_shared_threads: SMART_SHARED_DOORBELL_CLIFF_THREADS,
        })
    );
    assert!(
        Mlx5SmartPolicy::try_new(
            DoorbellAffinity::SharedBounded,
            32,
            SMART_DEFAULT_MAX_INFLIGHT_WQES,
            BLUEFLAME_INLINE_MAX_BYTES,
        )
        .is_ok()
    );

    // 3. Bounded WQE in-flight depth prevents RNIC WQE-cache thrashing.
    assert_eq!(policy_64.admit_inflight(48, 16), Ok(64));
    assert_eq!(
        policy_64.admit_inflight(48, 17),
        Err(FastNetError::InflightWqeLimitExceeded { requested: 65, max_inflight: 64 })
    );

    // 4. All-MMIO BlueFlame inline <= 256 B (CAS digest lookups) vs Registered DMA > 256 B.
    assert_eq!(BLUEFLAME_INLINE_MAX_BYTES, 256);
    assert_eq!(policy_64.classify_wqe(0), Err(FastNetError::ZeroLengthPayload));
    assert_eq!(
        policy_64.classify_wqe(32),
        Ok(Mlx5WqeTransport::BlueFlameInlineMmio { payload_bytes: 32 })
    );
    assert_eq!(
        policy_64.classify_wqe(64),
        Ok(Mlx5WqeTransport::BlueFlameInlineMmio { payload_bytes: 64 })
    );
    assert_eq!(
        policy_64.classify_wqe(256),
        Ok(Mlx5WqeTransport::BlueFlameInlineMmio { payload_bytes: 256 })
    );
    assert_eq!(
        escape.classify_send_transport(256),
        Ok(Mlx5WqeTransport::BlueFlameInlineMmio { payload_bytes: 256 })
    );
    assert_eq!(
        policy_64.classify_wqe(257),
        Ok(Mlx5WqeTransport::RegisteredDma { payload_bytes: 257 })
    );
    assert_eq!(
        escape.classify_send_transport(257),
        Ok(Mlx5WqeTransport::RegisteredDma { payload_bytes: 257 })
    );
    assert_eq!(
        policy_64.classify_wqe(4096),
        Ok(Mlx5WqeTransport::RegisteredDma { payload_bytes: 4096 })
    );
}
