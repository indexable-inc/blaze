//! Run the hardware package's networking suite through the public runtime API.

#![cfg(feature = "testing")]

pub use blaze_hw::{
    BypassPolicy, DmaAddr, MrKey, MrRegion, MrRegionSpec, NetWorkload, NumaNode, QpNum, RdmaFence,
    RdmaOp, RdmaReadArgs, RdmaSendArgs, RdmaSqBatch, SignaledMode, WrId,
};
pub use blaze_runtime::net::fast::*;

#[path = "../../hw/src/fast_tests.rs"]
mod fast_tests;
