//! Typed discovery and execution for host accelerators.

use core::fmt;

use crate::ane::{AneDeviceInfo, AneEvalTiming, AneProgram, IoSurfaceBuf};
use crate::error::{ErrorMsg, SiliconError};
use crate::gpu_backend::{MetalBackendConfig, MetalGpuBackend};
use crate::metal::{MetalDevice, MetalDeviceInfo};

/// Maximum number of input or output tensors in one ANE graph.
pub const MAX_ANE_TENSORS: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AcceleratorTarget {
    MetalGpu,
    AppleAne,
    CpuSme2,
    Cuda,
    Vulkan,
    ExternalNpu,
}

impl AcceleratorTarget {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MetalGpu => "Metal GPU",
            Self::AppleAne => "Apple ANE",
            Self::CpuSme2 => "CPU SME2",
            Self::Cuda => "CUDA",
            Self::Vulkan => "Vulkan",
            Self::ExternalNpu => "external NPU",
        }
    }
}

impl fmt::Display for AcceleratorTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AcceleratorStatus {
    Available,
    Unavailable,
    /// CPU instructions execute inline and have no accelerator driver in this crate.
    CpuInline,
    DriverNotPresent,
}

pub struct SiliconHostInfo {
    pub metal: Option<MetalDeviceInfo>,
    pub ane: Option<AneDeviceInfo>,
}

impl SiliconHostInfo {
    pub fn status_for(&self, target: AcceleratorTarget) -> AcceleratorStatus {
        match target {
            AcceleratorTarget::MetalGpu if self.metal.is_some() => AcceleratorStatus::Available,
            AcceleratorTarget::AppleAne if self.ane.is_some_and(|info| info.has_ane) => {
                AcceleratorStatus::Available
            }
            AcceleratorTarget::MetalGpu | AcceleratorTarget::AppleAne => {
                AcceleratorStatus::Unavailable
            }
            AcceleratorTarget::CpuSme2 => AcceleratorStatus::CpuInline,
            AcceleratorTarget::Cuda | AcceleratorTarget::Vulkan | AcceleratorTarget::ExternalNpu => {
                AcceleratorStatus::DriverNotPresent
            }
        }
    }
}

pub struct SiliconHost;

impl SiliconHost {
    pub fn discover() -> SiliconHostInfo {
        SiliconHostInfo {
            metal: MetalDevice::system_default().ok().map(|device| device.info()),
            ane: AneDeviceInfo::query().ok().filter(|info| info.has_ane),
        }
    }

    pub fn open_metal(config: MetalBackendConfig) -> Result<MetalGpuBackend, SiliconError> {
        MetalGpuBackend::open(config)
    }

    pub fn open_ane() -> Result<AneGraphBackend, SiliconError> {
        AneGraphBackend::open()
    }

    pub fn refuse_unsupported_target(target: AcceleratorTarget) -> SiliconError {
        match target {
            AcceleratorTarget::CpuSme2 => SiliconError::UnsupportedPlatform(
                ErrorMsg::from_str_trunc("CPU SME2 executes inline"),
            ),
            AcceleratorTarget::Cuda | AcceleratorTarget::Vulkan | AcceleratorTarget::ExternalNpu => {
                SiliconError::UnsupportedPlatform(ErrorMsg::from_fmt(format_args!(
                    "{target} driver is not present"
                )))
            }
            AcceleratorTarget::MetalGpu | AcceleratorTarget::AppleAne => {
                SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                    "open {target} through its typed host entry point"
                )))
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AneTensorDesc {
    pub shape: [usize; 4],
}

impl AneTensorDesc {
    pub const fn new_nchw(n: usize, c: usize, h: usize, w: usize) -> Self {
        Self { shape: [n, c, h, w] }
    }

    pub fn elem_count(&self) -> Result<usize, SiliconError> {
        if self.shape.contains(&0) {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "ANE tensor dimensions must be nonzero",
            )));
        }
        self.shape.iter().try_fold(1usize, |count, &dim| {
            count.checked_mul(dim).ok_or_else(|| {
                SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                    "ANE tensor element count overflow",
                ))
            })
        })
    }

    pub fn byte_len_f16(&self) -> Result<usize, SiliconError> {
        self.elem_count()?.checked_mul(2).ok_or_else(|| {
            SiliconError::InvalidArgument(ErrorMsg::from_str_trunc("ANE FP16 byte length overflow"))
        })
    }
}

pub struct AneTensorBuf {
    surface: IoSurfaceBuf,
    desc: AneTensorDesc,
}

impl AneTensorBuf {
    pub const fn desc(&self) -> AneTensorDesc {
        self.desc
    }

    fn check_transfer_len(&self, len: usize) -> Result<(), SiliconError> {
        let expected = self.surface.elem_count();
        if len != expected {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "ANE tensor transfer has {len} elements, expected {expected}"
            ))));
        }
        Ok(())
    }

    pub fn write_f32(&mut self, data: &[f32]) -> Result<(), SiliconError> {
        self.check_transfer_len(data.len())?;
        self.surface.write_f32_as_f16(data)
    }

    pub fn read_f32(&self, out: &mut [f32]) -> Result<(), SiliconError> {
        self.check_transfer_len(out.len())?;
        self.surface.read_f16_as_f32(out)
    }
}

pub struct AneGraphSpec<'a> {
    pub mil_source: &'a str,
    pub weights_blob: Option<&'a [u8]>,
    pub inputs: &'a [AneTensorDesc],
    pub outputs: &'a [AneTensorDesc],
}

struct AneTensorTable {
    descs: [AneTensorDesc; MAX_ANE_TENSORS],
    len: usize,
}

impl AneTensorTable {
    fn new(descs: &[AneTensorDesc], kind: &str) -> Result<Self, SiliconError> {
        if descs.is_empty() || descs.len() > MAX_ANE_TENSORS {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "ANE graph requires 1..={MAX_ANE_TENSORS} {kind} tensors, got {}",
                descs.len()
            ))));
        }
        for desc in descs {
            desc.byte_len_f16()?;
        }
        let mut table = Self {
            descs: [AneTensorDesc { shape: [0; 4] }; MAX_ANE_TENSORS],
            len: descs.len(),
        };
        table.descs[..table.len].copy_from_slice(descs);
        Ok(table)
    }

    fn validate(
        &self,
        descs: impl ExactSizeIterator<Item = AneTensorDesc>,
        kind: &str,
    ) -> Result<(), SiliconError> {
        if descs.len() != self.len {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "ANE graph expected {} {kind} tensors, got {}",
                self.len,
                descs.len()
            ))));
        }
        for (index, (got, expected)) in descs.zip(&self.descs[..self.len]).enumerate() {
            if got != *expected {
                return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                    "ANE {kind} tensor {index} shape {:?}, expected {:?}",
                    got.shape, expected.shape
                ))));
            }
        }
        Ok(())
    }
}

pub struct AneCompiledGraph {
    program: AneProgram,
    inputs: AneTensorTable,
    outputs: AneTensorTable,
}

pub struct AneGraphBackend {
    info: AneDeviceInfo,
}

impl AneGraphBackend {
    pub fn open() -> Result<Self, SiliconError> {
        let info = AneDeviceInfo::query()?;
        if !info.has_ane {
            return Err(SiliconError::AneUnavailable(ErrorMsg::from_str_trunc(
                "host reports no Apple Neural Engine",
            )));
        }
        Ok(Self { info })
    }

    pub const fn info(&self) -> AneDeviceInfo {
        self.info
    }

    pub fn alloc_tensor_f16(&self, desc: AneTensorDesc) -> Result<AneTensorBuf, SiliconError> {
        let surface = IoSurfaceBuf::new_f16(desc.elem_count()?)?;
        Ok(AneTensorBuf { surface, desc })
    }

    pub fn compile_graph(&self, spec: &AneGraphSpec<'_>) -> Result<AneCompiledGraph, SiliconError> {
        let inputs = AneTensorTable::new(spec.inputs, "input")?;
        let outputs = AneTensorTable::new(spec.outputs, "output")?;
        let program = match spec.weights_blob {
            Some(weights) => AneProgram::compile_mil_with_weights(spec.mil_source, weights)?,
            None => AneProgram::compile_mil(spec.mil_source)?,
        };
        Ok(AneCompiledGraph { program, inputs, outputs })
    }

    pub fn evaluate(
        &self,
        graph: &AneCompiledGraph,
        inputs: &[&AneTensorBuf],
        outputs: &[&mut AneTensorBuf],
    ) -> Result<AneEvalTiming, SiliconError> {
        graph.inputs.validate(inputs.iter().map(|buf| buf.desc()), "input")?;
        graph.outputs.validate(outputs.iter().map(|buf| buf.desc()), "output")?;
        graph.program.evaluate_surfaces(
            inputs.iter().map(|buf| &buf.surface),
            outputs.iter().map(|buf| &buf.surface),
        )
    }
}
