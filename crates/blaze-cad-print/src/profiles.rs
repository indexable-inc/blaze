//! `const` catalogs of 3D printer profiles (18 printers with exact build volumes and exclusion
//! zones), filament/resin/powder material profiles (9 materials), and standard brass heat-set
//! insert geometry specifications (M2 through M6).

#![blaze::sans_io]

use blaze_math::Vec3;
use blaze_text::{Put, Show, Writes};
use blaze_units::{Angle, Density, Length};

use crate::PrintError;

const fn mm(x_tenths_um: i64) -> Length {
    // Helper taking whole millimetres -> nanometres.
    Length::nm(x_tenths_um * 1_000_000)
}

const fn um(micrometres: i64) -> Length {
    Length::nm(micrometres * 1_000)
}

const fn deg(degrees: i64) -> Angle {
    Angle::microarcsec(degrees * 3_600_000_000)
}

/// Additive manufacturing process family.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PrintProcess {
    /// Fused Deposition Modeling / Fused Filament Fabrication.
    Fdm,
    /// Stereolithography / Masked SLA resin vat photopolymerization.
    Sla,
    /// Selective Laser Sintering (self-supporting powder bed).
    Sls,
}

impl Show for PrintProcess {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            PrintProcess::Fdm => out.str("FDM"),
            PrintProcess::Sla => out.str("SLA"),
            PrintProcess::Sls => out.str("SLS"),
        };
    }
}

/// An axis-aligned build-volume keep-out box in build-plate coordinates (`[0, build_volume]`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ExclusionZone {
    pub name: &'static str,
    pub min: [Length; 3],
    pub max: [Length; 3],
}

impl ExclusionZone {
    pub(crate) fn bounds_m(&self) -> [Vec3; 2] {
        [self.min, self.max].map(|[x, y, z]| Vec3::new(x.as_m(), y.as_m(), z.as_m()))
    }
}

/// Stable identifier for every shipped printer profile.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PrinterId {
    BambuX1C,
    BambuP1S,
    BambuP1P,
    BambuA1,
    BambuA1Mini,
    BambuH2D,
    PrusaMk4S,
    PrusaCoreOne,
    PrusaXl,
    PrusaMiniPlus,
    Voron24_350,
    Voron24_300,
    Voron02,
    CrealityK2Plus,
    CrealityK1Max,
    RatRigVCore4_400,
    FormlabsForm4,
    FormlabsFuse1Plus,
}

/// Hardware capabilities, build envelope, exclusion zones, and multi-material parameters.
#[derive(Clone, Copy, PartialEq)]
pub struct PrinterProfile {
    pub id: PrinterId,
    pub name: &'static str,
    pub process: PrintProcess,
    /// Printable envelope `[X, Y, Z]` in build-plate coordinates.
    pub build_volume: [Length; 3],
    /// Keep-out regions inside `build_volume` (e.g. filament cutter, toolhead docks, chute).
    pub exclusion_zones: &'static [ExclusionZone],
    /// Standard nozzle diameter (FDM), XY pixel pitch (SLA), or laser spot (SLS).
    pub default_nozzle: Length,
    /// Standard layer height.
    pub default_layer_height: Length,
    /// Sustained volumetric flow ceiling (`mm^3/s`).
    pub max_volumetric_flow_mm3_s: f64,
    /// Whether the printer supports automatic multi-color / multi-material printing.
    pub supports_multi_color: bool,
    /// Maximum automatic filament / toolhead slots (`0` for single-material / SLA / SLS).
    pub ams_slots: u8,
    /// Filament volume purged or primed per color swap (`mm^3`).
    pub swap_purge_volume_mm3: f64,
    /// Time overhead per filament / toolhead swap (seconds).
    pub swap_time_seconds: f64,
    /// Whether the printer has an actively heated or enclosed high-temp chamber.
    pub heated_chamber: bool,
}

impl Show for PrinterProfile {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.name).str(" (").show(&self.process).str(")");
    }
}

const NO_EXCLUSIONS: &[ExclusionZone] = &[];

/// Bambu X1C / P1S / P1P front-left filament cutter exclusion + rear purge chute keep-out.
const BAMBU_256_EXCLUSIONS: &[ExclusionZone] = &[
    ExclusionZone {
        name: "front-left filament cutter",
        min: [mm(0), mm(0), mm(0)],
        max: [mm(18), mm(28), mm(256)],
    },
    ExclusionZone {
        name: "rear purge wiper margin",
        min: [mm(180), mm(248), mm(0)],
        max: [mm(256), mm(256), mm(256)],
    },
];

/// Bambu H2D dual-nozzle left/right single-nozzle parking exclusion strips.
const BAMBU_H2D_EXCLUSIONS: &[ExclusionZone] = &[
    ExclusionZone {
        name: "left nozzle parking zone",
        min: [mm(0), mm(0), mm(0)],
        max: [mm(25), mm(320), mm(325)],
    },
    ExclusionZone {
        name: "right nozzle parking zone",
        min: [mm(325), mm(0), mm(0)],
        max: [mm(350), mm(320), mm(325)],
    },
];

/// Prusa XL front calibration/wipe strip.
const PRUSA_XL_EXCLUSIONS: &[ExclusionZone] = &[ExclusionZone {
    name: "front purge line strip",
    min: [mm(0), mm(0), mm(0)],
    max: [mm(360), mm(8), mm(4)],
}];

/// Formlabs Form 4 perimeter tank gasket keep-out.
const FORM4_EXCLUSIONS: &[ExclusionZone] = &[ExclusionZone {
    name: "front tank margin",
    min: [mm(0), mm(0), mm(0)],
    max: [mm(200), mm(4), mm(210)],
}];

/// Catalog entries share the standard FDM nozzle and layer unless specified.
#[blaze::args]
struct PrinterOpts {
    id: PrinterId,
    name: &'static str,
    volume_mm: [i64; 3],
    flow_mm3_s: f64,
    heated_chamber: bool,
    process: PrintProcess = PrintProcess::Fdm,
    exclusions: &'static [ExclusionZone] = NO_EXCLUSIONS,
    nozzle_um: i64 = 400,
    layer_um: i64 = 200,
    swaps: Option<SwapProfile> = None,
}

#[derive(Clone, Copy)]
struct SwapProfile {
    slots: u8,
    purge_mm3: f64,
    seconds: f64,
}

const fn printer(opts: PrinterOpts) -> PrinterProfile {
    let [x, y, z] = opts.volume_mm;
    let swaps = match opts.swaps {
        Some(swaps) => swaps,
        None => SwapProfile { slots: 0, purge_mm3: 0.0, seconds: 0.0 },
    };
    PrinterProfile {
        id: opts.id,
        name: opts.name,
        process: opts.process,
        build_volume: [mm(x), mm(y), mm(z)],
        exclusion_zones: opts.exclusions,
        default_nozzle: um(opts.nozzle_um),
        default_layer_height: um(opts.layer_um),
        max_volumetric_flow_mm3_s: opts.flow_mm3_s,
        supports_multi_color: swaps.slots > 0,
        ams_slots: swaps.slots,
        swap_purge_volume_mm3: swaps.purge_mm3,
        swap_time_seconds: swaps.seconds,
        heated_chamber: opts.heated_chamber,
    }
}

const BAMBU_AMS: SwapProfile = SwapProfile { slots: 16, purge_mm3: 85.0, seconds: 95.0 };
const BAMBU_AMS_LITE: SwapProfile = SwapProfile { slots: 4, purge_mm3: 75.0, seconds: 85.0 };
const PRUSA_MMU: SwapProfile = SwapProfile { slots: 5, purge_mm3: 50.0, seconds: 42.0 };

/// Shipped table of 18 desktop, prosumer, and industrial 3D printers.
pub const PRINTERS: [PrinterProfile; 18] = [
    printer(PrinterOpts {
        id: PrinterId::BambuX1C, name: "Bambu Lab X1-Carbon", volume_mm: [256; 3],
        flow_mm3_s: 24.0, heated_chamber: true, exclusions: BAMBU_256_EXCLUSIONS, swaps: Some(BAMBU_AMS), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::BambuP1S, name: "Bambu Lab P1S", volume_mm: [256; 3],
        flow_mm3_s: 24.0, heated_chamber: true, exclusions: BAMBU_256_EXCLUSIONS, swaps: Some(BAMBU_AMS), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::BambuP1P, name: "Bambu Lab P1P", volume_mm: [256; 3],
        flow_mm3_s: 24.0, heated_chamber: false, exclusions: BAMBU_256_EXCLUSIONS, swaps: Some(BAMBU_AMS), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::BambuA1, name: "Bambu Lab A1", volume_mm: [256; 3],
        flow_mm3_s: 22.0, heated_chamber: false, swaps: Some(BAMBU_AMS_LITE), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::BambuA1Mini, name: "Bambu Lab A1 Mini", volume_mm: [180; 3],
        flow_mm3_s: 22.0, heated_chamber: false, swaps: Some(BAMBU_AMS_LITE), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::BambuH2D, name: "Bambu Lab H2D", volume_mm: [350, 320, 325],
        flow_mm3_s: 32.0, heated_chamber: true, exclusions: BAMBU_H2D_EXCLUSIONS,
        swaps: Some(SwapProfile { slots: 16, purge_mm3: 18.0, seconds: 15.0 }), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::PrusaMk4S, name: "Prusa MK4S", volume_mm: [250, 210, 220],
        flow_mm3_s: 20.0, heated_chamber: false, swaps: Some(PRUSA_MMU), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::PrusaCoreOne, name: "Prusa CORE One", volume_mm: [250, 220, 270],
        flow_mm3_s: 24.0, heated_chamber: true, swaps: Some(PRUSA_MMU), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::PrusaXl, name: "Prusa XL 5-Toolhead", volume_mm: [360; 3],
        flow_mm3_s: 24.0, heated_chamber: false, exclusions: PRUSA_XL_EXCLUSIONS,
        swaps: Some(SwapProfile { slots: 5, purge_mm3: 8.0, seconds: 8.0 }), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::PrusaMiniPlus, name: "Prusa MINI+", volume_mm: [180; 3],
        flow_mm3_s: 14.0, heated_chamber: false, ..
    }),
    printer(PrinterOpts {
        id: PrinterId::Voron24_350, name: "Voron 2.4 350", volume_mm: [350, 350, 330],
        flow_mm3_s: 28.0, heated_chamber: true, ..
    }),
    printer(PrinterOpts {
        id: PrinterId::Voron24_300, name: "Voron 2.4 300", volume_mm: [300, 300, 280],
        flow_mm3_s: 28.0, heated_chamber: true, ..
    }),
    printer(PrinterOpts {
        id: PrinterId::Voron02, name: "Voron 0.2", volume_mm: [120; 3],
        flow_mm3_s: 20.0, heated_chamber: true, ..
    }),
    printer(PrinterOpts {
        id: PrinterId::CrealityK2Plus, name: "Creality K2 Plus", volume_mm: [350; 3],
        flow_mm3_s: 32.0, heated_chamber: true,
        swaps: Some(SwapProfile { slots: 16, purge_mm3: 80.0, seconds: 90.0 }), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::CrealityK1Max, name: "Creality K1 Max", volume_mm: [300; 3],
        flow_mm3_s: 23.0, heated_chamber: true, ..
    }),
    printer(PrinterOpts {
        id: PrinterId::RatRigVCore4_400, name: "RatRig V-Core 4 400", volume_mm: [400; 3],
        flow_mm3_s: 35.0, heated_chamber: true,
        swaps: Some(SwapProfile { slots: 2, purge_mm3: 12.0, seconds: 10.0 }), ..
    }),
    printer(PrinterOpts {
        id: PrinterId::FormlabsForm4, name: "Formlabs Form 4", volume_mm: [200, 125, 210],
        flow_mm3_s: 12.0, heated_chamber: true, exclusions: FORM4_EXCLUSIONS,
        process: PrintProcess::Sla, nozzle_um: 50, layer_um: 50, ..
    }),
    printer(PrinterOpts {
        id: PrinterId::FormlabsFuse1Plus, name: "Formlabs Fuse 1+ 30W", volume_mm: [165, 165, 300],
        flow_mm3_s: 18.0, heated_chamber: true,
        process: PrintProcess::Sls, nozzle_um: 200, layer_um: 110, ..
    }),
];

/// Look up a printer profile by [`PrinterId`] in O(1).
pub const fn printer_profile(id: PrinterId) -> &'static PrinterProfile {
    let [
        x1c, p1s, p1p, a1, a1_mini, h2d, mk4s, core_one, xl, mini_plus,
        voron_350, voron_300, voron_02, k2_plus, k1_max, vcore, form4, fuse1_plus,
    ] = &PRINTERS;
    match id {
        PrinterId::BambuX1C => x1c,
        PrinterId::BambuP1S => p1s,
        PrinterId::BambuP1P => p1p,
        PrinterId::BambuA1 => a1,
        PrinterId::BambuA1Mini => a1_mini,
        PrinterId::BambuH2D => h2d,
        PrinterId::PrusaMk4S => mk4s,
        PrinterId::PrusaCoreOne => core_one,
        PrinterId::PrusaXl => xl,
        PrinterId::PrusaMiniPlus => mini_plus,
        PrinterId::Voron24_350 => voron_350,
        PrinterId::Voron24_300 => voron_300,
        PrinterId::Voron02 => voron_02,
        PrinterId::CrealityK2Plus => k2_plus,
        PrinterId::CrealityK1Max => k1_max,
        PrinterId::RatRigVCore4_400 => vcore,
        PrinterId::FormlabsForm4 => form4,
        PrinterId::FormlabsFuse1Plus => fuse1_plus,
    }
}

/// Case-insensitive exact or substring lookup in [`PRINTERS`].
pub fn find_printer(query: &str) -> Option<&'static PrinterProfile> {
    find_profile(&PRINTERS, query, |p| p.name)
}

// ---- Material Profiles ----------------------------------------------------------------------

/// Stable identifier for shipped 3D printing materials.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MaterialId {
    Pla,
    Petg,
    Abs,
    Asa,
    Tpu95A,
    PaCf,
    ResinStandard,
    ResinTough,
    Nylon12Sls,
}

/// Material DFM limits, physical density, and thermal settings.
#[derive(Clone, Copy, PartialEq)]
pub struct MaterialProfile {
    pub id: MaterialId,
    pub name: &'static str,
    pub process: PrintProcess,
    /// Minimum safe structural wall thickness.
    pub min_wall: Length,
    /// Minimum legible embossed/engraved detail width.
    pub min_feature: Length,
    /// Maximum unsupported overhang angle measured from vertical (`0°` = vertical, `90°` = flat).
    pub max_overhang: Angle,
    /// Maximum unsupported horizontal bridge span.
    pub max_bridge_span: Length,
    /// Bulk solid density (`g/cm^3`).
    pub density_g_cm3: f64,
    /// Extruder nozzle temperature (`°C`, `0` for SLA/SLS).
    pub nozzle_temp_c: u16,
    /// Build plate / powder bed temperature (`°C`).
    pub bed_temp_c: u16,
    /// Recommended mating / moving-part clearance gap.
    pub recommended_clearance: Length,
    /// Whether an enclosed/heated chamber is recommended to prevent warp.
    pub needs_heated_chamber: bool,
    /// Whether the process powder bed supports overhangs and islands automatically (SLS).
    pub self_supporting_powder: bool,
}

impl MaterialProfile {
    /// Bulk solid density, or zero when the density is nonpositive or unrepresentable in kg/m³.
    /// Profile validation rejects these values.
    #[inline]
    pub fn density(&self) -> Density {
        let kg_per_m3 = self.density_g_cm3 * 1000.0;
        if kg_per_m3.is_finite() && kg_per_m3 > 0.0 {
            Density::kg_per_m3(kg_per_m3)
        } else {
            Density::ZERO
        }
    }
}

/// Public profile fields can be overridden independently of the shipped tables.
pub(crate) fn validate_profiles(printer: &PrinterProfile, material: &MaterialProfile) -> Result<(), PrintError> {
    if !printer.build_volume.iter().all(|d| d.is_positive())
        || !printer.default_nozzle.is_positive()
        || !printer.default_layer_height.is_positive()
        || !printer.max_volumetric_flow_mm3_s.is_finite()
        || printer.max_volumetric_flow_mm3_s <= 0.0
    {
        return Err(PrintError::Argument {
            function: "validate_profiles",
            arg: "printer",
            accepted: "positive dimensions and positive finite volumetric flow",
        });
    }
    for zone in printer.exclusion_zones {
        if zone.min.iter().zip(&zone.max).any(|(min, max)| min > max) {
            return Err(PrintError::Argument {
                function: "validate_profiles",
                arg: "exclusion_zones",
                accepted: "ordered bounds on each axis",
            });
        }
    }
    if !printer.swap_purge_volume_mm3.is_finite()
        || printer.swap_purge_volume_mm3 < 0.0
        || !printer.swap_time_seconds.is_finite()
        || printer.swap_time_seconds < 0.0
    {
        return Err(PrintError::Argument {
            function: "validate_profiles",
            arg: "printer swaps",
            accepted: "finite nonnegative purge volume and time",
        });
    }
    if !material.min_wall.is_positive()
        || material.max_bridge_span < Length::ZERO
        || material.recommended_clearance < Length::ZERO
        || material.max_overhang < Angle::ZERO
        || material.max_overhang > deg(90)
        || material.density() == Density::ZERO
    {
        return Err(PrintError::Argument {
            function: "validate_profiles",
            arg: "material",
            accepted: "positive wall and finite positive density, nonnegative span and clearance, overhang in 0..=90 degrees",
        });
    }
    Ok(())
}

impl Show for MaterialProfile {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.name).str(" (").show(&self.process).str(")");
    }
}

/// Shipped table of 9 additive manufacturing material profiles.
pub const MATERIALS: [MaterialProfile; 9] = [
    MaterialProfile {
        id: MaterialId::Pla,
        name: "PLA",
        process: PrintProcess::Fdm,
        min_wall: um(800),
        min_feature: um(400),
        max_overhang: deg(45),
        max_bridge_span: mm(25),
        density_g_cm3: 1.24,
        nozzle_temp_c: 210,
        bed_temp_c: 60,
        recommended_clearance: um(200),
        needs_heated_chamber: false,
        self_supporting_powder: false,
    },
    MaterialProfile {
        id: MaterialId::Petg,
        name: "PETG",
        process: PrintProcess::Fdm,
        min_wall: um(1000),
        min_feature: um(500),
        max_overhang: deg(40),
        max_bridge_span: mm(15),
        density_g_cm3: 1.27,
        nozzle_temp_c: 245,
        bed_temp_c: 80,
        recommended_clearance: um(250),
        needs_heated_chamber: false,
        self_supporting_powder: false,
    },
    MaterialProfile {
        id: MaterialId::Abs,
        name: "ABS",
        process: PrintProcess::Fdm,
        min_wall: um(1000),
        min_feature: um(500),
        max_overhang: deg(40),
        max_bridge_span: mm(15),
        density_g_cm3: 1.04,
        nozzle_temp_c: 260,
        bed_temp_c: 100,
        recommended_clearance: um(250),
        needs_heated_chamber: true,
        self_supporting_powder: false,
    },
    MaterialProfile {
        id: MaterialId::Asa,
        name: "ASA",
        process: PrintProcess::Fdm,
        min_wall: um(1000),
        min_feature: um(500),
        max_overhang: deg(40),
        max_bridge_span: mm(12),
        density_g_cm3: 1.07,
        nozzle_temp_c: 260,
        bed_temp_c: 100,
        recommended_clearance: um(250),
        needs_heated_chamber: true,
        self_supporting_powder: false,
    },
    MaterialProfile {
        id: MaterialId::Tpu95A,
        name: "TPU 95A",
        process: PrintProcess::Fdm,
        min_wall: um(1200),
        min_feature: um(600),
        max_overhang: deg(35),
        max_bridge_span: mm(8),
        density_g_cm3: 1.21,
        nozzle_temp_c: 225,
        bed_temp_c: 45,
        recommended_clearance: um(300),
        needs_heated_chamber: false,
        self_supporting_powder: false,
    },
    MaterialProfile {
        id: MaterialId::PaCf,
        name: "PA-CF",
        process: PrintProcess::Fdm,
        min_wall: um(1200),
        min_feature: um(500),
        max_overhang: deg(45),
        max_bridge_span: mm(20),
        density_g_cm3: 1.20,
        nozzle_temp_c: 290,
        bed_temp_c: 100,
        recommended_clearance: um(250),
        needs_heated_chamber: true,
        self_supporting_powder: false,
    },
    MaterialProfile {
        id: MaterialId::ResinStandard,
        name: "Resin (Standard SLA)",
        process: PrintProcess::Sla,
        min_wall: um(600),
        min_feature: um(150),
        max_overhang: deg(30),
        max_bridge_span: mm(2),
        density_g_cm3: 1.15,
        nozzle_temp_c: 0,
        bed_temp_c: 30,
        recommended_clearance: um(150),
        needs_heated_chamber: false,
        self_supporting_powder: false,
    },
    MaterialProfile {
        id: MaterialId::ResinTough,
        name: "Resin (Tough 2000 SLA)",
        process: PrintProcess::Sla,
        min_wall: um(800),
        min_feature: um(200),
        max_overhang: deg(30),
        max_bridge_span: mm(2),
        density_g_cm3: 1.18,
        nozzle_temp_c: 0,
        bed_temp_c: 35,
        recommended_clearance: um(180),
        needs_heated_chamber: false,
        self_supporting_powder: false,
    },
    MaterialProfile {
        id: MaterialId::Nylon12Sls,
        name: "Nylon 12 (PA12 SLS)",
        process: PrintProcess::Sls,
        min_wall: um(800),
        min_feature: um(300),
        max_overhang: deg(90),
        max_bridge_span: mm(165),
        density_g_cm3: 1.01,
        nozzle_temp_c: 0,
        bed_temp_c: 175,
        recommended_clearance: um(300),
        needs_heated_chamber: true,
        self_supporting_powder: true,
    },
];

/// Look up a material profile by [`MaterialId`] in O(1).
pub const fn material_profile(id: MaterialId) -> &'static MaterialProfile {
    let [pla, petg, abs, asa, tpu, pa_cf, standard, tough, nylon] = &MATERIALS;
    match id {
        MaterialId::Pla => pla,
        MaterialId::Petg => petg,
        MaterialId::Abs => abs,
        MaterialId::Asa => asa,
        MaterialId::Tpu95A => tpu,
        MaterialId::PaCf => pa_cf,
        MaterialId::ResinStandard => standard,
        MaterialId::ResinTough => tough,
        MaterialId::Nylon12Sls => nylon,
    }
}

/// Case-insensitive lookup in [`MATERIALS`].
pub fn find_material(query: &str) -> Option<&'static MaterialProfile> {
    find_profile(&MATERIALS, query, |m| m.name)
}

// ---- Brass Heat-Set Insert Specs (M2..M6) ---------------------------------------------------

/// Metric thread size for standard knurled brass heat-set inserts.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InsertSize {
    M2,
    M2_5,
    M3,
    M4,
    M5,
    M6,
}

/// Exact bore, depth, and boss wall geometry for a brass heat-set threaded insert.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct HeatSetInsertSpec {
    pub size: InsertSize,
    pub name: &'static str,
    /// Nominal metric thread major diameter.
    pub thread_major_diameter: Length,
    /// Outer knurled diameter of the brass insert.
    pub insert_od: Length,
    /// Nominal length of the brass insert.
    pub insert_length: Length,
    /// Recommended printed pilot hole diameter.
    pub hole_diameter: Length,
    /// Recommended printed pilot hole depth (insert length + melt clearance reservoir).
    pub hole_depth: Length,
    /// Minimum radial plastic wall thickness surrounding the pilot hole.
    pub min_boss_wall: Length,
    /// Minimum outer boss diameter (`hole_diameter + 2 * min_boss_wall`).
    pub min_boss_od: Length,
    /// Recommended entry lead-in chamfer for self-centering alignment.
    pub lead_in_chamfer: Length,
}

/// Shipped table of CNC Kitchen / Ruthex standard brass heat-set insert dimensions (M2..M6).
pub const HEAT_SET_INSERTS: [HeatSetInsertSpec; 6] = [
    HeatSetInsertSpec {
        size: InsertSize::M2,
        name: "M2",
        thread_major_diameter: um(2000),
        insert_od: um(3600),
        insert_length: um(3000),
        hole_diameter: um(3200),
        hole_depth: um(4000),
        min_boss_wall: um(1200),
        min_boss_od: um(5600),
        lead_in_chamfer: um(400),
    },
    HeatSetInsertSpec {
        size: InsertSize::M2_5,
        name: "M2.5",
        thread_major_diameter: um(2500),
        insert_od: um(4600),
        insert_length: um(4000),
        hole_diameter: um(4000),
        hole_depth: um(5000),
        min_boss_wall: um(1400),
        min_boss_od: um(6800),
        lead_in_chamfer: um(400),
    },
    HeatSetInsertSpec {
        size: InsertSize::M3,
        name: "M3",
        thread_major_diameter: um(3000),
        insert_od: um(4600),
        insert_length: um(5700),
        hole_diameter: um(4000),
        hole_depth: um(6700),
        min_boss_wall: um(1600),
        min_boss_od: um(7200),
        lead_in_chamfer: um(500),
    },
    HeatSetInsertSpec {
        size: InsertSize::M4,
        name: "M4",
        thread_major_diameter: um(4000),
        insert_od: um(6300),
        insert_length: um(8100),
        hole_diameter: um(5600),
        hole_depth: um(9100),
        min_boss_wall: um(2000),
        min_boss_od: um(9600),
        lead_in_chamfer: um(600),
    },
    HeatSetInsertSpec {
        size: InsertSize::M5,
        name: "M5",
        thread_major_diameter: um(5000),
        insert_od: um(7100),
        insert_length: um(9500),
        hole_diameter: um(6400),
        hole_depth: um(10500),
        min_boss_wall: um(2400),
        min_boss_od: um(11200),
        lead_in_chamfer: um(700),
    },
    HeatSetInsertSpec {
        size: InsertSize::M6,
        name: "M6",
        thread_major_diameter: um(6000),
        insert_od: um(8700),
        insert_length: um(12700),
        hole_diameter: um(8000),
        hole_depth: um(13700),
        min_boss_wall: um(3200),
        min_boss_od: um(14400),
        lead_in_chamfer: um(800),
    },
];

/// Look up brass heat-set insert geometry by [`InsertSize`] in O(1).
pub const fn heat_set_insert(size: InsertSize) -> &'static HeatSetInsertSpec {
    let [m2, m2_5, m3, m4, m5, m6] = &HEAT_SET_INSERTS;
    match size {
        InsertSize::M2 => m2,
        InsertSize::M2_5 => m2_5,
        InsertSize::M3 => m3,
        InsertSize::M4 => m4,
        InsertSize::M5 => m5,
        InsertSize::M6 => m6,
    }
}

fn find_profile<T>(
    profiles: &'static [T],
    query: &str,
    name: impl Fn(&T) -> &'static str,
) -> Option<&'static T> {
    if query.is_empty() {
        return None;
    }
    profiles.iter().find(|p| name(p).eq_ignore_ascii_case(query)).or_else(|| {
        profiles.iter().find(|p| {
            name(p).as_bytes().windows(query.len()).any(|s| s.eq_ignore_ascii_case(query.as_bytes()))
        })
    })
}
