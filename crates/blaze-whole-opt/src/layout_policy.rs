//! Site-level layout policy for logical table profiles and whole-program synthesis.
//! Keep this module core-only so blaze-std can re-export the const API.

/// Physical strategy for a layout-free table, in logical_table.rs discriminant order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TableLayoutChoice {
    AoS = 0,
    Soa = 1,
    HybridHotCold = 2,
    BitPacked = 3,
}

/// One field's traffic at a table site. Width zero denotes a constant or unknown width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TableFieldProfile {
    pub field_index: u16,
    pub byte_size: u16,
    pub bit_width: u16,
    pub reads_per_tick: u64,
    pub writes_per_tick: u64,
}

impl TableFieldProfile {
    #[must_use]
    pub const fn traffic(self) -> u64 {
        self.reads_per_tick.saturating_add(self.writes_per_tick)
    }
}

const HOT_BPS: u64 = 2_000;

const fn small_table(fields: usize, rows: usize) -> bool {
    fields <= 1 || rows < 32
}

// Stage-0 From is not const. Zero-extend the traffic counter before scaling.
const fn wide(value: u64) -> u128 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    u128::from_le_bytes([a, b, c, d, e, f, g, h, 0, 0, 0, 0, 0, 0, 0, 0])
}

pub(crate) const fn is_hot(weight: u64, peak: u64, threshold_bps: u64) -> bool {
    weight > 0 && wide(weight) * 10_000 >= wide(peak) * wide(threshold_bps)
}

pub(crate) const fn narrow(width: u16) -> bool {
    width >= 1 && width <= 4
}

/// The planner already has per-field totals and proved widths. Accumulate those
/// directly without narrowing native sizes into the table telemetry format.
pub(crate) struct SiteTraffic {
    peak: u64,
    hot_count: usize,
    hot: u128,
    total: u128,
    has_cold: bool,
}

impl SiteTraffic {
    pub(crate) const fn new(peak: u64) -> Self {
        Self { peak, hot_count: 0, hot: 0, total: 0, has_cold: false }
    }

    pub(crate) const fn record(mut self, weight: u64) -> Self {
        // A slice of TableFieldProfile fits in isize::MAX bytes, so even
        // five times the sum of its u64 counters fits in u128 on 64-bit hosts.
        self.total += wide(weight);
        if is_hot(weight, self.peak, HOT_BPS) {
            self.hot_count += 1;
            self.hot += wide(weight);
        } else if weight <= self.peak / 20 {
            self.has_cold = true;
        }
        self
    }

    pub(crate) const fn choice(
        self,
        fields: usize,
        rows: usize,
        all_narrow: bool,
    ) -> TableLayoutChoice {
        if small_table(fields, rows) {
            TableLayoutChoice::AoS
        } else if all_narrow {
            TableLayoutChoice::BitPacked
        } else if self.peak == 0 {
            TableLayoutChoice::AoS
        } else if self.has_cold && self.hot_count > 1 && self.hot * 5 >= self.total * 4 {
            TableLayoutChoice::HybridHotCold
        } else if self.hot_count < fields {
            TableLayoutChoice::Soa
        } else {
            TableLayoutChoice::AoS
        }
    }
}

/// Select a table layout from one profile per declared field. At 32 or more rows,
/// widths of 1–4 bits take precedence over traffic. A hybrid needs multiple hot
/// fields (at least 20% of peak) carrying at least 80% of traffic, plus a cold
/// field (at most 5% of peak). A single dominant column uses SoA.
#[blaze::pure]
#[must_use]
pub const fn choose_layout_from_pgo(
    fields: &[TableFieldProfile],
    row_count: usize,
) -> TableLayoutChoice {
    if small_table(fields.len(), row_count) {
        return TableLayoutChoice::AoS;
    }
    let mut peak = 0;
    let mut all_narrow = true;
    let mut rest = fields;
    while let [field, tail @ ..] = rest {
        let weight = field.traffic();
        if weight > peak {
            peak = weight;
        }
        all_narrow = all_narrow && narrow(field.bit_width);
        rest = tail;
    }
    let mut site = SiteTraffic::new(peak);
    rest = fields;
    while let [field, tail @ ..] = rest {
        site = site.record(field.traffic());
        rest = tail;
    }
    site.choice(fields.len(), row_count, all_narrow)
}
