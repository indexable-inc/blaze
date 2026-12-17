//! Shared distribution, attribution and gate policy for ladder reports.
#[cfg(unix)]
use super::atomic;
use super::{
    BuildMode, CommonOpts, KpiRow, LadderOpts, ProfileSummary, RungResult, SelftestCase, SuiteKind,
    check_format,
    curriculum::{CrateRung, CrateSpec, FnRung},
    kpi_row,
    measure::{Driver, Measurements},
    output,
    profile::{fmt_tab_f64, tab_quoted},
    stats::{self, SampleSummary, ScalingPoint, fit_scaling, summarize_samples},
};
use blaze_script::json::{self, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    fs,
    path::Path,
    time::Duration,
};
#[cfg(unix)]
use std::{
    io::Write as _,
    sync::atomic::{AtomicU64, Ordering},
};

pub(super) fn report_dir<'a>(ladder: &'a LadderOpts, root: &'a Path) -> Option<&'a Path> {
    ladder.report_dir.as_deref().or_else(|| (ladder.suite != SuiteKind::Default).then_some(root))
}

pub(super) const REPORT_TAB: &str = "perfladder-report.tab";
pub(super) const REPORT_JSON: &str = "perfladder-report.json";
const MAX_REPORT_BYTES: usize = 256 << 20;
const OLD_TAB: &str = ".perfladder-report.tab.old";
const NEW_TAB: &str = ".perfladder-report.tab.new";
const NEW_JSON: &str = ".perfladder-report.json.new";
const TXN: &str = ".perfladder-report.txn";
pub(super) const REPORT_STAGING: [&str; 4] = [OLD_TAB, NEW_TAB, NEW_JSON, TXN];

pub(super) fn waste_warning(label: &str, count: u64) -> String {
    format!("WARN: wasted_entries={count} on {label}")
}

struct Series {
    name: &'static str,
    times: SampleSummary,
    p50_double_ns: Option<u128>,
    p99_ns: Option<u64>,
    middle_ms: Option<(f64, f64)>,
    profile: ProfileSummary,
    p99_profile: Option<ProfileSummary>,
}

fn top_phases(profile: &ProfileSummary) -> (&str, &str) {
    (
        profile.top_phases_wall.first().map_or("-", |p| p.name.as_str()),
        profile.top_phases_cpu.first().map_or("-", |p| p.name.as_str()),
    )
}

struct Partition {
    delta_ms: f64,
    ratio: Option<f64>,
    invariant_ok: bool,
}

pub(super) struct Row {
    id: String,
    description: String,
    crate_info: Option<(CrateSpec, usize)>,
    series: [Series; 4],
    partition: Option<Partition>,
    wasted: u64,
    missing_telemetry: bool,
    alerts: Vec<String>,
}

impl Row {
    fn new(
        id: String,
        description: String,
        crate_info: Option<(CrateSpec, usize)>,
        runs: Measurements,
    ) -> Self {
        let mut alerts = Vec::new();
        let mut wasted = 0_u64;
        let mut missing_telemetry = false;
        for (name, profiles) in [
            ("warm_noop", &runs.warm_noop),
            ("edit_1fn", &runs.edit_1fn),
            ("padded_warm_noop", &runs.padded_warm_noop),
            ("padded_edit", &runs.padded_edit),
        ] {
            if profiles.iter().any(|p| !p.has_waste_telemetry) {
                missing_telemetry = true;
                alerts.push(format!("WARN: missing engine stages / wasted_entries telemetry in .blaze/profile.txt on {name}"));
            }
            let count = profiles.iter().fold(0_u64, |n, p| n.saturating_add(p.wasted_entries));
            if count > 0 {
                let label = if name == "padded_edit" { "edit_1fn (+50)" } else { name };
                alerts.push(waste_warning(label, count));
                wasted = wasted.saturating_add(count);
            }
        }
        let mut summarize = |name: &'static str, profiles: Vec<ProfileSummary>| {
            let samples = profiles.iter().map(|p| p.wall_ms).collect::<Vec<_>>();
            let times = summarize_samples(&samples);
            // A phase-derived wall time has no exact nanosecond observation.
            let mut ranked = profiles.iter().filter(|p| p.wall_ms.is_finite()).collect::<Vec<_>>();
            let (p50_double_ns, tail) = if ranked.iter().all(|p| p.wall_ns > 0) {
                stats::exact_percentiles_ns(&mut ranked, |p| p.wall_ns).unzip()
            } else {
                ranked.sort_by(|a, b| a.wall_ms.total_cmp(&b.wall_ms));
                (None, stats::nearest_rank_p99(&ranked))
            };
            let p99_ns = p50_double_ns.and(tail).map(|p| p.wall_ns);
            let p99_profile = tail.cloned();
            let middle_ms = if p50_double_ns.is_none() && times.n > 0 {
                ranked
                    .get((times.n - 1) / 2)
                    .zip(ranked.get(times.n / 2))
                    .map(|(lo, hi)| (lo.wall_ms, hi.wall_ms))
            } else {
                None
            };
            // Attribute p50 to its nearest observation, retaining a real profile.
            let distance = |p: &ProfileSummary| (p.wall_ms - times.p50).abs();
            let profile = profiles
                .into_iter()
                .min_by(|a, b| distance(a).total_cmp(&distance(b)))
                .unwrap_or_default();
            alerts.extend(profile.speedup_opportunities.iter().map(|a| format!("{name}: {a}")));
            Series { name, times, p50_double_ns, p99_ns, middle_ms, profile, p99_profile }
        };
        let series = [
            summarize("cold", runs.cold),
            summarize("warm_noop", runs.warm_noop),
            summarize("edit_1fn", runs.edit_1fn),
            summarize("padded_edit", runs.padded_edit),
        ];
        let [_, _, edit, padded] = &series;
        let partition = (padded.times.n > 0).then(|| {
            let delta_ms = padded.times.p50 - edit.times.p50;
            let ratio = (edit.times.p50 > 0.0)
                .then(|| padded.times.p50 / edit.times.p50)
                .filter(|r| r.is_finite());
            let invariant_ok = match edit.p50_double_ns.zip(padded.p50_double_ns) {
                Some((e, p)) if e > 0 => {
                    p <= e.saturating_add(30_000_000) || p.saturating_mul(4) <= e.saturating_mul(5)
                }
                Some(_) | None => delta_ms <= 15.0 || ratio.is_some_and(|r| r <= 1.25),
            };
            if !invariant_ok {
                let factor = ratio.map_or_else(String::new, |r| format!(" ({r:.2}x)"));
                alerts.push(format!("WARN: +50 unrelated functions cost {delta_ms:.2}ms{factor}"));
            }
            Partition { delta_ms, ratio, invariant_ok }
        });
        Self { id, description, crate_info, series, partition, wasted, missing_telemetry, alerts }
    }
    pub(super) fn from_default(r: RungResult) -> Result<Self, String> {
        let mut runs = Measurements::default();
        match r.kind.as_str() {
            "warm" => runs.warm_noop.push(r.profile),
            "inc" => runs.edit_1fn.push(r.profile),
            "cold" => runs.cold.push(r.profile),
            other => return Err(format!("unexpected default measurement kind {other:?}")),
        }
        Ok(Self::new(format!("{}-{}", r.rung, r.label), r.label, None, runs))
    }
    fn top(&self) -> (&str, &str) {
        self.series.iter().find(|s| s.times.n > 0).map_or(("-", "-"), |s| top_phases(&s.profile))
    }
    fn snapshot(&self, mode: BuildMode) -> Value {
        let spec = self.crate_info.map(|(s, _)| s);
        let goals = spec.filter(|_| mode == BuildMode::Build);
        let [cold, _, edit, _] = &self.series;
        let p = self.partition.as_ref();
        let (wall, cpu) = self.top();
        let mut fields = vec![
            ("id".to_owned(), json::text(&self.id)),
            ("description".to_owned(), json::text(&self.description)),
            ("scale_weight".to_owned(), self.crate_info.map_or(Value::Null, |(_, n)| json::of(&n))),
            ("top_phase_wall".to_owned(), json::text(wall)),
            ("top_phase_cpu".to_owned(), json::text(cpu)),
            ("wasted_entries".to_owned(), json::of(&self.wasted)),
            ("alerts".to_owned(), json::list(self.alerts.iter().map(|a| json::text(a)))),
            ("delta_ms".to_owned(), number(p.map(|v| v.delta_ms))),
            ("ratio".to_owned(), number(p.and_then(|v| v.ratio))),
            ("invariant_ok".to_owned(), boolean(p.map(|v| v.invariant_ok))),
            (
                "cold_goal_ms".to_owned(),
                goals.and_then(|s| s.cold_goal_ms).map_or(Value::Null, |(lo, hi)| {
                    json::list([json::of(&f64::from(lo)), json::of(&f64::from(hi))])
                }),
            ),
            (
                "cold_goal_ok".to_owned(),
                boolean(goals.and_then(|s| s.cold_goal_ok(cold.times.p50, cold.p50_double_ns))),
            ),
            (
                "edit_goal_max_ms".to_owned(),
                number(goals.and_then(|s| s.edit_goal_max_ms).map(f64::from)),
            ),
            (
                "edit_goal_ok".to_owned(),
                boolean(goals.and_then(|s| s.edit_goal_ok(edit.times.p50, edit.p50_double_ns))),
            ),
        ];
        if let Some((spec, closure)) = self.crate_info {
            if spec.cold_goal_ms.is_some() {
                let status = match mode {
                    BuildMode::Check => "skipped_in_check_mode",
                    BuildMode::Build => "evaluated",
                };
                fields.push(("goals_status".to_owned(), json::text(status)));
            }
            fields.push((
                "packages".to_owned(),
                json::list(
                    spec.targets.iter().flat_map(|t| t.packages.iter().map(|p| json::text(p))),
                ),
            ));
            fields.push(("primary".to_owned(), json::text(spec.primary)));
            fields.push(("closure_crates".to_owned(), json::of(&closure)));
        }
        for s in &self.series {
            let name = s.name;
            if s.times.n > 0 {
                fields.push((format!("{name}_p50_ms"), json::of(&s.times.p50)));
                if let Some(ns) = s.p50_double_ns {
                    let value = match u64::try_from(ns) {
                        Ok(n) => json::of(&n),
                        Err(_) => json::text(&ns.to_string()),
                    };
                    fields.push((format!("{name}_p50_double_ns"), value));
                } else if let Some((lo, hi)) = s.middle_ms {
                    fields.push((
                        format!("{name}_p50_mid"),
                        json::list([json::of(&lo), json::of(&hi)]),
                    ));
                }
                fields.push((format!("{name}_p99_ms"), json::of(&s.times.p99)));
                if let Some(ns) = s.p99_ns {
                    fields.push((format!("{name}_p99_ns"), json::of(&ns)));
                }
                fields.push((
                    name.to_owned(),
                    json::object([
                        ("samples", s.times.snapshot()),
                        ("profile", s.profile.snapshot()),
                        (
                            "p99_profile",
                            s.p99_profile.as_ref().map_or(Value::Null, |p| p.snapshot()),
                        ),
                    ]),
                ));
            }
        }
        json::object(fields)
    }

    fn tab(&self, out: &mut String, mode: BuildMode) {
        let (wall, cpu) = self.top();
        check_format(write!(
            out,
            "\n  [{} {} {}",
            tab_quoted(&self.id),
            tab_quoted(&self.description),
            self.crate_info.map_or_else(|| "_".to_owned(), |(_, n)| n.to_string())
        ));
        for s in &self.series {
            if s.times.n == 0 {
                out.push_str(" _ _");
            } else {
                check_format(write!(
                    out,
                    " {} {}",
                    fmt_tab_f64(s.times.p50, 3),
                    fmt_tab_f64(s.times.p99, 3)
                ));
            }
        }
        if let Some(p) = &self.partition {
            check_format(write!(
                out,
                " {} {} {}",
                fmt_tab_f64(p.delta_ms, 3),
                p.ratio.map_or_else(|| "null".to_owned(), |r| fmt_tab_f64(r, 3)),
                p.invariant_ok
            ));
        } else {
            out.push_str(" _ _ _");
        }
        let [cold, _, edit, _] = &self.series;
        let goals = self.crate_info.and_then(|(s, _)| {
            let (lo, hi) = s.cold_goal_ms?;
            let limit = s.edit_goal_max_ms?;
            if mode == BuildMode::Check {
                return Some("C5 self-host goals require --mode build".to_owned());
            }
            Some(format!(
                "cold {lo}..={hi}ms pass={} edit <{limit}ms pass={}",
                s.cold_goal_ok(cold.times.p50, cold.p50_double_ns)?,
                s.edit_goal_ok(edit.times.p50, edit.p50_double_ns)?
            ))
        });
        check_format(write!(
            out,
            " {} {} {} {} {}]",
            self.wasted,
            tab_quoted(wall),
            tab_quoted(cpu),
            tab_quoted(goals.as_deref().unwrap_or("-")),
            tab_quoted(&self.alerts.join(" | "))
        ));
    }
}
fn number(x: Option<f64>) -> Value {
    x.map_or(Value::Null, |n| json::of(&n))
}
fn boolean(x: Option<bool>) -> Value {
    x.map_or(Value::Null, |b| json::of(&b))
}

pub(super) fn curriculum_rows(
    driver: &Driver<'_>,
    ladder: &LadderOpts,
) -> Result<(Vec<Row>, Vec<ScalingPoint>), String> {
    let mut rows = Vec::new();
    let points = match ladder.suite {
        SuiteKind::Default => return Err("default ladder has no curriculum".to_owned()),
        SuiteKind::FnCurriculum => {
            for rung in FnRung::ALL {
                rows.push(Row::new(
                    rung.id().to_owned(),
                    rung.description().to_owned(),
                    None,
                    driver.function(rung)?,
                ));
            }
            driver.scaling()?
        }
        SuiteKind::CrateCurriculum => {
            let repo = driver.checkout.as_ref().ok_or("missing pinned checkout")?;
            let graph = repo.load_graph(driver.root)?;
            let mut points = Vec::new();
            for rung in CrateRung::ALL {
                let s = rung.spec();
                let closure = graph.closure_crates(s)?;
                let row = Row::new(
                    s.id.to_owned(),
                    s.description.to_owned(),
                    Some((s, closure)),
                    driver.crates(rung, repo)?,
                );
                if closure >= 2 {
                    let [cold, _, _, _] = &row.series;
                    points.push(ScalingPoint {
                        n: stats::count_f64(closure),
                        wall_ms: cold.times.p50,
                    });
                }
                rows.push(row);
            }
            points
        }
    };
    Ok((rows, points))
}

pub(super) fn curriculum_kpis(opts: &CommonOpts, rows: &[Row]) -> Result<Vec<KpiRow>, String> {
    rows.iter()
        .map(|row| {
            let [cold, warm, edit, _] = &row.series;
            let mut kpi = kpi_row(
                opts,
                format!("perfladder_{}", row.id),
                &cold.profile,
                None,
                cold.times.p50,
            )?;
            kpi.warm_ms = warm.times.p50;
            kpi.inc_ms = edit.times.p50;
            Ok(kpi)
        })
        .collect()
}

#[derive(Default)]
pub(super) struct Baseline(BTreeMap<String, PriorRung>);

type PriorRung = BTreeMap<&'static str, PriorMetric>;
struct PriorMetric {
    median_ms: f64,
    doubled: DoubledMs,
    p99: Option<(f64, DoubledMs)>,
    top_phase: String,
    p99_top_phase: Option<String>,
}

// json::parse already checked grammar, nesting and duplicate keys. Only split
// at separators directly inside this container, preserving number spellings.
fn raw_tokens(raw: &str, open: char, close: char) -> Result<impl Iterator<Item = &str>, String> {
    let body = raw
        .trim()
        .strip_prefix(open)
        .and_then(|s| s.strip_suffix(close))
        .ok_or_else(|| format!("expected JSON container {open}{close}"))?;
    let mut quoted = false;
    let mut escaped = false;
    let mut depth = 0_u32;
    Ok(body
        .split(move |ch| {
            match ch {
                _ if escaped => escaped = false,
                '\\' if quoted => escaped = true,
                '"' => quoted = !quoted,
                _ if quoted => {}
                '[' | '{' => depth += 1,
                ']' | '}' => depth -= 1,
                other => return depth == 0 && matches!(other, ',' | ':'),
            }
            false
        })
        .map(str::trim))
}

fn raw_field<'a>(raw: &'a str, value: &Value, key: &str) -> Result<&'a str, String> {
    // blaze_script preserves source order even when field names contain escapes.
    let fields = value.as_map().ok_or_else(|| format!("expected object containing {key}"))?;
    let values = raw_tokens(raw, '{', '}')?.skip(1).step_by(2);
    fields
        .iter()
        .zip(values)
        .find_map(|((name, _), token)| (name == key).then_some(token))
        .ok_or_else(|| format!("missing JSON token for {key}"))
}

fn doubled_ns_to_ms(ns: u128) -> Result<f64, String> {
    // At most 65 bits. Both parts convert exactly before the single rounded sum.
    let hi = u64::try_from(ns >> 32).map_err(|e| e.to_string())?;
    let [a, b, c, d, ..] = ns.to_le_bytes();
    let lo = u32::from_le_bytes([a, b, c, d]);
    Ok((stats::u64_to_f64(hi) * 4_294_967_296.0 + f64::from(lo)) / 2_000_000.0)
}

fn decimal(text: &str) -> Result<(u128, i32), String> {
    let (significand, exponent) = text.split_once(['e', 'E']).unwrap_or((text, "0"));
    let power = exponent.parse::<i32>().map_err(|e| e.to_string())?;
    let fraction = significand.split_once('.').map_or(0, |(_, tail)| tail.len());
    let digits = significand.replace('.', "");
    let normalized = digits.trim_end_matches('0');
    let trailing = digits.len() - normalized.len();
    let significant = normalized.trim_start_matches('0');
    if significant.len() > 30 {
        return Err("measurement exceeds 30 significant digits".to_owned());
    }
    let mantissa =
        significant.parse::<u128>().map_err(|e| format!("invalid measurement {text}: {e}"))?;
    let shift = i32::try_from(trailing).map_err(|e| e.to_string())?
        - i32::try_from(fraction).map_err(|e| e.to_string())?;
    let exp10 =
        power.checked_add(shift).ok_or_else(|| format!("decimal exponent out of range: {text}"))?;
    Ok((mantissa, exp10))
}

// Keep the sum as two decimal terms so even widely separated observations
// survive until the comparison. A single u128 cannot align all f64 exponents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DoubledMs([(u128, i32); 2]);

impl DoubledMs {
    fn from_ns(doubled_ns: u128) -> Self {
        Self([(doubled_ns, -6), (0, 0)])
    }

    fn middle(lo: &str, hi: &str) -> Result<(f64, Self), String> {
        let lower = lo.parse::<f64>().map_err(|e| e.to_string())?;
        let upper = hi.parse::<f64>().map_err(|e| e.to_string())?;
        if !(lower.is_finite() && lower >= 0.0 && upper.is_finite() && upper > 0.0) {
            return Err("expected ordered, nonnegative observations with a positive median".into());
        }
        let a = if lower == 0.0 {
            let mantissa = lo.split_once(['e', 'E']).map_or(lo, |(m, _)| m);
            if !mantissa.bytes().all(|b| matches!(b, b'0' | b'.' | b'-')) {
                return Err("lower observation underflows f64".into());
            }
            (0, 0)
        } else {
            decimal(lo)?
        };
        let b = decimal(hi)?;
        if cmp_exact_decimal(a, b) == std::cmp::Ordering::Greater {
            return Err("expected ordered middle observations".into());
        }
        Ok((lower + (upper - lower) * 0.5, Self([a, b])))
    }

    // Sparse base-10 addition. Each term has at most 30 significant digits,
    // so multiplying by 20 or 23 and carrying one digit always fits u128.
    fn scaled(self, factor: u128) -> BTreeMap<i64, u128> {
        let mut digits = BTreeMap::new();
        for (mantissa, exponent) in self.0 {
            let mut carry = mantissa * factor;
            let mut place = i64::from(exponent);
            while carry != 0 {
                let digit = digits.entry(place).or_insert(0);
                carry += *digit;
                *digit = carry % 10;
                carry /= 10;
                place += 1;
            }
        }
        digits.retain(|_, digit| *digit != 0);
        digits
    }
}

fn cmp_exact_decimal(lo: (u128, i32), hi: (u128, i32)) -> std::cmp::Ordering {
    let digits = |term| DoubledMs([term, (0, 0)]).scaled(1).into_iter().rev();
    digits(lo).cmp(digits(hi))
}

fn compare_exact_decimal(
    prior: DoubledMs,
    middle_ms: Option<(f64, f64)>,
    current_ns: Option<u128>,
) -> Result<bool, String> {
    let current = if let Some(ns) = current_ns {
        DoubledMs::from_ns(ns)
    } else {
        let (lo, hi) = middle_ms.ok_or("missing middle samples")?;
        DoubledMs::middle(&lo.to_string(), &hi.to_string())?.1
    };
    // Most significant nonzero place first, then digit, on both sides.
    Ok(current.scaled(20).iter().rev().gt(prior.scaled(23).iter().rev()))
}

struct RegressionFinding<'a> {
    id: &'a str,
    metric: String,
    baseline_ms: f64,
    current_ms: f64,
    delta_pct: Option<f64>,
    baseline_phase: &'a str,
    wall: &'a str,
    cpu: &'a str,
}
impl RegressionFinding<'_> {
    fn snapshot(&self) -> Value {
        json::object([
            ("rung", json::text(self.id)),
            ("metric", json::text(&self.metric)),
            ("baseline_ms", json::of(&self.baseline_ms)),
            ("current_ms", json::of(&self.current_ms)),
            ("delta_pct", number(self.delta_pct)),
            ("baseline_top_phase_wall", json::text(self.baseline_phase)),
            ("top_phase_wall", json::text(self.wall)),
            ("top_phase_cpu", json::text(self.cpu)),
        ])
    }
}

impl Baseline {
    pub(super) fn load(opts: &LadderOpts, mode: BuildMode) -> Result<Self, String> {
        use std::io::Read as _;
        let Some(path) = &opts.baseline else { return Ok(Self::default()) };
        #[cfg(unix)]
        let opened = super::lock::open_read(path);
        #[cfg(not(unix))]
        let opened = fs::File::open(path);
        let file = opened.map_err(|e| format!("open baseline {}: {e}", path.display()))?;
        let meta =
            file.metadata().map_err(|e| format!("inspect baseline {}: {e}", path.display()))?;
        if !meta.is_file() {
            return Err(format!("baseline {} is not a regular file", path.display()));
        }
        let limit = u64::try_from(MAX_REPORT_BYTES).map_err(|e| e.to_string())?;
        let oversized = || format!("baseline {} exceeds {MAX_REPORT_BYTES} bytes", path.display());
        if meta.len() > limit {
            return Err(oversized());
        }
        let mut raw = String::new();
        file.take(limit + 1)
            .read_to_string(&mut raw)
            .map_err(|e| format!("read baseline {}: {e}", path.display()))?;
        if raw.len() > MAX_REPORT_BYTES {
            return Err(oversized());
        }
        Self::parse(&raw, opts.suite, mode).map_err(|e| format!("baseline {}: {e}", path.display()))
    }
    fn parse(raw: &str, suite: SuiteKind, mode: BuildMode) -> Result<Self, String> {
        let data = json::parse(raw).map_err(|e| format!("invalid JSON: {e}"))?;
        for (field, expected) in [("suite", suite.name()), ("mode", mode.subcommand())] {
            let value = data.get(field).ok_or_else(|| format!("baseline missing {field}"))?;
            let actual =
                value.as_str().ok_or_else(|| format!("baseline {field} must be a string"))?;
            if actual != expected {
                return Err(format!(
                    "baseline {field} {actual:?} differs from selected {expected:?}"
                ));
            }
        }
        let rows = data
            .get("rungs")
            .and_then(Value::as_list)
            .ok_or_else(|| "missing rungs array".to_owned())?;
        let mut raw_rows = raw_tokens(raw_field(raw, &data, "rungs")?, '[', ']')?;
        let mut out = Self::default();
        for r in rows {
            let raw_row = raw_rows.next().ok_or("missing raw baseline rung")?;
            let id = r
                .get("id")
                .or_else(|| r.get("rung"))
                .and_then(Value::as_str)
                .ok_or_else(|| "missing rung id".to_owned())?;
            let mut medians = PriorRung::new();
            let positive = |key: &str| {
                r.get(key)
                    .and_then(|v| v.as_f64().or_else(|| v.as_u64().map(stats::u64_to_f64)))
                    .filter(|ms| ms.is_finite() && *ms > 0.0)
                    .ok_or_else(|| format!("baseline {id} needs positive {key}"))
            };
            let exact_ms = |key: &str| {
                let token = raw_field(raw_row, r, key)?;
                let exact = decimal(token).map_err(|e| format!("baseline {id} {key}: {e}"))?;
                Ok::<_, String>(DoubledMs([exact; 2]))
            };
            let checked_ns = |key: &str, ms: f64, ns_key: &str, doubled_ns: u128| {
                let derived_ms = doubled_ns_to_ms(doubled_ns)?;
                // Both are finite and positive, so bit distance counts ULPs.
                if derived_ms.to_bits().abs_diff(ms.to_bits()) > 4 {
                    return Err(format!(
                        "baseline {id} {key}={ms} disagrees with {ns_key} ({derived_ms} ms)"
                    ));
                }
                Ok((derived_ms, DoubledMs::from_ns(doubled_ns)))
            };
            for name in ["cold", "warm_noop", "edit_1fn", "padded_edit"] {
                let key = format!("{name}_p50_ms");
                let required = match suite {
                    SuiteKind::Default => false,
                    SuiteKind::FnCurriculum => true,
                    SuiteKind::CrateCurriculum => name != "padded_edit",
                };
                let mut tail = format!("{name}_p99_ms");
                if name == "edit_1fn" && r.get("edit_p99_ms").is_some() {
                    if r.get(&tail).is_some() {
                        return Err(format!("baseline {id} has both {tail} and edit_p99_ms"));
                    }
                    tail = "edit_p99_ms".to_owned();
                }
                let tail_ns = format!("{name}_p99_ns");
                let p99 = if let Some(value) = r.get(&tail_ns) {
                    let ms = positive(&tail)?;
                    let ns = value.as_u64().filter(|&ns| ns > 0).ok_or_else(|| {
                        format!("baseline {id} needs a positive u64 in {tail_ns}")
                    })?;
                    Some(checked_ns(&tail, ms, &tail_ns, 2 * u128::from(ns))?)
                } else if r.get(&tail).is_some() {
                    Some((positive(&tail)?, exact_ms(&tail)?))
                } else {
                    None
                };
                let exact_key = format!("{name}_p50_double_ns");
                let exact = r.get(&exact_key);
                let mid_key = format!("{name}_p50_mid");
                let has_middle = r.get(&mid_key).is_some();
                if required
                    || r.get(&key).is_some()
                    || exact.is_some()
                    || has_middle
                    || p99.is_some()
                {
                    // Display and delta use floats. Keep the original integer or
                    // decimal spelling for the threshold even beyond 53 bits.
                    let median_ms = positive(&key)?;
                    let (median_ms, doubled) = if let Some(v) = exact {
                        if has_middle {
                            return Err(format!(
                                "baseline {id} has both {exact_key} and {mid_key}"
                            ));
                        }
                        let invalid = || {
                            format!(
                                "baseline {id} needs a positive doubled u64 duration in {exact_key}"
                            )
                        };
                        let ns = if let Some(n) = v.as_u64() {
                            u128::from(n)
                        } else {
                            v.as_str()
                                .ok_or_else(invalid)?
                                .parse::<u128>()
                                .map_err(|_| invalid())?
                        };
                        if ns == 0 || ns > 2 * u128::from(u64::MAX) {
                            return Err(invalid());
                        }
                        checked_ns(&key, median_ms, &exact_key, ns)?
                    } else if has_middle {
                        let mut tokens = raw_tokens(raw_field(raw_row, r, &mid_key)?, '[', ']')?;
                        let (Some(lo), Some(hi), None) =
                            (tokens.next(), tokens.next(), tokens.next())
                        else {
                            return Err(format!(
                                "baseline {id} needs two observations in {mid_key}"
                            ));
                        };
                        let (derived_ms, doubled) = DoubledMs::middle(lo, hi)
                            .map_err(|e| format!("baseline {id} {mid_key}: {e}"))?;
                        if derived_ms != median_ms {
                            return Err(format!(
                                "baseline {id} {key}={median_ms} disagrees with {mid_key}"
                            ));
                        }
                        (derived_ms, doubled)
                    } else {
                        (median_ms, exact_ms(&key)?)
                    };
                    let phase = |field: &str| {
                        r.get(name)
                            .and_then(|s| s.get(field))
                            .and_then(|p| p.get("top_phases_wall"))
                            .and_then(Value::as_list)
                            .and_then(|phases| phases.first())
                            .and_then(|phase| phase.get("name"))
                            .and_then(Value::as_str)
                            .filter(|name| !name.is_empty() && *name != "-")
                    };
                    let top_phase = phase("profile").unwrap_or("-").to_owned();
                    let p99_top_phase = phase("p99_profile").map(str::to_owned);
                    medians.insert(
                        name,
                        PriorMetric { median_ms, doubled, p99, top_phase, p99_top_phase },
                    );
                }
            }
            if medians.is_empty() {
                return Err(format!("baseline {id} has no medians"));
            }
            if out.0.insert(id.to_owned(), medians).is_some() {
                return Err(format!("duplicate rung {id}"));
            }
        }
        if out.0.is_empty() {
            return Err("empty baseline".to_owned());
        }
        Ok(out)
    }
    fn compare<'a>(&'a self, rows: &'a [Row]) -> Result<Vec<RegressionFinding<'a>>, String> {
        let mut findings = Vec::new();
        if self.0.is_empty() {
            return Ok(findings);
        }
        let mut seen = BTreeSet::new();
        for r in rows {
            if !seen.insert(r.id.as_str()) {
                return Err(format!("duplicate current rung {}", r.id));
            }
            let old = self.0.get(&r.id).ok_or_else(|| format!("baseline missing rung {}", r.id))?;
            for s in &r.series {
                if s.times.n == 0 {
                    if old.contains_key(s.name) {
                        return Err(format!("current rung {} missing {}_p50_ms", r.id, s.name));
                    }
                    continue;
                }
                let metric = format!("{}_p50", s.name);
                let prior = old
                    .get(s.name)
                    .ok_or_else(|| format!("baseline {} missing {metric}_ms", r.id))?;
                let mut record =
                    |metric: String,
                     base: f64,
                     current: f64,
                     baseline_phase: &'a str,
                     (wall, cpu): (&'a str, &'a str)| {
                        let raw_pct = (current - base) / base * 100.0;
                        findings.push(RegressionFinding {
                            id: &r.id,
                            metric,
                            baseline_ms: base,
                            current_ms: current,
                            delta_pct: raw_pct.is_finite().then_some(raw_pct),
                            baseline_phase,
                            wall,
                            cpu,
                        });
                    };
                if compare_exact_decimal(prior.doubled, s.middle_ms, s.p50_double_ns)
                    .map_err(|e| format!("{} {metric}: {e}", r.id))?
                {
                    let current =
                        s.p50_double_ns.map(doubled_ns_to_ms).transpose()?.unwrap_or(s.times.p50);
                    record(
                        metric,
                        prior.median_ms,
                        current,
                        &prior.top_phase,
                        top_phases(&s.profile),
                    );
                }
                if let Some((base, doubled)) = prior.p99 {
                    let name = if s.name == "edit_1fn" { "edit" } else { s.name };
                    let current = s.times.p99;
                    let doubled_ns = s.p99_ns.map(|ns| u128::from(ns) * 2);
                    if compare_exact_decimal(doubled, Some((current, current)), doubled_ns)
                        .map_err(|e| format!("{} {name}_p99_ms: {e}", r.id))?
                    {
                        record(
                            format!("{name}_p99_ms"),
                            base,
                            current,
                            prior.p99_top_phase.as_deref().unwrap_or("unknown"),
                            s.p99_profile.as_ref().map_or(("-", "-"), top_phases),
                        );
                    }
                }
            }
        }
        if let Some(id) = self.0.keys().find(|id| !seen.contains(id.as_str())) {
            return Err(format!("current report missing rung {id}"));
        }
        Ok(findings)
    }

    pub(super) fn render(
        &self,
        opts: &LadderOpts,
        rows: &[Row],
        points: &[ScalingPoint],
        mode: BuildMode,
        elapsed: Duration,
    ) -> Result<Report, String> {
        let regressions = self.compare(rows)?;
        let wasted = rows.iter().fold(0_u64, |n, r| n.saturating_add(r.wasted));
        let alpha = if opts.suite == SuiteKind::Default {
            None
        } else {
            Some(fit_scaling(points)?.alpha_theil_sen)
        };
        let superlinear = alpha.is_some_and(|a| a > stats::SUPERLINEAR_ALPHA_THRESHOLD);
        let ok = !(opts.fail_wasted && (wasted > 0 || rows.iter().any(|r| r.missing_telemetry))
            || opts.fail_superlinear && superlinear
            || opts.fail_on_regression && !regressions.is_empty());
        let suite = opts.suite.name();
        let mut alerts = Vec::new();
        if superlinear {
            alerts.push(format!(
                "WARN: superlinear curriculum alpha > {}",
                stats::SUPERLINEAR_ALPHA_THRESHOLD
            ));
        }
        for f in &regressions {
            let delta = f.delta_pct.map_or_else(|| ">max%".to_owned(), |pct| format!("+{pct:.2}%"));
            alerts.push(format!(
                "REGRESSION {} {} {:.3} -> {:.3}ms ({delta}) wall={} -> {} CPU={}",
                f.id, f.metric, f.baseline_ms, f.current_ms, f.baseline_phase, f.wall, f.cpu
            ));
        }
        let total = elapsed.as_secs_f64() * 1000.0;
        let samples = if opts.suite == SuiteKind::Default { 1 } else { opts.samples };
        let mut json = json::to_string_pretty(&json::object([
            ("command", json::text("ladder")),
            ("suite", json::text(suite)),
            ("mode", json::text(mode.subcommand())),
            (
                "scaling_points",
                json::list(points.iter().map(|p| {
                    json::object([("n", json::of(&p.n)), ("cold_p50_ms", json::of(&p.wall_ms))])
                })),
            ),
            ("samples", json::of(&samples)),
            ("total_wall_ms", json::of(&total)),
            ("ok", json::of(&ok)),
            ("alpha_theil_sen", number(alpha)),
            ("superlinear_alpha_flag", json::of(&superlinear)),
            ("total_wasted_warm_or_edit_entries", json::of(&wasted)),
            ("alerts", json::list(alerts.iter().map(|a| json::text(a)))),
            ("regressions", json::list(regressions.iter().map(RegressionFinding::snapshot))),
            ("rungs", json::list(rows.iter().map(|row| row.snapshot(mode)))),
        ]));
        json.push('\n');
        let slope = alpha.map_or_else(|| "null".to_owned(), |a| fmt_tab_f64(a, 4));
        let total = fmt_tab_f64(total, 3);
        let mut tab = format!(
            "{{suite: {suite} mode: {} samples: {samples} total_wall_ms: {total} ok: {ok} alpha_theil_sen: {slope} superlinear_alpha_flag: {superlinear} total_wasted_warm_or_edit_entries: {wasted} alerts: {}\n\
 ladder: [[id description scale_weight cold_p50_ms cold_p99_ms warm_noop_p50_ms warm_noop_p99_ms edit_1fn_p50_ms edit_1fn_p99_ms padded_edit_p50_ms padded_edit_p99_ms delta_ms ratio invariant_ok wasted_entries top_phase_wall top_phase_cpu goals alerts];",
            mode.subcommand(),
            tab_quoted(&alerts.join(" | "))
        );
        for row in rows {
            row.tab(&mut tab, mode);
        }
        tab.push_str("]}\n");
        let report = Report { tab, json, ok };
        report.validate_size()?;
        validate_tab(&report.tab)?;
        Ok(report)
    }
}
pub(super) struct Report {
    tab: String,
    json: String,
    ok: bool,
}

#[cfg(unix)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Create,
    Replace,
}

#[cfg(unix)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum TxnState {
    Staging,
    Committing,
    Rollback,
}

#[cfg(unix)]
fn digest(bytes: &[u8]) -> String {
    blaze_hex::Hex(&blaze_blake3::hash(bytes)).to_string()
}

fn valid_txn_id(id: &str) -> bool {
    let Some((pid, counter)) = id.split_once('-') else { return false };
    pid.parse::<u32>().is_ok_and(|v| v.to_string() == pid)
        && counter.parse::<u64>().is_ok_and(|v| v.to_string() == counter)
}

pub(super) fn is_transaction_stage(name: &str) -> bool {
    name.strip_prefix(".perfladder-report.").and_then(|rest| rest.split_once('.')).is_some_and(
        |(id, suffix)| valid_txn_id(id) && matches!(suffix, "tab.new" | "json.new" | "tab.old"),
    )
}

#[cfg(unix)]
type FileId = (u64, u64);

#[cfg(unix)]
fn file_id(meta: &fs::Metadata) -> FileId {
    use std::os::unix::fs::MetadataExt;
    (meta.dev(), meta.ino())
}

/// Keep the inode pinned until either the marker takes ownership or cleanup runs.
#[cfg(unix)]
struct StagingCleanupGuard<'a> {
    publication: &'a Publication,
    path: Option<std::path::PathBuf>,
    expected_id: FileId,
    file: fs::File,
}

#[cfg(unix)]
impl Drop for StagingCleanupGuard<'_> {
    fn drop(&mut self) {
        let Some(path) = self.path.take() else { return };
        let cleanup = fs::symlink_metadata(&path).and_then(|meta| {
            if file_id(&meta) == self.expected_id {
                self.publication.verify_dir().map_err(std::io::Error::other)?;
                fs::remove_file(&path)?;
            }
            Ok(())
        });
        if let Err(err) = cleanup
            && err.kind() != std::io::ErrorKind::NotFound
        {
            drop(writeln!(std::io::stderr().lock(), "remove stage {}: {err}", path.display()));
        }
    }
}

#[cfg(unix)]
struct Claim<'a> {
    name: String,
    bytes: Option<u64>,
    hash: Option<&'a str>,
    id: Option<FileId>,
}

#[cfg(unix)]
impl Claim<'_> {
    fn live(&self, name: &str) -> Self {
        Self { name: name.to_owned(), ..*self }
    }
}

#[cfg(unix)]
#[derive(Clone, PartialEq, Eq)]
struct Intent {
    txn_id: String,
    state: TxnState,
    mode: Mode,
    tab_bytes: u64,
    json_bytes: u64,
    tab_blake3: String,
    json_blake3: String,
    old_tab_blake3: Option<String>,
    old_json_blake3: Option<String>,
    old_tab_id: Option<FileId>,
    old_json_id: Option<FileId>,
    staged_ids: [FileId; 2],
}

#[cfg(unix)]
impl Intent {
    fn old_json(&self) -> Claim<'_> {
        Claim {
            name: REPORT_JSON.to_owned(),
            bytes: None,
            hash: self.old_json_blake3.as_deref(),
            id: self.old_json_id,
        }
    }

    fn stage_names(txn_id: &str) -> [String; 3] {
        let prefix = format!(".perfladder-report.{txn_id}");
        [format!("{prefix}.tab.new"), format!("{prefix}.json.new"), format!("{prefix}.tab.old")]
    }

    fn stages(&self) -> [Claim<'_>; 3] {
        let [tab, json, backup] = Self::stage_names(&self.txn_id);
        let [tab_id, json_id] = self.staged_ids;
        [
            Claim {
                name: tab,
                bytes: Some(self.tab_bytes),
                hash: Some(&self.tab_blake3),
                id: Some(tab_id),
            },
            Claim {
                name: json,
                bytes: Some(self.json_bytes),
                hash: Some(&self.json_blake3),
                id: Some(json_id),
            },
            Claim {
                name: backup,
                bytes: None,
                hash: self.old_tab_blake3.as_deref(),
                id: self.old_tab_id,
            },
        ]
    }

    fn encode(&self) -> String {
        let state = match self.state {
            TxnState::Staging => "staging",
            TxnState::Committing => "committing",
            TxnState::Rollback => "rollback",
        };
        let mode = match self.mode {
            Mode::Create => "create",
            Mode::Replace => "replace",
        };
        let mut text = format!(
            "perfladder-report-txn-v5\ntxn_id={}\nstate={state}\nmode={mode}\ntab_bytes={}\njson_bytes={}\ntab_blake3={}\njson_blake3={}\n",
            self.txn_id, self.tab_bytes, self.json_bytes, self.tab_blake3, self.json_blake3
        );
        if let Some(hash) = &self.old_tab_blake3 {
            text.push_str(&format!("old_tab_blake3={hash}\n"));
        }
        let previous = self.old_json_blake3.as_deref().unwrap_or("none");
        text.push_str(&format!("old_json_blake3={previous}\n"));
        if let Some((dev, ino)) = self.old_tab_id {
            text.push_str(&format!("old_tab_id={dev}:{ino}\n"));
        }
        if let Some((dev, ino)) = self.old_json_id {
            text.push_str(&format!("old_json_id={dev}:{ino}\n"));
        }
        let [(td, ti), (jd, ji)] = self.staged_ids;
        text.push_str(&format!("new_tab_id={td}:{ti}\nnew_json_id={jd}:{ji}\n"));
        text
    }

    fn parse(text: &str) -> Result<Self, String> {
        let invalid = || format!("invalid {TXN} header");
        let mut lines =
            text.strip_prefix("perfladder-report-txn-v5\n").ok_or_else(invalid)?.lines();
        let mut field = |prefix: &str| {
            lines.next().and_then(|line| line.strip_prefix(prefix)).ok_or_else(invalid)
        };
        let txn_id = field("txn_id=")?;
        if !valid_txn_id(txn_id) {
            return Err(invalid());
        }
        let state = match field("state=")? {
            "staging" => TxnState::Staging,
            "committing" => TxnState::Committing,
            "rollback" => TxnState::Rollback,
            other => return Err(format!("invalid {TXN} state: {other:?}")),
        };
        let mode = match field("mode=")? {
            "create" => Mode::Create,
            "replace" => Mode::Replace,
            other => return Err(format!("invalid {TXN} mode: {other:?}")),
        };
        let tab_bytes =
            field("tab_bytes=")?.parse().map_err(|e| format!("invalid {TXN} tab length: {e}"))?;
        let json_bytes =
            field("json_bytes=")?.parse().map_err(|e| format!("invalid {TXN} JSON length: {e}"))?;
        let hash = |value: &str| {
            if value.len() != 64
                || !value.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            {
                return Err(invalid());
            }
            Ok(value.to_owned())
        };
        let tab_blake3 = hash(field("tab_blake3=")?)?;
        let json_blake3 = hash(field("json_blake3=")?)?;
        let old_tab_blake3 =
            (mode == Mode::Replace).then(|| hash(field("old_tab_blake3=")?)).transpose()?;
        let old_json_blake3 = match field("old_json_blake3=")? {
            "none" => None,
            value => Some(hash(value)?),
        };
        let mut identity = |prefix: &str| -> Result<FileId, String> {
            let (dev, ino) = field(prefix)?.split_once(':').ok_or_else(invalid)?;
            Ok((dev.parse().map_err(|_| invalid())?, ino.parse().map_err(|_| invalid())?))
        };
        let intent = Self {
            txn_id: txn_id.to_owned(),
            state,
            mode,
            tab_bytes,
            json_bytes,
            tab_blake3,
            json_blake3,
            old_tab_id: old_tab_blake3.as_ref().map(|_| identity("old_tab_id=")).transpose()?,
            old_json_id: old_json_blake3.as_ref().map(|_| identity("old_json_id=")).transpose()?,
            staged_ids: [identity("new_tab_id=")?, identity("new_json_id=")?],
            old_tab_blake3,
            old_json_blake3,
        };
        if intent.encode() != text {
            return Err(invalid());
        }
        Ok(intent)
    }
}

#[cfg(unix)]
struct Publication {
    dir: std::path::PathBuf,
    lock_file: fs::File,
    locked_id: FileId,
    #[cfg(test)]
    before_json_publish: Option<fn(&Path) -> std::io::Result<()>>,
}

#[cfg(not(unix))]
enum Publication {}

#[cfg(not(unix))]
impl Publication {
    fn open(_dir: &Path) -> Result<Self, String> {
        Err("atomic report publication requires a Unix host".to_owned())
    }
}

#[cfg(unix)]
impl Publication {
    fn open(dir: &Path) -> Result<Self, String> {
        let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
        let inspect = |err| format!("inspect report directory {}: {err}", dir.display());
        let canon = dir.canonicalize().map_err(inspect)?;
        let expected = file_id(&canon.symlink_metadata().map_err(inspect)?);
        let lock_file = super::lock::directory(&canon)
            .map_err(|err| format!("lock {}: {err}", canon.display()))?;
        let locked_id = file_id(&lock_file.metadata().map_err(inspect)?);
        if locked_id != expected || dir.canonicalize().map_err(inspect)? != canon {
            return Err(format!("report directory changed while locking {}", dir.display()));
        }
        let pair = Self {
            dir: canon,
            lock_file,
            locked_id,
            #[cfg(test)]
            before_json_publish: None,
        };
        pair.recover()?;
        Ok(pair)
    }

    // #![forbid(unsafe_code)] rules out raw openat/renameat/linkat. Like thirdparty/atomic.rs,
    // we use paths, so recheck before each mutation to narrow the remaining race.
    fn verify_dir(&self) -> Result<(), String> {
        let inspect = |err| format!("inspect report directory {}: {err}", self.dir.display());
        if fs::canonicalize(&self.dir).map_err(inspect)? != self.dir
            || file_id(&fs::symlink_metadata(&self.dir).map_err(inspect)?) != self.locked_id
        {
            return Err(format!("locked report directory changed: {}", self.dir.display()));
        }
        Ok(())
    }

    fn sync(&self) -> Result<(), String> {
        self.verify_dir()?;
        self.lock_file.sync_all().map_err(|e| format!("sync {}: {e}", self.dir.display()))
    }

    fn metadata(&self, name: &str) -> Result<Option<fs::Metadata>, String> {
        let path = self.dir.join(name);
        match fs::symlink_metadata(&path) {
            Ok(meta) if meta.is_file() && !meta.permissions().readonly() => Ok(Some(meta)),
            Ok(_) => Err(format!("expected a writable regular file at {}", path.display())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(format!("inspect {}: {e}", path.display())),
        }
    }

    fn open_bounded(
        &self,
        name: &str,
        expected: &fs::Metadata,
        max_bytes: usize,
    ) -> Result<std::io::Take<fs::File>, String> {
        use std::io::Read as _;
        let path = self.dir.join(name);
        let file =
            super::lock::open_read(&path).map_err(|e| format!("open {}: {e}", path.display()))?;
        let opened = file.metadata().map_err(|e| format!("inspect {}: {e}", path.display()))?;
        let limit = opened.len();
        if !opened.is_file()
            || file_id(&opened) != file_id(expected)
            || limit != expected.len()
            || limit > u64::try_from(max_bytes).map_err(|e| e.to_string())?
            || self.metadata(name)?.as_ref().map(file_id) != Some(file_id(expected))
        {
            return Err(format!("changed or oversized file at {}", path.display()));
        }
        Ok(file.take(limit + 1))
    }

    fn file_digest(&self, name: &str, meta: &fs::Metadata) -> Result<String, String> {
        use std::io::{BufRead, BufReader};
        let read_error = |err| format!("hash {}: {err}", self.dir.join(name).display());
        let mut input = BufReader::new(self.open_bounded(name, meta, MAX_REPORT_BYTES)?);
        let mut hasher = blaze_blake3::Hasher::new();
        loop {
            let buf = input.fill_buf().map_err(read_error)?;
            if buf.is_empty() {
                break;
            }
            hasher.update(buf);
            let len = buf.len();
            input.consume(len);
        }
        if input.get_ref().limit() != 1 {
            return Err(format!("size changed while hashing {name}"));
        }
        if hasher.is_err() {
            return Err(format!("BLAKE3 input too long: {name}"));
        }
        Ok(blaze_hex::Hex(&hasher.finalize()).to_string())
    }

    fn inspect(&self, claim: &Claim<'_>) -> Result<Option<fs::Metadata>, String> {
        let Some(meta) = self.metadata(&claim.name)? else { return Ok(None) };
        if claim.id != Some(file_id(&meta))
            || claim.bytes.is_some_and(|len| len != meta.len())
            || claim.hash.is_none()
            || claim.hash != Some(self.file_digest(&claim.name, &meta)?.as_str())
            || self.metadata(&claim.name)?.as_ref().map(file_id) != claim.id
        {
            return Err(format!("{TXN} does not own {}", self.dir.join(&claim.name).display()));
        }
        Ok(Some(meta))
    }

    fn require(&self, claim: &Claim<'_>) -> Result<(), String> {
        self.inspect(claim)?.map(|_| ()).ok_or_else(|| format!("{TXN} missing {}", claim.name))
    }

    fn verify_old_json(&self, intent: &Intent) -> Result<(), String> {
        if intent.old_json_blake3.is_none() {
            return match fs::symlink_metadata(self.dir.join(REPORT_JSON)) {
                Ok(_) => Err(format!("publish {REPORT_JSON}: AlreadyExists")),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
                Err(e) => Err(format!("inspect {REPORT_JSON}: {e}")),
            };
        }
        self.require(&intent.old_json())
    }

    fn remove_owned(&self, claim: &Claim<'_>) -> Result<(), String> {
        if self.inspect(claim)?.is_some() {
            self.verify_dir()?;
            fs::remove_file(self.dir.join(&claim.name))
                .map_err(|e| format!("remove {}: {e}", claim.name))?;
        }
        Ok(())
    }

    fn write_intent(&self, intent: &Intent) -> Result<(), String> {
        self.publish_marker(intent)?;
        self.sync()
    }

    fn publish_marker(&self, intent: &Intent) -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        let previous = match intent.state {
            TxnState::Staging => None,
            TxnState::Committing => Some(TxnState::Staging),
            TxnState::Rollback => Some(TxnState::Committing),
        };
        if let Some(state) = previous {
            self.verify_marker(&Intent { state, ..intent.clone() })?;
        }
        self.verify_dir()?;
        atomic::publish_with(&self.dir.join(TXN), previous.is_some(), |file| {
            file.set_permissions(fs::Permissions::from_mode(0o600))?;
            file.write_all(intent.encode().as_bytes())
        })
        .map_err(|e| format!("write {TXN}: {e}"))
    }

    fn read_intent(&self) -> Result<Intent, String> {
        use std::io::Read as _;
        let meta = self.metadata(TXN)?.ok_or_else(|| format!("missing {TXN}"))?;
        let mut input = self.open_bounded(TXN, &meta, 768)?;
        let mut text = String::new();
        input.read_to_string(&mut text).map_err(|e| format!("read {TXN}: {e}"))?;
        if input.limit() != 1 || self.metadata(TXN)?.as_ref().map(file_id) != Some(file_id(&meta)) {
            return Err(format!("{TXN} changed while reading"));
        }
        Intent::parse(&text)
    }

    fn verify_marker(&self, intent: &Intent) -> Result<(), String> {
        if self.read_intent()? != *intent {
            return Err(format!("{TXN} changed during publication"));
        }
        Ok(())
    }

    fn finish(&self, intent: &Intent) -> Result<(), String> {
        self.verify_marker(intent)?;
        let [tab, json, backup] = intent.stages();
        // Check the full set before any unlink, then recheck each file at removal.
        let has_tab = self.inspect(&tab)?.is_some();
        let has_json = self.inspect(&json)?.is_some();
        let has_backup = self.inspect(&backup)?.is_some();
        match intent.state {
            TxnState::Committing if !has_tab && !has_json => {
                self.require(&tab.live(REPORT_TAB))?;
                self.require(&json.live(REPORT_JSON))?;
                self.remove_owned(&backup)?;
            }
            TxnState::Staging => {
                if has_backup {
                    self.require(&backup.live(REPORT_TAB))?;
                    self.remove_owned(&backup)?;
                }
                self.remove_owned(&tab)?;
                self.remove_owned(&json)?;
            }
            TxnState::Rollback if !has_backup && !has_tab => self.remove_owned(&json)?,
            TxnState::Committing | TxnState::Rollback => {
                return Err(format!("inconsistent staging files for {TXN}"));
            }
        }
        // Never retire the owner while a staging name could survive a crash.
        self.sync()?;
        self.verify_marker(intent)?;
        self.verify_dir()?;
        fs::remove_file(self.dir.join(TXN)).map_err(|e| format!("remove {TXN}: {e}"))?;
        self.sync()
    }

    fn start_rollback(&self, intent: &Intent) -> Result<(), String> {
        let rollback = Intent { state: TxnState::Rollback, ..intent.clone() };
        self.write_intent(&rollback)?;
        self.rollback(&rollback)
    }

    fn rollback(&self, intent: &Intent) -> Result<(), String> {
        self.verify_marker(intent)?;
        let [tab, json, backup] = intent.stages();
        if self.inspect(&tab)?.is_some() {
            return Err(format!("unexpected staged tab during {TXN} rollback"));
        }
        let _staged_json = self.inspect(&json)?;
        let has_backup = self.inspect(&backup)?.is_some();
        match intent.mode {
            Mode::Replace if has_backup => {
                self.require(&tab.live(REPORT_TAB))?;
                self.require(&backup)?;
                self.verify_dir()?;
                fs::rename(self.dir.join(&backup.name), self.dir.join(REPORT_TAB))
                    .map_err(|e| format!("restore {REPORT_TAB}: {e}"))?;
            }
            // A prior attempt may already have restored the old tab.
            Mode::Replace => self.require(&backup.live(REPORT_TAB))?,
            Mode::Create => self.remove_owned(&tab.live(REPORT_TAB))?,
        }
        self.sync()?;
        self.finish(intent)
    }

    fn require_empty_staging(&self) -> Result<(), String> {
        for name in [NEW_TAB, NEW_JSON, OLD_TAB] {
            if self.metadata(name)?.is_some() {
                return Err(format!("refusing {name} without {TXN} in {}", self.dir.display()));
            }
        }
        Ok(())
    }

    fn linked(&self, staged: &fs::Metadata, name: &str) -> Result<bool, String> {
        match fs::symlink_metadata(self.dir.join(name)) {
            Ok(live) => Ok(file_id(staged) == file_id(&live)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(format!("inspect {name}: {e}")),
        }
    }

    fn recover(&self) -> Result<(), String> {
        self.verify_dir()?;
        if self.metadata(TXN)?.is_none() {
            return self.require_empty_staging();
        }
        let invalid =
            || format!("invalid {TXN} or inconsistent report files in {}", self.dir.display());
        let intent = self.read_intent()?;
        // Persist any completed link or rename before removing a staging name.
        self.sync()?;
        match intent.state {
            TxnState::Staging => {
                self.verify_old_json(&intent)?;
                return self.finish(&intent);
            }
            TxnState::Rollback => {
                let original_json = self.verify_old_json(&intent);
                self.rollback(&intent)?;
                return original_json;
            }
            TxnState::Committing => {}
        }
        let [tab, json, backup] = intent.stages();
        let old = self.inspect(&backup)?;
        let staged_tab = self.inspect(&tab)?;
        let staged_json = self.inspect(&json)?;
        if let Some(meta) = staged_tab {
            if staged_json.is_none() {
                return Err(invalid());
            }
            if intent.mode == Mode::Replace || !self.linked(&meta, REPORT_TAB)? {
                return self.commit(&intent);
            }
            self.remove_owned(&tab)?;
            self.sync()?;
        }
        let Some(meta) = staged_json else { return self.finish(&intent) };
        if (intent.mode == Mode::Replace) != old.is_some() {
            return Err(invalid());
        }
        self.require(&tab.live(REPORT_TAB))?;
        if intent.old_json_blake3.is_none() && self.linked(&meta, REPORT_JSON)? {
            self.remove_owned(&json)?;
            return self.finish(&intent);
        }
        let original_json = self.verify_old_json(&intent);
        self.start_rollback(&intent)?;
        original_json
    }

    fn publish_stage(&self, stage: &Claim<'_>, prior: &Claim<'_>) -> Result<(), String> {
        let staged = self.dir.join(&stage.name);
        let dest = self.dir.join(&prior.name);
        if prior.hash.is_some() {
            self.require(prior)?;
        }
        self.verify_dir()?;
        #[cfg(test)]
        if prior.name == REPORT_JSON
            && let Some(interfere) = self.before_json_publish
        {
            interfere(&self.dir).map_err(|e| format!("inject JSON collision: {e}"))?;
        }
        if prior.hash.is_some() {
            fs::rename(&staged, &dest)
        } else {
            fs::hard_link(&staged, &dest)
        }
        .map_err(|e| format!("publish {} ({:?}): {e}", dest.display(), e.kind()))
    }

    // A sync/unlink failure after publication must leave Committing in place,
    // even for the second file. Recovery can then recognize the linked pair.
    fn sync_stage(&self, stage: &Claim<'_>, prior: &Claim<'_>) -> Result<(), String> {
        self.sync()?;
        if prior.hash.is_none() {
            self.remove_owned(stage)?;
            self.sync()?;
        }
        Ok(())
    }

    fn commit(&self, intent: &Intent) -> Result<(), String> {
        self.verify_marker(intent)?;
        let [new_tab, new_json, backup] = intent.stages();
        let prior_tab = backup.live(REPORT_TAB);
        let prior_json = intent.old_json();
        if self.inspect(&backup)?.is_some() != (intent.mode == Mode::Replace) {
            return Err(format!("inconsistent tab or backup for {TXN}"));
        }
        self.require(&new_json)?;
        self.require(&new_tab)?;
        self.verify_old_json(intent)?;
        self.publish_stage(&new_tab, &prior_tab)?;
        self.sync_stage(&new_tab, &prior_tab)?;
        self.require(&new_json)?;
        if let Err(error) = self.publish_stage(&new_json, &prior_json) {
            self.start_rollback(intent).map_err(|cause| format!("{error}; rollback: {cause}"))?;
            return Err(error);
        }
        self.sync_stage(&new_json, &prior_json)?;
        self.finish(intent)
    }

    /// Only a collision at exclusive creation returns None.
    fn stage_file(
        &self,
        name: &str,
        target: Option<&fs::Metadata>,
        body: &str,
    ) -> Result<Option<StagingCleanupGuard<'_>>, String> {
        use std::os::unix::fs::OpenOptionsExt;

        let path = self.dir.join(name);
        let error = |e| format!("stage {}: {e}", path.display());
        self.verify_dir()?;
        let file = match fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(&path)
        {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => return Ok(None),
            Err(e) => return Err(error(e)),
        };
        let expected_id = file_id(&file.metadata().map_err(error)?);
        let mut stage =
            StagingCleanupGuard { publication: self, path: Some(path.clone()), expected_id, file };
        if let Some(meta) = target {
            stage.file.set_permissions(meta.permissions()).map_err(error)?;
        }
        stage.file.write_all(body.as_bytes()).map_err(error)?;
        stage.file.sync_all().map_err(error)?;
        Ok(Some(stage))
    }

    fn publish(&self, report: &Report) -> Result<(), String> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        self.publish_with_counter(report, &NEXT)
    }

    fn publish_with_counter(&self, report: &Report, next: &AtomicU64) -> Result<(), String> {
        self.verify_dir()?;
        report.validate_size()?;
        let tab = self.metadata(REPORT_TAB)?;
        let json = self.metadata(REPORT_JSON)?;
        self.require_empty_staging()?;
        let old_tab_blake3 = tab.as_ref().map(|m| self.file_digest(REPORT_TAB, m)).transpose()?;
        let old_json_blake3 =
            json.as_ref().map(|m| self.file_digest(REPORT_JSON, m)).transpose()?;
        // PID reuse can collide with files left before a marker was created.
        // Retry only while the cleanup guards still own every new file.
        let mut attempts = 128;
        let (txn_id, mut staged_tab, mut staged_json) = 'retry: loop {
            if attempts == 0 {
                return Err(format!(
                    "no free {TXN} staging names after 128 attempts in {}",
                    self.dir.display()
                ));
            }
            attempts -= 1;
            let counter = next
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
                .map_err(|_| format!("{TXN} counter exhausted"))?;
            let txn_id = format!("{}-{counter}", std::process::id());
            let names = Intent::stage_names(&txn_id);
            for name in &names {
                match fs::symlink_metadata(self.dir.join(name)) {
                    Ok(_) => continue 'retry,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    Err(e) => return Err(format!("inspect {name}: {e}")),
                }
            }
            let [new_tab, new_json, _] = names;
            let Some(tab_stage) = self.stage_file(&new_tab, tab.as_ref(), &report.tab)? else {
                continue;
            };
            let Some(json_stage) = self.stage_file(&new_json, json.as_ref(), &report.json)? else {
                continue;
            };
            break (txn_id, tab_stage, json_stage);
        };
        let mut intent = Intent {
            txn_id,
            state: TxnState::Staging,
            mode: if tab.is_some() { Mode::Replace } else { Mode::Create },
            tab_bytes: u64::try_from(report.tab.len()).map_err(|e| format!("{REPORT_TAB}: {e}"))?,
            json_bytes: u64::try_from(report.json.len())
                .map_err(|e| format!("{REPORT_JSON}: {e}"))?,
            tab_blake3: digest(report.tab.as_bytes()),
            json_blake3: digest(report.json.as_bytes()),
            old_tab_blake3,
            old_json_blake3,
            old_tab_id: tab.as_ref().map(file_id),
            old_json_id: json.as_ref().map(file_id),
            // A crash before the marker leaves unclaimed files. No recovery
            // may infer ownership from a name or matching content alone.
            staged_ids: [staged_tab.expected_id, staged_json.expected_id],
        };
        // Copied permissions can prevent reopening a stage. Check both while
        // the cleanup guards still own them and no marker needs recovery.
        let [tab, json, backup] = intent.stages();
        self.require(&tab)?;
        self.require(&json)?;
        // Transfer ownership before syncing the directory. Even an error from
        // publish_with can mean that only the temporary link failed to unlink.
        let published = self.publish_marker(&intent);
        if published.is_ok() || self.verify_marker(&intent).is_ok() {
            staged_tab.path = None;
            staged_json.path = None;
        }
        published?;
        drop((staged_tab, staged_json));
        self.sync()?;
        if intent.mode == Mode::Replace {
            self.require(&backup.live(REPORT_TAB))?;
            self.verify_dir()?;
            fs::hard_link(self.dir.join(REPORT_TAB), self.dir.join(&backup.name))
                .map_err(|e| format!("back up {REPORT_TAB}: {e}"))?;
            self.require(&backup)?;
        }
        self.sync()?;
        intent.state = TxnState::Committing;
        self.write_intent(&intent)?;
        self.commit(&intent)
    }
}

impl Report {
    fn validate_size(&self) -> Result<(), String> {
        for (name, len) in [(REPORT_TAB, self.tab.len()), (REPORT_JSON, self.json.len())] {
            if len > MAX_REPORT_BYTES {
                return Err(format!("{name} is {len} bytes, limit is {MAX_REPORT_BYTES}"));
            }
        }
        Ok(())
    }

    #[cfg(not(unix))]
    pub(super) fn write_to(&self, dir: &Path) -> Result<(), String> {
        self.validate_size()?;
        Publication::open(dir).map(|never| match never {})
    }

    #[cfg(unix)]
    pub(super) fn write_to(&self, dir: &Path) -> Result<(), String> {
        self.validate_size()?;
        Publication::open(dir)?.publish(self)?;
        writeln!(std::io::stderr(), "perfladder reports in {}", dir.display())
            .map_err(|e| format!("report path: {e}"))
    }

    pub(super) fn emit(&self, as_json: bool) -> Result<bool, String> {
        let body = if as_json { &self.json } else { &self.tab };
        output(body.trim_end())?;
        Ok(self.ok)
    }
}

pub(super) fn cases() -> Vec<SelftestCase> {
    let result = check_report();
    vec![SelftestCase {
        name: "curriculum_report_roundtrip_and_gates",
        passed: result.is_ok(),
        detail: format!("{result:?}"),
    }]
}

fn check_report() -> Result<(), String> {
    let make = |n: usize, factor: f64| {
        let profile = |ms, wasted| {
            let mut p = super::parse_profile_summary(
                "build phases front=35ms\nphase used   solve: user 20ms sys 1ms",
                ms,
                21.0,
                0,
                4,
            );
            p.has_waste_telemetry = true;
            p.wasted_entries = wasted;
            p
        };
        let weight = stats::count_f64(n);
        Row::new(
            format!("F{n}"),
            "test".to_owned(),
            None,
            Measurements {
                cold: vec![profile(weight * weight * 100.0 * factor, 10)],
                warm_noop: vec![profile(10.0, 2), profile(11.0, 0), profile(12.0, 0)],
                edit_1fn: vec![profile(100.0 * factor, 3)],
                padded_warm_noop: vec![profile(11.0, 0)],
                padded_edit: vec![profile(160.0 * factor, 0)],
            },
        )
    };
    let rows = |factor| (2..=6).map(|n| make(n, factor)).collect::<Vec<_>>();
    let mut opts =
        LadderOpts { suite: SuiteKind::FnCurriculum, samples: 3, ..LadderOpts::default() };
    let render = |base: &Baseline, opts: &LadderOpts, rows: &[Row]| {
        let scaling = [16.0, 32.0, 64.0, 128.0].map(|n| ScalingPoint { n, wall_ms: n * n });
        base.render(opts, rows, &scaling, BuildMode::Check, Duration::ZERO)
    };
    let empty = Baseline::default();
    let initial = render(&empty, &opts, &rows(1.0))?;
    let baseline = Baseline::parse(&initial.json, opts.suite, BuildMode::Check)?;
    let current = rows(1.22);
    let findings = baseline.compare(&current)?;
    if !initial.ok
        || !initial.tab.starts_with("{suite: fn-curriculum")
        || !initial.tab.ends_with("]]}\n")
        || !initial.tab.contains("superlinear_alpha_flag: true")
        || !initial.tab.contains("total_wasted_warm_or_edit_entries: 25")
        || !initial.tab.contains("WARN: wasted_entries=2 on warm_noop")
        || !initial.tab.contains("WARN: wasted_entries=3 on edit_1fn")
        || !initial.tab.contains("WARN: +50")
        || findings.len() != 30
        || !findings.iter().all(|f| {
            f.delta_pct.is_some_and(|pct| (pct - 22.0).abs() < 1e-6)
                && f.wall == "front"
                && f.cpu == "solve"
                && f.baseline_phase == "front"
        })
        || !baseline.compare(&rows(1.05))?.is_empty()
    {
        return Err(format!("incorrect report: {}", initial.tab));
    }
    opts.fail_on_regression = true;
    if render(&baseline, &opts, &current)?.ok || !render(&baseline, &opts, &rows(1.05))?.ok {
        return Err("regression gate".to_owned());
    }
    opts.fail_on_regression = false;
    opts.fail_wasted = true;
    if render(&empty, &opts, &current)?.ok {
        return Err("wasted gate".to_owned());
    }
    opts.fail_wasted = false;
    opts.fail_superlinear = true;
    if render(&empty, &opts, &current)?.ok {
        return Err("slope gate".to_owned());
    }
    let mut c5 = make(10, 1.0);
    c5.crate_info = Some((CrateRung::C5.spec(), 10));
    c5.id = "C5".to_owned();
    let checked = c5.snapshot(BuildMode::Check);
    if checked.get("goals_status").and_then(Value::as_str) != Some("skipped_in_check_mode")
        || !["cold_goal_ms", "edit_goal_max_ms", "cold_goal_ok", "edit_goal_ok"]
            .iter()
            .all(|field| checked.get(field).is_some_and(Value::is_null))
    {
        return Err("check mode evaluated self-host budgets".to_owned());
    }
    let snapshot = c5.snapshot(BuildMode::Build);
    let mut tab = String::new();
    c5.tab(&mut tab, BuildMode::Build);
    if snapshot.get("cold_goal_ok").and_then(Value::as_bool) != Some(true)
        || snapshot.get("edit_goal_ok").and_then(Value::as_bool) != Some(false)
        || !tab.contains("cold 10000..=60000ms pass=true edit <100ms pass=false")
    {
        return Err(format!("missing self-host budgets in {tab}"));
    }
    Ok(())
}

/// Parse the report subset of blaze-tab independently of the writer. Keep quoted
/// delimiters inside their cell and let the strict JSON reader check escapes.
pub(super) fn validate_tab(raw: &str) -> Result<(), String> {
    #[derive(Clone, Copy)]
    enum Site {
        Header,
        Column,
    }
    struct Input<'a>(&'a str);
    impl<'a> Input<'a> {
        fn rest(&self) -> &'a str {
            let mut text = self.0.trim_start_matches([' ', '\t', '\n']);
            while let Some(after) = text.strip_prefix("\r\n") {
                text = after.trim_start_matches([' ', '\t', '\n']);
            }
            text
        }

        fn take(&mut self, literal: &str) -> Result<(), String> {
            self.0 = self
                .rest()
                .strip_prefix(literal)
                .ok_or_else(|| format!("expected {literal:?} in ladder report"))?;
            Ok(())
        }

        fn close(&mut self, delimiter: &str) -> Result<(), String> {
            self.take(delimiter)?;
            if self.rest().len() == self.0.len()
                && self.0.starts_with(|ch: char| !matches!(ch, ']' | '}' | ','))
            {
                return Err(format!("missing separator after {delimiter}"));
            }
            Ok(())
        }

        fn token(&mut self) -> Result<&'a str, String> {
            let text = self.rest();
            let end = if let Some(body) = text.strip_prefix('"') {
                let mut chars = body.char_indices();
                loop {
                    match chars.next() {
                        Some((i, '"')) => break i + 2,
                        Some((_, '\\')) => {
                            if chars.next().is_none() {
                                return Err("unterminated report escape".to_owned());
                            }
                        }
                        Some((_, ch)) if ch.is_ascii_control() => {
                            return Err("raw control character in report string".to_owned());
                        }
                        Some((_, _)) => {}
                        None => return Err("unterminated report string".to_owned()),
                    }
                }
            } else {
                text.find([' ', '\t', '\n', '\r', ']']).unwrap_or(text.len())
            };
            let (value, rest) = text
                .split_at_checked(end)
                .ok_or_else(|| "invalid report token boundary".to_owned())?;
            if value.is_empty()
                || !(rest.starts_with([' ', '\t', '\n', ']']) || rest.starts_with("\r\n"))
            {
                return Err(format!("invalid report token {value:?}"));
            }
            self.0 = rest;
            Ok(value)
        }

        fn field(&mut self, key: &str, curriculum: bool, site: Site) -> Result<(), String> {
            let token = self.token()?;
            // Match blaze_tab::Limits::SHIPPED.most_number_len before parsing.
            if token.len() > 100 && token.starts_with(|ch: char| ch == '-' || ch.is_ascii_digit()) {
                return Err(format!("{key} numeric token exceeds 100 bytes"));
            }
            let valid = match key {
                "suite" => matches!(token, "default" | "fn-curriculum" | "crate-curriculum"),
                "mode" => matches!(token, "check" | "build"),
                "passed" if matches!(site, Site::Header) => {
                    json::parse(token).is_ok_and(|v| v.as_u64().is_some())
                }
                "bimodal" | "passed" | "invariant_ok" | "ok" | "superlinear_alpha_flag" => {
                    matches!(token, "true" | "false")
                }
                "alerts" if !curriculum => json::parse(token).is_ok_and(|v| v.as_u64().is_some()),
                "stressor" | "rung" | "label" | "kind" | "top_phase" | "decision" | "arm"
                | "case" => {
                    super::profile::tab_atom(token) == token
                        || json::parse(token).is_ok_and(|v| v.as_str().is_some())
                }
                "id" | "description" | "top_phase_wall" | "top_phase_cpu" | "goals" | "alerts"
                | "best_class" | "warning" | "alert" | "class" | "detail" => {
                    json::parse(token).is_ok_and(|v| v.as_str().is_some())
                }
                "alpha_theil_sen"
                | "amdahl_serial_fraction"
                | "amdahl_ceiling"
                | "aicc"
                | "ratio"
                    if token == "null" =>
                {
                    true
                }
                "total"
                | "samples"
                | "fsyncs"
                | "wasted_entries"
                | "total_wasted_warm_or_edit_entries" => {
                    json::parse(token).is_ok_and(|v| v.as_u64().is_some())
                }
                column if token == "_" => {
                    matches!(site, Site::Column)
                        && curriculum
                        && (column.ends_with("_ms") || column == "scale_weight")
                }
                _number => json::parse(token).is_ok_and(|v| v.as_f64().is_some_and(f64::is_finite)),
            };
            if valid { Ok(()) } else { Err(format!("invalid {key} value {token:?}")) }
        }
    }

    let mut input = Input(raw);
    input.take("{")?;
    let body = input.rest();
    let curriculum = body.starts_with("suite:");
    let (fields, tables): (&str, &[(&str, &str)]) = if curriculum {
        (
            "suite mode samples total_wall_ms ok alpha_theil_sen superlinear_alpha_flag total_wasted_warm_or_edit_entries alerts",
            &[(
                "ladder",
                "id description scale_weight cold_p50_ms cold_p99_ms warm_noop_p50_ms warm_noop_p99_ms edit_1fn_p50_ms edit_1fn_p99_ms padded_edit_p50_ms padded_edit_p99_ms delta_ms ratio invariant_ok wasted_entries top_phase_wall top_phase_cpu goals alerts",
            )],
        )
    } else if body.starts_with("rungs:") {
        (
            "rungs total_wall_ms alerts",
            &[(
                "ladder",
                "rung label kind wall_ms avg_cores amdahl_serial_fraction rss_mb max_single_ms lpt_tail fsyncs top_phase alert",
            )],
        )
    } else if body.starts_with("passed:") {
        ("passed total ok", &[("selftest", "case passed detail")])
    } else {
        input.take("stressor:")?;
        input.field("stressor", false, Site::Header)?;
        if input.rest().starts_with("alpha:") {
            (
                "alpha ci95 best_class r2 aicc bic extrap_100k_ms outliers alert",
                &[
                    (
                        "samples",
                        "n wall_ms avg_cores amdahl_serial_fraction rss_mb max_single_ms lpt_tail top_phase",
                    ),
                    ("models", "class k r2 aicc bic extrap_100k_ms"),
                ],
            )
        } else {
            input.take("size:")?;
            input.field("size", false, Site::Header)?;
            if input.rest().starts_with("serial_fraction:") {
                (
                    "serial_fraction amdahl_ceiling eff_par eff_pct serial_wall_share_pct r2 alert",
                    &[(
                        "cores",
                        "workers wall_ms speedup avg_cores amdahl_serial_fraction rss_mb top_phase",
                    )],
                )
            } else {
                (
                    "pairs speedup_hl ci95 mw_p wilcoxon_p bf10 decision",
                    &[(
                        "arms",
                        "arm label n min_ms p50_ms p95_ms p99_ms mad_ms outlier_pct bimodal",
                    )],
                )
            }
        }
    };
    for key in fields.split_whitespace() {
        input.take(key)?;
        input.take(":")?;
        if key == "ci95" {
            input.take("[")?;
            input.field(key, curriculum, Site::Header)?;
            input.field(key, curriculum, Site::Header)?;
            input.close("]")?;
        } else {
            input.field(key, curriculum, Site::Header)?;
        }
    }
    if fields.starts_with("alpha ") && input.rest().starts_with("warning:") {
        input.take("warning:")?;
        input.field("warning", curriculum, Site::Header)?;
    }
    for &(name, columns) in tables {
        for literal in [name, ":", "[", "["] {
            input.take(literal)?;
        }
        for column in columns.split_whitespace() {
            if input.token()? != column {
                return Err(format!("expected report column {column}"));
            }
        }
        // The table header has its own mandatory separator.
        input.take("]")?;
        input.take(";")?;
        if input.rest().starts_with(']') {
            input.close("]")?;
            continue;
        }
        loop {
            input.take("[")?;
            let mut missing_partition = false;
            for column in columns.split_whitespace() {
                // Unmeasured partitions emit a single group of three missing cells.
                if column == "delta_ms" {
                    missing_partition = input.rest().starts_with('_');
                }
                if missing_partition && matches!(column, "delta_ms" | "ratio" | "invariant_ok") {
                    if input.token()? != "_" {
                        return Err(format!("expected missing {column} for absent partition"));
                    }
                } else {
                    input.field(column, curriculum, Site::Column)?;
                }
            }
            input.close("]")?;
            let rest = input.rest();
            if let Some(next) = rest.strip_prefix(',') {
                input.0 = next;
            } else if !rest.starts_with('[') {
                break;
            }
        }
        input.close("]")?;
    }
    input.close("}")?;
    if !input.rest().is_empty() {
        return Err("trailing data after ladder report".to_owned());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        Baseline, BuildMode, LadderOpts, Measurements, ProfileSummary, Publication, Row, SuiteKind,
        validate_tab,
    };
    #[cfg(unix)]
    use std::fs;

    fn sample_ms(ms: f64) -> ProfileSummary {
        super::super::parse_profile_summary("", ms, 0.0, 0, 1)
    }

    fn samples_ns(samples: &[u64]) -> Vec<ProfileSummary> {
        samples
            .iter()
            .map(|&wall_ns| ProfileSummary {
                wall_ns,
                wall_ms: super::stats::u64_to_f64(wall_ns) / 1_000_000.0,
                ..ProfileSummary::default()
            })
            .collect()
    }

    #[test]
    fn edit_tail_uses_its_own_phases_even_with_a_legacy_baseline() -> Result<(), String> {
        let row = |tail_ns, tail_phase| {
            let sample = |wall_ns, name: &str| {
                let wall_ms = super::stats::u64_to_f64(wall_ns) / 1_000_000.0;
                let phase = super::super::profile::PhaseShare {
                    name: name.into(),
                    wall_ms,
                    self_cpu_ns: wall_ns,
                    share_pct: 100.0,
                };
                ProfileSummary {
                    wall_ns,
                    wall_ms,
                    top_phases_wall: vec![phase.clone()],
                    top_phases_cpu: vec![phase],
                    ..ProfileSummary::default()
                }
            };
            let edit_1fn =
                vec![sample(10_000_000, "A"), sample(10_000_000, "A"), sample(tail_ns, tail_phase)];
            Row::new(
                "R".into(),
                String::new(),
                None,
                Measurements { edit_1fn, ..Measurements::default() },
            )
        };
        let initial = Baseline::default().render(
            &LadderOpts::default(),
            &[row(20_000_000, "C")],
            &[],
            BuildMode::Check,
            super::Duration::ZERO,
        )?;
        let legacy = initial.json.replace("\"p99_profile\"", "\"unused\"");
        let rows = [row(100_000_000, "B")];
        for (raw, previous) in [(&initial.json, "C"), (&legacy, "unknown")] {
            let baseline = Baseline::parse(raw, SuiteKind::Default, BuildMode::Check)?;
            let findings = baseline.compare(&rows)?;
            let [tail] = findings.as_slice() else {
                return Err("expected one tail regression".into());
            };
            assert_eq!(tail.metric, "edit_p99_ms");
            assert_eq!((tail.baseline_phase, tail.wall, tail.cpu), (previous, "B", "B"));
        }
        Ok(())
    }

    #[test]
    fn edit_tail_alone_trips_regression_gate_after_round_trip() -> Result<(), String> {
        let row = |tail| {
            let edit_1fn = vec![sample_ms(10.0), sample_ms(10.0), sample_ms(tail)];
            Row::new(
                "R".into(),
                String::new(),
                None,
                Measurements { edit_1fn, ..Measurements::default() },
            )
        };
        let opts = LadderOpts { fail_on_regression: true, ..LadderOpts::default() };
        let render = |base: &Baseline, tail| {
            base.render(&opts, &[row(tail)], &[], BuildMode::Check, super::Duration::ZERO)
        };
        let initial = render(&Baseline::default(), 10.0)?;
        let alias = initial.json.replace("edit_1fn_p99_ms", "edit_p99_ms");
        for raw in [&initial.json, &alias] {
            let base = Baseline::parse(raw, SuiteKind::Default, BuildMode::Check)?;
            assert!(render(&base, 11.5)?.ok);
            assert!(!render(&base, 11.501)?.ok);
            let report = render(&base, 100.0)?;
            assert!(!report.ok);
            assert!(report.tab.contains("REGRESSION R edit_p99_ms 10.000 -> 100.000ms"));
            let data = super::json::parse(&report.json).map_err(|e| e.to_string())?;
            let findings = data
                .get("regressions")
                .and_then(super::Value::as_list)
                .ok_or("missing regression list")?;
            assert_eq!(findings.len(), 1);
            let metric = findings.first().and_then(|f| f.get("metric"));
            assert_eq!(metric.and_then(super::Value::as_str), Some("edit_p99_ms"));
        }
        Ok(())
    }

    #[test]
    fn optional_tail_requires_positive_exact_decimal_and_median() -> Result<(), String> {
        let raw = r#"{"suite":"default","mode":"check","rungs":[
            {"id":"R","warm_noop_p50_ms":1,"warm_noop_p99_ms":9.9999999999999999}
        ]}"#;
        let parse = |s: &str| Baseline::parse(s, SuiteKind::Default, BuildMode::Check);
        for value in ["null", "0", "-1", r#""10""#] {
            assert!(parse(&raw.replace("9.9999999999999999", value)).is_err());
        }
        assert!(parse(&raw.replace("warm_noop_p50_ms", "cold_p50_ms")).is_err());
        let baseline = parse(raw)?;
        let rows = [Row::new(
            "R".into(),
            String::new(),
            None,
            Measurements {
                warm_noop: vec![sample_ms(1.0), sample_ms(1.0), sample_ms(11.5)],
                ..Measurements::default()
            },
        )];
        let findings = baseline.compare(&rows)?;
        assert_eq!(findings.len(), 1);
        assert_eq!(findings.first().map(|f| f.metric.as_str()), Some("warm_noop_p99_ms"));
        Ok(())
    }

    #[test]
    fn overflowing_regression_delta_still_fails_gate() -> Result<(), String> {
        let baseline = Baseline::parse(
            r#"{"suite":"default","mode":"check","rungs":[{"id":"R","cold_p50_ms":1e-308}]}"#,
            SuiteKind::Default,
            BuildMode::Check,
        )?;
        let row = Row::new(
            "R".into(),
            String::new(),
            None,
            Measurements { cold: samples_ns(&[1_000_000]), ..Measurements::default() },
        );
        let report = baseline.render(
            &LadderOpts { fail_on_regression: true, ..LadderOpts::default() },
            &[row],
            &[],
            BuildMode::Check,
            super::Duration::ZERO,
        )?;
        assert!(!report.ok);
        let data = super::json::parse(&report.json).map_err(|e| e.to_string())?;
        let delta = data
            .get("regressions")
            .and_then(super::Value::as_list)
            .and_then(|findings| findings.first())
            .and_then(|finding| finding.get("delta_pct"));
        assert!(delta.is_some_and(super::Value::is_null));
        assert!(report.tab.contains("REGRESSION R cold_p50"));
        assert!(report.tab.contains("(>max%)"));
        validate_tab(&report.tab)
    }

    #[cfg(unix)]
    #[test]
    fn baseline_refuses_fifo_without_writer() -> Result<(), Box<dyn std::error::Error>> {
        let temp = blaze_script::TempDir::new("perfladder-baseline-fifo-")?;
        let path = temp.path().join("baseline.json");
        let status = std::process::Command::new("mkfifo").arg(&path).status()?;
        assert!(status.success(), "mkfifo failed with {status}");
        let opts = LadderOpts { baseline: Some(path), ..LadderOpts::default() };
        assert!(
            matches!(Baseline::load(&opts, BuildMode::Check), Err(e) if e.contains("not a regular file"))
        );
        Ok(())
    }

    #[test]
    fn baseline_refuses_oversized_file_before_parsing() -> Result<(), Box<dyn std::error::Error>> {
        let temp = blaze_script::TempDir::new("perfladder-baseline-size-")?;
        let path = temp.path().join("baseline.json");
        std::fs::File::create_new(&path)?.set_len(u64::try_from(super::MAX_REPORT_BYTES)? + 1)?;
        let opts = LadderOpts { baseline: Some(path), ..LadderOpts::default() };
        assert!(matches!(Baseline::load(&opts, BuildMode::Check), Err(e) if e.contains("exceeds")));
        Ok(())
    }

    #[test]
    fn overflowing_partition_ratio_is_null_in_both_reports() -> Result<(), String> {
        let phase = |wall_ms| ProfileSummary { wall_ms, ..ProfileSummary::default() };
        let row = Row::new(
            "extreme".into(),
            String::new(),
            None,
            Measurements {
                edit_1fn: vec![phase(1e-300)],
                padded_edit: vec![phase(1e300)],
                ..Measurements::default()
            },
        );
        let report = Baseline::default().render(
            &LadderOpts::default(),
            &[row],
            &[],
            BuildMode::Check,
            super::Duration::ZERO,
        )?;
        let data = super::json::parse(&report.json).map_err(|e| e.to_string())?;
        let ratio = data
            .get("rungs")
            .and_then(super::Value::as_list)
            .and_then(|rows| rows.first())
            .and_then(|row| row.get("ratio"));
        assert!(ratio.is_some_and(super::Value::is_null));
        assert!(report.tab.contains(" null false 0 "));
        validate_tab(&report.tab)
    }

    #[test]
    fn c5_check_mode_omits_all_goal_values() {
        let row = Row::new(
            "C5".into(),
            String::new(),
            Some((super::CrateRung::C5.spec(), 10)),
            Measurements {
                cold: samples_ns(&[20_000_000_000]),
                edit_1fn: samples_ns(&[10_000_000]),
                ..Measurements::default()
            },
        );
        let json = row.snapshot(BuildMode::Check);
        for key in ["cold_goal_ms", "edit_goal_max_ms", "cold_goal_ok", "edit_goal_ok"] {
            assert!(json.get(key).is_some_and(super::Value::is_null), "{key}");
        }
    }

    #[test]
    fn c5_goals_use_exact_medians_in_json_and_tab() {
        for (cold, edit, cold_ok, edit_ok) in [
            ([59_999_999_999, 60_000_000_001], [20_000_006, 179_999_994], true, false),
            ([60_000_000_000, 60_000_000_002], [20_000_005, 179_999_994], false, true),
        ] {
            let row = Row::new(
                "C5".into(),
                String::new(),
                Some((super::CrateRung::C5.spec(), 10)),
                Measurements {
                    cold: samples_ns(&cold),
                    edit_1fn: samples_ns(&edit),
                    ..Measurements::default()
                },
            );
            let json = row.snapshot(BuildMode::Build);
            assert_eq!(json.get("cold_goal_ok").and_then(super::Value::as_bool), Some(cold_ok));
            assert_eq!(json.get("edit_goal_ok").and_then(super::Value::as_bool), Some(edit_ok));
            let mut tab = String::new();
            row.tab(&mut tab, BuildMode::Build);
            assert!(tab.contains(&format!(
                "cold 10000..=60000ms pass={cold_ok} edit <100ms pass={edit_ok}"
            )));
        }
    }

    #[test]
    fn phase_derived_medians_round_trip_without_exact_ns() -> Result<(), String> {
        let derived = ProfileSummary { wall_ms: 5.0, wall_ns: 0, ..ProfileSummary::default() };
        let mut mixed = samples_ns(&[3_000_000, 7_000_000]);
        mixed.push(derived.clone());
        let measured =
            ProfileSummary { wall_ms: 3.0, wall_ns: 3_000_000, ..ProfileSummary::default() };
        let mut derived_first = derived.clone();
        derived_first.merge(&measured);
        let mut measured_first = measured;
        measured_first.merge(&derived);
        for merged in [&derived_first, &measured_first] {
            assert_eq!(merged.wall_ms, 8.0);
            assert_eq!(merged.wall_ns, 0);
        }
        for (cold, median) in [
            (vec![derived], 5.0),
            (mixed, 5.0),
            (vec![derived_first], 8.0),
            (vec![measured_first], 8.0),
        ] {
            let row = Row::new(
                "R".into(),
                String::new(),
                None,
                Measurements { cold, ..Measurements::default() },
            );
            let [series, _, _, _] = &row.series;
            assert_eq!(series.times.p50, median);
            assert_eq!(series.p50_double_ns, None);
            let rows = [row];
            let report = Baseline::default().render(
                &LadderOpts::default(),
                &rows,
                &[],
                BuildMode::Check,
                super::Duration::ZERO,
            )?;
            assert!(!report.json.contains("cold_p50_double_ns"));
            let baseline = Baseline::parse(&report.json, SuiteKind::Default, BuildMode::Check)?;
            assert!(baseline.compare(&rows)?.is_empty());
        }
        Ok(())
    }

    #[test]
    fn phase_derived_even_median_preserves_threshold_after_round_trip() -> Result<(), String> {
        let row = |samples: &[f64]| {
            let cold = samples
                .iter()
                .map(|&wall_ms| ProfileSummary { wall_ms, wall_ns: 0, ..ProfileSummary::default() })
                .collect();
            Row::new(
                "R".into(),
                String::new(),
                None,
                Measurements { cold, ..Measurements::default() },
            )
        };
        let report = Baseline::default().render(
            &LadderOpts::default(),
            &[row(&[0.3, 0.6])],
            &[],
            BuildMode::Check,
            super::Duration::ZERO,
        )?;
        assert!(report.json.contains("cold_p50_mid"));
        let baseline = Baseline::parse(&report.json, SuiteKind::Default, BuildMode::Check)?;
        for (current, expected) in [(0.5175, false), (0.5176, true)] {
            let is_regression = !baseline.compare(&[row(&[current])])?.is_empty();
            assert_eq!(is_regression, expected, "current={current}");
        }
        Ok(())
    }

    #[test]
    fn baseline_middle_tokens_are_exact_and_validated() -> Result<(), String> {
        let raw = r#"{"suite":"default","mode":"check","rungs":[
            {"id":"R","cold_p50_ms":1.0,"cold_p50_mid":[0.99999999999999999,1]}
        ]}"#;
        let parse = |s: &str| Baseline::parse(s, SuiteKind::Default, BuildMode::Check);
        let rows = [Row::new(
            "R".into(),
            String::new(),
            None,
            Measurements { cold: samples_ns(&[1_150_000]), ..Measurements::default() },
        )];
        assert_eq!(parse(raw)?.compare(&rows)?.len(), 1);
        let with_pair = |pair: &str| parse(&raw.replace("[0.99999999999999999,1]", pair));
        assert!(with_pair("[1,1]")?.compare(&rows)?.is_empty());
        assert!(with_pair("[1, 0.99999999999999999]").is_err());
        for invalid in ["[1]", "[1,1,1]", "[0,1]", "[2,0]", "[-1,3]", "null"] {
            assert!(with_pair(invalid).is_err(), "{invalid}");
        }
        Ok(())
    }

    #[test]
    fn phase_derived_threshold_uses_both_middle_decimals() -> Result<(), String> {
        let baseline = Baseline::parse(
            r#"{"suite":"default","mode":"check","rungs":[{"id":"R","cold_p50_ms":0.3}]}"#,
            SuiteKind::Default,
            BuildMode::Check,
        )?;
        for (lo, hi, expected) in
            [(0.01, 0.68, false), (0.01, 0.680001, true), (0.0, 0.69, false), (1e-100, 0.69, true)]
        {
            let cold = [lo, hi]
                .into_iter()
                .map(|wall_ms| ProfileSummary { wall_ms, wall_ns: 0, ..ProfileSummary::default() })
                .collect();
            let rows = [Row::new(
                "R".into(),
                String::new(),
                None,
                Measurements { cold, ..Measurements::default() },
            )];
            let is_regression = !baseline.compare(&rows)?.is_empty();
            assert_eq!(is_regression, expected, "{lo} and {hi}");
        }
        Ok(())
    }

    #[test]
    fn exact_p99_threshold_survives_json_round_trip() -> Result<(), String> {
        let row = |tail| {
            let cold = samples_ns(&[1_000_000, 1_000_000, tail]);
            Row::new(
                "R".into(),
                String::new(),
                None,
                Measurements { cold, ..Measurements::default() },
            )
        };
        let report = Baseline::default().render(
            &LadderOpts::default(),
            &[row(40_000_000_000_000_020)],
            &[],
            BuildMode::Check,
            super::Duration::ZERO,
        )?;
        let baseline = Baseline::parse(&report.json, SuiteKind::Default, BuildMode::Check)?;
        assert!(baseline.compare(&[row(46_000_000_000_000_023)])?.is_empty());
        let rows = [row(46_000_000_000_000_024)];
        let findings = baseline.compare(&rows)?;
        assert_eq!(findings.iter().map(|f| f.metric.as_str()).collect::<Vec<_>>(), ["cold_p99_ms"]);
        Ok(())
    }

    #[test]
    fn exact_regression_threshold_round_trips_even_samples() -> Result<(), String> {
        let row = |samples: &[u64]| {
            let cold = samples_ns(samples);
            Row::new(
                "R".into(),
                String::new(),
                None,
                Measurements { cold, ..Measurements::default() },
            )
        };
        let round_trip = |samples: &[u64], expected: u128| -> Result<Baseline, String> {
            let report = Baseline::default().render(
                &LadderOpts::default(),
                &[row(samples)],
                &[],
                BuildMode::Check,
                super::Duration::ZERO,
            )?;
            let baseline = Baseline::parse(&report.json, SuiteKind::Default, BuildMode::Check)?;
            let cold = baseline.0.get("R").and_then(|metrics| metrics.get("cold"));
            assert_eq!(cold.map(|m| m.doubled), Some(super::DoubledMs::from_ns(expected)));
            Ok(baseline)
        };
        let legacy = Baseline::parse(
            r#"{"suite":"default","mode":"check","rungs":[{"id":"R","cold_p50_ms":1.0}]}"#,
            SuiteKind::Default,
            BuildMode::Check,
        )?;
        for (hi, expected) in [(1_400_003, false), (1_400_005, true)] {
            let is_regression = !legacy.compare(&[row(&[899_997, hi])])?.is_empty();
            assert_eq!(is_regression, expected);
        }
        let baseline = round_trip(&[1_000_000], 2_000_000)?;
        for (hi, expected) in [(1_370_000, false), (1_370_002, true)] {
            let samples = [930_000, hi];
            let current = [row(&samples)];
            let findings = baseline.compare(&current)?;
            assert!(findings.iter().any(|f| f.metric == "cold_p99_ms"));
            let is_regression = findings.iter().any(|f| f.metric == "cold_p50");
            assert_eq!(is_regression, expected);
            round_trip(&samples, 930_000 + u128::from(hi))?;
        }
        // These durations differ by one ns but round to the same f64.
        let unit = 1_000_000_000_000_000_u64;
        let large = round_trip(&[20 * unit], 40 * u128::from(unit))?;
        assert!(large.compare(&[row(&[23 * unit])])?.is_empty());
        let rows = [row(&[23 * unit + 1])];
        let findings = large.compare(&rows)?;
        assert_eq!(
            findings.iter().map(|f| f.metric.as_str()).collect::<Vec<_>>(),
            ["cold_p50", "cold_p99_ms"]
        );
        round_trip(&[u64::MAX, u64::MAX - 1], 2 * u128::from(u64::MAX) - 1)?;
        Ok(())
    }

    #[test]
    fn merged_c1_p99_distinguishes_one_ns_above_fifteen_percent() -> Result<(), String> {
        let baseline = Baseline::parse(
            r#"{"suite":"crate-curriculum","mode":"check","rungs":[{
                "id":"C1","cold_p50_ms":1,"cold_p99_ms":20000000000,
                "warm_noop_p50_ms":1,"edit_1fn_p50_ms":1
            }]}"#,
            SuiteKind::CrateCurriculum,
            BuildMode::Check,
        )?;
        // Both sums round to the same f64. With 100 samples the nearest-rank
        // p99 is the second largest, independent of the maximum.
        let unit = 1_000_000_000_000_000_u64;
        for extra_ns in [0, 1] {
            let mut packages = samples_ns(&[11 * unit, 12 * unit + extra_ns]);
            let [first, second] = packages.as_mut_slice() else {
                return Err("expected two C1 packages".into());
            };
            first.merge(second);
            let mut cold = samples_ns(&[1_000_000; 98]);
            cold.extend(samples_ns(&[24 * unit]));
            cold.push(first.clone());
            let rows = [Row::new(
                "C1".into(),
                String::new(),
                Some((super::CrateRung::C1.spec(), 2)),
                Measurements {
                    cold,
                    warm_noop: samples_ns(&[1_000_000]),
                    edit_1fn: samples_ns(&[1_000_000]),
                    ..Measurements::default()
                },
            )];
            let findings = baseline.compare(&rows)?;
            if extra_ns == 0 {
                assert!(findings.is_empty());
            } else {
                assert_eq!(findings.len(), 1);
                assert_eq!(findings.first().map(|f| f.metric.as_str()), Some("cold_p99_ms"));
            }
        }
        Ok(())
    }

    #[test]
    fn baseline_requires_consistent_p99_units() -> Result<(), String> {
        let parse = |fields: &str| {
            let raw = format!(
                r#"{{"suite":"default","mode":"check","rungs":[{{"id":"R","cold_p50_ms":1,{fields}}}]}}"#
            );
            Baseline::parse(&raw, SuiteKind::Default, BuildMode::Check)
        };
        parse(r#""cold_p99_ms":1.0000000000000002,"cold_p99_ns":1000000"#)?;
        assert!(parse(r#""cold_p99_ns":1000000"#).is_err());
        for ns in ["0", "-1", "1000000.5", "1000001", "18446744073709551616"] {
            assert!(parse(&format!(r#""cold_p99_ms":1,"cold_p99_ns":{ns}"#)).is_err());
        }
        Ok(())
    }

    #[test]
    fn baseline_requires_consistent_median_units() -> Result<(), String> {
        let raw = r#"{"suite":"default","mode":"check","rungs":[{"id":"R","cold_p50_ms":1.0,"cold_p50_double_ns":4000000}]}"#;
        let parse = |s: &str| Baseline::parse(s, SuiteKind::Default, BuildMode::Check);
        assert!(matches!(parse(raw), Err(e) if e.contains("disagrees")));
        assert!(parse(&raw.replace("4000000", "0")).is_err());
        let consistent = raw.replace("4000000", "2000000");
        assert!(
            matches!(parse(&consistent.replace("1.0", "1.0000005")), Err(e) if e.contains("disagrees"))
        );
        let baseline = parse(&consistent.replace("1.0", "1.0000000000000002"))?;
        let rows = [Row::new(
            "R".into(),
            String::new(),
            None,
            Measurements { cold: vec![sample_ms(1.5)], ..Measurements::default() },
        )];
        let findings = baseline.compare(&rows)?;
        assert_eq!(findings.first().and_then(|f| f.delta_pct), Some(50.0));
        Ok(())
    }

    #[test]
    fn legacy_median_preserves_digits_beyond_f64_precision() -> Result<(), String> {
        let raw = r#"{"suite":"default","mode":"check","rungs":[
            {"profile":{"cold_p50_ms":7,"text":"\",:]}"},"cold_p50_ms":0.99999999999999999,"id":"R"}
        ]}"#;
        let parse = |s: &str| Baseline::parse(s, SuiteKind::Default, BuildMode::Check);
        let rows = [Row::new(
            "R".into(),
            String::new(),
            None,
            Measurements { cold: samples_ns(&[1_150_000]), ..Measurements::default() },
        )];
        let baseline = parse(raw)?;
        assert_eq!(baseline.compare(&rows)?.len(), 1);
        let equal = raw.replace("0.99999999999999999", "10.00e-1");
        assert!(parse(&equal)?.compare(&rows)?.is_empty());
        let too_long = equal.replace("10.00e-1", "0.1234567890123456789012345678901");
        assert!(matches!(parse(&too_long), Err(e) if e.contains("30 significant digits")));
        Ok(())
    }

    #[test]
    fn strict_regression_threshold() -> Result<(), String> {
        let regressed = |base: f64, current| {
            let prior = super::DoubledMs([super::decimal(&base.to_string())?; 2]);
            super::compare_exact_decimal(prior, Some((current, current)), None)
        };
        assert!(!regressed(1.4, 1.61)?);
        assert!(regressed(1.4, 1.62)?);
        assert!(!regressed(1.00000048, 1.15000054)?);
        assert!(regressed(1.00000048, 1.15000056)?);
        assert!(regressed(1.000000000000559, 1.150000000000643)?);
        assert!(!regressed(1.0000000000000127, 1.1500000000000146)?);
        assert!(regressed(1.4, 1.61_f64.next_up())?);
        assert!(!regressed(20.0, 23.0)?);
        assert!(regressed(20.0, 23.0_f64.next_up())?);
        assert!(regressed(f64::from_bits(1), f64::from_bits(2))?);
        assert!(regressed(f64::MIN_POSITIVE, f64::MAX)?);
        assert!(!regressed(f64::MAX, f64::MIN_POSITIVE)?);
        for invalid in [0.0, -1.0, f64::INFINITY, f64::NAN] {
            assert!(regressed(invalid, 1.0).is_err());
            assert!(regressed(1.0, invalid).is_err());
        }
        Ok(())
    }

    #[test]
    fn baseline_requires_identity_and_all_measured_values() -> Result<(), String> {
        let raw = r#"{"suite":"fn-curriculum","mode":"check","rungs":[{"id":"F0",
            "cold_p50_ms":1,"warm_noop_p50_ms":2,"edit_1fn_p50_ms":3,"padded_edit_p50_ms":4,
            "cold":{"profile":{"top_phases_wall":[{"name":"front"}]}},
            "warm_noop":{"profile":{"top_phases_wall":[{"name":"setup"}]}},
            "edit_1fn":{"profile":{"top_phases_wall":[{"name":"emit"}]}},
            "padded_edit":{"profile":{"top_phases_wall":[{"name":"link"}]}}}]}"#;
        let parse = |s: &str| Baseline::parse(s, SuiteKind::FnCurriculum, BuildMode::Check);
        for (from, to) in [
            ("suite", "other"),
            ("mode", "other"),
            ("check", "build"),
            ("fn-curriculum", "default"),
            (r#""check""#, "null"),
            (r#""fn-curriculum""#, "1"),
            ("cold_p50_ms", "other"),
            ("warm_noop_p50_ms", "other"),
            ("edit_1fn_p50_ms", "other"),
            ("padded_edit_p50_ms", "other"),
        ] {
            assert!(parse(&raw.replacen(from, to, 1)).is_err(), "{from} -> {to}");
        }
        let baseline = parse(raw)?;
        let samples = || vec![sample_ms(10.0)];
        let row = |id: &str| {
            Row::new(
                id.into(),
                String::new(),
                None,
                Measurements {
                    cold: samples(),
                    warm_noop: samples(),
                    edit_1fn: samples(),
                    padded_warm_noop: samples(),
                    padded_edit: samples(),
                },
            )
        };
        let rows = [row("F0")];
        let findings = baseline.compare(&rows)?;
        assert_eq!(
            findings.iter().map(|f| f.baseline_phase).collect::<Vec<_>>(),
            ["front", "setup", "emit", "link"]
        );
        assert!(baseline.compare(&[row("F0"), row("F1")]).is_err());
        assert!(baseline.compare(&[row("F0"), row("F0")]).is_err());
        assert!(matches!(baseline.compare(&[]), Err(e) if e.contains("missing rung F0")));
        let mut incomplete = row("F0");
        let [_, _, _, padded] = &mut incomplete.series;
        padded.times.n = 0;
        assert!(
            matches!(baseline.compare(&[incomplete]), Err(e) if e.contains("missing padded_edit_p50_ms"))
        );
        Ok(())
    }

    #[test]
    fn warm_certificate_passes_fail_wasted() -> Result<(), String> {
        let profile = super::super::parse_profile_summary(
            "driver: certificate\ncertificate stood: nothing the stored answer read moved; no task entered, no page read (the lines record alone), nothing written but the roots renewed (and the journal's checkpoint when due)",
            1.0,
            0.0,
            0,
            1,
        );
        let row = Row::new(
            "R".into(),
            String::new(),
            None,
            Measurements { warm_noop: vec![profile], ..Measurements::default() },
        );
        let opts = LadderOpts { fail_wasted: true, ..LadderOpts::default() };
        let report = Baseline::default().render(
            &opts,
            &[row],
            &[],
            BuildMode::Check,
            super::Duration::ZERO,
        )?;
        assert!(report.ok, "{}", report.tab);
        Ok(())
    }

    #[test]
    fn padded_warm_noop_gates_waste_without_changing_warm_timings() -> Result<(), String> {
        let opts = LadderOpts { fail_wasted: true, ..LadderOpts::default() };
        for (wasted_entries, has_waste_telemetry, warning) in [
            (7, true, "WARN: wasted_entries=7 on padded_warm_noop"),
            (
                0,
                false,
                "WARN: missing engine stages / wasted_entries telemetry in .blaze/profile.txt on padded_warm_noop",
            ),
        ] {
            let row = Row::new(
                "F0".into(),
                String::new(),
                None,
                Measurements {
                    warm_noop: vec![ProfileSummary { has_waste_telemetry: true, ..sample_ms(2.0) }],
                    padded_warm_noop: vec![ProfileSummary {
                        wasted_entries,
                        has_waste_telemetry,
                        ..sample_ms(100.0)
                    }],
                    ..Measurements::default()
                },
            );
            let [_, warm, _, _] = &row.series;
            assert_eq!((warm.times.n, warm.times.p50), (1, 2.0));
            let report = Baseline::default().render(
                &opts,
                &[row],
                &[],
                BuildMode::Check,
                super::Duration::ZERO,
            )?;
            assert!(!report.ok);
            assert!(report.tab.contains(warning), "{}", report.tab);
            assert!(
                report
                    .tab
                    .contains(&format!("total_wasted_warm_or_edit_entries: {wasted_entries} "))
            );
        }
        Ok(())
    }

    #[test]
    fn missing_telemetry_in_nonmedian_sample_fails_gate() -> Result<(), String> {
        let profile = |wall_ms, has_waste_telemetry| ProfileSummary {
            has_waste_telemetry,
            ..sample_ms(wall_ms)
        };
        let row = Row::new(
            "F0".into(),
            String::new(),
            None,
            Measurements {
                warm_noop: vec![profile(1.0, true), profile(2.0, true), profile(3.0, false)],
                ..Measurements::default()
            },
        );
        let opts = LadderOpts {
            suite: SuiteKind::FnCurriculum,
            fail_wasted: true,
            ..LadderOpts::default()
        };
        let scaling = [16.0, 32.0, 64.0].map(|n| super::ScalingPoint { n, wall_ms: n });
        let report = Baseline::default().render(
            &opts,
            &[row],
            &scaling,
            BuildMode::Check,
            super::Duration::ZERO,
        )?;
        assert!(!report.ok);
        assert!(report.tab.contains("WARN: missing engine stages / wasted_entries telemetry"));
        Ok(())
    }

    #[test]
    fn partition_thresholds_are_disjunctive() {
        for (base, padded, expected) in [
            (1_000_000, 16_000_000, true),
            (1_000_000, 16_000_001, false),
            (100_000_000, 115_000_000, true),
            (200_000_000, 250_000_000, true),
            (200_000_000, 250_000_001, false),
        ] {
            let row = super::Row::new(
                "F0".into(),
                "floor".into(),
                None,
                super::Measurements {
                    edit_1fn: samples_ns(&[base]),
                    padded_edit: samples_ns(&[padded]),
                    ..super::Measurements::default()
                },
            );
            assert_eq!(row.partition.map(|p| p.invariant_ok), Some(expected));
        }
    }

    #[test]
    fn offline_report() -> Result<(), String> {
        super::check_report()
    }

    #[cfg(not(unix))]
    #[test]
    fn publication_requires_unix_before_io() {
        let dir = std::path::Path::new("");
        let message = "atomic report publication requires a Unix host";
        assert!(matches!(Publication::open(dir), Err(error) if error == message));
        let report = super::Report { tab: String::new(), json: String::new(), ok: true };
        assert!(matches!(report.write_to(dir), Err(error) if error == message));
    }

    #[cfg(unix)]
    mod publication {
        use super::super::{Intent, Mode, REPORT_JSON, REPORT_TAB, TXN, TxnState, digest, file_id};
        use super::{Publication, fs};

        #[test]
        fn swapped_directory_blocks_staging_and_recovery() -> Result<(), Box<dyn std::error::Error>>
        {
            let temp = blaze_script::TempDir::new("perfladder-directory-swap-")?;
            let dir = temp.path().join("reports");
            let moved = temp.path().join("moved");
            fs::create_dir(&dir)?;
            let pair = Publication::open(&dir)?;
            fs::rename(&dir, &moved)?;
            fs::create_dir(&dir)?;
            let [tab, _, _] = Intent::stage_names("1-2");
            assert!(pair.stage_file(&tab, None, "tab").is_err());
            assert!(pair.recover().is_err());
            assert!(!dir.join(&tab).try_exists()?);
            fs::remove_dir(&dir)?;
            std::os::unix::fs::symlink(&moved, &dir)?;
            assert!(pair.recover().is_err());
            Ok(())
        }

        #[test]
        fn unpublished_stages_remove_only_owned_files() -> Result<(), Box<dyn std::error::Error>> {
            use std::os::unix::fs::PermissionsExt;
            let temp = blaze_script::TempDir::new("perfladder-stage-cleanup-")?;
            let dir = temp.path();
            let pair = Publication::open(dir)?;
            let [tab, json, _] = Intent::stage_names("1-2");
            fs::write(dir.join(&json), b"unrelated")?;
            {
                let first = pair.stage_file(&tab, None, "tab")?.ok_or("tab occupied")?;
                assert_eq!(first.file.metadata()?.permissions().mode() & 0o077, 0);
                assert!(pair.stage_file(&json, None, "json")?.is_none());
            }
            assert!(!dir.join(&tab).try_exists()?);
            assert_eq!(fs::read(dir.join(&json))?, b"unrelated");
            {
                let _first = pair.stage_file(&tab, None, "tab")?.ok_or("tab occupied")?;
                fs::remove_file(dir.join(&tab))?;
                fs::write(dir.join(&tab), b"replacement")?;
            }
            assert_eq!(fs::read(dir.join(&tab))?, b"replacement");
            Ok(())
        }

        #[test]
        fn pid_reuse_skips_unclaimed_stages() -> Result<(), Box<dyn std::error::Error>> {
            use std::sync::atomic::{AtomicU64, Ordering};
            let temp = blaze_script::TempDir::new("perfladder-pid-reuse-")?;
            let dir = temp.path();
            let next = AtomicU64::new(0);
            let [_, json, _] = Intent::stage_names(&format!("{}-0", std::process::id()));
            let stale = dir.join(json);
            fs::write(&stale, b"unclaimed")?;
            let original = file_id(&fs::metadata(&stale)?);
            let report = super::super::Report { tab: "tab".into(), json: "{}".into(), ok: true };
            Publication::open(dir)?.publish_with_counter(&report, &next)?;
            assert_eq!(next.load(Ordering::Relaxed), 2);
            assert_eq!(file_id(&fs::metadata(&stale)?), original);
            assert_eq!(fs::read(stale)?, b"unclaimed");
            assert_eq!(fs::read_to_string(dir.join(REPORT_TAB))?, report.tab);
            assert_eq!(fs::read_to_string(dir.join(REPORT_JSON))?, report.json);
            assert!(!dir.join(TXN).try_exists()?);
            Ok(())
        }

        #[test]
        fn unreadable_stage_leaves_no_transaction() -> std::io::Result<()> {
            use std::os::unix::fs::PermissionsExt;
            let report =
                super::super::Report { tab: "new tab".into(), json: "{}".into(), ok: true };
            for (name, suffix) in [(REPORT_TAB, ".tab.new"), (REPORT_JSON, ".json.new")] {
                let temp = blaze_script::TempDir::new("perfladder-stage-mode-")?;
                let dir = temp.path();
                let path = dir.join(name);
                fs::write(&path, b"old report")?;
                let original = fs::metadata(&path)?;
                fs::set_permissions(&path, fs::Permissions::from_mode(0o060))?;
                match fs::File::open(&path) {
                    Ok(_) => return Ok(()), // Privileged readers bypass the mode restriction.
                    Err(e) if e.kind() == std::io::ErrorKind::PermissionDenied => {}
                    Err(e) => return Err(e),
                }
                // Let the old report be hashed. Only its mode, not its ACL, reaches the stage.
                #[cfg(target_os = "macos")]
                assert!(
                    std::process::Command::new("/bin/chmod")
                        .args(["+a", "everyone allow read"])
                        .arg(&path)
                        .status()?
                        .success()
                );
                let result = report.write_to(dir);
                let expected = if cfg!(target_os = "macos") { suffix } else { name };
                assert!(matches!(&result, Err(e) if e.contains(expected)), "{result:?}");
                for entry in fs::read_dir(dir)? {
                    assert_eq!(entry?.file_name(), name);
                }
                let after = fs::metadata(&path)?;
                assert_eq!(file_id(&after), file_id(&original));
                assert_eq!(after.permissions().mode() & 0o777, 0o060);
                fs::set_permissions(&path, original.permissions())?;
                assert_eq!(fs::read(&path)?, b"old report");
            }
            Ok(())
        }

        #[test]
        fn failed_marker_creation_cleans_both_stages() -> Result<(), Box<dyn std::error::Error>> {
            let temp = blaze_script::TempDir::new("perfladder-failed-marker-")?;
            let dir = temp.path();
            let pair = Publication::open(dir)?;
            fs::write(dir.join(TXN), b"unrelated")?;
            let report = super::super::Report { tab: "tab".into(), json: "{}".into(), ok: true };
            assert!(
                matches!(pair.publish(&report), Err(e) if e.starts_with(&format!("write {TXN}:")))
            );
            assert_eq!(fs::read(dir.join(TXN))?, b"unrelated");
            for entry in fs::read_dir(dir)? {
                assert_eq!(entry?.file_name(), TXN);
            }
            Ok(())
        }

        #[test]
        fn bounded_read_refuses_fifo_after_inspection() -> Result<(), Box<dyn std::error::Error>> {
            use std::os::unix::fs::FileTypeExt as _;
            let temp = blaze_script::TempDir::new("perfladder-fifo-")?;
            let pair = Publication::open(temp.path())?;
            for name in [TXN, REPORT_TAB] {
                let path = temp.path().join(name);
                fs::File::create_new(&path)?;
                let regular = fs::metadata(&path)?;
                fs::remove_file(&path)?;
                let status = std::process::Command::new("mkfifo").arg(&path).status()?;
                assert!(status.success(), "mkfifo failed with {status}");
                let fifo = fs::symlink_metadata(&path)?;
                assert!(fifo.file_type().is_fifo());
                // No writer is present, so a blocking open would hang here.
                assert!(pair.open_bounded(name, &regular, 768).is_err());
                let after = fs::symlink_metadata(&path)?;
                assert!(after.file_type().is_fifo());
                assert_eq!(file_id(&after), file_id(&fifo));
            }
            Ok(())
        }

        #[test]
        fn refuse_unowned_report_staging() -> Result<(), Box<dyn std::error::Error>> {
            for name in [
                ".perfladder-report.tab.new",
                ".perfladder-report.json.new",
                ".perfladder-report.tab.old",
            ] {
                let temp = blaze_script::TempDir::new("perfladder-unowned-")?;
                let path = temp.path().join(name);
                fs::write(&path, b"unrelated")?;
                assert!(matches!(Publication::open(temp.path()), Err(e) if e.contains(TXN)));
                assert_eq!(fs::read(path)?, b"unrelated");
            }
            Ok(())
        }

        #[test]
        fn staging_is_exclusive_even_after_open() -> Result<(), Box<dyn std::error::Error>> {
            let temp = blaze_script::TempDir::new("perfladder-exclusive-")?;
            let pair = Publication::open(temp.path())?;
            let name = ".perfladder-report.tab.new";
            let path = temp.path().join(name);
            fs::write(&path, b"unrelated")?;
            let report = super::super::Report { tab: "new".into(), json: "{}".into(), ok: true };
            assert!(matches!(pair.publish(&report), Err(e) if e.contains(name)));
            assert_eq!(fs::read(path)?, b"unrelated");
            assert!(!temp.path().join(TXN).try_exists()?);
            Ok(())
        }

        #[test]
        fn refuse_invalid_report_intent() -> Result<(), Box<dyn std::error::Error>> {
            let temp = blaze_script::TempDir::new("perfladder-invalid-")?;
            let dir = temp.path();
            fs::write(dir.join(NEW_TAB), b"new tab")?;
            fs::write(dir.join(NEW_JSON), b"new json")?;
            let valid = report_intent(dir, TxnState::Committing, Mode::Create)?.encode();
            let (without_ids, _) = valid.split_once("new_tab_id=").ok_or("missing staged IDs")?;
            let legacy = "perfladder-report-txn-v1\nstate=committing\nmode=create\ntab_bytes=7\njson_bytes=8\n";
            for marker in [
                legacy.to_owned(),
                without_ids.replace("state=committing", "state=staging"),
                without_ids.replace("state=committing", "state=rollback"),
                valid.replace("txn_id=123-4", "txn_id=../123-4"),
                valid.replace("state=committing", "state=bad"),
                valid.replace("state=committing\n", ""),
                valid.replace(&digest(b"new tab"), &"g".repeat(64)),
                valid.replace("json_blake3=", "json_blake3=0"),
                valid.replace("old_json_blake3=none\n", ""),
                valid.replace("old_json_blake3=none", "old_json_blake3=bad"),
                valid.replace("new_tab_id=", "new_tab_id=bad"),
                valid.replace("new_json_id=", "new_json_id=bad"),
                valid.replace("tab_bytes=7", "tab_bytes=6"),
                valid.replace("json_bytes=8", "json_bytes=9"),
                valid.replace("mode=create", "mode=replace"),
                format!("{valid}extra\n"),
            ] {
                fs::write(dir.join(TXN), &marker)?;
                assert!(matches!(Publication::open(dir), Err(e) if e.contains(TXN)));
                assert_eq!(fs::read_to_string(dir.join(TXN))?, marker);
                assert_eq!(fs::read(dir.join(NEW_TAB))?, b"new tab");
                assert_eq!(fs::read(dir.join(NEW_JSON))?, b"new json");
                assert!(!dir.join(REPORT_TAB).try_exists()?);
                assert!(!dir.join(REPORT_JSON).try_exists()?);
            }
            Ok(())
        }

        const NEW_TAB: &str = ".perfladder-report.123-4.tab.new";
        const NEW_JSON: &str = ".perfladder-report.123-4.json.new";
        const OLD_TAB: &str = ".perfladder-report.123-4.tab.old";
        const REPORT_STAGING: [&str; 4] = [NEW_TAB, NEW_JSON, OLD_TAB, TXN];

        fn report_intent(
            dir: &std::path::Path,
            state: TxnState,
            mode: Mode,
        ) -> std::io::Result<Intent> {
            let old_tab = if state == TxnState::Rollback { OLD_TAB } else { REPORT_TAB };
            let new_tab = if state == TxnState::Rollback { REPORT_TAB } else { NEW_TAB };
            let staged_ids = [
                file_id(&fs::metadata(dir.join(new_tab))?),
                file_id(&fs::metadata(dir.join(NEW_JSON))?),
            ];
            let old_tab_id = (mode == Mode::Replace)
                .then(|| fs::metadata(dir.join(old_tab)).map(|meta| file_id(&meta)))
                .transpose()?;
            let old_json_id = match fs::metadata(dir.join(REPORT_JSON)) {
                Ok(meta) => meta.is_file().then(|| file_id(&meta)),
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
                Err(err) => return Err(err),
            };
            Ok(Intent {
                txn_id: "123-4".into(),
                state,
                mode,
                tab_bytes: 7,
                json_bytes: 8,
                tab_blake3: digest(b"new tab"),
                json_blake3: digest(b"new json"),
                old_tab_blake3: (mode == Mode::Replace).then(|| digest(b"old tab")),
                old_json_blake3: old_json_id.map(|_| digest(b"old json")),
                old_tab_id,
                old_json_id,
                staged_ids,
            })
        }

        #[test]
        fn published_marker_is_owner_read_write_only() -> Result<(), Box<dyn std::error::Error>> {
            use std::os::unix::fs::PermissionsExt;
            let temp = blaze_script::TempDir::new("perfladder-marker-mode-")?;
            let dir = temp.path();
            let pair = Publication::open(dir)?;
            fs::write(dir.join(NEW_TAB), b"new tab")?;
            fs::write(dir.join(NEW_JSON), b"new json")?;
            for state in [TxnState::Staging, TxnState::Committing] {
                let intent = report_intent(dir, state, Mode::Create)?;
                pair.publish_marker(&intent)?;
                assert_eq!(fs::metadata(dir.join(TXN))?.permissions().mode() & 0o7777, 0o600);
                pair.verify_marker(&intent)?;
            }
            Ok(())
        }

        #[test]
        fn create_never_replaces_a_late_arrival() -> Result<(), Box<dyn std::error::Error>> {
            for (name, contents) in [(REPORT_TAB, "new tab"), (REPORT_JSON, "new json")] {
                let temp = blaze_script::TempDir::new("perfladder-late-create-")?;
                let dir = temp.path();
                let pair = Publication::open(dir)?;
                fs::write(dir.join(NEW_TAB), b"new tab")?;
                fs::write(dir.join(NEW_JSON), b"new json")?;
                let intent = report_intent(dir, TxnState::Committing, Mode::Create)?;
                fs::write(dir.join(TXN), intent.encode())?;
                // Even byte-for-byte identical contents belong to the external writer.
                let path = dir.join(name);
                fs::write(&path, contents)?;
                let external = file_id(&fs::metadata(&path)?);
                assert!(
                    matches!(pair.commit(&intent), Err(e) if e.contains("AlreadyExists") && e.contains(name))
                );
                assert_eq!(file_id(&fs::metadata(&path)?), external);
                drop(pair);
                assert!(Publication::open(dir).is_err());
                assert_eq!(file_id(&fs::metadata(&path)?), external);
                assert_eq!(fs::read_to_string(&path)?, contents);
            }
            Ok(())
        }

        #[test]
        fn recover_between_link_and_unlink() -> Result<(), Box<dyn std::error::Error>> {
            for linked_json in [false, true] {
                let temp = blaze_script::TempDir::new("perfladder-linked-")?;
                let dir = temp.path();
                fs::write(dir.join(NEW_TAB), b"new tab")?;
                fs::write(dir.join(NEW_JSON), b"new json")?;
                let intent = report_intent(dir, TxnState::Committing, Mode::Create)?;
                fs::write(dir.join(TXN), intent.encode())?;
                fs::hard_link(dir.join(NEW_TAB), dir.join(REPORT_TAB))?;
                if linked_json {
                    fs::remove_file(dir.join(NEW_TAB))?;
                    fs::hard_link(dir.join(NEW_JSON), dir.join(REPORT_JSON))?;
                }
                drop(Publication::open(dir)?);
                if linked_json {
                    assert_eq!(fs::read(dir.join(REPORT_TAB))?, b"new tab");
                    assert_eq!(fs::read(dir.join(REPORT_JSON))?, b"new json");
                } else {
                    assert!(!dir.join(REPORT_TAB).try_exists()?);
                    assert!(!dir.join(REPORT_JSON).try_exists()?);
                }
                for name in REPORT_STAGING {
                    assert!(!dir.join(name).try_exists()?);
                }
            }
            Ok(())
        }

        #[test]
        fn replace_refuses_identical_bytes_on_another_inode()
        -> Result<(), Box<dyn std::error::Error>> {
            for (name, contents) in [(REPORT_TAB, "old tab"), (REPORT_JSON, "old json")] {
                let temp = blaze_script::TempDir::new("perfladder-replaced-")?;
                let dir = temp.path();
                let pair = Publication::open(dir)?;
                fs::write(dir.join(REPORT_TAB), b"old tab")?;
                fs::write(dir.join(REPORT_JSON), b"old json")?;
                fs::write(dir.join(NEW_TAB), b"new tab")?;
                fs::write(dir.join(NEW_JSON), b"new json")?;
                fs::hard_link(dir.join(REPORT_TAB), dir.join(OLD_TAB))?;
                let intent = report_intent(dir, TxnState::Committing, Mode::Replace)?;
                fs::write(dir.join(TXN), intent.encode())?;
                let path = dir.join(name);
                fs::rename(&path, dir.join("original"))?;
                fs::write(&path, contents)?;
                let external = file_id(&fs::metadata(&path)?);
                assert!(pair.commit(&intent).is_err());
                drop(pair);
                assert!(Publication::open(dir).is_err());
                assert_eq!(file_id(&fs::metadata(&path)?), external);
                assert_eq!(fs::read_to_string(&path)?, contents);
            }
            Ok(())
        }

        #[test]
        fn staging_collision_after_marker_publication() -> Result<(), Box<dyn std::error::Error>> {
            for (name, unrelated) in
                [(NEW_TAB, "bad tab"), (NEW_JSON, "bad json"), (OLD_TAB, "bad tab")]
            {
                let temp = blaze_script::TempDir::new("perfladder-collision-")?;
                let dir = temp.path();
                fs::write(dir.join(REPORT_TAB), b"old tab")?;
                fs::write(dir.join(REPORT_JSON), b"old json")?;
                let pair = Publication::open(dir)?;
                fs::write(dir.join(NEW_TAB), b"new tab")?;
                fs::write(dir.join(NEW_JSON), b"new json")?;
                let intent = report_intent(dir, TxnState::Staging, Mode::Replace)?;
                pair.write_intent(&intent)?;
                // An in-place change preserves the staged inode and length.
                fs::write(dir.join(name), unrelated)?;
                drop(pair);
                assert!(Publication::open(dir).is_err());
                assert_eq!(fs::read_to_string(dir.join(name))?, unrelated);
                assert_eq!(fs::read_to_string(dir.join(TXN))?, intent.encode());
                assert_eq!(fs::read(dir.join(REPORT_TAB))?, b"old tab");
            }
            Ok(())
        }

        #[test]
        fn recovery_preserves_identical_bytes_on_another_inode()
        -> Result<(), Box<dyn std::error::Error>> {
            for state in [TxnState::Staging, TxnState::Rollback] {
                let tab = if state == TxnState::Rollback { REPORT_TAB } else { NEW_TAB };
                for (name, contents) in [(tab, "new tab"), (NEW_JSON, "new json")] {
                    let temp = blaze_script::TempDir::new("perfladder-recovery-replaced-")?;
                    let dir = temp.path();
                    fs::write(dir.join(tab), b"new tab")?;
                    fs::write(dir.join(NEW_JSON), b"new json")?;
                    let marker = report_intent(dir, state, Mode::Create)?.encode();
                    fs::write(dir.join(TXN), &marker)?;
                    let path = dir.join(name);
                    let original = file_id(&fs::metadata(&path)?);
                    let replacement = dir.join("replacement");
                    fs::write(&replacement, contents)?;
                    fs::rename(&replacement, &path)?;
                    let external = file_id(&fs::metadata(&path)?);
                    assert_ne!(original, external);
                    assert!(matches!(Publication::open(dir), Err(e) if e.contains(name)));
                    assert_eq!(file_id(&fs::metadata(&path)?), external);
                    assert_eq!(fs::read(dir.join(tab))?, b"new tab");
                    assert_eq!(fs::read(dir.join(NEW_JSON))?, b"new json");
                    assert_eq!(fs::read_to_string(dir.join(TXN))?, marker);
                }
            }
            Ok(())
        }

        #[test]
        fn rollback_refuses_unowned_live_tab_or_backup() -> Result<(), Box<dyn std::error::Error>> {
            for (mode, live, backup) in [
                (Mode::Create, "bad tab", None),
                (Mode::Replace, "bad tab", Some("old tab")),
                (Mode::Replace, "new tab", Some("bad tab")),
            ] {
                let temp = blaze_script::TempDir::new("perfladder-rollback-collision-")?;
                let dir = temp.path();
                fs::write(dir.join(REPORT_TAB), live)?;
                fs::write(dir.join(NEW_JSON), b"new json")?;
                if let Some(previous) = backup {
                    fs::write(dir.join(OLD_TAB), previous)?;
                }
                let marker = report_intent(dir, TxnState::Rollback, mode)?.encode();
                fs::write(dir.join(TXN), &marker)?;
                assert!(Publication::open(dir).is_err());
                assert_eq!(fs::read_to_string(dir.join(TXN))?, marker);
                assert_eq!(fs::read_to_string(dir.join(REPORT_TAB))?, live);
                if let Some(previous) = backup {
                    assert_eq!(fs::read_to_string(dir.join(OLD_TAB))?, previous);
                }
            }
            Ok(())
        }

        #[test]
        fn recover_partial_report_staging() -> Result<(), Box<dyn std::error::Error>> {
            for count in 0..=3 {
                let temp = blaze_script::TempDir::new("perfladder-staging-")?;
                let dir = temp.path();
                fs::write(dir.join(REPORT_TAB), b"old tab")?;
                fs::write(dir.join(REPORT_JSON), b"old json")?;
                fs::write(dir.join(NEW_TAB), b"new tab")?;
                fs::write(dir.join(NEW_JSON), b"new json")?;
                fs::write(
                    dir.join(TXN),
                    report_intent(dir, TxnState::Staging, Mode::Replace)?.encode(),
                )?;
                fs::hard_link(dir.join(REPORT_TAB), dir.join(OLD_TAB))?;
                // Crash after each possible prefix of the cleanup sequence.
                for name in [OLD_TAB, NEW_TAB, NEW_JSON].into_iter().take(count) {
                    fs::remove_file(dir.join(name))?;
                }
                drop(Publication::open(dir)?);
                assert_eq!(fs::read(dir.join(REPORT_TAB))?, b"old tab");
                assert_eq!(fs::read(dir.join(REPORT_JSON))?, b"old json");
                for name in REPORT_STAGING {
                    assert!(!dir.join(name).try_exists()?);
                }
            }
            Ok(())
        }

        #[test]
        fn refuse_external_json_before_commit_or_recovery() -> Result<(), Box<dyn std::error::Error>>
        {
            for mode in [Mode::Create, Mode::Replace] {
                for recover in [false, true] {
                    let temp = blaze_script::TempDir::new("perfladder-json-change-")?;
                    let dir = temp.path();
                    let pair = Publication::open(dir)?;
                    if mode == Mode::Replace {
                        fs::write(dir.join(REPORT_TAB), b"old tab")?;
                        fs::write(dir.join(REPORT_JSON), b"old json")?;
                    }
                    fs::write(dir.join(NEW_TAB), b"new tab")?;
                    fs::write(dir.join(NEW_JSON), b"new json")?;
                    if mode == Mode::Replace {
                        fs::hard_link(dir.join(REPORT_TAB), dir.join(OLD_TAB))?;
                    }
                    let intent = report_intent(dir, TxnState::Committing, mode)?;
                    fs::write(dir.join(TXN), intent.encode())?;
                    if recover {
                        drop(pair);
                        fs::write(dir.join(REPORT_JSON), b"ext json")?;
                        assert!(
                            matches!(Publication::open(dir), Err(e) if e.contains(REPORT_JSON))
                        );
                    } else {
                        fs::write(dir.join(REPORT_JSON), b"ext json")?;
                        assert!(matches!(pair.commit(&intent), Err(e) if e.contains(REPORT_JSON)));
                    }
                    assert_eq!(fs::read(dir.join(REPORT_JSON))?, b"ext json");
                    assert_eq!(fs::read(dir.join(NEW_TAB))?, b"new tab");
                    assert_eq!(fs::read(dir.join(NEW_JSON))?, b"new json");
                    assert_eq!(fs::read_to_string(dir.join(TXN))?, intent.encode());
                    assert_eq!(dir.join(OLD_TAB).try_exists()?, mode == Mode::Replace);
                }
            }
            Ok(())
        }

        #[test]
        fn recover_committing_before_and_after_renames() -> Result<(), Box<dyn std::error::Error>> {
            for renamed in [false, true] {
                let temp = blaze_script::TempDir::new("perfladder-recover-")?;
                let dir = temp.path();
                let tab = dir.join(REPORT_TAB);
                let json = dir.join(REPORT_JSON);
                fs::write(&tab, b"old tab")?;
                fs::write(&json, b"old json")?;
                fs::write(dir.join(NEW_TAB), b"new tab")?;
                fs::write(dir.join(NEW_JSON), b"new json")?;
                fs::hard_link(&tab, dir.join(OLD_TAB))?;
                fs::write(
                    dir.join(TXN),
                    report_intent(dir, TxnState::Committing, Mode::Replace)?.encode(),
                )?;
                if renamed {
                    fs::rename(dir.join(NEW_TAB), &tab)?;
                    fs::rename(dir.join(NEW_JSON), &json)?;
                }
                drop(Publication::open(dir)?);
                assert_eq!(fs::read(&tab)?, b"new tab");
                assert_eq!(fs::read(&json)?, b"new json");
                for name in REPORT_STAGING {
                    assert!(!dir.join(name).try_exists()?);
                }
            }
            Ok(())
        }

        #[test]
        fn pre_rename_backup_must_link_live_tab() -> Result<(), Box<dyn std::error::Error>> {
            let temp = blaze_script::TempDir::new("perfladder-link-")?;
            let dir = temp.path();
            let tab = dir.join(REPORT_TAB);
            let backup = dir.join(OLD_TAB);
            fs::write(&tab, b"old tab")?;
            fs::write(dir.join(REPORT_JSON), b"old json")?;
            fs::write(&backup, b"old tab")?;
            fs::write(dir.join(NEW_TAB), b"new tab")?;
            fs::write(dir.join(NEW_JSON), b"new json")?;
            fs::write(
                dir.join(TXN),
                report_intent(dir, TxnState::Committing, Mode::Replace)?.encode(),
            )?;
            assert!(matches!(Publication::open(dir), Err(e) if e.contains(TXN)));
            assert_eq!(fs::read(&tab)?, b"old tab");
            fs::remove_file(&backup)?;
            fs::hard_link(&tab, &backup)?;
            drop(Publication::open(dir)?);
            assert_eq!(fs::read(&tab)?, b"new tab");
            assert_eq!(fs::read(dir.join(REPORT_JSON))?, b"new json");
            assert!(!backup.try_exists()?);
            Ok(())
        }

        #[test]
        fn resume_rollback_before_and_after_restoring_or_deleting_tab()
        -> Result<(), Box<dyn std::error::Error>> {
            for mode in [Mode::Create, Mode::Replace] {
                for step in 0..=2 {
                    let temp = blaze_script::TempDir::new("perfladder-restore-")?;
                    let dir = temp.path();
                    let tab = dir.join(REPORT_TAB);
                    let backup = dir.join(OLD_TAB);
                    fs::write(&tab, b"new tab")?;
                    fs::write(dir.join(REPORT_JSON), b"old json")?;
                    fs::write(dir.join(NEW_JSON), b"new json")?;
                    if mode == Mode::Replace {
                        fs::write(&backup, b"old tab")?;
                    }
                    let intent = report_intent(dir, TxnState::Rollback, mode)?;
                    fs::write(dir.join(TXN), intent.encode())?;
                    if mode == Mode::Replace {
                        if step >= 1 {
                            fs::rename(&backup, &tab)?;
                        }
                    } else if step >= 1 {
                        fs::remove_file(&tab)?;
                    }
                    if step == 2 {
                        fs::remove_file(dir.join(NEW_JSON))?;
                    }
                    drop(Publication::open(dir)?);
                    if mode == Mode::Replace {
                        assert_eq!(fs::read(&tab)?, b"old tab");
                    } else {
                        assert!(!tab.try_exists()?);
                    }
                    assert_eq!(fs::read(dir.join(REPORT_JSON))?, b"old json");
                    for name in REPORT_STAGING {
                        assert!(!dir.join(name).try_exists()?);
                    }
                }
            }
            Ok(())
        }

        #[test]
        fn rollback_interrupted_or_failed_second_rename() -> Result<(), Box<dyn std::error::Error>>
        {
            for (mode, interrupted) in [
                (Mode::Create, false),
                (Mode::Replace, false),
                (Mode::Create, true),
                (Mode::Replace, true),
            ] {
                let temp = blaze_script::TempDir::new("perfladder-rollback-")?;
                let dir = temp.path();
                let tab = dir.join(REPORT_TAB);
                let json = dir.join(REPORT_JSON);
                let sentinel = json.join("unrelated");
                if mode == Mode::Replace {
                    fs::write(&tab, b"old tab")?;
                }
                let mut pair = Publication::open(dir)?;
                fs::write(dir.join(NEW_TAB), b"new tab")?;
                fs::write(dir.join(NEW_JSON), b"new json")?;
                if mode == Mode::Replace {
                    fs::hard_link(&tab, dir.join(OLD_TAB))?;
                }
                let intent = report_intent(dir, TxnState::Committing, mode)?;
                fs::write(dir.join(TXN), intent.encode())?;
                if interrupted {
                    fs::create_dir(&json)?;
                    fs::write(&sentinel, b"preserve")?;
                    assert!(matches!(pair.commit(&intent), Err(e) if e.contains(REPORT_JSON)));
                    assert_eq!(fs::read(&sentinel)?, b"preserve");
                    // Simulate interruption after the tab rename but before JSON publication.
                    fs::rename(dir.join(NEW_TAB), &tab)?;
                    drop(pair);
                    assert!(matches!(Publication::open(dir), Err(e) if e.contains(REPORT_JSON)));
                } else {
                    pair.before_json_publish = Some(|dir| {
                        assert_eq!(fs::read(dir.join(REPORT_TAB))?, b"new tab");
                        let json = dir.join(REPORT_JSON);
                        fs::create_dir(&json)?;
                        fs::write(json.join("unrelated"), b"preserve")
                    });
                    assert!(matches!(pair.commit(&intent), Err(e)
                        if e.starts_with("publish ") && e.contains(REPORT_JSON)
                            && !e.contains("rollback:")));
                }
                if mode == Mode::Replace {
                    assert_eq!(fs::read(&tab)?, b"old tab");
                } else {
                    assert!(!tab.try_exists()?);
                }
                assert_eq!(fs::read(&sentinel)?, b"preserve");
                for name in REPORT_STAGING {
                    assert!(!dir.join(name).try_exists()?);
                }
            }
            Ok(())
        }
    }

    #[test]
    fn fsyncs_require_exact_unsigned_integers() -> Result<(), String> {
        let rung = super::RungResult {
            rung: "F0".into(),
            label: "floor".into(),
            kind: "cold".into(),
            profile: ProfileSummary { fsyncs: 9_007_199_254_740_993, ..sample_ms(2.0) },
        };
        let tab = super::super::profile::format_ladder_tab(2.0, &[rung]);
        validate_tab(&tab)?;
        for invalid in ["1.5", "-1", "18446744073709551616"] {
            assert!(validate_tab(&tab.replace("9007199254740993", invalid)).is_err());
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn failed_json_publication_restores_tab() -> std::io::Result<()> {
        use std::os::unix::fs::{PermissionsExt, symlink};
        let dir = blaze_script::TempDir::new("perfladder-report-")?;
        let tab = dir.path().join(super::REPORT_TAB);
        let json = dir.path().join(super::REPORT_JSON);
        let report = super::Report { tab: "new".into(), json: "{}".into(), ok: true };
        fs::write(&json, b"old json")?;
        // A protected destination must be rejected even when rename would succeed.
        fs::set_permissions(&json, fs::Permissions::from_mode(0o400))?;
        assert!(matches!(report.write_to(dir.path()), Err(e) if e.contains(super::REPORT_JSON)));
        assert!(!tab.try_exists()?);
        fs::write(&tab, b"old tab")?;
        fs::set_permissions(&tab, fs::Permissions::from_mode(0o600))?;
        assert!(matches!(report.write_to(dir.path()), Err(e) if e.contains(super::REPORT_JSON)));
        assert_eq!(fs::read(&tab)?, b"old tab");
        assert_eq!(fs::metadata(&tab)?.permissions().mode() & 0o777, 0o600);
        assert_eq!(fs::read(&json)?, b"old json");
        fs::remove_file(&json)?;
        symlink(&tab, &json)?;
        assert!(report.write_to(dir.path()).is_err());
        assert_eq!(fs::read_link(&json)?, tab);
        assert_eq!(fs::read(&tab)?, b"old tab");

        // Replace the writable destination only after validation so the rename itself fails.
        fs::remove_file(&json)?;
        fs::write(&json, b"old json")?;
        let mut pair = Publication::open(dir.path()).map_err(std::io::Error::other)?;
        pair.before_json_publish = Some(|dir| {
            assert_eq!(fs::read(dir.join(super::REPORT_TAB))?, b"new");
            let json = dir.join(super::REPORT_JSON);
            fs::rename(&json, dir.join("saved.json"))?;
            fs::create_dir(json)
        });
        assert!(matches!(pair.publish(&report), Err(e)
            if e.starts_with("publish ") && e.contains(super::REPORT_JSON)
                && !e.contains("rollback:")));
        assert_eq!(fs::read(&tab)?, b"old tab");
        assert_eq!(fs::metadata(&tab)?.permissions().mode() & 0o777, 0o600);
        assert_eq!(fs::read(dir.path().join("saved.json"))?, b"old json");
        assert!(fs::metadata(&json)?.is_dir());
        for entry in fs::read_dir(dir.path())? {
            assert!(!entry?.file_name().as_encoded_bytes().starts_with(b".perfladder-report."));
        }
        Ok(())
    }

    #[test]
    fn all_formatters_emit_single_map_tables() -> Result<(), String> {
        use super::super::{profile, stats};
        let sample = || ProfileSummary { rss_mb: 1e100, ..sample_ms(2.0) };
        let rung = super::RungResult {
            rung: "F0".into(),
            label: "label ] }".into(),
            kind: "cold".into(),
            profile: sample(),
        };
        validate_tab(&profile::format_ladder_tab(1e100, std::slice::from_ref(&rung)))?;
        let rows = [Row::from_default(rung)?];
        let report = Baseline::default().render(
            &LadderOpts::default(),
            &rows,
            &[],
            BuildMode::Check,
            super::Duration::ZERO,
        )?;
        validate_tab(&report.tab)?;
        let baseline = Baseline::parse(&report.json, SuiteKind::Default, BuildMode::Check)?;
        assert!(baseline.compare(&rows)?.is_empty());
        let [mut extra] = rows;
        let [cold, _, _, _] = &mut extra.series;
        cold.times.p99 = 1e100;
        let extreme = Baseline::default().render(
            &LadderOpts::default(),
            std::slice::from_ref(&extra),
            &[],
            BuildMode::Check,
            super::Duration::ZERO,
        )?;
        validate_tab(&extreme.tab)?;
        let [_, warm, _, _] = &mut extra.series;
        warm.times.n = 1;
        assert!(
            matches!(baseline.compare(&[extra]), Err(e) if e.contains("missing warm_noop_p50_ms"))
        );

        let points = [2.0, 4.0, 8.0, 16.0].map(|n| stats::ScalingPoint { n, wall_ms: n });
        let mut scaling = stats::fit_scaling(&points)?;
        scaling.extrapolated_100k_ms = 1e18;
        scaling.residual_warning = Some("quoted \" warning".into());
        validate_tab(&profile::format_scaling_tab("test", &[(2, sample())], &scaling))?;
        let mut amdahl = stats::fit_amdahl(&[
            stats::CorePoint { cores: 1, wall_ms: 2.0 },
            stats::CorePoint { cores: 2, wall_ms: 1.5 },
        ])?;
        for ceiling in [Some(2.0), None] {
            amdahl.amdahl_ceiling = ceiling;
            let tab = profile::format_amdahl_tab("test", 2, &[(1, sample())], &amdahl);
            validate_tab(&tab)?;
            assert!(validate_tab(&tab.replace("eff_par: ", "eff_par: 2x ")).is_err());
        }
        let pairs = [0, 1, 2]
            .map(|pair_index| stats::AbPair::from_ms(pair_index, pair_index != 1, 2.0, 1.5));
        let mut ab = stats::compare_ab(&pairs, 3, 1)?;
        ab.candidate.p99 = 1e100;
        validate_tab(&profile::format_ab_tab("test", 2, "serial_fraction: 1", "new", &ab))?;
        for (factor, expected) in [(1e130, "1.0000e130"), (1.23e-5, "1.2300e-5")] {
            ab.bf10 = factor;
            let tab = profile::format_ab_tab("test", 2, "old", "new", &ab);
            assert!(tab.contains(&format!("bf10: {expected} ")));
            validate_tab(&tab)?;
        }
        validate_tab(&profile::format_selftest_tab(&[super::SelftestCase {
            name: "case",
            passed: true,
            detail: "a\x7fb".into(),
        }]))
    }

    #[test]
    fn scaling_tab_accepts_empty_measurements() -> Result<(), String> {
        use super::super::{profile, stats};

        let points = [2.0, 4.0, 8.0, 16.0].map(|n| stats::ScalingPoint { n, wall_ms: n });
        let scaling = stats::fit_scaling(&points)?;
        let tab = profile::format_scaling_tab("test", &[], &scaling);
        assert!(tab.contains("top_phase];]"));
        validate_tab(&tab)?;
        validate_tab(&tab.replace("];]", "]; \n]"))
    }

    #[test]
    fn tab_requires_row_separators() -> Result<(), String> {
        let table = |rows: &str| {
            format!("{{passed: 2 total: 2 ok: true selftest: [[case passed detail]; {rows}]}}")
        };
        assert!(validate_tab(&table("[a b][c d]")).is_err());
        let adjacent = r#"[a true "b"][c true "d"]"#;
        assert!(
            matches!(validate_tab(&table(adjacent)), Err(e) if e.contains("missing separator"))
        );
        for separator in ["] [", "]\n[", "],[", "] , ["] {
            validate_tab(&table(&adjacent.replace("][", separator)))?;
        }
        Ok(())
    }

    #[test]
    fn tab_requires_escaped_del_in_strings() -> Result<(), String> {
        let escaped = r#"{passed: 1 total: 1 ok: true selftest: [[case passed detail]; [demo true "\u007f"]]}"#;
        validate_tab(escaped)?;
        assert!(validate_tab(&escaped.replace(r"\u007f", "\x7f")).is_err());
        Ok(())
    }

    #[test]
    fn tab_rejects_numeric_boolean_columns() -> Result<(), String> {
        let selftest =
            r#"{passed: 1 total: 1 ok: true selftest: [[case passed detail]; [demo true "ok"]]}"#;
        let ab = "{stressor: demo size: 2 pairs: 1 speedup_hl: 1 ci95: [1 1] mw_p: 1 wilcoxon_p: 1 bf10: 1 decision: same
            arms: [[arm label n min_ms p50_ms p95_ms p99_ms mad_ms outlier_pct bimodal]; [baseline old 1 1 1 1 1 0 0 false]]}";
        validate_tab(selftest)?;
        validate_tab(ab)?;
        assert!(validate_tab(&ab.replace("] mw_p:", "]mw_p:")).is_err());
        assert!(validate_tab(&selftest.replace("passed: 1", "passed: true")).is_err());
        for value in ["0", "1"] {
            assert!(
                validate_tab(&selftest.replace("demo true", &format!("demo {value}"))).is_err()
            );
            assert!(validate_tab(&ab.replace("false", value)).is_err());
        }
        Ok(())
    }

    #[test]
    fn tab_rejects_damaged_reports() -> Result<(), String> {
        let valid = r#"{suite: default mode: check samples: 1 total_wall_ms: 1.0 ok: true alpha_theil_sen: null superlinear_alpha_flag: false total_wasted_warm_or_edit_entries: 0 alerts: ""
    ladder: [[id description scale_weight cold_p50_ms cold_p99_ms warm_noop_p50_ms warm_noop_p99_ms edit_1fn_p50_ms edit_1fn_p99_ms padded_edit_p50_ms padded_edit_p99_ms delta_ms ratio invariant_ok wasted_entries top_phase_wall top_phase_cpu goals alerts];
    ["r" "quoted \" ] } \u0009" _ 1 2 _ _ _ _ _ _ _ _ _ 0 "wall" "cpu" "-" ""]]}"#;
        validate_tab(valid)?;
        validate_tab(&valid.replace(" mode:", "\r\n\tmode:"))?;
        validate_tab(&valid.replace("_ _ _ 0", "2 1 true 0"))?;
        for invalid in ["2 1 _ 0", "2 1 1 0", "_ _ 1 0"] {
            assert!(validate_tab(&valid.replace("_ _ _ 0", invalid)).is_err());
        }
        let limit = format!("1.{}", "0".repeat(98));
        validate_tab(&valid.replacen("1.0", &limit, 1))?;
        assert!(validate_tab(&valid.replacen("1.0", &format!("{limit}0"), 1)).is_err());
        for (from, to) in [
            ("total_wall_ms: 1.0", "total_wall_ms: _"),
            (" mode:", "\u{00A0}mode:"),
            (" mode:", "\rmode:"),
            ("mode:", "mode"),
            ("check", "9check"),
            ("true", "tru"),
            ("null", "nul"),
            ("id description", "id"),
            ("alerts];", "alerts extra];"),
            ("];", "]"),
            ("1 2", "1"),
            ("1 2", "1 2 3"),
            ("1 2", "1 NaN"),
            ("\\u0009", "\\u{9}"),
            ("cpu\"", "cpu"),
            ("]]}", "]}"),
            ("]]}", "]]"),
            ("]]}", "]]} junk"),
        ] {
            assert!(validate_tab(&valid.replacen(from, to, 1)).is_err(), "{from:?} -> {to:?}");
        }
        Ok(())
    }
}
