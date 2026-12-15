//! The scheduler owns priority and producer completion. The engine alone decides whether a
//! released row stands, needs revalidation, or must run. All tables here are request-local.
use blaze_build::compiled_world::{DagBuilder, KahnLptScheduler, NodeId, PriorityMode, ScheduleMode};
use blaze_drive::view::{UnitView, ViewKey, at_view};
use blaze_hash::HashMap;
use blaze_own::{Alloc, Vec};
use blaze_world::crate_list::{CrateGraph, CrateList};
use bstd::mem::Frame;

use super::{CliError, EngineCheckError, Kind, Name, Outlined, Planned, ScopeIndex, Stage};
use crate::engine_body_plan::UnitViews;

type Heap = Alloc<'static>;

struct Row {
    name: Name,
    stage: Stage,
    bytes: u64,
    // Compare outstanding claims across polls. Consumers have at most one remaining edge
    // (a signature or impl table feeding a body). The scheduler ranks the whole DAG.
    longest_body: u64,
    order: Option<u32>,
}

struct Tasks {
    ids: HashMap<Name, NodeId, Heap>,
    rows: Vec<Row, Heap>,
    // Each file's scope and impl producers, including shared files. A newly discovered
    // module inherits its unit root's producers without walking the workspace again.
    owners: HashMap<Name, core::ops::Range<usize>, Heap>,
    producers: Vec<(NodeId, NodeId, usize), Heap>,
    list: CrateList<'static>,
    view_index: Option<UnitViews<'static>>,
    views: Vec<Option<ViewKey>, Heap>,
}

// Reuse the maps across the initial file walk. A Frame retains every allocation until
// the walk finishes, so allocating fresh per-file maps costs the sum of all outlines.
struct FileScratch<'a> {
    parts: HashMap<Name, u32, &'a Frame>,
    spans: HashMap<u32, (u64, u64), &'a Frame>,
    heads: HashMap<u32, NodeId, &'a Frame>,
    deps: Vec<NodeId, &'a Frame>,
}

impl<'a> FileScratch<'a> {
    fn new(frame: &'a Frame) -> Self {
        Self {
            parts: HashMap::new_in(frame),
            spans: HashMap::new_in(frame),
            heads: HashMap::new_in(frame),
            deps: Vec::new_in(frame),
        }
    }
}

pub(super) struct Schedule {
    scheduler: KahnLptScheduler<Heap>,
    tasks: Tasks,
    added_body_owners: HashMap<Name, Name, Heap>,
    claimed: Vec<NodeId, Heap>,
    next: u32,
    selective: bool,
}

impl Tasks {
    fn record(&mut self, id: NodeId, name: Name, stage: Stage, bytes: u64) {
        debug_assert_eq!(id.0 as usize, self.rows.len());
        self.ids.insert(name, id);
        self.rows.push(Row { name, stage, bytes, longest_body: 0, order: None });
    }

    /// Read item spans once per file. The persisted part's place is the corresponding
    /// item's first byte for both heads and bodies (work.rs), including macro entries.
    fn file(
        &mut self,
        plan: &[Planned],
        outlined: &[Outlined<'_>],
        reachable: Option<&[Name]>,
        owner: Option<Name>,
        scratch: &mut FileScratch<'_>,
        mut add: impl FnMut(u64, &[NodeId], bool) -> Result<NodeId, EngineCheckError>,
    ) -> Result<(), CliError> {
        let Some(first) = plan.first() else { return Ok(()) };
        let file = first.file;
        if !plan.iter().any(|p| matches!(p.name.kind, Kind::Signature | Kind::BodyCheck) && !self.ids.contains_key(&p.name)) {
            return Ok(());
        }
        let producers = self.owners.get(&file).or_else(|| owner.and_then(|root| self.owners.get(&root)))
            .cloned().unwrap_or(0..0);
        let FileScratch { parts, spans, heads, deps } = scratch;
        parts.clear();
        spans.clear();
        heads.clear();
        let mut mean = 1;
        if let Ok(at) = outlined.binary_search_by_key(&file, |row| row.name)
            && let Ok(record) = &outlined[at].made
        {
            let view = crate::engine_tasks::outline_items(record)?;
            let mut total = 0u64;
            for entry in view.items() {
                let item = entry.item;
                let body = u64::from(item.body.unwrap_or(item.range).len()).max(1);
                total += body;
                spans.insert(item.range.start, (u64::from(item.signature.len()).max(1), body));
            }
            mean = (total / (view.len() as u64).max(1)).max(1);
            for part in record.parts.iter().filter(|p| matches!(p.name.kind, Kind::Signature | Kind::BodyCheck)) {
                parts.insert(part.name, part.place);
            }
            // The first cfg holder keeps the base name. Only additional holders need
            // view hashing. Build one collision index only if an extra view is needed.
            if plan.iter().any(|p| p.name.kind == Kind::BodyCheck && !parts.contains_key(&p.name)) {
                let index = self.view_index.get_or_insert_with(|| UnitViews::new(&self.list, *self.views.allocator()));
                for &(_, _, c) in &self.producers[producers.clone()] {
                    let view = *self.views[c].get_or_insert_with(|| index.view(c));
                    for part in record.parts.iter().filter(|p| p.name.kind == Kind::BodyCheck) {
                        parts.insert(at_view(part.name, UnitView::At(view)), part.place);
                    }
                }
            }
        }
        for kind in [Kind::Signature, Kind::BodyCheck] {
            deps.clear();
            deps.extend(self.producers[producers.clone()].iter().map(|&(scope, table, _)| {
                if kind == Kind::Signature { scope } else { table }
            }));
            for task in plan.iter().filter(|p| p.name.kind == kind) {
                let place = parts.get(&task.name);
                let id = if let Some(&known) = self.ids.get(&task.name) {
                    known
                } else {
                    let (head, body) = place.and_then(|at| spans.get(at)).copied().unwrap_or((mean, mean));
                    let bytes = if kind == Kind::Signature { head } else { body };
                    let initial = deps.len();
                    if kind == Kind::BodyCheck && let Some(&sig) = place.and_then(|at| heads.get(at)) {
                        deps.push(sig);
                    }
                    // Calls establish demand, not execution order. Even mutually recursive
                    // bodies are independent roots with their own producer prerequisites.
                    let root = kind == Kind::BodyCheck
                        && reachable.is_some_and(|names| names.binary_search(&task.name).is_ok());
                    let id = add(bytes, deps, root)?;
                    if kind == Kind::BodyCheck {
                        for dep in deps.iter() {
                            let row = &mut self.rows[dep.0 as usize];
                            row.longest_body = row.longest_body.max(bytes);
                        }
                    }
                    deps.truncate(initial);
                    self.record(id, task.name, task.phase.stage, bytes);
                    id
                };
                if kind == Kind::Signature && let Some(&at) = place {
                    heads.insert(at, id);
                }
            }
        }
        Ok(())
    }
}

impl Schedule {
    /// `None` schedules the entire workspace. `Some` holds the demand plan's sorted
    /// production body names, including the empty set for a selective request.
    pub(super) fn new(
        index: &ScopeIndex,
        list: &CrateList<'static>,
        outlined: &[Outlined<'_>],
        planned: &[Planned],
        reachable: Option<&[Name]>,
        alloc: Heap,
        frame: &Frame,
    ) -> Result<Self, CliError> {
        let mut builder = DagBuilder::new_in(alloc);
        let mut roots = Vec::new_in(frame);
        let mut tasks = Tasks {
            ids: HashMap::with_capacity_in(planned.len(), alloc),
            rows: Vec::with_capacity_in(planned.len(), alloc),
            owners: HashMap::with_capacity_in(index.file_members_index.len(), alloc),
            producers: Vec::with_capacity_in(index.file_members_flat.len(), alloc),
            list: *list,
            view_index: None,
            views: Vec::from_elem_in(None, index.scope_names.len(), alloc),
        };
        let count = index.scope_names.len();
        let mut bytes = Vec::from_elem_in(1u64, count, frame);
        for (fi, &(file, _, _)) in index.file_members_index.iter().enumerate() {
            if let Ok(at) = outlined.binary_search_by_key(&file, |row| row.name)
                && let Ok(record) = &outlined[at].made
            {
                let size = record.payload_bytes()?.len() as u64;
                for &owner in index.file_members_at(fi) {
                    bytes[owner as usize] += size;
                }
            }
        }
        // Only planned scopes read producers. This matches the scoped Names DAG even
        // when the full crate list contains a cycle outside the selected workspace.
        let mut active = Vec::from_elem_in(false, count, frame);
        for task in planned.iter().filter(|p| p.phase.stage == Stage::Names) {
            if let Ok(at) = index.scope_by_name.binary_search_by_key(&task.name, |&(name, _)| name) {
                active[index.scope_by_name[at].1 as usize] = true;
            }
        }
        let mut units = Vec::with_capacity_in(count, frame);
        for (c, &cost) in bytes.iter().enumerate() {
            let scope = builder.add_node(cost);
            tasks.record(scope, index.scope_names[c], Stage::Names, cost);
            let table = builder.add_node(cost);
            tasks.record(table, index.impl_names[c], Stage::Heads, cost);
            units.push((scope, table));
        }
        let mut direct = Vec::new_in(frame);
        for (c, &(scope, table)) in units.iter().enumerate() {
            builder.add_edge(scope, table).map_err(EngineCheckError::Schedule)?;
            if active[c] {
                direct.clear();
                direct.extend(crate::engine_names::edges_listed(list, c));
                direct.sort_unstable();
                direct.dedup();
                for &dep in &direct {
                    builder.add_edge(units[dep].0, scope).map_err(EngineCheckError::Schedule)?;
                }
            }
            // Ordinary complete closures now reach the table through the owner's scope.
            // Target toolchain tables additionally read implicit sysroot scopes. For a
            // partial edit, a standing scope can cut the path to another planned producer.
            let closure = index.closure_slice(c);
            if list.toolchain(c) || !active[c] || closure.iter().any(|&dep| !active[dep as usize]) {
                for &dep in closure {
                    if dep as usize != c {
                        builder.add_edge(units[dep as usize].0, table).map_err(EngineCheckError::Schedule)?;
                    }
                }
            }
        }
        for (fi, &(file, _, _)) in index.file_members_index.iter().enumerate() {
            let start = tasks.producers.len();
            tasks.producers.extend(index.file_members_at(fi).iter().map(|&c| {
                let (scope, table) = units[c as usize];
                (scope, table, c as usize)
            }));
            tasks.owners.insert(file, start..tasks.producers.len());
        }
        let mut scratch = FileScratch::new(frame);
        for group in planned.chunk_by(|a, b| a.file == b.file) {
            tasks.file(group, outlined, reachable, None, &mut scratch, |weight, deps, root| {
                let id = builder.add_node(weight);
                for &dep in deps {
                    builder.add_edge(dep, id).map_err(EngineCheckError::Schedule)?;
                }
                if root { roots.push(id); }
                Ok(id)
            })?;
        }
        let mode = match reachable {
            None => ScheduleMode::All,
            Some(_) => ScheduleMode::ReachableFirst { roots: &roots },
        };
        let scheduler = builder.build_scheduler_with_mode(PriorityMode::CriticalPathLpt, mode)
            .map_err(EngineCheckError::Schedule)?;
        let mut schedule = Self {
            scheduler,
            tasks,
            added_body_owners: HashMap::new_in(alloc),
            claimed: Vec::new_in(alloc),
            next: 0,
            selective: reachable.is_some(),
        };
        schedule.poll();
        #[cfg(test)]
        super::r4_tests::reachability::observe_schedule(&schedule, planned);
        Ok(schedule)
    }

    /// A discovered module can reach an already scheduled body even when its file's
    /// plan is unchanged. Promote those roots once per replan before admitting new rows.
    pub(super) fn promote_reachable(&mut self, reachable: Option<&[Name]>) -> Result<(), CliError> {
        if let Some(names) = reachable {
            for name in names {
                if let Some(&id) = self.tasks.ids.get(name) {
                    self.scheduler.promote_demand_root(id).map_err(EngineCheckError::Schedule)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn admit_file(
        &mut self,
        file: Name,
        now: &[Planned],
        outlined: &[Outlined<'_>],
        reachable: Option<&[Name]>,
        owner: Option<Name>,
        frame: &Frame,
    ) -> Result<(), CliError> {
        debug_assert!(now.iter().all(|p| p.file == file));
        let first = self.tasks.rows.len();
        self.tasks.file(now, outlined, reachable, owner, &mut FileScratch::new(frame), |weight, deps, root| {
            self.scheduler.add_node_with_deps(weight, deps, root).map_err(EngineCheckError::Schedule)
        })?;
        let owner = if self.tasks.owners.contains_key(&file) { Some(file) } else { owner };
        if let Some(owner) = owner {
            for row in &self.tasks.rows[first..] {
                if row.stage == Stage::Bodies {
                    self.added_body_owners.insert(row.name, owner);
                }
            }
        }
        Ok(())
    }

    pub(super) fn added_body_owner(&self, name: Name) -> Option<Name> {
        self.added_body_owners.get(&name).copied()
    }

    fn poll(&mut self) {
        while let Some(id) = self.scheduler.poll_ready() {
            self.tasks.rows[id.0 as usize].order = Some(self.next);
            self.next += 1;
            self.claimed.push(id);
        }
    }

    /// A poll claims a row for the coordinator, not a worker slot. Retire it only when
    /// the engine has filed it or certified it standing. Either can release more standers.
    pub(super) fn update(&mut self, unsettled: &dyn Fn(Name) -> bool) -> Result<(), CliError> {
        let mut read = 0;
        let mut kept = 0;
        loop {
            self.poll();
            while read < self.claimed.len() {
                let id = self.claimed[read];
                read += 1;
                if unsettled(self.tasks.rows[id.0 as usize].name) {
                    self.claimed[kept] = id;
                    kept += 1;
                } else {
                    self.scheduler.complete(id).map_err(EngineCheckError::Schedule)?;
                }
            }
            if self.scheduler.ready_count() == 0 { break; }
        }
        self.claimed.truncate(kept);
        self.scheduler.check_progress().map_err(EngineCheckError::Schedule)?;
        Ok(())
    }

    pub(super) fn preferred(&self) -> Option<Stage> {
        self.claimed.iter().filter_map(|&id| {
            let row = &self.tasks.rows[id.0 as usize];
            (row.stage != Stage::Names).then_some((
                self.scheduler.is_reachable(id),
                row.bytes + row.longest_body,
                core::cmp::Reverse(id),
                row.stage,
            ))
        }).max().map(|(_, _, _, stage)| stage)
    }

    pub(super) fn ready(&self, name: Name) -> bool {
        // Made rows admitted during engine revalidation are absent from the input plan.
        self.tasks.ids.get(&name).is_none_or(|id| self.tasks.rows[id.0 as usize].order.is_some())
    }

    pub(super) fn reachable(&self, name: Name) -> bool {
        self.selective && self.tasks.ids.get(&name).is_some_and(|&id| self.scheduler.is_reachable(id))
    }

    pub(super) fn name_rank(&self, name: Name) -> Option<u64> {
        let id = self.tasks.ids.get(&name)?;
        // The pipeline may settle standing names inside its first admit(). Delayed
        // scopes still get the demand bit and retain their measured preparse priority.
        let priority = self.tasks.rows[id.0 as usize].order.map_or(0, |order| u32::MAX - order);
        let reachable = self.selective && self.scheduler.is_reachable(*id);
        Some((u64::from(reachable) << 63) | u64::from(priority))
    }
}
