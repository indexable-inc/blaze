//! Pure-Blaze embedded SQL database engine directly over raw 4 KiB [`bstd::storage::BlockDriver`]
//! pages — zero `libsqlite3-sys`, zero C FFI, zero second SQL parser.
//!
//! Reuses [`blaze_sql`] directly for lexing, parsing, and schema type-checking
//! ([`blaze_sql::Checked`]), backed by a power-loss-safe Copy-on-Write (CoW) 4 KiB pager,
//! BLAKE3-verified 4 KiB B+Trees, a persistent schema/index catalog, a cost-aware physical query
//! planner, and a strict typed SQL executor. Format v2 binds each page reference to its block
//! address, transaction generation, and BLAKE3 tag. Tree pages are verified on traversal.
//!
//! Strictly `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, single-owner `&mut`
//! actor-native (zero `Arc<Mutex>`).

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod btree;
pub mod catalog;
pub mod error;
pub mod exec;
pub mod pager;
pub mod plan;
pub mod record;

#[cfg(test)]
mod tests;

#[cfg(test)]
#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: unexpected success {value:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}

use core::alloc::Allocator;

use blaze_own::planted::{NoPlant, Planted};
use blaze_sql::Checked;
use blaze_sql::ast::Statement;
use blaze_sql::schema::{Schema, Table};
use bstd::storage::BlockDriver;
use bstd::safety::ScopeGuard;

pub use crate::catalog::{Catalog, CatalogColumn, CatalogIndex, CatalogTable};
pub use crate::error::DbError;
pub use crate::exec::{NullsOrder, ParamBind, ParamValue, ResultSet, Row};
pub use crate::pager::{
    BlockIoDriver, DEFAULT_CACHE_SLOTS, DriverRef, MAX_BITMAP_BLOCKS, MIN_VOLUME_BLOCKS, PageRef,
    Pager, PagerCommitPhase, PagerPlant, PagerStats, PreparedPagerCommit, ReadOnlySnapshot,
    SUPERBLOCK_MAGIC, SUPERBLOCK_VERSION, SnapId, Superblock, TimeTravelVolume, TxState,
};
pub use crate::plan::{AccessKind, ExecStats, JoinStrategy, QueryPlan};
pub use crate::record::{MAX_KEY_BYTES, MAX_ROW_BYTES, ROW_MAGIC, Value};

/// Single-owner embedded SQL database directly over raw 4 KiB [`BlockDriver`] blocks.
pub struct Database<D: BlockDriver, A: Allocator + Copy> {
    pager: Pager<D, A>,
    catalog: Catalog<A>,
    // Owned from begin through the superblock sync. Neither rollback nor
    // publication may allocate, even if the allocator is already exhausted.
    rollback_catalog: Option<Catalog<A>>,
    alloc: A,
}

impl<D: BlockDriver, A: Allocator + Copy> Database<D, A> {
    /// Formats a fresh volume and opens a new empty database at `txg = 1`.
    pub fn create(driver: D, alloc: A) -> Result<Self, DbError> {
        Self::create_with_cache(driver, DEFAULT_CACHE_SLOTS, alloc)
    }

    /// Formats a fresh volume with a custom bounded clock cache slot count.
    pub fn create_with_cache(
        driver: D,
        cache_slots: usize,
        alloc: A,
    ) -> Result<Self, DbError> {
        let pager = Pager::format_with_cache(driver, cache_slots, alloc)?;
        let catalog = Catalog::empty(alloc);
        Ok(Self { pager, catalog, rollback_catalog: None, alloc })
    }

    /// Opens an existing formatted database, recovering the highest valid alternating superblock
    /// and loading its persisted catalog.
    pub fn open(driver: D, alloc: A) -> Result<Self, DbError> {
        Self::open_with_options(driver, false, DEFAULT_CACHE_SLOTS, alloc)
    }

    /// Opens an existing formatted database in read-only mode (ideal for historical
    /// [`ReadOnlySnapshot`] SQL time-travel queries!).
    pub fn open_readonly(driver: D, alloc: A) -> Result<Self, DbError> {
        Self::open_with_options(driver, true, DEFAULT_CACHE_SLOTS, alloc)
    }

    /// Opens an existing database with custom read-only flag and clock cache slot count.
    pub fn open_with_options(
        driver: D,
        read_only: bool,
        cache_slots: usize,
        alloc: A,
    ) -> Result<Self, DbError> {
        let mut pager = Pager::open_with_cache(driver, read_only, cache_slots, alloc)?;
        let cat_root = pager.catalog_root_pba();
        let catalog = Catalog::load(&mut pager, cat_root, alloc)?;
        Ok(Self { pager, catalog, rollback_catalog: None, alloc })
    }

    /// Opens an existing formatted database, or formats a verified all-zero uninitialized volume.
    ///
    /// Never overwrites a non-zero corrupt volume: propagates superblock corruption errors loudly.
    pub fn open_or_create(driver: D, alloc: A) -> Result<Self, DbError> {
        if Pager::<D, A>::is_uninitialized(&driver)? {
            Self::create(driver, alloc)
        } else {
            Self::open(driver, alloc)
        }
    }

    /// Current committed transaction generation (`txg`).
    #[inline]
    #[must_use]
    pub const fn txg(&self) -> u64 {
        self.pager.committed_txg()
    }

    /// Current committed schema hash from the superblock.
    #[inline]
    #[must_use]
    pub fn schema_hash(&self) -> [u8; 32] {
        self.pager.committed_superblock().schema_hash
    }

    /// Borrows the effective catalog (tentative while active, committed otherwise).
    #[inline]
    #[must_use]
    pub const fn catalog(&self) -> &Catalog<A> {
        match &self.rollback_catalog {
            Some(saved) if !self.pager.is_in_tx() => saved,
            Some(_) | None => &self.catalog,
        }
    }

    /// Returns pager I/O and cache statistics.
    #[inline]
    #[must_use]
    pub const fn pager_stats(&self) -> PagerStats {
        self.pager.stats()
    }

    /// Borrows the underlying block driver.
    #[inline]
    #[must_use]
    pub const fn driver(&self) -> &D {
        self.pager.driver()
    }

    /// Mutably borrows the underlying block driver (primarily for DST fault injection).
    /// During a prepared commit this invalidates the plan and requires reopening the database.
    #[inline]
    pub fn driver_mut(&mut self) -> &mut D {
        self.pager.driver_mut()
    }

    /// Consumes the database and returns its underlying block driver.
    #[inline]
    pub fn into_driver(self) -> D {
        self.pager.into_driver()
    }

    /// Verifies that the persisted catalog matches `schema` strictly.
    pub fn verify_schema(&self, schema: &Schema<'_>) -> Result<(), DbError> {
        self.pager.require_readable()?;
        self.catalog.verify_schema(schema)
    }

    /// Registers a single table from [`blaze_sql::schema::Table`] and commits atomically.
    pub fn create_table(&mut self, table: &Table<'_>) -> Result<(), DbError> {
        let mut tx = self.begin()?;
        tx.create_table(table)?;
        tx.commit().map(|_| ())
    }

    /// Registers every table in `schema` and commits atomically.
    pub fn create_schema(&mut self, schema: &Schema<'_>) -> Result<(), DbError> {
        self.with_auto_tx(|db| {
            db.catalog.create_schema(schema, db.alloc)?;
            let old_root = db.pager.catalog_root_pba();
            db.catalog.save(&mut db.pager, old_root)?;
            Ok(())
        })
    }

    /// Creates and backfills a secondary index on `table_name(column_name)`, committing atomically.
    pub fn create_index(
        &mut self,
        index_name: &str,
        table_name: &str,
        column_name: &str,
        unique: bool,
    ) -> Result<(), DbError> {
        let mut tx = self.begin()?;
        tx.create_index(index_name, table_name, column_name, unique)?;
        tx.commit().map(|_| ())
    }

    /// Executes a pre-checked [`blaze_sql::Checked`] statement directly (zero re-parsing!).
    ///
    /// Read-only `SELECT` statements run directly against the current committed snapshot without
    /// opening a write transaction (so `open_readonly` / `TimeTravelVolume` snapshots work!).
    /// Mutating `INSERT`/`UPDATE`/`DELETE` statements auto-commit in an atomic CoW transaction.
    pub fn execute_checked<B: Allocator>(
        &mut self,
        checked: &Checked<'_, B>,
        params: &[ParamBind<'_>],
    ) -> Result<ResultSet<A>, DbError> {
        self.pager.require_readable()?;
        match checked.statement() {
            Statement::Select(_) => {
                exec::execute_statement(&mut self.pager, &mut self.catalog, checked, params)
            }
            Statement::Insert(_) | Statement::Update(_) | Statement::Delete(_) => {
                self.with_auto_tx(|db| {
                    exec::execute_statement(&mut db.pager, &mut db.catalog, checked, params)
                })
            }
        }
    }

    /// Convenience helper: parses and type-checks `sql` via [`blaze_sql::check`] against `schema`,
    /// then executes the resulting [`Checked`] statement.
    pub fn query_sql(
        &mut self,
        schema: &Schema<'_>,
        sql: &str,
        params: &[ParamBind<'_>],
    ) -> Result<ResultSet<A>, DbError> {
        self.pager.require_readable()?;
        let checked = check_sql(schema, sql, self.alloc)?;
        self.execute_checked(&checked, params)
    }

    /// Begins an explicit multi-statement CoW transaction.
    ///
    /// Dropping the returned [`Tx`] without calling [`Tx::commit`] automatically rolls back all
    /// uncommitted writes and catalog edits!
    pub fn begin(&mut self) -> Result<Tx<'_, D, A>, DbError> {
        self.begin_raw()?;
        Ok(Tx { db: self })
    }

    /// Low-level transaction start (paired with [`Self::commit_planted`] / [`Self::prepare_commit`]
    /// for step-by-step crash DST).
    pub fn begin_raw(&mut self) -> Result<(), DbError> {
        self.pager.begin_tx()?;
        let pager = ScopeGuard::new(&mut self.pager, |pager| {
            pager.rollback_if_possible();
        });
        self.rollback_catalog = Some(self.catalog.try_clone_in(self.alloc)?);
        pager.defuse();
        Ok(())
    }

    /// Executes a checked statement inside an already-active raw transaction without committing.
    /// Failed writes abort the entire transaction, including earlier statements.
    pub fn execute_in_raw_tx<B: Allocator>(
        &mut self,
        checked: &Checked<'_, B>,
        params: &[ParamBind<'_>],
    ) -> Result<ResultSet<A>, DbError> {
        self.pager.require_active()?;
        let result = exec::execute_statement(&mut self.pager, &mut self.catalog, checked, params);
        if result.is_err() && !matches!(checked.statement(), Statement::Select(_)) {
            self.rollback_raw()?;
        }
        result
    }

    /// Convenience SQL execution inside an active raw transaction without committing.
    pub fn query_sql_in_raw_tx(
        &mut self,
        schema: &Schema<'_>,
        sql: &str,
        params: &[ParamBind<'_>],
    ) -> Result<ResultSet<A>, DbError> {
        self.pager.require_active()?;
        let checked = check_sql(schema, sql, self.alloc)?;
        self.execute_in_raw_tx(&checked, params)
    }

    /// Prepares the active raw transaction for step-by-step crash DST commit execution.
    pub fn prepare_commit(&mut self) -> Result<&PreparedPagerCommit<A>, DbError> {
        self.pager.prepare_commit()
    }

    /// Advances a prepared commit by one phase through the [`Planted<PagerPlant>`] seam.
    pub fn step_commit_phase<P: Planted<PagerPlant>>(
        &mut self,
        plant: P,
    ) -> Result<PagerCommitPhase, DbError> {
        // Trim can fail only on the step after TrimRetired has published this catalog.
        let phase = self.pager.step_commit_phase(plant)?;
        match phase {
            PagerCommitPhase::WriteDataPages
            | PagerCommitPhase::SyncDataBarrier
            | PagerCommitPhase::WriteSuperblock
            | PagerCommitPhase::SyncSuperblock => {}
            PagerCommitPhase::TrimRetired | PagerCommitPhase::Done => {
                self.rollback_catalog = None;
            }
        }
        Ok(phase)
    }

    /// Commits the active raw transaction through the [`Planted<PagerPlant>`] seam.
    pub fn commit_planted<P: Planted<PagerPlant>>(&mut self, plant: P) -> Result<u64, DbError> {
        let result = self.pager.commit_tx_planted(plant);
        if let Ok(_) | Err(DbError::CommittedWithTrimError { .. }) = result {
            self.rollback_catalog = None;
        }
        result
    }

    /// Rolls back the active raw transaction and restores the committed catalog.
    pub fn rollback_raw(&mut self) -> Result<(), DbError> {
        self.pager.rollback_tx()?;
        self.restore_catalog();
        Ok(())
    }

    fn rollback_if_possible(&mut self) {
        if self.pager.rollback_if_possible() {
            self.restore_catalog();
        }
    }

    fn restore_catalog(&mut self) {
        if let Some(saved) = self.rollback_catalog.take() {
            self.catalog = saved;
        }
    }

    fn with_auto_tx<R>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<R, DbError>,
    ) -> Result<R, DbError> {
        self.begin_raw()?;
        let mut db = ScopeGuard::new(self, Self::rollback_if_possible);
        let result = f(&mut **db)?;
        db.commit_planted(NoPlant)?;
        db.defuse();
        Ok(result)
    }
}

/// Explicit CoW database transaction borrowing [`Database`].
///
/// A failed mutation aborts the transaction. Subsequent writes and commit return
/// [`DbError::NoActiveTransaction`]. Automatically rolls back on [`Drop`] if neither [`Tx::commit`] nor [`Tx::rollback`] was called.
pub struct Tx<'a, D: BlockDriver, A: Allocator + Copy> {
    db: &'a mut Database<D, A>,
}

impl<D: BlockDriver, A: Allocator + Copy> Tx<'_, D, A> {
    /// Executes a pre-checked [`blaze_sql::Checked`] statement inside this transaction.
    pub fn execute_checked<B: Allocator>(
        &mut self,
        checked: &Checked<'_, B>,
        params: &[ParamBind<'_>],
    ) -> Result<ResultSet<A>, DbError> {
        self.db.execute_in_raw_tx(checked, params)
    }

    /// Parses, type-checks, and executes `sql` inside this transaction.
    pub fn query_sql(
        &mut self,
        schema: &Schema<'_>,
        sql: &str,
        params: &[ParamBind<'_>],
    ) -> Result<ResultSet<A>, DbError> {
        self.db.query_sql_in_raw_tx(schema, sql, params)
    }

    /// Creates a table inside this transaction (durable only upon [`Tx::commit`]).
    ///
    /// Failure aborts the transaction, including earlier statements.
    pub fn create_table(&mut self, table: &Table<'_>) -> Result<(), DbError> {
        self.db.pager.require_active()?;
        let res = (|| {
            self.db.catalog.create_table(table, self.db.alloc)?;
            let old_root = self.db.pager.catalog_root_pba();
            self.db.catalog.save(&mut self.db.pager, old_root)?;
            Ok(())
        })();
        if res.is_err() {
            self.db.rollback_raw()?;
        }
        res
    }

    /// Creates and backfills a secondary index inside this transaction.
    ///
    /// Failure aborts the transaction, including earlier statements.
    pub fn create_index(
        &mut self,
        index_name: &str,
        table_name: &str,
        column_name: &str,
        unique: bool,
    ) -> Result<(), DbError> {
        self.db.pager.require_active()?;
        let res = (|| {
            let idx_id = self.db.catalog.create_index(
                index_name,
                table_name,
                column_name,
                unique,
                self.db.alloc,
            )?;
            exec::backfill_index(&mut self.db.pager, &mut self.db.catalog, idx_id)?;
            let old_root = self.db.pager.catalog_root_pba();
            self.db.catalog.save(&mut self.db.pager, old_root)?;
            Ok(())
        })();
        if res.is_err() {
            self.db.rollback_raw()?;
        }
        res
    }

    /// Atomically commits this transaction with full 2-phase durability barriers.
    ///
    /// [`DbError::CommittedWithTrimError`] means the writes are durable. Do not replay them.
    /// If superblock publication failed, reopen the database to determine the outcome.
    pub fn commit(self) -> Result<u64, DbError> {
        self.commit_planted(NoPlant)
    }

    /// Atomically commits this transaction through the [`Planted<PagerPlant>`] seam.
    pub fn commit_planted<P: Planted<PagerPlant>>(self, plant: P) -> Result<u64, DbError> {
        self.db.commit_planted(plant)
    }

    /// Explicitly rolls back all uncommitted mutations in O(dirty_pages).
    pub fn rollback(self) -> Result<(), DbError> {
        self.db.rollback_raw()
    }
}

impl<D: BlockDriver, A: Allocator + Copy> Drop for Tx<'_, D, A> {
    fn drop(&mut self) {
        self.db.rollback_if_possible();
    }
}

/// Maps [`blaze_sql::check`] into our typed lossless [`DbError`].
fn check_sql<'s, A: Allocator + Copy>(
    schema: &Schema<'s>,
    sql: &'s str,
    alloc: A,
) -> Result<Checked<'s, A>, DbError> {
    blaze_sql::check(schema, sql, alloc).map_err(|err| match err {
        blaze_sql::Error::Syntax(s) => DbError::SqlSyntax { start: s.span.start, end: s.span.end },
        blaze_sql::Error::Type(t) => DbError::SqlType { start: t.span.start, end: t.span.end },
    })
}
