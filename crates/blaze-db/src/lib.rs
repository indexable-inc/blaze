//! Pure-Blaze embedded SQL database engine directly over raw 4 KiB [`bstd::storage::BlockDriver`]
//! pages — zero `libsqlite3-sys`, zero C FFI, zero second SQL parser.
//!
//! Reuses [`blaze_sql`] directly for lexing, parsing, and schema type-checking
//! ([`blaze_sql::Checked`]), backed by a power-loss-safe Copy-on-Write (CoW) 4 KiB pager,
//! BLAKE3-verified 4 KiB B+Trees, a persistent schema/index catalog, a cost-aware physical query
//! planner, and a strict typed SQL executor.
//!
//! Strictly `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, single-owner `&mut`
//! actor-native (zero `Arc<Mutex>`), and zero `as` casts.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod btree;
pub mod catalog;
pub mod error;
pub mod exec;
pub mod pager;
pub mod plan;
pub mod record;

#[cfg(test)]
mod tests;

use core::alloc::Allocator;

use blaze_own::planted::{NoPlant, Planted};
use blaze_sql::Checked;
use blaze_sql::ast::Statement;
use blaze_sql::schema::{Schema, Table};
use bstd::storage::BlockDriver;

pub use crate::catalog::{Catalog, CatalogColumn, CatalogIndex, CatalogTable};
pub use crate::error::DbError;
pub use crate::exec::{NullsOrder, ParamBind, ParamValue, ResultSet, Row};
pub use crate::pager::{
    BlockIoAdapter, DEFAULT_CACHE_SLOTS, DriverRef, MAX_BITMAP_BLOCKS, MIN_VOLUME_BLOCKS, Pager,
    PagerCommitPhase, PagerPlant, PagerStats, PreparedPagerCommit, SUPERBLOCK_MAGIC,
    SUPERBLOCK_VERSION, SnapshotBlockView, SnapshotId, Superblock, TimeTravelVolume,
};
pub use crate::plan::{AccessKind, ExecStats, JoinStrategy, QueryPlan};
pub use crate::record::{MAX_KEY_BYTES, MAX_ROW_BYTES, ROW_MAGIC, Value};

/// Single-owner embedded SQL database directly over raw 4 KiB [`BlockDriver`] blocks.
pub struct Database<D: BlockDriver, A: Allocator + Copy> {
    pager: Pager<D, A>,
    catalog: Catalog<A>,
    committed_catalog: Catalog<A>,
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
        let committed_catalog = Catalog::empty(alloc);
        Ok(Self { pager, catalog, committed_catalog, alloc })
    }

    /// Opens an existing formatted database, recovering the highest valid alternating superblock
    /// and loading its persisted catalog.
    pub fn open(driver: D, alloc: A) -> Result<Self, DbError> {
        Self::open_with_options(driver, false, DEFAULT_CACHE_SLOTS, alloc)
    }

    /// Opens an existing formatted database in read-only mode (ideal for historical
    /// [`SnapshotBlockView`] SQL time-travel queries!).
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
        let committed_catalog = catalog.clone_in(alloc);
        Ok(Self { pager, catalog, committed_catalog, alloc })
    }

    /// Opens an existing formatted database, or formats a verified all-zero uninitialized volume.
    ///
    /// Never overwrites a non-zero corrupt volume: propagates superblock corruption errors loudly.
    pub fn open_or_create(driver: D, alloc: A) -> Result<Self, DbError> {
        if Pager::is_uninitialized(&driver)? {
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
        self.pager.schema_hash()
    }

    /// Borrows the current persisted catalog.
    #[inline]
    #[must_use]
    pub const fn catalog(&self) -> &Catalog<A> {
        &self.catalog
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
        self.catalog.verify_schema(schema)
    }

    /// Registers a single table from [`blaze_sql::schema::Table`] and commits atomically.
    pub fn create_table(&mut self, table: &Table<'_>) -> Result<(), DbError> {
        self.with_auto_tx(|db| {
            let _ = db.catalog.create_table(table, db.alloc)?;
            let old_root = db.pager.catalog_root_pba();
            let _ = db.catalog.save(&mut db.pager, old_root)?;
            Ok(())
        })
    }

    /// Registers every table in `schema` and commits atomically.
    pub fn create_schema(&mut self, schema: &Schema<'_>) -> Result<(), DbError> {
        self.with_auto_tx(|db| {
            db.catalog.create_schema(schema, db.alloc)?;
            let old_root = db.pager.catalog_root_pba();
            let _ = db.catalog.save(&mut db.pager, old_root)?;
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
        self.with_auto_tx(|db| {
            let idx_id = db.catalog.create_index(
                index_name,
                table_name,
                column_name,
                unique,
                db.alloc,
            )?;
            exec::backfill_index(&mut db.pager, &mut db.catalog, idx_id)?;
            let old_root = db.pager.catalog_root_pba();
            let _ = db.catalog.save(&mut db.pager, old_root)?;
            Ok(())
        })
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
        match checked.statement() {
            Statement::Select(_) => {
                exec::execute_checked(&mut self.pager, &mut self.catalog, checked, params)
            }
            Statement::Insert(_) | Statement::Update(_) | Statement::Delete(_) => {
                self.with_auto_tx(|db| {
                    exec::execute_checked(&mut db.pager, &mut db.catalog, checked, params)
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
        let checked = check_sql(schema, sql, self.alloc)?;
        self.execute_checked(&checked, params)
    }

    /// Begins an explicit multi-statement CoW transaction.
    ///
    /// Dropping the returned [`Tx`] without calling [`Tx::commit`] automatically rolls back all
    /// uncommitted writes and catalog edits!
    pub fn begin(&mut self) -> Result<Tx<'_, D, A>, DbError> {
        self.begin_raw()?;
        Ok(Tx { db: self, active: true })
    }

    /// Low-level transaction start (paired with [`Self::commit_planted`] / [`Self::prepare_commit`]
    /// for step-by-step crash DST).
    pub fn begin_raw(&mut self) -> Result<(), DbError> {
        self.pager.begin_tx()?;
        self.committed_catalog = self.catalog.clone_in(self.alloc);
        Ok(())
    }

    /// Executes a checked statement inside an already-active raw transaction without committing.
    pub fn execute_in_raw_tx<B: Allocator>(
        &mut self,
        checked: &Checked<'_, B>,
        params: &[ParamBind<'_>],
    ) -> Result<ResultSet<A>, DbError> {
        if !self.pager.is_in_tx() {
            return Err(DbError::NoActiveTransaction);
        }
        exec::execute_checked(&mut self.pager, &mut self.catalog, checked, params)
    }

    /// Convenience SQL execution inside an active raw transaction without committing.
    pub fn query_sql_in_raw_tx(
        &mut self,
        schema: &Schema<'_>,
        sql: &str,
        params: &[ParamBind<'_>],
    ) -> Result<ResultSet<A>, DbError> {
        let checked = check_sql(schema, sql, self.alloc)?;
        self.execute_in_raw_tx(&checked, params)
    }

    /// Prepares the active raw transaction for step-by-step crash DST commit execution.
    pub fn prepare_commit(&mut self) -> Result<PreparedPagerCommit<A>, DbError> {
        self.pager.prepare_commit()
    }

    /// Advances a prepared commit by one phase through the [`Planted<PagerPlant>`] seam.
    pub fn step_commit_phase<P: Planted<PagerPlant>>(
        &mut self,
        prepared: &mut PreparedPagerCommit<A>,
        plant: P,
    ) -> Result<PagerCommitPhase, DbError> {
        let phase = self.pager.step_commit_phase(prepared, plant)?;
        if phase == PagerCommitPhase::Done {
            self.committed_catalog = self.catalog.clone_in(self.alloc);
        }
        Ok(phase)
    }

    /// Commits the active raw transaction through the [`Planted<PagerPlant>`] seam.
    pub fn commit_planted<P: Planted<PagerPlant>>(&mut self, plant: P) -> Result<u64, DbError> {
        let txg = self.pager.commit_tx_planted(plant)?;
        self.committed_catalog = self.catalog.clone_in(self.alloc);
        Ok(txg)
    }

    /// Rolls back the active raw transaction and restores the committed catalog.
    pub fn rollback_raw(&mut self) -> Result<(), DbError> {
        self.pager.rollback_tx()?;
        self.catalog = self.committed_catalog.clone_in(self.alloc);
        Ok(())
    }

    fn with_auto_tx<R>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<R, DbError>,
    ) -> Result<R, DbError> {
        self.begin_raw()?;
        match f(self) {
            Ok(res) => match self.commit_planted(NoPlant) {
                Ok(_) => Ok(res),
                Err(err) => {
                    if self.pager.is_in_tx() {
                        let _ = self.rollback_raw();
                    }
                    Err(err)
                }
            },
            Err(err) => {
                let _ = self.rollback_raw();
                Err(err)
            }
        }
    }
}

/// Explicit CoW database transaction borrowing [`Database`].
///
/// Automatically rolls back on [`Drop`] if neither [`Tx::commit`] nor [`Tx::rollback`] was called.
pub struct Tx<'a, D: BlockDriver, A: Allocator + Copy> {
    db: &'a mut Database<D, A>,
    active: bool,
}

impl<D: BlockDriver, A: Allocator + Copy> Tx<'_, D, A> {
    /// Executes a pre-checked [`blaze_sql::Checked`] statement inside this transaction.
    pub fn execute_checked<B: Allocator>(
        &mut self,
        checked: &Checked<'_, B>,
        params: &[ParamBind<'_>],
    ) -> Result<ResultSet<A>, DbError> {
        if !self.active {
            return Err(DbError::NoActiveTransaction);
        }
        self.db.execute_in_raw_tx(checked, params)
    }

    /// Parses, type-checks, and executes `sql` inside this transaction.
    pub fn query_sql(
        &mut self,
        schema: &Schema<'_>,
        sql: &str,
        params: &[ParamBind<'_>],
    ) -> Result<ResultSet<A>, DbError> {
        if !self.active {
            return Err(DbError::NoActiveTransaction);
        }
        self.db.query_sql_in_raw_tx(schema, sql, params)
    }

    /// Creates a table inside this transaction (durable only upon [`Tx::commit`]).
    ///
    /// Restores the in-memory catalog if persisting the updated catalog page fails.
    pub fn create_table(&mut self, table: &Table<'_>) -> Result<(), DbError> {
        if !self.active {
            return Err(DbError::NoActiveTransaction);
        }
        let prev_catalog = self.db.catalog.clone_in(self.db.alloc);
        let res = (|| {
            let _ = self.db.catalog.create_table(table, self.db.alloc)?;
            let old_root = self.db.pager.catalog_root_pba();
            let _ = self.db.catalog.save(&mut self.db.pager, old_root)?;
            Ok(())
        })();
        if res.is_err() {
            self.db.catalog = prev_catalog;
        }
        res
    }

    /// Creates and backfills a secondary index inside this transaction.
    ///
    /// Restores the in-memory catalog if backfill or catalog persistence fails.
    pub fn create_index(
        &mut self,
        index_name: &str,
        table_name: &str,
        column_name: &str,
        unique: bool,
    ) -> Result<(), DbError> {
        if !self.active {
            return Err(DbError::NoActiveTransaction);
        }
        let prev_catalog = self.db.catalog.clone_in(self.db.alloc);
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
            let _ = self.db.catalog.save(&mut self.db.pager, old_root)?;
            Ok(())
        })();
        if res.is_err() {
            self.db.catalog = prev_catalog;
        }
        res
    }

    /// Atomically commits this transaction with full 2-phase durability barriers.
    pub fn commit(self) -> Result<u64, DbError> {
        self.commit_planted(NoPlant)
    }

    /// Atomically commits this transaction through the [`Planted<PagerPlant>`] seam.
    pub fn commit_planted<P: Planted<PagerPlant>>(mut self, plant: P) -> Result<u64, DbError> {
        if !self.active {
            return Err(DbError::NoActiveTransaction);
        }
        match self.db.commit_planted(plant) {
            Ok(txg) => {
                self.active = false;
                Ok(txg)
            }
            Err(err) => {
                if self.db.pager.is_in_tx() {
                    let _ = self.db.rollback_raw();
                }
                self.active = false;
                Err(err)
            }
        }
    }

    /// Explicitly rolls back all uncommitted mutations in O(dirty_pages).
    pub fn rollback(mut self) -> Result<(), DbError> {
        if !self.active {
            return Err(DbError::NoActiveTransaction);
        }
        self.active = false;
        self.db.rollback_raw()
    }
}

impl<D: BlockDriver, A: Allocator + Copy> Drop for Tx<'_, D, A> {
    fn drop(&mut self) {
        if self.active {
            self.active = false;
            let _ = self.db.rollback_raw();
        }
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
