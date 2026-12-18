//! Persistent Schema & Index Catalog stored in BLAKE3-verified CoW 4 KiB pages.
//!
//! Persists every table's schema (matching [`blaze_sql::schema::Schema`]), primary B+Tree root
//! reference, auto-increment `next_rowid` counter, and all secondary index definitions and roots.
//! Supports authenticated page chains for large schemas and computes a canonical BLAKE3
//! `schema_hash` recorded in the pager superblock.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::str;

use blaze_int::Int;
use blaze_own::{Alloc, Erased, String, cap};
use blaze_sql::desc::Storage;
use blaze_sql::schema::{Schema, Table};
use bstd::digest::Blake3;
use bstd::storage::{BLOCK_SIZE, Block4K, BlockDriver};

use crate::error::DbError;
use crate::pager::{BITMAP_DATA_BYTES, PageRef, Pager, bitmap_is_set, set_bitmap_bit};

const CATALOG_PAGE_MAGIC: [u8; 8] = *b"BZCT02\0\0";
const CATALOG_TRAILER_MAGIC: [u8; 8] = *b"20TCZB\0\0";
const CATALOG_HASH_DOMAIN: &[u8; 32] = b"blaze-db.catalog_page.v2\0\0\0\0\0\0\0\0";
const SCHEMA_HASH_DOMAIN: &[u8; 32] = b"blaze-db.schema_hash.v1\0\0\0\0\0\0\0\0\0";

// Catalog page layout:
// 0..8:   magic ("BZCT02\0\0")
// 8..16:  pba_self: u64
// 16..24: txg: u64
// 24..32: blake3_tag: u64
// 32..56: next: PageRef (EMPTY terminates the chain)
// 56..60: chunk_len: u32
// 60..4080: payload bytes (4020 bytes per page)
// 4080..4088: trailer_magic ("20TCZB\0\0")
// 4088..4096: trailer_tag: u64 (mirror of blake3_tag)
const CAT_LENGTH_OFFSET: usize = 32 + PageRef::LEN;
const CAT_HEADER_LEN: usize = CAT_LENGTH_OFFSET + 4;
const CAT_TRAILER_LEN: usize = 16;
const CAT_CHUNK_CAP: usize = BLOCK_SIZE - CAT_HEADER_LEN - CAT_TRAILER_LEN;

const CAT_STREAM_MAGIC: [u8; 6] = *b"BZSC02";
const MAX_CATALOG_PAGES: usize = 1024;

/// Owned column descriptor persisted in the catalog.
#[derive(Debug)]
pub struct CatalogColumn<A: Allocator> {
    pub name: String<A>,
    pub storage: Storage,
    pub nullable: bool,
    pub primary_key: bool,
}

impl<A: Allocator + Copy> CatalogColumn<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> CatalogColumn<B> {
        CatalogColumn {
            name: String::from_str_in(self.name.as_str(), alloc),
            storage: self.storage,
            nullable: self.nullable,
            primary_key: self.primary_key,
        }
    }
}

/// Owned table descriptor persisted in the catalog.
#[derive(Debug)]
pub struct CatalogTable<A: Allocator> {
    // The name and column backing storage are built with the same allocator.
    pub(crate) name: String<A>,
    pub(crate) columns: cap::Vec<CatalogColumn<A>>,
    pub root_pba: PageRef,
    pub next_rowid: i64,
    pub pk_col_index: Option<u32>,
}

impl<A: Allocator> Drop for CatalogTable<A> {
    fn drop(&mut self) {
        let heap = Erased::new(self.name.allocator());
        with (alloc = heap.handle()) { self.columns.clear_and_free(); }
    }
}

impl<A: Allocator + Copy> CatalogTable<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> CatalogTable<B> {
        let mut table = CatalogTable {
            name: String::from_str_in(self.name.as_str(), alloc),
            columns: cap::Vec::new(),
            root_pba: self.root_pba,
            next_rowid: self.next_rowid,
            pk_col_index: self.pk_col_index,
        };
        let heap = Erased::new(alloc);
        with (alloc = heap.handle()) { table.columns.reserve_exact(self.columns.len()); }
        for c in self.columns.as_slice() {
            let column = c.clone_in(alloc);
            with (alloc = heap.handle()) { table.columns.push(column); }
        }
        table
    }

    /// Finds a column by ASCII case-insensitive name, returning `(column_index, &CatalogColumn)`.
    #[must_use]
    pub fn find_column(&self, name: &str) -> Option<(usize, &CatalogColumn<A>)> {
        self.columns
            .as_slice()
            .iter()
            .enumerate()
            .find(|(_, c)| c.name.as_str().eq_ignore_ascii_case(name))
    }
}

/// Owned secondary index descriptor persisted in the catalog.
#[derive(Debug)]
pub struct CatalogIndex<A: Allocator> {
    pub name: String<A>,
    pub table_name: String<A>,
    pub column_index: u32,
    pub unique: bool,
    pub root_pba: PageRef,
}

impl<A: Allocator + Copy> CatalogIndex<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> CatalogIndex<B> {
        CatalogIndex {
            name: String::from_str_in(self.name.as_str(), alloc),
            table_name: String::from_str_in(self.table_name.as_str(), alloc),
            column_index: self.column_index,
            unique: self.unique,
            root_pba: self.root_pba,
        }
    }
}

/// Persistent database catalog holding all table schemas, root references, and secondary indexes.
#[derive(Debug)]
pub struct Catalog<A: Allocator> {
    alloc: A,
    pub(crate) tables: cap::Vec<CatalogTable<A>>,
    pub(crate) indexes: cap::Vec<CatalogIndex<A>>,
}

impl<A: Allocator> Drop for Catalog<A> {
    fn drop(&mut self) {
        let heap = Erased::new(&self.alloc);
        with (alloc = heap.handle()) {
            self.indexes.clear_and_free();
            self.tables.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> Catalog<A> {
    /// Creates an empty catalog.
    #[must_use]
    pub fn empty(alloc: A) -> Self {
        Self { alloc, tables: cap::Vec::new(), indexes: cap::Vec::new() }
    }

    /// Prepare a detached rollback snapshot before exposing a write transaction.
    /// Every partial table owns its column buffer even if a name allocation fails.
    pub(crate) fn try_clone_in(&self, owner: A) -> Result<Self, DbError> {
        let mut catalog = Self::empty(owner);
        let heap = Erased::new(owner);
        with (alloc = heap.handle()) {
            catalog.tables.try_reserve_exact(self.tables.len())?;
            catalog.indexes.try_reserve_exact(self.indexes.len())?;
            for source in self.tables.as_slice() {
                let mut table = CatalogTable {
                    name: source.name.try_clone_in(owner)?,
                    columns: cap::Vec::new(),
                    root_pba: source.root_pba,
                    next_rowid: source.next_rowid,
                    pk_col_index: source.pk_col_index,
                };
                table.columns.try_reserve_exact(source.columns.len())?;
                for column in source.columns.as_slice() {
                    table.columns.try_push(CatalogColumn {
                        name: column.name.try_clone_in(owner)?,
                        storage: column.storage,
                        nullable: column.nullable,
                        primary_key: column.primary_key,
                    })?;
                }
                catalog.tables.try_push(table)?;
            }
            for index in self.indexes.as_slice() {
                catalog.indexes.try_push(CatalogIndex {
                    name: index.name.try_clone_in(owner)?,
                    table_name: index.table_name.try_clone_in(owner)?,
                    column_index: index.column_index,
                    unique: index.unique,
                    root_pba: index.root_pba,
                })?;
            }
        }
        Ok(catalog)
    }

    /// Deep-clones this catalog into the supplied allocator.
    #[must_use]
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> Catalog<B> {
        let mut catalog = Catalog::empty(alloc);
        let heap = Erased::new(alloc);
        with (alloc = heap.handle()) {
            catalog.tables.reserve_exact(self.tables.len());
            for t in self.tables.as_slice() {
                catalog.tables.push(t.clone_in(catalog.alloc));
            }
            catalog.indexes.reserve_exact(self.indexes.len());
            for ix in self.indexes.as_slice() {
                catalog.indexes.push(ix.clone_in(catalog.alloc));
            }
        }
        catalog
    }

    /// Finds a table index and reference by ASCII case-insensitive name.
    #[must_use]
    pub fn find_table(&self, name: &str) -> Option<(usize, &CatalogTable<A>)> {
        self.tables
            .as_slice()
            .iter()
            .enumerate()
            .find(|(_, t)| t.name.as_str().eq_ignore_ascii_case(name))
    }

    /// Finds a mutable table reference by ASCII case-insensitive name.
    pub fn find_table_mut(&mut self, name: &str) -> Option<(usize, &mut CatalogTable<A>)> {
        self.tables
            .as_mut_slice()
            .iter_mut()
            .enumerate()
            .find(|(_, t)| t.name.as_str().eq_ignore_ascii_case(name))
    }

    /// Registers a new table from a [`blaze_sql::schema::Table`].
    pub fn create_table(&mut self, table: &Table<'_>, alloc: A) -> Result<usize, DbError> {
        if self.find_table(table.name).is_some() {
            return Err(DbError::TableAlreadyExists);
        }
        let mut entry = CatalogTable {
            name: String::try_from_str_in(table.name, alloc)?,
            columns: cap::Vec::new(),
            root_pba: PageRef::EMPTY,
            next_rowid: 1,
            pk_col_index: None,
        };
        let heap = Erased::new(alloc);
        with (alloc = heap.handle()) { entry.columns.try_reserve_exact(table.columns.len())?; }
        for (i, col) in table.columns.iter().enumerate() {
            if col.primary_key {
                if entry.pk_col_index.is_some() {
                    return Err(DbError::UnsupportedSql {
                        feature: "composite primary keys (use single primary_key column)",
                    });
                }
                entry.pk_col_index = Some(u32::try_from(i)?);
            }
            let column = CatalogColumn {
                name: String::try_from_str_in(col.name, alloc)?,
                storage: col.storage,
                nullable: col.nullable,
                primary_key: col.primary_key,
            };
            with (alloc = heap.handle()) { entry.columns.try_push(column)?; }
        }
        // Reject ambiguous lookups before create_schema loses its rollback point.
        with (alloc = heap.handle()) {
            let _columns = unique_names(entry.columns.as_slice(), |c| c.name.as_str())?;
        }
        let idx = self.tables.len();
        let owner = Erased::new(self.alloc);
        with (alloc = owner.handle()) { self.tables.try_push(entry)?; }
        Ok(idx)
    }

    /// Registers all tables of a [`blaze_sql::schema::Schema`].
    pub fn create_schema(&mut self, schema: &Schema<'_>, alloc: A) -> Result<(), DbError> {
        let original_len = self.tables.len();
        for table in schema.tables {
            if let Err(err) = self.create_table(table, alloc) {
                self.tables.truncate(original_len);
                return Err(err);
            }
        }
        Ok(())
    }

    /// Registers a secondary index on `table_name(column_name)`.
    pub fn create_index(
        &mut self,
        index_name: &str,
        table_name: &str,
        column_name: &str,
        unique: bool,
        alloc: A,
    ) -> Result<usize, DbError> {
        if self
            .indexes
            .as_slice()
            .iter()
            .any(|ix| ix.name.as_str().eq_ignore_ascii_case(index_name))
        {
            return Err(DbError::IndexAlreadyExists);
        }
        let (_, table) = self.find_table(table_name).ok_or(DbError::TableNotFound)?;
        let (col_idx, _) = table.find_column(column_name).ok_or(DbError::ColumnNotFound)?;
        let col_idx_u32 = u32::try_from(col_idx)?;
        let canonical_table = String::try_from_str_in(table.name.as_str(), alloc)?;
        let idx = self.indexes.len();
        let index = CatalogIndex {
            name: String::try_from_str_in(index_name, alloc)?,
            table_name: canonical_table,
            column_index: col_idx_u32,
            unique,
            root_pba: PageRef::EMPTY,
        };
        let owner = Erased::new(self.alloc);
        with (alloc = owner.handle()) { self.indexes.try_push(index)?; }
        Ok(idx)
    }

    /// Verifies that every table and column in `schema` matches the persisted catalog strictly.
    pub fn verify_schema(&self, schema: &Schema<'_>) -> Result<(), DbError> {
        for expected_table in schema.tables {
            let Some((_, actual_table)) = self.find_table(expected_table.name) else {
                return Err(DbError::SchemaMismatch {
                    reason: "table in Schema is missing from database catalog",
                });
            };
            if actual_table.columns.len() != expected_table.columns.len() {
                return Err(DbError::SchemaMismatch {
                    reason: "column count mismatch between Schema and catalog",
                });
            }
            for (exp_col, act_col) in
                expected_table.columns.iter().zip(actual_table.columns.as_slice().iter())
            {
                if !act_col.name.as_str().eq_ignore_ascii_case(exp_col.name) {
                    return Err(DbError::SchemaMismatch {
                        reason: "column name mismatch between Schema and catalog",
                    });
                }
                if act_col.storage != exp_col.storage {
                    return Err(DbError::SchemaMismatch {
                        reason: "column storage type mismatch between Schema and catalog",
                    });
                }
                if act_col.nullable != exp_col.nullable {
                    return Err(DbError::SchemaMismatch {
                        reason: "column nullability mismatch between Schema and catalog",
                    });
                }
                if act_col.primary_key != exp_col.primary_key {
                    return Err(DbError::SchemaMismatch {
                        reason: "column primary_key flag mismatch between Schema and catalog",
                    });
                }
            }
        }
        Ok(())
    }

    /// Computes a canonical BLAKE3 digest of the schema definition (tables, columns, indexes).
    #[must_use]
    pub fn schema_hash(&self) -> [u8; 32] {
        let mut hasher = Blake3::new();
        hasher.update(SCHEMA_HASH_DOMAIN);
        hasher.update(&self.tables.len().widen_to::<u64>().to_le_bytes());
        for t in self.tables.as_slice() {
            hasher.update(&t.name.len().widen_to::<u64>().to_le_bytes());
            hasher.update(t.name.as_str().as_bytes());
            hasher.update(&t.columns.len().widen_to::<u64>().to_le_bytes());
            for c in t.columns.as_slice() {
                hasher.update(&c.name.len().widen_to::<u64>().to_le_bytes());
                hasher.update(c.name.as_str().as_bytes());
                hasher.update(&[
                    storage_to_u8(c.storage),
                    u8::from(c.nullable),
                    u8::from(c.primary_key),
                ]);
            }
        }
        hasher.update(&self.indexes.len().widen_to::<u64>().to_le_bytes());
        for ix in self.indexes.as_slice() {
            hasher.update(&ix.name.len().widen_to::<u64>().to_le_bytes());
            hasher.update(ix.name.as_str().as_bytes());
            hasher.update(&ix.table_name.len().widen_to::<u64>().to_le_bytes());
            hasher.update(ix.table_name.as_str().as_bytes());
            hasher.update(&ix.column_index.to_le_bytes());
            hasher.update(&[u8::from(ix.unique)]);
        }
        hasher.finalize()
    }

    /// Loads the catalog selected by the pager, including every authenticated continuation.
    pub fn load<D: BlockDriver>(
        pager: &mut Pager<D, A>,
        root_pba: PageRef,
        owner: A,
    ) -> Result<Self, DbError> {
        let heap = Erased::new(owner);
        with (alloc = heap.handle()) {
            let mut stream = cap::Vec::new();
            let mut pages = walk_catalog(pager, root_pba, |chunk| {
                with (alloc = heap.handle()) {
                    stream.try_extend_from_slice(chunk)?;
                }
                Ok(())
            })?;
            if root_pba == PageRef::EMPTY {
                if pager.schema_hash() != [0; 32] {
                    return Err(DbError::CorruptCatalog { reason: "schema hash without catalog" });
                }
                return Ok(Self::empty(owner));
            }
            pages.as_mut_slice().sort_unstable();
            let catalog = decode_catalog_stream(stream.as_slice(), root_pba.txg, owner, |root| {
                if pages.as_slice().binary_search(&root.pba).is_ok() {
                    return Err(DbError::CorruptCatalog { reason: "tree root aliases catalog" });
                }
                pager.require_live(root)
            })?;
            if catalog.schema_hash() != pager.schema_hash() {
                return Err(DbError::CorruptCatalog { reason: "catalog schema hash mismatch" });
            }
            Ok(catalog)
        }
    }

    // Catalog fields are mutable. Apply the same routing invariants before
    // publication and after decoding, even for fields excluded from schema_hash.
    fn validate_metadata(
        &self,
        mut verify_root: impl FnMut(PageRef) -> Result<(), DbError>,
    ) -> Result<(), DbError> using alloc: Alloc<'_> {
        let tables = unique_names(self.tables.as_slice(), |t| t.name.as_str())?;
        for table in self.tables.as_slice() {
            if table.next_rowid < 1 {
                return Err(DbError::CorruptCatalog { reason: "nonpositive next rowid" });
            }
            let pk = table.pk_col_index.map(|idx| idx.widen_to::<usize>());
            if pk.is_some_and(|idx| idx >= table.columns.len()) {
                return Err(DbError::CorruptCatalog { reason: "primary key column out of bounds" });
            }
            for (i, column) in table.columns.as_slice().iter().enumerate() {
                if column.primary_key != (pk == Some(i)) {
                    return Err(DbError::CorruptCatalog { reason: "inconsistent primary key column" });
                }
            }
            let _columns = unique_names(table.columns.as_slice(), |c| c.name.as_str())?;
        }
        {
            let _indexes = unique_names(self.indexes.as_slice(), |ix| ix.name.as_str())?;
        }
        for ix in self.indexes.as_slice() {
            let Ok(pos) = tables.as_slice()
                .binary_search_by(|table| compare_names(table.name.as_str(), ix.table_name.as_str()))
            else {
                return Err(DbError::CorruptCatalog { reason: "unknown index table" });
            };
            let table = tables.get(pos).ok_or(DbError::CorruptCatalog {
                reason: "index table position out of range",
            })?;
            if ix.column_index.widen_to::<usize>() >= table.columns.len() {
                return Err(DbError::CorruptCatalog { reason: "index column out of bounds" });
            }
            // Every row, including a NULL value, contributes one index entry.
            if (ix.root_pba == PageRef::EMPTY) != (table.root_pba == PageRef::EMPTY) {
                return Err(DbError::CorruptCatalog { reason: "index/table emptiness mismatch" });
            }
        }

        // Mutating a tree retires its old root. A second owner would be left dangling.
        let mut roots = cap::Vec::new();
        let primary = self.tables.as_slice().iter().map(|table| table.root_pba);
        let secondary = self.indexes.as_slice().iter().map(|ix| ix.root_pba);
        for root in primary.chain(secondary) {
            if root != PageRef::EMPTY {
                verify_root(root)?;
                roots.try_push(root.pba)?;
            }
        }
        roots.as_mut_slice().sort_unstable();
        if roots.as_slice().windows(2).any(|pair| matches!(pair, [a, b] if a == b)) {
            return Err(DbError::CorruptCatalog { reason: "shared tree root" });
        }
        Ok(())
    }

    /// Stages the new chain before retiring any previous catalog pages. A partial save
    /// requires rollback, including when B+Tree roots have already been replaced.
    pub fn save<D: BlockDriver>(
        &self,
        pager: &mut Pager<D, A>,
        old_root_pba: PageRef,
    ) -> Result<(PageRef, [u8; 32]), DbError> {
        pager.require_active()?;
        let result = self.save_active(pager, old_root_pba);
        if let Err(err) = result {
            pager.mark_rollback_only(err);
        }
        result
    }

    fn save_active<D: BlockDriver>(
        &self,
        pager: &mut Pager<D, A>,
        old_root_pba: PageRef,
    ) -> Result<(PageRef, [u8; 32]), DbError> {
        let heap = Erased::new(pager.allocator());
        with (alloc = heap.handle()) {
            self.validate_metadata(|root| crate::btree::read_verified_page(pager, root))?;
            let stream = encode_catalog_stream(self)?;
            let chunks = stream.as_slice().chunks(CAT_CHUNK_CAP);
            if chunks.len() > MAX_CATALOG_PAGES {
                return Err(DbError::CorruptCatalog { reason: "catalog exceeds 1024-page limit" });
            }

            let old_pbas = walk_catalog(pager, old_root_pba, |_| Ok(()))?;

            // The tag for each page covers its successor's complete reference.
            let txg = pager.active_txg();
            let mut root_pba = PageRef::EMPTY;
            for chunk in chunks.rev() {
                let pba = pager.alloc_page()?;
                let (page, block) = encode_catalog_page(pba, root_pba, txg, chunk);
                pager.write_page(page, block)?;
                root_pba = page;
            }

            let hash = self.schema_hash();
            pager.set_catalog_root(root_pba, hash)?;
            for &old_pba in old_pbas.as_slice() {
                pager.retire_page(old_pba)?;
            }
            Ok((root_pba, hash))
        }
    }
}

fn compare_names(left: &str, right: &str) -> core::cmp::Ordering {
    left.bytes().map(|b| b.to_ascii_lowercase()).cmp(right.bytes().map(|b| b.to_ascii_lowercase()))
}

// Bound work on untrusted counts without changing the persisted column order.
fn unique_names<'a, T>(
    items: &'a [T],
    name: impl Fn(&T) -> &str,
) -> Result<cap::Vec<&'a T>, DbError> using alloc: Alloc<'_> {
    let mut sorted = cap::Vec::new();
    sorted.try_reserve_exact(items.len())?;
    for item in items {
        sorted.try_push(item)?;
    }
    sorted.as_mut_slice().sort_unstable_by(|a, b| compare_names(name(a), name(b)));
    if sorted.as_slice().windows(2).any(|pair| {
        matches!(pair, [a, b] if name(*a).eq_ignore_ascii_case(name(*b)))
    }) {
        return Err(DbError::CorruptCatalog { reason: "duplicate catalog name" });
    }
    Ok(sorted)
}

fn walk_catalog<D: BlockDriver, A: Allocator + Copy>(
    pager: &mut Pager<D, A>,
    root: PageRef,
    mut visit: impl FnMut(&[u8]) -> Result<(), DbError>,
) -> Result<cap::Vec<u64>, DbError> using alloc: Alloc<'_> {
    pager.require_readable()?;
    if root != pager.catalog_root_pba() {
        return Err(DbError::CorruptCatalog { reason: "catalog root differs from pager" });
    }
    let mut current = root;
    let mut pages = cap::Vec::new();
    let mut visited = [0u8; BITMAP_DATA_BYTES];
    while current != PageRef::EMPTY {
        if pages.len() >= MAX_CATALOG_PAGES {
            return Err(DbError::CorruptCatalog { reason: "catalog chain exceeds page limit" });
        }
        // A save rewrites the entire chain. Later empty transactions can retain it.
        if current.txg != root.txg {
            return Err(DbError::CorruptCatalog { reason: "mixed catalog generations" });
        }
        let block = pager.read_ref(current)?;
        if bitmap_is_set(&visited, current.pba) {
            return Err(DbError::CorruptCatalog { reason: "catalog chain cycle" });
        }
        set_bitmap_bit(&mut visited, current.pba);
        let page = verify_catalog_page(current.pba, &block)?;
        pages.try_push(current.pba)?;
        visit(page.chunk)?;
        current = page.next;
    }
    Ok(pages)
}

fn encode_catalog_stream<A: Allocator + Copy>(
    catalog: &Catalog<A>,
) -> Result<cap::Vec<u8>, DbError> using alloc: Alloc<'_> {
    let mut out = cap::Vec::new();
    out.try_reserve_exact(256)?;
    out.try_extend_from_slice(&CAT_STREAM_MAGIC)?;
    let t_count = u32::try_from(catalog.tables.len())?;
    let i_count = u32::try_from(catalog.indexes.len())?;
    out.try_extend_from_slice(&t_count.to_le_bytes())?;
    out.try_extend_from_slice(&i_count.to_le_bytes())?;

    for t in catalog.tables.as_slice() {
        write_str(&mut out, t.name.as_str())?;
        out.try_extend_from_slice(&t.root_pba.to_le_bytes())?;
        out.try_extend_from_slice(&t.next_rowid.to_le_bytes())?;
        match t.pk_col_index {
            Some(idx) => {
                out.try_push(1)?;
                out.try_extend_from_slice(&idx.to_le_bytes())?;
            }
            None => {
                out.try_push(0)?;
                out.try_extend_from_slice(&0u32.to_le_bytes())?;
            }
        }
        let col_count = u32::try_from(t.columns.len())?;
        out.try_extend_from_slice(&col_count.to_le_bytes())?;
        for c in t.columns.as_slice() {
            write_str(&mut out, c.name.as_str())?;
            out.try_push(storage_to_u8(c.storage))?;
            out.try_push(u8::from(c.nullable))?;
            out.try_push(u8::from(c.primary_key))?;
        }
    }

    for ix in catalog.indexes.as_slice() {
        write_str(&mut out, ix.name.as_str())?;
        write_str(&mut out, ix.table_name.as_str())?;
        out.try_extend_from_slice(&ix.column_index.to_le_bytes())?;
        out.try_push(u8::from(ix.unique))?;
        out.try_extend_from_slice(&ix.root_pba.to_le_bytes())?;
    }
    Ok(out)
}

fn decode_catalog_stream<A: Allocator + Copy>(
    bytes: &[u8],
    catalog_txg: u64,
    alloc: A,
    verify_root: impl FnMut(PageRef) -> Result<(), DbError>,
) -> Result<Catalog<A>, DbError> {
    if bytes.len() < 14 {
        return Err(DbError::CorruptCatalog { reason: "catalog stream too short" });
    }
    if bytes.get(0..6).unwrap_or(&[]) != CAT_STREAM_MAGIC {
        return Err(DbError::CorruptCatalog { reason: "invalid catalog stream magic" });
    }
    let t_count = read_u32_le(bytes, 6)?.widen_to::<usize>();
    let i_count = read_u32_le(bytes, 10)?.widen_to::<usize>();
    let mut cursor = 14usize;
    let remaining_after_hdr = bytes.len().saturating_sub(cursor);
    // Empty names and zero columns give the minimum record sizes. Never
    // count the same bytes toward reservations for multiple record kinds.
    const TABLE_MIN: usize = 21 + PageRef::LEN;
    const INDEX_MIN: usize = 13 + PageRef::LEN;
    if t_count > remaining_after_hdr / TABLE_MIN {
        return Err(DbError::CorruptCatalog { reason: "table count exceeds catalog stream size" });
    }
    if i_count > (remaining_after_hdr - t_count * TABLE_MIN) / INDEX_MIN {
        return Err(DbError::CorruptCatalog { reason: "index count exceeds remaining catalog bytes" });
    }
    let mut tail_min = t_count * TABLE_MIN + i_count * INDEX_MIN;

    let heap = Erased::new(alloc);
    let mut catalog = Catalog::empty(alloc);
    with (alloc = heap.handle()) { catalog.tables.try_reserve_exact(t_count)?; }
    for _ in 0..t_count {
        tail_min -= TABLE_MIN;
        // Leave enough room for later tables and indexes, including when
        // the current table claims an oversized name or column count.
        let (bytes, _) = bytes.split_at(bytes.len() - tail_min);
        let name = read_str(bytes, &mut cursor, alloc)?;
        let root_pba = read_tree_root(bytes, &mut cursor, catalog_txg)?;
        let next_rowid = i64::from_le_bytes(read_u64_le(bytes, cursor)?.to_le_bytes());
        cursor += 8;
        let has_pk = *bytes
            .get(cursor)
            .ok_or(DbError::CorruptCatalog { reason: "truncated pk flag" })?;
        cursor += 1;
        let pk_idx_raw = read_u32_le(bytes, cursor)?;
        cursor += 4;
        let pk_col_index = match has_pk {
            0 if pk_idx_raw == 0 => None,
            0 => return Err(DbError::CorruptCatalog { reason: "nonzero absent primary key index" }),
            1 => Some(pk_idx_raw),
            _ => return Err(DbError::CorruptCatalog { reason: "invalid pk flag" }),
        };
        let col_count = read_u32_le(bytes, cursor)?.widen_to::<usize>();
        cursor += 4;
        // Minimum encoded column is 7 bytes (4 name len + 3 flags).
        if col_count > bytes.len().saturating_sub(cursor) / 7 {
            return Err(DbError::CorruptCatalog {
                reason: "column count exceeds remaining catalog bytes",
            });
        }
        let mut table = CatalogTable {
            name,
            columns: cap::Vec::new(),
            root_pba,
            next_rowid,
            pk_col_index,
        };
        with (alloc = heap.handle()) { table.columns.try_reserve_exact(col_count)?; }
        for _ in 0..col_count {
            let col_name = read_str(bytes, &mut cursor, alloc)?;
            let storage_byte = *bytes
                .get(cursor)
                .ok_or(DbError::CorruptCatalog { reason: "truncated storage tag" })?;
            let nullable_byte = *bytes
                .get(cursor + 1)
                .ok_or(DbError::CorruptCatalog { reason: "truncated nullable flag" })?;
            let pk_byte = *bytes
                .get(cursor + 2)
                .ok_or(DbError::CorruptCatalog { reason: "truncated primary_key flag" })?;
            cursor += 3;
            let storage = storage_from_u8(storage_byte)?;
            let nullable = byte_to_bool(nullable_byte)?;
            let primary_key = byte_to_bool(pk_byte)?;
            let column = CatalogColumn { name: col_name, storage, nullable, primary_key };
            with (alloc = heap.handle()) { table.columns.try_push(column)?; }
        }
        with (alloc = heap.handle()) { catalog.tables.try_push(table)?; }
    }

    with (alloc = heap.handle()) { catalog.indexes.try_reserve_exact(i_count)?; }
    for _ in 0..i_count {
        let name = read_str(bytes, &mut cursor, alloc)?;
        let table_name = read_str(bytes, &mut cursor, alloc)?;
        let column_index = read_u32_le(bytes, cursor)?;
        cursor += 4;
        let unique_byte = *bytes
            .get(cursor)
            .ok_or(DbError::CorruptCatalog { reason: "truncated unique flag" })?;
        cursor += 1;
        let unique = byte_to_bool(unique_byte)?;
        let root_pba = read_tree_root(bytes, &mut cursor, catalog_txg)?;
        let index = CatalogIndex { name, table_name, column_index, unique, root_pba };
        with (alloc = heap.handle()) { catalog.indexes.try_push(index)?; }
    }

    if cursor != bytes.len() {
        return Err(DbError::CorruptCatalog { reason: "trailing bytes in catalog stream" });
    }
    with (alloc = heap.handle()) { catalog.validate_metadata(verify_root)?; }
    Ok(catalog)
}

fn read_tree_root(bytes: &[u8], cursor: &mut usize, catalog_txg: u64) -> Result<PageRef, DbError> {
    let root = PageRef::decode(bytes.get(*cursor..).unwrap_or(&[]))?;
    if root.txg > catalog_txg {
        return Err(DbError::CorruptCatalog { reason: "tree root newer than catalog" });
    }
    *cursor += PageRef::LEN;
    Ok(root)
}

fn encode_catalog_page(
    pba: u64,
    next: PageRef,
    txg: u64,
    chunk: &[u8],
) -> (PageRef, Block4K) {
    let mut block = Block4K::ZERO;
    let raw = block.as_bytes_mut();
    copy_into(raw, 0, &CATALOG_PAGE_MAGIC);
    copy_into(raw, 8, &pba.to_le_bytes());
    copy_into(raw, 16, &txg.to_le_bytes());
    copy_into(raw, 32, &next.to_le_bytes());
    // The caller chunks the stream at CAT_CHUNK_CAP bytes.
    let chunk_len = chunk.len().truncate_to::<u32>();
    copy_into(raw, CAT_LENGTH_OFFSET, &chunk_len.to_le_bytes());
    copy_into(raw, CAT_HEADER_LEN, chunk);

    let tag = catalog_page_tag(
        raw.get(0..24).unwrap_or(&[]),
        raw.get(32..CAT_HEADER_LEN + CAT_CHUNK_CAP).unwrap_or(&[]),
    );
    copy_into(raw, 24, &tag.to_le_bytes());
    copy_into(raw, 4080, &CATALOG_TRAILER_MAGIC);
    copy_into(raw, 4088, &tag.to_le_bytes());
    (PageRef { pba, txg, tag }, block)
}

struct VerifiedCatalogPage<'a> {
    next: PageRef,
    chunk: &'a [u8],
}

fn verify_catalog_page(
    expected_pba: u64,
    block: &Block4K,
) -> Result<VerifiedCatalogPage<'_>, DbError> {
    let raw = block.as_bytes();
    if raw.get(0..8).unwrap_or(&[]) != CATALOG_PAGE_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "invalid catalog magic" });
    }
    if raw.get(4080..4088).unwrap_or(&[]) != CATALOG_TRAILER_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "torn catalog trailer" });
    }
    let stored_tag = read_u64_le_unchecked(raw, 24);
    let trailer_tag = read_u64_le_unchecked(raw, 4088);
    if stored_tag != trailer_tag {
        return Err(DbError::CorruptPage {
            page: expected_pba,
            reason: "torn catalog checksum mirror",
        });
    }
    let actual_tag = catalog_page_tag(
        raw.get(0..24).unwrap_or(&[]),
        raw.get(32..CAT_HEADER_LEN + CAT_CHUNK_CAP).unwrap_or(&[]),
    );
    if stored_tag != actual_tag {
        return Err(DbError::CorruptPage {
            page: expected_pba,
            reason: "catalog BLAKE3 checksum mismatch",
        });
    }
    let next = PageRef::decode(raw.get(32..CAT_LENGTH_OFFSET).unwrap_or(&[]))?;
    let chunk_len = read_u32_le(raw, CAT_LENGTH_OFFSET)?.widen_to::<usize>();
    if chunk_len == 0 || chunk_len > CAT_CHUNK_CAP
        || (next != PageRef::EMPTY && chunk_len != CAT_CHUNK_CAP)
    {
        return Err(DbError::CorruptPage {
            page: expected_pba,
            reason: "catalog chunk length out of bounds",
        });
    }
    let payload = raw
        .get(CAT_HEADER_LEN..BLOCK_SIZE - CAT_TRAILER_LEN)
        .ok_or(DbError::CorruptPage {
            page: expected_pba,
            reason: "catalog chunk slice out of bounds",
        })?;
    // The range above has exactly CAT_CHUNK_CAP bytes, checked against chunk_len.
    let (chunk, padding) = payload.split_at(chunk_len);
    if padding.iter().any(|&b| b != 0) {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "nonzero catalog padding" });
    }
    Ok(VerifiedCatalogPage { next, chunk })
}

fn catalog_page_tag(prefix: &[u8], body: &[u8]) -> u64 {
    let mut hasher = Blake3::new();
    hasher.update(CATALOG_HASH_DOMAIN);
    hasher.update(prefix);
    hasher.update(body);
    let digest = hasher.finalize();
    read_u64_le_unchecked(&digest, 0)
}

fn storage_to_u8(s: Storage) -> u8 {
    match s {
        Storage::Boolean => 1,
        Storage::Integer => 2,
        Storage::Real => 3,
        Storage::Text => 4,
        Storage::Blob => 5,
    }
}

fn storage_from_u8(b: u8) -> Result<Storage, DbError> {
    match b {
        1 => Ok(Storage::Boolean),
        2 => Ok(Storage::Integer),
        3 => Ok(Storage::Real),
        4 => Ok(Storage::Text),
        5 => Ok(Storage::Blob),
        _ => Err(DbError::CorruptCatalog { reason: "unknown column storage tag" }),
    }
}

fn byte_to_bool(b: u8) -> Result<bool, DbError> {
    match b {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(DbError::CorruptCatalog { reason: "invalid boolean flag in catalog" }),
    }
}

fn write_str(out: &mut cap::Vec<u8>, s: &str) -> Result<(), DbError> using alloc: Alloc<'_> {
    let len = u32::try_from(s.len())?;
    out.try_extend_from_slice(&len.to_le_bytes())?;
    out.try_extend_from_slice(s.as_bytes())?;
    Ok(())
}

fn read_str<A: Allocator + Copy>(
    bytes: &[u8],
    cursor: &mut usize,
    alloc: A,
) -> Result<String<A>, DbError> {
    let len = read_u32_le(bytes, *cursor)?.widen_to::<usize>();
    *cursor += 4;
    let end = cursor
        .checked_add(len)
        .ok_or(DbError::CorruptCatalog { reason: "string length overflow" })?;
    let slice = bytes
        .get(*cursor..end)
        .ok_or(DbError::CorruptCatalog { reason: "truncated catalog string" })?;
    *cursor = end;
    let s = str::from_utf8(slice)
        .map_err(|source| DbError::InvalidUtf8 { field: "catalog string", source })?;
    Ok(String::try_from_str_in(s, alloc)?)
}

fn copy_into(dst: &mut [u8], off: usize, src: &[u8]) {
    if let Some(target) = dst.get_mut(off..off + src.len()) {
        target.copy_from_slice(src);
    }
}

fn read_u32_le(src: &[u8], off: usize) -> Result<u32, DbError> {
    let arr = src.get(off..).and_then(|s| s.first_chunk::<4>())
        .ok_or(DbError::CorruptCatalog { reason: "truncated u32" })?;
    Ok(u32::from_le_bytes(*arr))
}

fn read_u64_le(src: &[u8], off: usize) -> Result<u64, DbError> {
    let arr = src.get(off..).and_then(|s| s.first_chunk::<8>())
        .ok_or(DbError::CorruptCatalog { reason: "truncated u64" })?;
    Ok(u64::from_le_bytes(*arr))
}

fn read_u64_le_unchecked(src: &[u8], off: usize) -> u64 {
    let Some(slice) = src.get(off..off + 8) else {
        return 0;
    };
    let Ok(arr) = <[u8; 8]>::try_from(slice) else {
        return 0;
    };
    u64::from_le_bytes(arr)
}

#[cfg(test)]
mod tests {
    use super::{
        CAT_HEADER_LEN, Catalog, catalog_page_tag, copy_into, decode_catalog_stream,
        encode_catalog_page, encode_catalog_stream, verify_catalog_page,
    };
    use blaze_own::{Erased, String, testing::TestHeap};
    use blaze_sql::desc::Storage;
    use blaze_sql::schema::{Column, Schema, Table};
    use crate::{DbError, PageRef, Pager, must_ok};

    #[test]
    fn ambiguous_columns_roll_back_schema_registration() {
        let mut cat = Catalog::empty(TestHeap);
        let existing = Table { name: "existing", columns: &[] };
        must_ok(cat.create_table(&existing, TestHeap), "create table");
        let column = Column {
            name: "id", storage: Storage::Integer, rust: Storage::Integer.plain(),
            nullable: false, primary_key: false,
        };
        let good = Table { name: "good", columns: &[column] };
        let bad = Table { name: "bad", columns: &[column, Column { name: "ID", ..column }] };
        assert_eq!(
            cat.create_schema(&Schema { tables: &[&good, &bad] }, TestHeap),
            Err(DbError::CorruptCatalog { reason: "duplicate catalog name" }),
        );
        assert_eq!(cat.tables.len(), 1);
        assert!(cat.find_table("existing").is_some());
    }

    #[test]
    fn column_reservation_cannot_borrow_the_next_table_header() {
        let mut cat = Catalog::empty(TestHeap);
        for name in ["a", "b"] {
            must_ok(cat.create_table(&Table { name, columns: &[] }, TestHeap), "create table");
        }
        let heap = Erased::new(TestHeap);
        with (alloc = heap.handle()) {
            let mut stream = must_ok(encode_catalog_stream(&cat), "encode catalog stream");
            let first_column_count = 14 + 4 + 1 + PageRef::LEN + 8 + 5;
            stream[first_column_count] = 1;
            assert!(matches!(decode_catalog_stream(stream.as_slice(), 1, TestHeap, |_| Ok(())),
                Err(DbError::CorruptCatalog { reason: "column count exceeds remaining catalog bytes" })));
        }
    }

    #[test]
    fn catalog_refuses_tree_roots_on_metadata_or_free_pages() {
        let mut pager =
            must_ok(Pager::format(bstd::storage::SimBlockVol::<8, 8>::new(), TestHeap), "format");
        let mut cat = Catalog::empty(TestHeap);
        must_ok(cat.create_table(&Table { name: "t", columns: &[] }, TestHeap), "create table");
        for target in [0, 1, 2] {
            must_ok(pager.begin_tx(), "begin tx");
            let pba = must_ok(pager.alloc_page(), "alloc page");
            let txg = pager.active_txg();
            cat.tables[0].root_pba = match target {
                0 => PageRef { pba, txg, tag: 7 },
                1 => pager.committed_superblock().free_bitmap_pba,
                _ => PageRef { pba: 7, txg, tag: 7 },
            };
            let heap = Erased::new(TestHeap);
            let (root, block) = with (alloc = heap.handle()) {
                let stream = must_ok(encode_catalog_stream(&cat), "encode catalog stream");
                encode_catalog_page(pba, PageRef::EMPTY, txg, stream.as_slice())
            };
            must_ok(pager.write_page(root, block), "write page");
            must_ok(pager.set_catalog_root(root, cat.schema_hash()), "set catalog root");
            assert!(Catalog::load(&mut pager, root, TestHeap).is_err());
            must_ok(pager.rollback_tx(), "rollback tx");
        }
    }

    #[test]
    fn index_count_cannot_reuse_table_bytes() {
        let mut cat = Catalog::empty(TestHeap);
        must_ok(cat.create_table(&Table { name: "t", columns: &[] }, TestHeap), "create table");
        let heap = Erased::new(TestHeap);
        with (alloc = heap.handle()) {
            let mut stream = must_ok(encode_catalog_stream(&cat), "encode catalog stream");
            stream[10] = 1;
            assert!(matches!(decode_catalog_stream(stream.as_slice(), 1, TestHeap, |_| Ok(())),
                Err(DbError::CorruptCatalog { reason: "index count exceeds remaining catalog bytes" })));
        }
    }

    #[test]
    fn catalog_rejects_resealed_padding_and_unused_pk_bytes() {
        let (_, mut page) = encode_catalog_page(3, PageRef::EMPTY, 1, b"x");
        let raw = page.as_bytes_mut();
        raw[CAT_HEADER_LEN + 1] = 1;
        let tag = catalog_page_tag(&raw[..24], &raw[32..4080]);
        copy_into(raw, 24, &tag.to_le_bytes());
        copy_into(raw, 4088, &tag.to_le_bytes());
        assert!(matches!(verify_catalog_page(3, &page),
            Err(DbError::CorruptPage { reason: "nonzero catalog padding", .. })));

        let mut cat = Catalog::empty(TestHeap);
        must_ok(cat.create_table(&Table { name: "t", columns: &[] }, TestHeap), "create table");
        let heap = Erased::new(TestHeap);
        with (alloc = heap.handle()) {
            let mut stream = must_ok(encode_catalog_stream(&cat), "encode catalog stream");
            let unused_index = 14 + 4 + 1 + PageRef::LEN + 8 + 1;
            stream[unused_index] = 1;
            assert!(matches!(decode_catalog_stream(stream.as_slice(), 1, TestHeap, |_| Ok(())),
                Err(DbError::CorruptCatalog { reason: "nonzero absent primary key index" })));
        }
    }

    #[test]
    fn catalog_refuses_ambiguous_names_and_inconsistent_routing() {
        let mut cat = Catalog::empty(TestHeap);
        let column = Column {
            name: "id", storage: Storage::Integer, rust: Storage::Integer.plain(),
            nullable: false, primary_key: true,
        };
        must_ok(cat.create_table(&Table { name: "t", columns: &[column] }, TestHeap), "create table");
        must_ok(cat.create_index("ix", "T", "ID", false, TestHeap), "create index");
        let decode = |cat: &Catalog<TestHeap>| {
            let heap = Erased::new(TestHeap);
            with (alloc = heap.handle()) {
                let bytes = must_ok(encode_catalog_stream(cat), "encode catalog stream");
                decode_catalog_stream(bytes.as_slice(), 1, TestHeap, |_| Ok(()))
            }
        };
        assert!(decode(&cat).is_ok());
        cat.tables[0].next_rowid = 0;
        assert!(decode(&cat).is_err());
        cat.tables[0].next_rowid = 1;
        cat.tables[0].pk_col_index = None;
        assert!(decode(&cat).is_err());
        cat.tables[0].pk_col_index = Some(0);
        cat.indexes[0].column_index = 1;
        assert!(decode(&cat).is_err());
        cat.indexes[0].column_index = 0;
        cat.indexes[0].table_name = String::from_str_in("missing", TestHeap);
        assert!(decode(&cat).is_err());
        cat.indexes[0].table_name = String::from_str_in("t", TestHeap);
        cat.tables[0].root_pba = PageRef { pba: 3, txg: 1, tag: 7 };
        assert!(decode(&cat).is_err());
        cat.indexes[0].root_pba = cat.tables[0].root_pba;
        assert!(decode(&cat).is_err());
        cat.indexes[0].root_pba.pba = 4;
        assert!(decode(&cat).is_ok());
        must_ok(cat.create_table(&Table { name: "u", columns: &[column] }, TestHeap), "create table");
        cat.tables[1].name = String::from_str_in("T", TestHeap);
        assert!(decode(&cat).is_err());
    }
}
