//! Persistent Schema & Index Catalog stored in BLAKE3-verified CoW 4 KiB pages.
//!
//! Persists every table's schema (matching [`blaze_sql::schema::Schema`]), primary B+Tree root
//! PBA, auto-increment `next_rowid` counter, and all secondary index definitions and root PBAs.
//! Supports multi-page chaining (`next_pba`) for large schemas and computes a canonical BLAKE3
//! `schema_hash` recorded in the pager superblock.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::str;

use blaze_int::Int;
use blaze_own::{String, Vec};
use blaze_sql::desc::Storage;
use blaze_sql::schema::{Schema, Table};
use bstd::digest::Blake3;
use bstd::storage::{BLOCK_SIZE, Block4K, BlockDriver};

use crate::error::DbError;
use crate::pager::Pager;

const CATALOG_PAGE_MAGIC: [u8; 8] = *b"BZCT01\0\0";
const CATALOG_TRAILER_MAGIC: [u8; 8] = *b"10TCZB\0\0";
const CATALOG_HASH_DOMAIN: &[u8; 32] = b"blaze-db.catalog_page.v1\0\0\0\0\0\0\0\0";
const SCHEMA_HASH_DOMAIN: &[u8; 32] = b"blaze-db.schema_hash.v1\0\0\0\0\0\0\0\0\0";

// Catalog page layout:
// 0..8:   magic ("BZCT01\0\0")
// 8..16:  pba_self: u64
// 16..24: next_pba: u64 (0 = last page in chain)
// 24..32: blake3_tag: u64
// 32..36: chunk_len: u32
// 36..40: txg_low: u32 (informational)
// 40..4080: payload bytes (4040 bytes per page)
// 4080..4088: trailer_magic ("10TCZB\0\0")
// 4088..4096: trailer_tag: u64 (mirror of blake3_tag)
const CAT_HEADER_LEN: usize = 40;
const CAT_TRAILER_LEN: usize = 16;
const CAT_CHUNK_CAP: usize = BLOCK_SIZE - CAT_HEADER_LEN - CAT_TRAILER_LEN;

const CAT_STREAM_MAGIC: [u8; 6] = *b"BZSC01";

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
    pub name: String<A>,
    pub columns: Vec<CatalogColumn<A>, A>,
    pub root_pba: u64,
    pub next_rowid: i64,
    pub pk_col_index: Option<u32>,
}

impl<A: Allocator + Copy> CatalogTable<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> CatalogTable<B> {
        let mut cols = Vec::with_capacity_in(self.columns.len(), alloc);
        for c in self.columns.as_slice() {
            cols.push(c.clone_in(alloc));
        }
        CatalogTable {
            name: String::from_str_in(self.name.as_str(), alloc),
            columns: cols,
            root_pba: self.root_pba,
            next_rowid: self.next_rowid,
            pk_col_index: self.pk_col_index,
        }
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
    pub root_pba: u64,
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

/// Persistent database catalog holding all table schemas, root PBAs, and secondary indexes.
#[derive(Debug)]
pub struct Catalog<A: Allocator> {
    pub tables: Vec<CatalogTable<A>, A>,
    pub indexes: Vec<CatalogIndex<A>, A>,
}

impl<A: Allocator + Copy> Catalog<A> {
    /// Creates an empty catalog.
    #[must_use]
    pub fn empty(alloc: A) -> Self {
        Self { tables: Vec::new_in(alloc), indexes: Vec::new_in(alloc) }
    }

    /// Deep-clones this catalog (used for O(1) transaction rollback restoration).
    #[must_use]
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> Catalog<B> {
        let mut tables = Vec::with_capacity_in(self.tables.len(), alloc);
        for t in self.tables.as_slice() {
            tables.push(t.clone_in(alloc));
        }
        let mut indexes = Vec::with_capacity_in(self.indexes.len(), alloc);
        for ix in self.indexes.as_slice() {
            indexes.push(ix.clone_in(alloc));
        }
        Catalog { tables, indexes }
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
        let mut cols = Vec::try_with_capacity_in(table.columns.len(), alloc)?;
        let mut pk_col_index: Option<u32> = None;
        for (i, col) in table.columns.iter().enumerate() {
            if col.primary_key {
                if pk_col_index.is_some() {
                    return Err(DbError::UnsupportedSql {
                        feature: "composite primary keys (use single primary_key column)",
                    });
                }
                pk_col_index = Some(u32::try_from(i).unwrap_or(u32::MAX));
            }
            cols.try_push(CatalogColumn {
                name: String::try_from_str_in(col.name, alloc)?,
                storage: col.storage,
                nullable: col.nullable,
                primary_key: col.primary_key,
            })
            .map_err(|_| DbError::AllocFailed)?;
        }
        let idx = self.tables.len();
        self.tables
            .try_push(CatalogTable {
                name: String::try_from_str_in(table.name, alloc)?,
                columns: cols,
                root_pba: 0,
                next_rowid: 1,
                pk_col_index,
            })
            .map_err(|_| DbError::AllocFailed)?;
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
        let col_idx_u32 = u32::try_from(col_idx).unwrap_or(u32::MAX);
        let canonical_table = String::try_from_str_in(table.name.as_str(), alloc)?;
        let idx = self.indexes.len();
        self.indexes
            .try_push(CatalogIndex {
                name: String::try_from_str_in(index_name, alloc)?,
                table_name: canonical_table,
                column_index: col_idx_u32,
                unique,
                root_pba: 0,
            })
            .map_err(|_| DbError::AllocFailed)?;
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

    /// Loads the catalog from its persisted page chain starting at `root_pba` (`0` = empty).
    pub fn load<D: BlockDriver>(
        pager: &mut Pager<D, A>,
        root_pba: u64,
        alloc: A,
    ) -> Result<Self, DbError> {
        let current_root = root_pba == pager.catalog_root_pba();
        if root_pba == 0 {
            if current_root && pager.schema_hash() != [0; 32] {
                return Err(DbError::CorruptCatalog { reason: "schema hash without catalog" });
            }
            return Ok(Self::empty(alloc));
        }
        let mut stream = Vec::new_in(alloc);
        let mut current = root_pba;
        let mut hops = 0u32;
        let mut chain_txg = None;
        while current != 0 {
            hops += 1;
            if hops > 1024 {
                return Err(DbError::CorruptCatalog { reason: "catalog page chain cycle" });
            }
            let block = pager.read_page(current)?;
            let (next_pba, chunk) = verify_catalog_page(current, &block)?;
            // A save rewrites the whole chain. A later empty transaction may retain it.
            let txg_low = read_u32_le(block.as_bytes(), 36)?;
            // The catalog stores only the low word. Zero first occurs at generation 2^32.
            if pager.page_txg_limit(current) <= u64::from(u32::MAX)
                && (txg_low == 0 || u64::from(txg_low) > pager.page_txg_limit(current))
            {
                return Err(DbError::CorruptCatalog { reason: "invalid catalog generation" });
            }
            if *chain_txg.get_or_insert(txg_low) != txg_low {
                return Err(DbError::CorruptCatalog { reason: "mixed catalog generations" });
            }
            stream.try_extend_from_slice(chunk)?;
            current = next_pba;
        }
        let catalog = decode_catalog_stream(stream.as_slice(), alloc)?;
        if current_root && catalog.schema_hash() != pager.schema_hash() {
            return Err(DbError::CorruptCatalog { reason: "catalog schema hash mismatch" });
        }
        Ok(catalog)
    }

    /// Saves the catalog to fresh CoW pages, retiring all pages of the previous catalog chain only
    /// AFTER the new chain is completely staged, and returns `(new_root_pba, schema_hash)`.
    pub fn save<D: BlockDriver>(
        &self,
        pager: &mut Pager<D, A>,
        old_root_pba: u64,
    ) -> Result<(u64, [u8; 32]), DbError> {
        let alloc = pager.allocator();
        let stream = encode_catalog_stream(self, alloc)?;
        let total_pages = stream.len().div_ceil(CAT_CHUNK_CAP).max(1);
        if total_pages > 1024 {
            return Err(DbError::CorruptCatalog { reason: "catalog exceeds 1024-page limit" });
        }

        // Collect old catalog chain PBAs before mutating pager state.
        let mut old_pbas = Vec::new_in(alloc);
        let mut cur = old_root_pba;
        let mut hops = 0u32;
        while cur != 0 {
            hops += 1;
            if hops > 1024 {
                return Err(DbError::CorruptCatalog { reason: "old catalog chain cycle" });
            }
            let blk = pager.read_page(cur)?;
            let (next_pba, _) = verify_catalog_page(cur, &blk)?;
            old_pbas.try_push(cur).map_err(|_| DbError::AllocFailed)?;
            cur = next_pba;
        }

        // Allocate and stage all new catalog pages first; on failure clean up newly allocated PBAs.
        let mut pbas = Vec::try_with_capacity_in(total_pages, alloc)?;
        for _ in 0..total_pages {
            match pager.alloc_page() {
                Ok(pba) => {
                    if pbas.try_push(pba).is_err() {
                        let _ = pager.retire_page(pba);
                        for &prev in pbas.as_slice() {
                            let _ = pager.retire_page(prev);
                        }
                        return Err(DbError::AllocFailed);
                    }
                }
                Err(err) => {
                    for &prev in pbas.as_slice() {
                        let _ = pager.retire_page(prev);
                    }
                    return Err(err);
                }
            }
        }

        let txg = pager.active_txg();
        for i in 0..total_pages {
            let pba = *pbas.get(i).ok_or(DbError::CorruptCatalog { reason: "missing page PBA" })?;
            let next_pba = pbas.get(i + 1).copied().unwrap_or(0);
            let start = i * CAT_CHUNK_CAP;
            let end = (start + CAT_CHUNK_CAP).min(stream.len());
            let chunk = stream.as_slice().get(start..end).unwrap_or(&[]);
            let block = encode_catalog_page(pba, next_pba, txg, chunk);
            if let Err(err) = pager.write_page(pba, block) {
                for &alloc_pba in pbas.as_slice() {
                    let _ = pager.retire_page(alloc_pba);
                }
                return Err(err);
            }
        }

        let root_pba = pbas.first().copied().unwrap_or(0);
        let hash = self.schema_hash();
        pager.set_catalog_root(root_pba, hash)?;
        // Only retire old catalog chain pages once the new catalog root is staged and published.
        for &old_pba in old_pbas.as_slice() {
            if let Err(err) = pager.retire_page(old_pba) {
                pager.mark_rollback_only(err);
                return Err(err);
            }
        }
        Ok((root_pba, hash))
    }
}

fn encode_catalog_stream<A: Allocator + Copy>(
    catalog: &Catalog<A>,
    alloc: A,
) -> Result<Vec<u8, A>, DbError> {
    let mut out = Vec::try_with_capacity_in(256, alloc)?;
    out.try_extend_from_slice(&CAT_STREAM_MAGIC)?;
    let t_count = u32::try_from(catalog.tables.len())
        .map_err(|_| DbError::CorruptCatalog { reason: "too many tables" })?;
    let i_count = u32::try_from(catalog.indexes.len())
        .map_err(|_| DbError::CorruptCatalog { reason: "too many indexes" })?;
    out.try_extend_from_slice(&t_count.to_le_bytes())?;
    out.try_extend_from_slice(&i_count.to_le_bytes())?;

    for t in catalog.tables.as_slice() {
        write_str(&mut out, t.name.as_str())?;
        out.try_extend_from_slice(&t.root_pba.to_le_bytes())?;
        out.try_extend_from_slice(&t.next_rowid.to_le_bytes())?;
        match t.pk_col_index {
            Some(idx) => {
                out.try_push(1).map_err(|_| DbError::AllocFailed)?;
                out.try_extend_from_slice(&idx.to_le_bytes())?;
            }
            None => {
                out.try_push(0).map_err(|_| DbError::AllocFailed)?;
                out.try_extend_from_slice(&0u32.to_le_bytes())?;
            }
        }
        let col_count = u32::try_from(t.columns.len())
            .map_err(|_| DbError::CorruptCatalog { reason: "too many columns" })?;
        out.try_extend_from_slice(&col_count.to_le_bytes())?;
        for c in t.columns.as_slice() {
            write_str(&mut out, c.name.as_str())?;
            out.try_push(storage_to_u8(c.storage)).map_err(|_| DbError::AllocFailed)?;
            out.try_push(u8::from(c.nullable)).map_err(|_| DbError::AllocFailed)?;
            out.try_push(u8::from(c.primary_key)).map_err(|_| DbError::AllocFailed)?;
        }
    }

    for ix in catalog.indexes.as_slice() {
        write_str(&mut out, ix.name.as_str())?;
        write_str(&mut out, ix.table_name.as_str())?;
        out.try_extend_from_slice(&ix.column_index.to_le_bytes())?;
        out.try_push(u8::from(ix.unique)).map_err(|_| DbError::AllocFailed)?;
        out.try_extend_from_slice(&ix.root_pba.to_le_bytes())?;
    }
    Ok(out)
}

fn decode_catalog_stream<A: Allocator + Copy>(
    bytes: &[u8],
    alloc: A,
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
    // Minimum encoded table is 29 bytes (4 name len + 8 root + 8 rowid + 1 pk flag + 4 pk idx + 4 col_count).
    if t_count > remaining_after_hdr / 29 {
        return Err(DbError::CorruptCatalog { reason: "table count exceeds catalog stream size" });
    }
    // Minimum encoded index is 21 bytes (4 name + 4 table + 4 col_idx + 1 unique + 8 root).
    if i_count > remaining_after_hdr / 21 {
        return Err(DbError::CorruptCatalog { reason: "index count exceeds catalog stream size" });
    }

    let mut tables = Vec::try_with_capacity_in(t_count, alloc)?;
    for _ in 0..t_count {
        let name = read_str(bytes, &mut cursor, alloc)?;
        let root_pba = read_u64_le(bytes, cursor)?;
        cursor += 8;
        let next_rowid = read_u64_le(bytes, cursor)?.cast_signed();
        cursor += 8;
        let has_pk = *bytes
            .get(cursor)
            .ok_or(DbError::CorruptCatalog { reason: "truncated pk flag" })?;
        cursor += 1;
        let pk_idx_raw = read_u32_le(bytes, cursor)?;
        cursor += 4;
        let pk_col_index = match has_pk {
            0 => None,
            1 => Some(pk_idx_raw),
            _ => return Err(DbError::CorruptCatalog { reason: "invalid pk flag" }),
        };
        let col_count = read_u32_le(bytes, cursor)?.widen_to::<usize>();
        cursor += 4;
        if pk_col_index.is_some_and(|idx| idx.widen_to::<usize>() >= col_count) {
            return Err(DbError::CorruptCatalog { reason: "primary key column out of bounds" });
        }
        // Minimum encoded column is 7 bytes (4 name len + 3 flags).
        if col_count > bytes.len().saturating_sub(cursor) / 7 {
            return Err(DbError::CorruptCatalog {
                reason: "column count exceeds remaining catalog bytes",
            });
        }
        let mut columns = Vec::try_with_capacity_in(col_count, alloc)?;
        for column in 0..col_count {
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
            // The schema hash covers the flags, but DML routes by the redundant index.
            if primary_key != (pk_col_index.map(|idx| idx.widen_to::<usize>()) == Some(column)) {
                return Err(DbError::CorruptCatalog { reason: "inconsistent primary key column" });
            }
            columns
                .try_push(CatalogColumn { name: col_name, storage, nullable, primary_key })
                .map_err(|_| DbError::AllocFailed)?;
        }
        tables
            .try_push(CatalogTable { name, columns, root_pba, next_rowid, pk_col_index })
            .map_err(|_| DbError::AllocFailed)?;
    }

    let mut indexes = Vec::try_with_capacity_in(i_count, alloc)?;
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
        let root_pba = read_u64_le(bytes, cursor)?;
        cursor += 8;
        indexes
            .try_push(CatalogIndex { name, table_name, column_index, unique, root_pba })
            .map_err(|_| DbError::AllocFailed)?;
    }

    if cursor != bytes.len() {
        return Err(DbError::CorruptCatalog { reason: "trailing bytes in catalog stream" });
    }
    Ok(Catalog { tables, indexes })
}

fn encode_catalog_page(pba: u64, next_pba: u64, txg: u64, chunk: &[u8]) -> Block4K {
    let mut block = Block4K::ZERO;
    let raw = block.as_bytes_mut();
    copy_into(raw, 0, &CATALOG_PAGE_MAGIC);
    copy_into(raw, 8, &pba.to_le_bytes());
    copy_into(raw, 16, &next_pba.to_le_bytes());
    let chunk_len_u32 = u32::try_from(chunk.len()).unwrap_or(0);
    copy_into(raw, 32, &chunk_len_u32.to_le_bytes());
    let txg_low = txg.truncate_to::<u32>();
    copy_into(raw, 36, &txg_low.to_le_bytes());
    copy_into(raw, CAT_HEADER_LEN, chunk);

    let tag = catalog_page_tag(
        raw.get(0..24).unwrap_or(&[]),
        raw.get(32..CAT_HEADER_LEN + CAT_CHUNK_CAP).unwrap_or(&[]),
    );
    copy_into(raw, 24, &tag.to_le_bytes());
    copy_into(raw, 4080, &CATALOG_TRAILER_MAGIC);
    copy_into(raw, 4088, &tag.to_le_bytes());
    block
}

fn verify_catalog_page<'a>(expected_pba: u64, block: &'a Block4K) -> Result<(u64, &'a [u8]), DbError> {
    let raw = block.as_bytes();
    if raw.get(0..8).unwrap_or(&[]) != CATALOG_PAGE_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "invalid catalog magic" });
    }
    if raw.get(4080..4088).unwrap_or(&[]) != CATALOG_TRAILER_MAGIC {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "torn catalog trailer" });
    }
    let page_pba = read_u64_le_unchecked(raw, 8);
    if page_pba != expected_pba {
        return Err(DbError::CorruptPage { page: expected_pba, reason: "misdirected catalog LBA" });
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
    let next_pba = read_u64_le_unchecked(raw, 16);
    let chunk_len = read_u32_le(raw, 32)?.widen_to::<usize>();
    if chunk_len > CAT_CHUNK_CAP {
        return Err(DbError::CorruptPage {
            page: expected_pba,
            reason: "catalog chunk length out of bounds",
        });
    }
    let chunk = raw.get(CAT_HEADER_LEN..CAT_HEADER_LEN + chunk_len).ok_or(DbError::CorruptPage {
        page: expected_pba,
        reason: "catalog chunk slice out of bounds",
    })?;
    Ok((next_pba, chunk))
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

fn write_str<A: Allocator>(out: &mut Vec<u8, A>, s: &str) -> Result<(), DbError> {
    let len = u32::try_from(s.len())
        .map_err(|_| DbError::CorruptCatalog { reason: "identifier too long" })?;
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
        .map_err(|_| DbError::CorruptCatalog { reason: "invalid UTF-8 in catalog string" })?;
    Ok(String::try_from_str_in(s, alloc)?)
}

fn copy_into(dst: &mut [u8], off: usize, src: &[u8]) {
    if let Some(target) = dst.get_mut(off..off + src.len()) {
        target.copy_from_slice(src);
    }
}

fn read_u32_le(src: &[u8], off: usize) -> Result<u32, DbError> {
    let slice = src
        .get(off..off + 4)
        .ok_or(DbError::CorruptCatalog { reason: "truncated u32" })?;
    let arr: [u8; 4] = slice
        .try_into()
        .map_err(|_| DbError::CorruptCatalog { reason: "u32 slice mismatch" })?;
    Ok(u32::from_le_bytes(arr))
}

fn read_u64_le(src: &[u8], off: usize) -> Result<u64, DbError> {
    let slice = src
        .get(off..off + 8)
        .ok_or(DbError::CorruptCatalog { reason: "truncated u64" })?;
    let arr: [u8; 8] = slice
        .try_into()
        .map_err(|_| DbError::CorruptCatalog { reason: "u64 slice mismatch" })?;
    Ok(u64::from_le_bytes(arr))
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
