//! The declaration record read in place: [`DeclsView::open`] checks every reference once (rule
//! 74), so the rendering and the differential compare index the columns with no check of
//! their own.

use blaze_format_core::{FormatError, open_as};

use crate::canon::{DeclsRoot, decls_schema};
use crate::model::{
    AbiRow, BaseRow, ConstRow, Conv, DeclKind, EnumRow, FieldRow, FloatKind, FnRow, HeaderRow, Linkage,
    MacroRow, MethodKind, NamespaceRow, RecordKind, RecordRow, Relocation, TypeRow, TypedefRow, Unexpressed,
    UnexpressedRow, UnitRow, ValueCategory, VarRow, init, is_c_identifier, tag, value,
};
use crate::{NONE, at, narrow};

/// A column of the record: where a check or a difference is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Table {
    Names,
    Headers,
    Namespaces,
    Types,
    TypeLists,
    Records,
    Fields,
    Units,
    Bases,
    Enums,
    Consts,
    Fns,
    NameLists,
    Vars,
    Typedefs,
    Macros,
    Strings,
    Unexpressed,
    Abi,
}

/// Why bytes are not a declaration record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ViewError {
    Format(FormatError),
    NameUtf8 { row: usize, error: core::str::Utf8Error },
    TypeResolution { table: Table, row: usize, error: crate::ModelError },
    /// Row `row` of `table` is not a row of a record [`crate::canon::encode`] writes.
    Invalid { table: Table, row: u32, what: &'static str },
}

/// A checked declaration record. Row accessors return empty slices for
/// out-of-range spans supplied by callers. [`DeclsView::open`] rejects those
/// spans in the record itself before handing out a view.
#[derive(Clone, Copy)]
pub struct DeclsView<'b> {
    pub name_bytes: &'b [u8],
    pub name_ends: &'b [u32],
    pub headers: &'b [HeaderRow],
    pub namespaces: &'b [NamespaceRow],
    pub types: &'b [TypeRow],
    pub type_lists: &'b [u32],
    pub records: &'b [RecordRow],
    pub fields: &'b [FieldRow],
    pub units: &'b [UnitRow],
    pub bases: &'b [BaseRow],
    pub enums: &'b [EnumRow],
    pub consts: &'b [ConstRow],
    pub fns: &'b [FnRow],
    pub name_lists: &'b [u32],
    pub vars: &'b [VarRow],
    pub typedefs: &'b [TypedefRow],
    pub macros: &'b [MacroRow],
    pub strings: &'b [u8],
    pub unexpressed: &'b [UnexpressedRow],
    pub abi: AbiRow,
}

fn rows<T>(column: &[T], start: u32, len: u32) -> Option<&[T]> {
    let start = at(start);
    column.get(start..start.checked_add(at(len))?)
}

impl<'b> DeclsView<'b> {
    pub fn open(buffer: &'b [u8]) -> Result<DeclsView<'b>, ViewError> {
        let root: &DeclsRoot = open_as::<DeclsRoot>(buffer, decls_schema()).map_err(ViewError::Format)?;
        let f = ViewError::Format;
        let view = DeclsView {
            name_bytes: root.name_bytes.follow(buffer).map_err(f)?,
            name_ends: root.name_ends.follow(buffer).map_err(f)?,
            headers: root.headers.follow(buffer).map_err(f)?,
            namespaces: root.namespaces.follow(buffer).map_err(f)?,
            types: root.types.follow(buffer).map_err(f)?,
            type_lists: root.type_lists.follow(buffer).map_err(f)?,
            records: root.records.follow(buffer).map_err(f)?,
            fields: root.fields.follow(buffer).map_err(f)?,
            units: root.units.follow(buffer).map_err(f)?,
            bases: root.bases.follow(buffer).map_err(f)?,
            enums: root.enums.follow(buffer).map_err(f)?,
            consts: root.consts.follow(buffer).map_err(f)?,
            fns: root.fns.follow(buffer).map_err(f)?,
            name_lists: root.name_lists.follow(buffer).map_err(f)?,
            vars: root.vars.follow(buffer).map_err(f)?,
            typedefs: root.typedefs.follow(buffer).map_err(f)?,
            macros: root.macros.follow(buffer).map_err(f)?,
            strings: root.strings.follow(buffer).map_err(f)?,
            unexpressed: root.unexpressed.follow(buffer).map_err(f)?,
            abi: root.abi,
        };
        view.check()?;
        Ok(view)
    }

    /// A name in this record. An invalid index yields the empty string, which
    /// cannot be a C identifier. Use `opt_name` to distinguish missing names.
    pub fn name(&self, name: u32) -> &'b str {
        self.opt_name(name).unwrap_or("")
    }

    /// The spelling, or `None` for [`NONE`], foreign indices or malformed text.
    pub fn opt_name(&self, name: u32) -> Option<&'b str> {
        if name == NONE {
            return None;
        }
        crate::model::name_text(self.name_bytes, self.name_ends, name)
    }

    pub fn fields_of(&self, record: &RecordRow) -> &'b [FieldRow] {
        rows(self.fields, record.fields_start, record.fields_len).unwrap_or(&[])
    }

    pub fn units_of(&self, record: &RecordRow) -> &'b [UnitRow] {
        rows(self.units, record.units_start, record.units_len).unwrap_or(&[])
    }

    pub fn bases_of(&self, record: &RecordRow) -> &'b [BaseRow] {
        rows(self.bases, record.bases_start, record.bases_len).unwrap_or(&[])
    }

    pub fn consts_of(&self, decl: &EnumRow) -> &'b [ConstRow] {
        rows(self.consts, decl.consts_start, decl.consts_len).unwrap_or(&[])
    }

    /// A function type's parameter types.
    pub fn params_of(&self, ty: &TypeRow) -> &'b [u32] {
        rows(self.type_lists, ty.b, ty.c).unwrap_or(&[])
    }

    pub fn param_names(&self, f: &FnRow) -> &'b [u32] {
        rows(self.name_lists, f.params_start, f.params_len).unwrap_or(&[])
    }

    pub fn string_of(&self, m: &MacroRow) -> &'b [u8] {
        rows(self.strings, m.str_start, m.str_len).unwrap_or(&[])
    }

    fn check(&self) -> Result<(), ViewError> {
        let bad = |table, row: usize, what| ViewError::Invalid { table, row: narrow(row).unwrap_or(NONE), what };
        let pointer = crate::Scalar { size: self.abi.pointer_size, align: self.abi.pointer_align };
        if !pointer.is_valid() || self.abi.little_endian > 1 || self.abi.char_signed > 1 {
            return Err(bad(Table::Abi, 0, "invalid pointer layout, byte order or char sign"));
        }
        // Names: ends rising, inside the bytes, each a C identifier, sorted and each once.
        let mut start = 0usize;
        let mut last: Option<&[u8]> = None;
        for (k, end) in self.name_ends.iter().enumerate() {
            let end = at(*end);
            let bytes = self.name_bytes.get(start..end)
                .ok_or_else(|| bad(Table::Names, k, "an end outside the bytes or before the start"))?;
            let text = core::str::from_utf8(bytes).map_err(|error| ViewError::NameUtf8 { row: k, error })?;
            if !is_c_identifier(text) {
                return Err(bad(Table::Names, k, "not a C identifier"));
            }
            if last.is_some_and(|l| l >= bytes) {
                return Err(bad(Table::Names, k, "names out of order or repeated"));
            }
            last = Some(bytes);
            start = end;
        }
        if start != self.name_bytes.len() {
            return Err(bad(Table::Names, self.name_ends.len(), "bytes past the last name"));
        }
        let names = self.name_ends.len();
        let name = |n: u32| at(n) < names;
        let opt_name = |n: u32| n == NONE || name(n);
        let header = |h: u32| at(h) < self.headers.len();
        let ns = |n: u32| n == NONE || at(n) < self.namespaces.len();
        for (k, row) in self.headers.iter().enumerate() {
            if crate::place::Root::from_byte(row.root).is_none() || row.pad != [0; 3] {
                return Err(bad(Table::Headers, k, "a root byte no root has, or padding not zero"));
            }
            if k.checked_sub(1).and_then(|i| self.headers.get(i)).is_some_and(|prev| prev >= row) {
                return Err(bad(Table::Headers, k, "headers out of order or repeated"));
            }
        }
        for (k, row) in self.namespaces.iter().enumerate() {
            if !name(row.name) || !(row.parent == NONE || at(row.parent) < k) {
                return Err(bad(Table::Namespaces, k, "a name or parent out of range"));
            }
        }
        let types = self.types.len();
        for (k, row) in self.types.iter().enumerate() {
            let earlier = |t: u32| at(t) < k;
            let ok = match row.kind {
                tag::VOID => true,
                tag::BOOL => row.scalar().is_some(),
                tag::INT => row.scalar().is_some() && row.integer_kind(self.abi.char_signed == 1).is_some(),
                tag::FLOAT => row.scalar().is_some() && FloatKind::from_byte(row.extra).is_some(),
                tag::POINTER | tag::VA_LIST => earlier(row.a),
                tag::REFERENCE => earlier(row.a) && ValueCategory::from_byte(row.extra).is_some(),
                tag::ARRAY => earlier(row.a),
                tag::FUNCTION => {
                    earlier(row.a)
                        && Conv::from_byte(row.extra).is_some()
                        && rows(self.type_lists, row.b, row.c)
                            .is_some_and(|params| params.iter().all(|p| earlier(*p)))
                }
                tag::RECORD => at(row.a) < self.records.len(),
                tag::ENUM => at(row.a) < self.enums.len(),
                tag::TYPEDEF => at(row.a) < self.typedefs.len(),
                tag::UNEXPRESSIBLE => Unexpressed::from_byte(row.extra).is_some(),
                _ => false,
            };
            if !ok || row.kind > tag::LAST {
                return Err(bad(Table::Types, k, "a kind, a reference or a list no type has"));
            }
        }
        let ty = |t: u32| at(t) < types;
        for (k, row) in self.records.iter().enumerate() {
            let fields = rows(self.fields, row.fields_start, row.fields_len);
            let units = rows(self.units, row.units_start, row.units_len);
            let bases = rows(self.bases, row.bases_start, row.bases_len);
            let (Some(fields), Some(units), Some(bases)) = (fields, units, bases) else {
                return Err(bad(Table::Records, k, "fields, units or bases out of range"));
            };
            if !opt_name(row.name)
                || !ns(row.ns)
                || !header(row.header)
                || RecordKind::from_byte(row.kind).is_none()
                || Relocation::from_byte(row.relocation).is_none()
                || row.complete > 1
            {
                return Err(bad(Table::Records, k, "a name, namespace, header or byte out of range"));
            }
            if row.complete == 0 {
                if row.size != 0 || row.align != 0 || row.pack != 0
                    || !fields.is_empty() || !units.is_empty() || !bases.is_empty()
                {
                    return Err(bad(Table::Records, k, "an incomplete record with a layout"));
                }
            } else if !RecordRow::valid_layout(row.size, row.align, row.pack) {
                return Err(bad(Table::Records, k, "invalid size, alignment or packing"));
            }
            for (j, unit) in units.iter().enumerate() {
                if u64::from(unit.offset).strict_add(u64::from(unit.size)) > row.size {
                    return Err(bad(Table::Units, at(row.units_start).strict_add(j), "a storage unit past the record"));
                }
            }
            for (j, field) in fields.iter().enumerate() {
                let unit_ok = match field.bitfield {
                    0 => {
                        let field_ty = TypeRow::resolved(self.types, self.typedefs, crate::TypeId(field.ty))
                            .map_err(|error| ViewError::TypeResolution {
                                table: Table::Fields,
                                row: at(row.fields_start).strict_add(j),
                                error,
                            })?;
                        field.unit == NONE && field.width == 0
                            && RecordRow::valid_field(row.kind, row.size, field.offset_bits, field_ty, j, fields.len())
                    }
                    1 => field.unit.checked_sub(row.units_start)
                        .and_then(|index| units.get(at(index)))
                        .is_some_and(|u| u.contains(field.offset_bits, field.width, field.name != NONE)),
                    _ => false,
                };
                if !opt_name(field.name) || !ty(field.ty) || !unit_ok {
                    return Err(bad(Table::Fields, at(row.fields_start).strict_add(j), "invalid name, type or field layout"));
                }
            }
            for (j, base) in bases.iter().enumerate() {
                if at(base.record) >= self.records.len() || base.flags > 1 {
                    return Err(bad(Table::Bases, at(row.bases_start).strict_add(j), "a base out of range"));
                }
            }
        }
        for (k, row) in self.enums.iter().enumerate() {
            let Some(consts) = rows(self.consts, row.consts_start, row.consts_len) else {
                return Err(bad(Table::Enums, k, "constants out of range"));
            };
            if !opt_name(row.name) || !ns(row.ns) || !header(row.header)
                || !(row.underlying == NONE || ty(row.underlying))
                || row.complete > 1 || row.scoped > 1
                || (row.complete == 1 && row.underlying == NONE)
                || (row.complete == 0 && row.consts_len != 0)
            {
                return Err(bad(Table::Enums, k, "a name, namespace, header or type out of range"));
            }
            if row.underlying != NONE {
                let base = TypeRow::resolved(self.types, self.typedefs, crate::TypeId(row.underlying))
                    .map_err(|error| ViewError::TypeResolution { table: Table::Enums, row: k, error })?;
                if base.kind != tag::INT || consts.iter().any(|c| !name(c.name) || !base.fits_enumerator(c.value)) {
                    return Err(bad(Table::Enums, k, "invalid enum base, constant name or value"));
                }
            }
        }
        for (k, row) in self.fns.iter().enumerate() {
            let params = rows(self.name_lists, row.params_start, row.params_len);
            let ok = params.is_some_and(|names| names.iter().all(|n| opt_name(*n)))
                && name(row.name)
                && name(row.symbol)
                && ns(row.ns)
                && self.types.get(at(row.ty)).is_some_and(|t| {
                    t.kind == tag::UNEXPRESSIBLE || (t.kind == tag::FUNCTION && t.c == row.params_len)
                })
                && header(row.header)
                && (row.owner == NONE || at(row.owner) < self.records.len())
                && MethodKind::from_byte(row.method).is_some()
                && Linkage::from_byte(row.linkage).is_some()
                && row.body <= 1
                && row.pad == 0;
            if !ok {
                return Err(bad(Table::Fns, k, "a name, type, owner, list, linkage or body out of range"));
            }
        }
        for (k, row) in self.vars.iter().enumerate() {
            let linkage_ok = match Linkage::from_byte(row.linkage) {
                Some(Linkage::External) => row.init <= init::OTHER,
                // A header-local variable is a definition (C's tentative one is zero).
                Some(Linkage::Internal) => (init::ZERO..=init::OTHER).contains(&row.init),
                Some(Linkage::Inline) | None => false,
            };
            let bits_ok = row.init == init::INT || row.init_bits == 0;
            if !name(row.name)
                || !name(row.symbol)
                || !ns(row.ns)
                || !ty(row.ty)
                || !header(row.header)
                || !linkage_ok
                || !bits_ok
                || row.pad != [0; 6]
            {
                return Err(bad(Table::Vars, k, "a name, type, header, linkage or initializer out of range"));
            }
        }
        for (k, row) in self.typedefs.iter().enumerate() {
            if !name(row.name) || !ns(row.ns) || !ty(row.ty) || !header(row.header) {
                return Err(bad(Table::Typedefs, k, "a name, type or header out of range"));
            }
        }
        for (k, row) in self.macros.iter().enumerate() {
            let var = |v: u32| at(v) < self.vars.len();
            // A constant names no variable; a slot or an address names one, and an address's
            // type is its variable's.
            let refs_ok = match row.kind {
                value::INT | value::FLOAT | value::STR => row.var == NONE && row.deref == 0,
                value::SLOT => var(row.var) && row.deref <= 1 && row.str_len == 0,
                value::ADDRESS_OF => self.vars.get(at(row.var)).is_some_and(|v| row.ty == v.ty)
                    && row.deref == 0 && row.value == 0 && row.str_len == 0,
                _ => false,
            };
            let ok = name(row.name)
                && ty(row.ty)
                && header(row.header)
                && row.kind <= value::LAST
                && refs_ok
                && row.pad == [0; 6]
                && rows(self.strings, row.str_start, row.str_len).is_some();
            if !ok {
                return Err(bad(Table::Macros, k, "a name, type, kind or string out of range"));
            }
        }
        for (k, row) in self.unexpressed.iter().enumerate() {
            if !name(row.name)
                || !ns(row.ns)
                || !header(row.header)
                || DeclKind::from_byte(row.kind).is_none()
                || Unexpressed::from_byte(row.cause).is_none()
            {
                return Err(bad(Table::Unexpressed, k, "a name, header, kind or cause out of range"));
            }
        }
        Ok(())
    }
}
