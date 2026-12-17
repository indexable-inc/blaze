//! The bridge blaze's server speaks: the pinned nightly's `library/proc_macro/src/bridge`,
//! whose sources are part of this crate. A module runs only against a `proc_macro` whose
//! bridge is these sources to the byte: the protocol is not versioned, and another bridge would
//! be read as this one. The module record's key names the toolchain, and the bootstrap builder
//! refuses a toolchain whose bridge sources differ from these.

/// Each file of the bridge, by its name, with its text.
pub(crate) const SOURCES: &[(&str, &str)] = &[
    ("arena.rs", include_str!("../../../library/proc_macro/src/bridge/arena.rs")),
    ("buffer.rs", include_str!("../../../library/proc_macro/src/bridge/buffer.rs")),
    ("client.rs", include_str!("../../../library/proc_macro/src/bridge/client.rs")),
    ("closure.rs", include_str!("../../../library/proc_macro/src/bridge/closure.rs")),
    ("fxhash.rs", include_str!("../../../library/proc_macro/src/bridge/fxhash.rs")),
    ("handle.rs", include_str!("../../../library/proc_macro/src/bridge/handle.rs")),
    ("mod.rs", include_str!("../../../library/proc_macro/src/bridge/mod.rs")),
    ("panic_message.rs", include_str!("../../../library/proc_macro/src/bridge/panic_message.rs")),
    ("rpc.rs", include_str!("../../../library/proc_macro/src/bridge/rpc.rs")),
    ("selfless_reify.rs", include_str!("../../../library/proc_macro/src/bridge/selfless_reify.rs")),
    ("server.rs", include_str!("../../../library/proc_macro/src/bridge/server.rs")),
    ("symbol.rs", include_str!("../../../library/proc_macro/src/bridge/symbol.rs")),
];

/// The server's methods in the pinned bridge's `with_api!` order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Method {
    TrackEnvVar,
    TrackPath,
    LiteralFromStr,
    EmitDiagnostic,
    TsDrop,
    TsClone,
    TsIsEmpty,
    TsExpandExpr,
    TsFromStr,
    TsToString,
    TsFromTokenTree,
    TsConcatTrees,
    TsConcatStreams,
    TsIntoTrees,
    SpanDebug,
    SpanParent,
    SpanSource,
    SpanByteRange,
    SpanStart,
    SpanEnd,
    SpanLine,
    SpanColumn,
    SpanFile,
    SpanLocalFile,
    SpanJoin,
    SpanSubspan,
    SpanResolvedAt,
    SpanSourceText,
    SpanSaveSpan,
    SpanRecoverProcMacroSpan,
    SymbolNormalizeAndValidateIdent,
}

/// The request tag indexes this table directly.
pub const METHODS: [(Method, &str); 31] = [
    Method::TrackEnvVar.entry(),
    Method::TrackPath.entry(),
    Method::LiteralFromStr.entry(),
    Method::EmitDiagnostic.entry(),
    Method::TsDrop.entry(),
    Method::TsClone.entry(),
    Method::TsIsEmpty.entry(),
    Method::TsExpandExpr.entry(),
    Method::TsFromStr.entry(),
    Method::TsToString.entry(),
    Method::TsFromTokenTree.entry(),
    Method::TsConcatTrees.entry(),
    Method::TsConcatStreams.entry(),
    Method::TsIntoTrees.entry(),
    Method::SpanDebug.entry(),
    Method::SpanParent.entry(),
    Method::SpanSource.entry(),
    Method::SpanByteRange.entry(),
    Method::SpanStart.entry(),
    Method::SpanEnd.entry(),
    Method::SpanLine.entry(),
    Method::SpanColumn.entry(),
    Method::SpanFile.entry(),
    Method::SpanLocalFile.entry(),
    Method::SpanJoin.entry(),
    Method::SpanSubspan.entry(),
    Method::SpanResolvedAt.entry(),
    Method::SpanSourceText.entry(),
    Method::SpanSaveSpan.entry(),
    Method::SpanRecoverProcMacroSpan.entry(),
    Method::SymbolNormalizeAndValidateIdent.entry(),
];

impl Method {
    const fn entry(self) -> (Self, &'static str) {
        (self, self.name())
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::TrackEnvVar => "track_env_var",
            Self::TrackPath => "track_path",
            Self::LiteralFromStr => "literal_from_str",
            Self::EmitDiagnostic => "emit_diagnostic",
            Self::TsDrop => "ts_drop",
            Self::TsClone => "ts_clone",
            Self::TsIsEmpty => "ts_is_empty",
            Self::TsExpandExpr => "ts_expand_expr",
            Self::TsFromStr => "ts_from_str",
            Self::TsToString => "ts_to_string",
            Self::TsFromTokenTree => "ts_from_token_tree",
            Self::TsConcatTrees => "ts_concat_trees",
            Self::TsConcatStreams => "ts_concat_streams",
            Self::TsIntoTrees => "ts_into_trees",
            Self::SpanDebug => "span_debug",
            Self::SpanParent => "span_parent",
            Self::SpanSource => "span_source",
            Self::SpanByteRange => "span_byte_range",
            Self::SpanStart => "span_start",
            Self::SpanEnd => "span_end",
            Self::SpanLine => "span_line",
            Self::SpanColumn => "span_column",
            Self::SpanFile => "span_file",
            Self::SpanLocalFile => "span_local_file",
            Self::SpanJoin => "span_join",
            Self::SpanSubspan => "span_subspan",
            Self::SpanResolvedAt => "span_resolved_at",
            Self::SpanSourceText => "span_source_text",
            Self::SpanSaveSpan => "span_save_span",
            Self::SpanRecoverProcMacroSpan => "span_recover_proc_macro_span",
            Self::SymbolNormalizeAndValidateIdent => "symbol_normalize_and_validate_ident",
        }
    }

    #[cfg(test)]
    pub(crate) fn tag(self) -> u8 {
        use crate::TestValue as _;
        let index = METHODS.iter().position(|entry| entry.0 == self).required("bridge method has a tag");
        u8::try_from(index).required("bridge tag fits one byte")
    }

    pub fn of(tag: u8) -> Option<Method> {
        METHODS.get(usize::from(tag)).map(|it| it.0)
    }
}

#[cfg(test)]
mod tests {
    use super::{METHODS, Method, SOURCES};
    use crate::TestValue as _;

    fn source(name: &str) -> &'static str {
        SOURCES.iter().find(|it| it.0 == name).required(name).1
    }

    /// The names in `with_api!`, in order, from the bridge's `mod.rs`.
    fn api_names() -> impl Iterator<Item = &'static str> {
        let module = source("mod.rs");
        let start = module.find("macro_rules! with_api").required("with_api definition");
        let body = &module[start..];
        let end = body.find("\n    };\n}").required("with_api terminator");
        body[..end]
            .lines()
            .filter_map(|line| line.trim().strip_prefix("fn "))
            .map(|rest| &rest[..rest.find('(').required("method arguments")])
    }

    #[test]
    fn the_methods_are_the_bridges_in_its_order() {
        assert!(METHODS.iter().map(|it| it.1).eq(api_names()));
        assert!(METHODS.windows(2).all(|pair| pair[0].0 < pair[1].0));
        for (tag, (method, _)) in METHODS.iter().enumerate() {
            assert_eq!(usize::from(method.tag()), tag);
            assert_eq!(Method::of(method.tag()), Some(*method));
        }
        assert_eq!(Method::of(u8::try_from(METHODS.len()).required("tag fits one byte")), None);
    }

    #[test]
    fn the_encodings_the_server_assumes_are_the_bridges() {
        let module = source("mod.rs");
        let rpc = source("rpc.rs");
        let client = source("client.rs");
        let buffer = source("buffer.rs");
        let closure = source("closure.rs");
        // `wire.rs`'s tags.
        assert!(module.contains("enum Option<T> {\n        Some(t),\n        None,\n    }"));
        assert!(module.contains("enum Result<T, E> {\n        Ok(t),\n        Err(e),\n    }"));
        assert!(module.contains("Included(x),\n        Excluded(x),\n        Unbounded,"));
        assert!(
            rpc.contains("#[cfg(target_pointer_width = \"64\")]\nrpc_encode_decode!(le usize);")
        );
        // A narrower client's `usize` is padded to eight bytes, so every client's is eight.
        assert!(rpc.contains("const MAX_USIZE_SIZE: usize = 8;"));
        assert!(rpc.contains("*r = &r[MAX_USIZE_SIZE..];"));
        // A request is its tag, then its arguments in order; a reply is
        // `Result<_, PanicMessage>`.
        assert!(client.contains("ApiTags::$method.encode(&mut buf, &mut ());\n                    $($arg.encode(&mut buf, &mut ());)*"));
        assert!(client.contains("Result::<_, PanicMessage>::decode(&mut &buf[..], &mut ())"));
        // `run.rs`'s layouts: the buffer's five words and the closure's two.
        assert!(buffer.contains(
            "#[repr(C)]\npub struct Buffer {\n    data: *mut u8,\n    len: usize,\n    capacity: usize,\n    reserve: extern \"C\" fn(Buffer, usize) -> Buffer,\n    drop: extern \"C\" fn(Buffer),\n}"
        ));
        assert!(closure.contains(
            "#[repr(C)]\npub(super) struct Closure<'a> {\n    call: extern \"C\" fn(*mut Env, Buffer) -> Buffer,\n    env: *mut Env,"
        ));
        // `guest/shim.rs`'s `Client`: one function pointer, called with the config.
        assert!(client.contains(
            "#[repr(C)]\n#[derive(Copy, Clone)]\npub struct Client {\n    pub(super) run: extern \"C\" fn(BridgeConfig<'_>) -> Buffer,\n}"
        ));
        assert!(module.contains(
            "#[repr(C)]\npub struct BridgeConfig<'a> {\n    /// Buffer used to pass initial input to the client.\n    input: Buffer,\n\n    /// Server-side function that the client uses to make requests.\n    dispatch: closure::Closure<'a>,\n\n    /// If 'true', always invoke the default panic hook\n    force_show_panics: bool,\n}"
        ));
    }
}
