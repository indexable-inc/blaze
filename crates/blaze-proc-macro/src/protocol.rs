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

macro_rules! bridge_methods {
    ($($method:ident => $name:literal),+ $(,)?) => {
        /// The server's methods in `with_api!` order. Each discriminant starts a request.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Method { $($method),+ }

        impl Method {
            pub fn name(self) -> &'static str {
                match self { $(Self::$method => $name),+ }
            }
        }

        /// The methods by their tag, with their names in `with_api!`.
        pub const METHODS: [(Method, &str); 31] = [$( (Method::$method, $name) ),+];
    };
}

bridge_methods! {
    TrackEnvVar => "track_env_var",
    TrackPath => "track_path",
    LiteralFromStr => "literal_from_str",
    EmitDiagnostic => "emit_diagnostic",
    TsDrop => "ts_drop",
    TsClone => "ts_clone",
    TsIsEmpty => "ts_is_empty",
    TsExpandExpr => "ts_expand_expr",
    TsFromStr => "ts_from_str",
    TsToString => "ts_to_string",
    TsFromTokenTree => "ts_from_token_tree",
    TsConcatTrees => "ts_concat_trees",
    TsConcatStreams => "ts_concat_streams",
    TsIntoTrees => "ts_into_trees",
    SpanDebug => "span_debug",
    SpanParent => "span_parent",
    SpanSource => "span_source",
    SpanByteRange => "span_byte_range",
    SpanStart => "span_start",
    SpanEnd => "span_end",
    SpanLine => "span_line",
    SpanColumn => "span_column",
    SpanFile => "span_file",
    SpanLocalFile => "span_local_file",
    SpanJoin => "span_join",
    SpanSubspan => "span_subspan",
    SpanResolvedAt => "span_resolved_at",
    SpanSourceText => "span_source_text",
    SpanSaveSpan => "span_save_span",
    SpanRecoverProcMacroSpan => "span_recover_proc_macro_span",
    SymbolNormalizeAndValidateIdent => "symbol_normalize_and_validate_ident",
}

impl Method {
    pub fn of(tag: u8) -> Option<Method> {
        METHODS.get(usize::from(tag)).map(|it| it.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The names in `with_api!`, in order, from the bridge's `mod.rs`.
    fn api_names() -> Vec<&'static str> {
        let module = SOURCES.iter().find(|it| it.0 == "mod.rs").unwrap().1;
        let start = module.find("macro_rules! with_api").unwrap();
        let body = &module[start..];
        let end = body.find("\n    };\n}").unwrap();
        body[..end]
            .lines()
            .filter_map(|line| line.trim().strip_prefix("fn "))
            .map(|rest| &rest[..rest.find('(').unwrap()])
            .collect() // alloc: test
    }

    #[test]
    fn the_methods_are_the_bridges_in_its_order() {
        let names: Vec<&str> = METHODS.iter().map(|it| it.1).collect(); // alloc: test
        assert_eq!(names, api_names());
        for (tag, (method, _)) in METHODS.iter().enumerate() {
            assert_eq!(*method as usize, tag);
            assert_eq!(Method::of(tag as u8), Some(*method));
        }
        assert_eq!(Method::of(METHODS.len() as u8), None);
    }

    #[test]
    fn the_encodings_the_server_assumes_are_the_bridges() {
        let module = SOURCES.iter().find(|it| it.0 == "mod.rs").unwrap().1;
        let rpc = SOURCES.iter().find(|it| it.0 == "rpc.rs").unwrap().1;
        let client = SOURCES.iter().find(|it| it.0 == "client.rs").unwrap().1;
        let buffer = SOURCES.iter().find(|it| it.0 == "buffer.rs").unwrap().1;
        let closure = SOURCES.iter().find(|it| it.0 == "closure.rs").unwrap().1;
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
