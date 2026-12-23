const fn string(mark: &'static str) -> crate::Region {
    crate::Region {
        open: mark,
        close: mark,
        kind: "string",
        multiline: true,
        nested: false,
        escape: Some('\\'),
    }
}
const fn comment(mark: &'static str) -> crate::Region {
    crate::Region {
        open: mark,
        close: "",
        kind: "comment",
        multiline: false,
        nested: false,
        escape: None,
    }
}
const BLOCK: crate::Region = crate::Region {
    close: "*/",
    multiline: true,
    ..comment("/*")
};
const DOUBLE: crate::Region = string("\"");
const SINGLE: crate::Region = string("'");
const OPS: &str = "+-*/%=!<>&|^~?";
const CALL: (&str, &str) = ("(", "function");
const MEMBER: (&str, &str) = (".", "property");
const BOOL: (&str, &str) = ("true false", "constant");
const RUST_WORDS: (&str, &str) = (
    "as async await break const continue crate dyn else enum extern fn for if impl in let loop match mod move mut pub ref return static struct super trait type union unsafe use where while yield",
    "keyword",
);
const PRIMITIVES: (&str, &str) = (
    "bool char str f32 f64 i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize",
    "type",
);
const SELF: (&str, &str) = ("self", "variable.builtin");

pub const RUST: crate::Language = crate::Language {
    regions: &[
        comment("//"),
        crate::Region {
            nested: true,
            ..BLOCK
        },
        crate::Region {
            close: "]",
            kind: "attribute",
            ..comment("#[")
        },
        DOUBLE,
        crate::Region {
            multiline: false,
            ..SINGLE
        },
    ],
    words: &[
        RUST_WORDS,
        PRIMITIVES,
        BOOL,
        SELF,
        ("Some None Ok Err", "constructor"),
    ],
    following: &[("fn", "function"), ("struct enum trait type union", "type")],
    label: Some('\''),
    suffixes: &[CALL, ("!", "function")],
    prefixes: &[MEMBER],
    operators: OPS,
    uppercase: "type",
    ..crate::EMPTY
};

pub const BLAZE: crate::Language = crate::Language {
    words: &[
        RUST_WORDS,
        PRIMITIVES,
        BOOL,
        SELF,
        ("Some None Ok Err", "constructor"),
        ("inline comptime using with via code pure sealed is", "keyword"),
    ],
    ..RUST
};

pub const BASH: crate::Language = crate::Language {
    regions: &[
        comment("#"),
        DOUBLE,
        crate::Region {
            escape: None,
            ..SINGLE
        },
        string("`"),
    ],
    words: &[
        (
            "if then elif else fi case esac while until for do done in function select time coproc",
            "keyword",
        ),
        BOOL,
    ],
    prefixes: &[("$", "variable.builtin")],
    operators: OPS,
    command_start: true,
    ..crate::EMPTY
};

const JS: (&str, &str) = (
    "as async await break case catch class const continue debugger default delete do else export extends finally for from function get if import in instanceof let new of return set static switch throw try typeof var void while with yield",
    "keyword",
);
const SPECIAL: (&str, &str) = ("true false null undefined NaN Infinity", "constant");
const THIS: (&str, &str) = ("this super", "variable.builtin");

pub const JAVASCRIPT: crate::Language = crate::Language {
    regions: &[comment("//"), BLOCK, DOUBLE, SINGLE, string("`")],
    words: &[JS, SPECIAL, THIS],
    following: &[
        ("function", "function"),
        ("class", "type"),
        ("new", "constructor"),
    ],
    prefixes: &[
        MEMBER,
        ("@", "attribute"),
        ("</", "constructor"),
        ("<", "constructor"),
    ],
    suffixes: &[CALL, (":", "property")],
    operators: OPS,
    uppercase: "type",
    quoted_key: ":",
    ..crate::EMPTY
};
pub const TYPESCRIPT: crate::Language = crate::Language {
    words: &[
        JS,
        SPECIAL,
        THIS,
        (
            "abstract declare enum implements interface keyof namespace private protected public readonly satisfies type infer asserts override",
            "keyword",
        ),
        (
            "any unknown never string number boolean bigint symbol object",
            "type",
        ),
    ],
    suffixes: &[CALL],
    following: &[
        ("function", "function"),
        ("class interface type enum", "type"),
        ("new", "constructor"),
    ],
    ..JAVASCRIPT
};

pub const PYTHON: crate::Language = crate::Language {
    regions: &[comment("#"), string("\"\"\""), string("'''"), SINGLE, DOUBLE],
    words: &[
        (
            "and as assert async await break case class continue def del elif else except finally for from global if import in is lambda match nonlocal not or pass raise return try while with yield",
            "keyword",
        ),
        ("False True None", "constant"),
        SELF,
    ],
    following: &[("def", "function"), ("class", "type")],
    prefixes: &[MEMBER, ("@", "attribute")],
    suffixes: &[CALL],
    operators: OPS,
    uppercase: "type",
    ..crate::EMPTY
};

pub const JSON: crate::Language = crate::Language {
    regions: &[DOUBLE, comment("//"), BLOCK],
    words: &[("true false null", "constant")],
    quoted_key: ":",
    ..crate::EMPTY
};
