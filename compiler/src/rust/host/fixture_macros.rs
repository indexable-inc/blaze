// The macro crate of the confined tests. `dev host` compiles it without its attributes, which
// stand alone on their lines, as macros.zig does for a macro crate.
extern crate proc_macro;
use proc_macro::{Ident, Span, TokenStream, TokenTree};

/// What it prints must not reach the answer.
#[proc_macro]
pub fn same(input: TokenStream) -> TokenStream {
    println!("same");
    input
}

/// Whether anything outside the grant can be read, or the library's path is known.
#[proc_macro]
pub fn opens(_: TokenStream) -> TokenStream {
    let open = std::fs::read_dir("..").is_ok() || std::fs::read("/etc/hosts").is_ok() || std::env::var_os("BLAZE_MACRO_HOST").is_some();
    unit(if open { "Opened" } else { "Closed" })
}

fn unit(name: &str) -> TokenStream {
    let word = |s| TokenTree::Ident(Ident::new(s, Span::call_site()));
    [word("pub"), word("struct"), word(name), TokenTree::Punct(proc_macro::Punct::new(';', proc_macro::Spacing::Alone))].into_iter().collect()
}

/// `struct NAMEShown;`
#[proc_macro_derive(Show, attributes(show))]
pub fn show(input: TokenStream) -> TokenStream {
    let mut words = input.into_iter().filter_map(|t| if let TokenTree::Ident(i) = t { Some(i.to_string()) } else { None });
    words.find(|w| w == "struct").expect("only structs");
    unit(&format!("{}Shown", words.next().unwrap()))
}

/// Asks where its input stands.
#[proc_macro]
pub fn placed(input: TokenStream) -> TokenStream {
    let span = input.into_iter().next().unwrap().span();
    unit(&format!("Line{}Column{}", span.line(), span.column()))
}

/// Joins the first and the last token, in either order.
#[proc_macro]
pub fn joined(input: TokenStream) -> TokenStream {
    let spans: Vec<_> = input.into_iter().map(|t| t.span()).collect();
    let (first, last) = (spans[0], spans[spans.len() - 1]);
    let all = first.join(last).unwrap();
    assert_eq!(all.byte_range(), last.join(first).unwrap().byte_range());
    unit(&format!("Line{}Column{}To{}", all.line(), all.column(), all.column() + all.byte_range().len()))
}

/// The ends of the input, and the text from the first token to the last.
#[proc_macro]
pub fn parts(input: TokenStream) -> TokenStream {
    let spans: Vec<_> = input.into_iter().map(|t| t.span()).collect();
    let (first, last) = (spans[0], spans[spans.len() - 1]);
    let all = first.join(last).unwrap();
    assert_eq!(all.source_text().unwrap(), "ab /* \u{e9} */ cd");
    assert_eq!((all.end().line(), all.end().column()), (last.line(), last.column() + 2));
    assert_eq!(all.end().byte_range(), last.end().start().byte_range());
    assert_eq!(all.start().byte_range(), first.byte_range().start..first.byte_range().start);
    assert_eq!(all.start().source_text().unwrap(), "");
    unit("Parts")
}

/// Reads a file of the package that calls it.
#[proc_macro]
pub fn reads(_: TokenStream) -> TokenStream {
    let dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    unit(std::fs::read_to_string(format!("{dir}/notes")).expect("no notes").trim())
}

#[proc_macro]
pub fn crash(_: TokenStream) -> TokenStream { std::process::abort() }

/// Adds `struct ARGS;` after the item, or nothing without arguments.
#[proc_macro_attribute]
pub fn beside(args: TokenStream, item: TokenStream) -> TokenStream {
    if args.is_empty() { return item; }
    item.into_iter().chain(unit(&args.to_string())).collect()
}

/// `a .. b | c`: fails unless the join of `a` and `b` has the hygiene of `c`.
#[proc_macro]
pub fn whose(input: TokenStream) -> TokenStream {
    let context = |s: Span| { let text = format!("{s:?}"); text[..text.find(' ').unwrap()].to_string() };
    let spans: Vec<_> = input.into_iter().map(|t| t.span()).collect();
    let n = spans.len();
    assert_eq!(context(spans[0].join(spans[n - 3]).unwrap()), context(spans[n - 1]));
    TokenStream::new()
}

/// Finds the real path of a file of the package that calls it, and may not leave that package.
#[proc_macro]
pub fn real(input: TokenStream) -> TokenStream {
    let dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let notes = std::path::Path::new(&dir).join("./notes");
    assert_eq!(notes.canonicalize().unwrap(), std::path::Path::new(&dir).join("notes"));
    assert!(std::fs::read_dir(&dir).unwrap().count() == 3 && std::fs::read_dir(format!("{dir}/..")).is_err());
    assert!(std::env::vars().all(|(name, _)| !name.starts_with("DYLD_") && !name.starts_with("BLAZE_")));
    if !input.is_empty() { std::fs::read("/etc/hosts").expect("no hosts"); }
    unit("Real")
}

static KEPT: std::sync::LazyLock<std::sync::Mutex<Vec<String>>> = std::sync::LazyLock::new(Default::default);

/// Remembers its input for `tells`, and makes nothing. Without input it only prepares to.
#[proc_macro]
pub fn keeps(input: TokenStream) -> TokenStream {
    let mut kept = KEPT.lock().unwrap();
    if !input.is_empty() { kept.push(input.to_string()); }
    TokenStream::new()
}

/// `struct ToldNAMES;` of all that `keeps` saw in this crate.
#[proc_macro]
pub fn tells(_: TokenStream) -> TokenStream { unit(&format!("Told{}", KEPT.lock().unwrap().concat())) }

static COUNTED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// `struct CountedNLineL;`: the how many-th call this is, and where. It counts before it asks.
#[proc_macro]
pub fn counts(_: TokenStream) -> TokenStream {
    let n = 1 + COUNTED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    unit(&format!("Counted{n}Line{}", Span::call_site().start().line()))
}
