# A name says each thing once

`window::Window` says the same word twice, and says nothing the second time. Our packages do it 1,835 times. It is not careless naming: a
package that is about one thing has to name the package and the thing, and there is only one good word. So the language has to give.

## What a bare name means

The first that fits:

1. a local or a type parameter,
2. a definition of this package, whatever file it is in,
3. **the main thing of a package: the one that has the name of the package.** `Window` is `Window` of the package `window`, `FileSystem` is that of
   `file-system`, `legalize(x)` calls the function of `legalize`.

Everything else of another package is written with the package: `window::Error`, `http::Server`. There the word adds something.

| Before | Now |
|---|---|
| `use blaze_window::Window;` and `Window` | `Window` |
| `crate::window::Window` | `Window` |
| `blaze_window::Error` | `window::Error` |
| `tls::TlsError` | `tls::Error` |

## Why this is safe

- **One spelling.** `window::Window` is accepted when read and printed as `Window`, unless this package has a `Window` of its own. Then the longer
  form is the right one.
- **Nothing changes silently.** The store keeps what a name refers to, not its spelling. If a package gets a `Window` of its own, places that
  meant the other are printed as `window::Window` from then on. After an edit of the text, a place that was not edited and now means something else is an error.
- **No list to learn.** `Vec`, `String` and `Path` need no place in a list of names that are always there: they are the main things of `vec`, `string` and `path`.
- **A reader finds it.** `Window` is defined here or in the package `window`. There is no third place.

## The rest of a name

A name does not begin with the name of its package: `tls::Error`, not `tls::TlsError`. This is advice and not an error, since a word can be
needed: `path::Buf` is worse than `PathBuf`. The 173 names that do it were decided once, in the rewrite.

Most repetition goes away without any name. A method needs none (`window.close()`), and neither does a value whose type is known (`.Hidden`).
