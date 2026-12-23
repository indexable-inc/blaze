# Terminal list Unicode data

The display width code and tables in `src/{lookup,props,width_info}.rs` and
`src/gen/` come from [unicode-width 0.2.3](https://crates.io/crates/unicode-width/0.2.3)
under [MIT](unicode-width.LICENSE-MIT). Only the narrow ambiguous-width mode is used.

`src/breaks.bl` keeps the extended grapheme properties from
[unicode-segmentation 1.13.3](https://crates.io/crates/unicode-segmentation/1.13.3)
under [MIT](unicode-segmentation.LICENSE-MIT).

The generated property tables contain Unicode data under the [Unicode License](UNICODE-LICENSE).
