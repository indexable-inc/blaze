//! `#[derive(Layout)]` and `#[derive(Component)]` for harness-native-flecs.
//!
//! `Layout` writes the type's recipe (hyperion-layout): every field's name, `offset_of!` and the recipe of its type, the size and
//! the alignment, so its layout hash changes whenever any of those does, in this type or in a type it holds. A fieldless enum is
//! an enum recipe with its constants (reflected as a flecs enum); an enum with data is a flecs opaque type that reads as a choice
//! of its variants (each holds at most one value), hashed by its size, alignment, variant names and field type names (a change
//! inside a field's own type does not reach that hash).
//! `Component` is `Layout` plus the world name (the type's name) by which every image, the host and each module, finds it.
use proc_macro::TokenStream;
use proc_macro2::TokenStream as T2;
use quote::quote;
use syn::{Data, DeriveInput, Fields, parse_macro_input};

#[proc_macro_derive(Layout, attributes(den))]
pub fn derive_layout(input: TokenStream) -> TokenStream {
    let di = parse_macro_input!(input as DeriveInput);
    layout(&di).unwrap_or_else(syn::Error::into_compile_error).into()
}

#[proc_macro_derive(Component, attributes(den))]
pub fn derive_component(input: TokenStream) -> TokenStream {
    let di = parse_macro_input!(input as DeriveInput);
    let name = &di.ident;
    let world_name = name.to_string();
    let out = layout(&di).map(|l| {
        quote! {
            #l
            impl ::harness_native_flecs::__private::ApiComponent for #name {
                const NAME: &'static str = #world_name;
                const API_CRATE: &'static str = env!("CARGO_PKG_NAME");
            }
        }
    });
    out.unwrap_or_else(syn::Error::into_compile_error).into()
}

fn layout(di: &DeriveInput) -> syn::Result<T2> {
    if !di.generics.params.is_empty() {
        return Err(syn::Error::new_spanned(&di.generics, "a harness-native-flecs layout type cannot be generic"));
    }
    let name = &di.ident;
    let p = quote!(::harness_native_flecs::__private);
    let mut proof = Vec::new();
    let mut enum_tags = Vec::new();
    let recipe = match &di.data {
        Data::Struct(s) => {
            // Opaque field readers form references, so every field must have
            // its natural alignment even when nested inside another recipe.
            for attr in di.attrs.iter().filter(|attr| attr.path().is_ident("repr")) {
                let repr = attr.parse_args_with(
                    syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                )?;
                if repr.iter().any(|item| item.path().is_ident("packed")) {
                    return Err(syn::Error::new_spanned(attr, "reflected fields require natural alignment"));
                }
            }
            for field in &s.fields {
                let ty = &field.ty;
                proof.push(quote!(#p::layout_proof::<#ty>()?;));
            }
            let fields: Vec<T2> = match &s.fields {
                Fields::Named(f) => f
                    .named
                    .iter()
                    .map(|f| {
                        let id = f.ident.as_ref().ok_or_else(|| syn::Error::new_spanned(f, "missing field name"))?;
                        let ty = &f.ty;
                        let n = id.to_string();
                        Ok(quote!(#p::Field { name: #p::raw_name(#n), offset: ::core::mem::offset_of!(#name, #id), ty: <#ty as #p::Layout>::RECIPE }))
                    })
                    .collect::<syn::Result<_>>()?,
                Fields::Unnamed(f) => f
                    .unnamed
                    .iter()
                    .enumerate()
                    .map(|(i, f)| {
                        let idx = syn::Index::from(i);
                        let ty = &f.ty;
                        let n = i.to_string();
                        quote!(#p::Field { name: #n, offset: ::core::mem::offset_of!(#name, #idx), ty: <#ty as #p::Layout>::RECIPE })
                    })
                    .collect(),
                Fields::Unit => Vec::new(),
            };
            quote!(#p::Recipe::Struct { fields: &[#(#fields),*], size: ::core::mem::size_of::<#name>(), align: ::core::mem::align_of::<#name>() })
        }
        Data::Enum(e) if e.variants.iter().all(|v| matches!(v.fields, Fields::Unit)) => {
            // A Rust discriminant need not be stored as its numeric value.
            // Even repr(u8, align(4)) includes unreadable trailing padding.
            let mut width = quote!(0);
            let mut repr_ty = syn::Ident::new("isize", name.span());
            for attr in di.attrs.iter().filter(|attr| attr.path().is_ident("repr")) {
                let repr = attr.parse_args_with(
                    syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                )?;
                for item in repr {
                    if let Some(id) = item.path().get_ident() {
                        if matches!(id.to_string().as_str(), "u128" | "i128") {
                            return Err(syn::Error::new_spanned(id, "reflected enum tags must fit in 64 bits"));
                        }
                        if matches!(id.to_string().as_str(), "u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "u64" | "i64" | "usize" | "isize") {
                            width = quote!(::core::mem::size_of::<::core::primitive::#id>());
                            repr_ty = id.clone();
                        }
                    }
                }
            }
            proof.push(quote! {
                if ::core::mem::size_of::<Self>() != #width {
                    return ::core::option::Option::None;
                }
            });
            // Recipes and goldens share the same signed slot. Preserve the high
            // bit of unsigned 64-bit tags, including pointer-sized tags.
            let repr = repr_ty.to_string();
            for v in &e.variants {
                let vi = &v.ident;
                let raw = quote!(#p::discriminant(&#name::#vi));
                let tag = match repr.as_str() {
                    "i64" => raw,
                    "u64" => quote!(#raw.cast_signed()),
                    "usize" => quote!(#p::Cast::<::core::primitive::usize, ::core::primitive::u64>::widen(#raw).cast_signed()),
                    _ => quote!(#p::Cast::<::core::primitive::#repr_ty, ::core::primitive::i64>::widen(#raw)),
                };
                enum_tags.push((vi.to_string(), tag));
            }
            let consts = enum_tags.iter().map(|(n, tag)| quote!((#n, #tag)));
            quote!(#p::Recipe::Enum {
                kind: #p::EnumKind::Enum,
                consts: &[#(#consts),*],
                tag: match ::core::mem::size_of::<#name>() {
                    1 => <::core::primitive::u8 as #p::Layout>::RECIPE,
                    2 => <::core::primitive::u16 as #p::Layout>::RECIPE,
                    4 => <::core::primitive::u32 as #p::Layout>::RECIPE,
                    _ => <::core::primitive::u64 as #p::Layout>::RECIPE,
                },
                size: ::core::mem::size_of::<#name>(),
                align: ::core::mem::align_of::<#name>(),
            })
        }
        Data::Enum(e) => {
            let variants: Vec<String> = e
                .variants
                .iter()
                .map(|v| {
                    let tys: Vec<String> = v.fields.iter().map(|f| f.ty.clone()).map(|t| quote!(#t).to_string()).collect();
                    format!("{}({})", v.ident, tys.join(", "))
                })
                .collect();
            let text = format!("enum {name} {{ {} }}", variants.join(", "));
            let mut described = Vec::new();
            let mut arms = Vec::new();
            for (i, v) in e.variants.iter().enumerate() {
                let vi = &v.ident;
                let n = vi.to_string();
                match &v.fields {
                    Fields::Unit => {
                        described.push(quote!(#p::Variant { name: #n, data: ::core::option::Option::None }));
                        arms.push(quote!(#name::#vi => (#i, ::core::ptr::null())));
                    }
                    Fields::Unnamed(f) if f.unnamed.len() == 1 => {
                        let field = f.unnamed.first().ok_or_else(|| syn::Error::new_spanned(v, "missing variant payload"))?;
                        let ty = &field.ty;
                        proof.push(quote!(#p::layout_proof::<#ty>()?;));
                        described.push(quote!(#p::Variant { name: #n, data: ::core::option::Option::Some(<#ty as #p::Layout>::RECIPE) }));
                        arms.push(quote!(#name::#vi(x) => (#i, ::core::ptr::from_ref(x).cast())));
                    }
                    Fields::Named(f) if f.named.len() == 1 => {
                        let payload = f.named.first().ok_or_else(|| syn::Error::new_spanned(v, "missing variant payload"))?;
                        let field = payload.ident.as_ref().ok_or_else(|| syn::Error::new_spanned(payload, "missing field name"))?;
                        let ty = &payload.ty;
                        proof.push(quote!(#p::layout_proof::<#ty>()?;));
                        described.push(quote!(#p::Variant { name: #n, data: ::core::option::Option::Some(<#ty as #p::Layout>::RECIPE) }));
                        arms.push(quote!(#name::#vi { #field } => (#i, ::core::ptr::from_ref(#field).cast())));
                    }
                    Fields::Named(_) | Fields::Unnamed(_) => {
                        return Err(syn::Error::new_spanned(
                            v,
                            "a variant of a harness-native-flecs enum holds at most one value: put several in a struct, so flecs can name them",
                        ));
                    }
                }
            }
            quote!(#p::Recipe::Opaque {
                shape: &#p::Recipe::Prim { name: #text, kind: #p::Prim::Ptr, size: ::core::mem::size_of::<#name>(), align: ::core::mem::align_of::<#name>() },
                form: #p::Form::OneOf {
                    variants: &[#(#described),*],
                    get: {
                        /// # Safety
                        /// `src` must address an aligned, live enum shared through
                        /// the last use of the returned payload pointer.
                        // SAFETY: each arm borrows its payload in place, including
                        // ZSTs. Only a unit variant returns a null pointer.
                        unsafe fn which(src: *const ::core::primitive::u8) -> (::core::primitive::usize, *const ::core::primitive::u8) {
                            // SAFETY: the caller lends this enum. Matching a shared
                            // reference projects only its initialized active payload.
                            match unsafe { &*src.cast::<#name>() } {
                                #(#arms),*
                            }
                        }
                        which
                    },
                },
                serialize: #p::serialize::<#name>,
            })
        }
        Data::Union(_) => return Err(syn::Error::new_spanned(name, "a harness-native-flecs layout type cannot be a union")),
    };
    let golden = golden::emit(di, &proc_macro::Span::call_site().file(), enum_tags)?;
    Ok(quote! {
        impl #p::Layout for #name {
            const RECIPE: &'static #p::Recipe = &#recipe;

            fn proof() -> ::core::option::Option<#p::Proof<Self>> {
                #(#proof)*
                // SAFETY: nonpacked struct offsets come from offset_of! and
                // all nested recipes are proved. Numeric tags have no padding
                // or are empty. Data enums use a typed match on the live value.
                ::core::option::Option::Some(unsafe { #p::Proof::<Self>::new() })
            }
        }
        #golden
    })
}

mod golden;
