//! Loads a crate's module tree from its root file (todo.md, Phase 5).
//!
//! The loader follows `mod name;` declarations with the Rust 2018 path rules.
//! A module `name` declared in a directory `dir` is read from `dir/name.rs` or
//! `dir/name/mod.rs`, and the modules it declares live in `dir/name/`. Inline
//! `mod name { .. }` blocks also get the `dir/name/` directory for their own
//! `mod` declarations.
//!
//! Every module is loaded, including those behind `#[cfg(..)]`. The verifier
//! may therefore check code the build would not compile. `#[path]` attributes
//! are rejected, because they need separate handling.

use std::fmt;
use std::path::{Path, PathBuf};

/// Why a crate could not be loaded.
#[derive(Debug)]
pub enum LoadError {
    /// A file could not be read.
    Io {
        /// The file that failed.
        path: PathBuf,
        /// The underlying error.
        err: std::io::Error,
    },
    /// A file is not valid Rust.
    Parse {
        /// The file that failed.
        path: PathBuf,
        /// The parse error.
        err: syn::Error,
    },
    /// A `mod name;` has no file, or has two candidate files.
    Module {
        /// The file that declares the module.
        from: PathBuf,
        /// The module name.
        name: String,
        /// What went wrong, including the candidate paths.
        reason: String,
    },
    /// The crate uses a construct the loader does not handle.
    Unsupported {
        /// The file with the construct.
        path: PathBuf,
        /// A description of the construct.
        what: String,
    },
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { path, err } => write!(f, "cannot read `{}`: {err}", path.display()),
            Self::Parse { path, err } => write!(f, "`{}`: {err}", path.display()),
            Self::Module { from, name, reason } => write!(
                f,
                "module `{name}` declared in `{}`: {reason}",
                from.display()
            ),
            Self::Unsupported { path, what } => {
                write!(f, "`{}`: {what} is not supported", path.display())
            }
        }
    }
}

impl std::error::Error for LoadError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io { err, .. } => Some(err),
            Self::Parse { err, .. } => Some(err),
            Self::Module { .. } | Self::Unsupported { .. } => None,
        }
    }
}

/// Loads the crate whose root file is `root` (for example `src/lib.rs`) and
/// returns the file with every `mod name;` replaced by its contents.
///
/// # Errors
///
/// Returns an error when a file cannot be read or parsed, when a `mod`
/// declaration has no file or two files, or when a `#[path]` attribute appears.
pub fn load_crate(root: &Path) -> Result<syn::File, LoadError> {
    let mut file = parse_file(root)?;
    tag_source_file(&mut file.items, root);
    let dir = root.parent().map(Path::to_path_buf).unwrap_or_default();
    expand_items(&mut file.items, root, &dir)?;
    Ok(file)
}

fn parse_file(path: &Path) -> Result<syn::File, LoadError> {
    let text = std::fs::read_to_string(path).map_err(|err| LoadError::Io {
        path: path.to_path_buf(),
        err,
    })?;
    syn::parse_file(&text).map_err(|err| LoadError::Parse {
        path: path.to_path_buf(),
        err,
    })
}

/// Replaces each `mod name;` in `items` with the parsed contents of its file.
/// `from` is the file that holds `items`, and `dir` is the directory that
/// `mod` declarations in `items` resolve against.
fn expand_items(items: &mut [syn::Item], from: &Path, dir: &Path) -> Result<(), LoadError> {
    for item in items {
        let syn::Item::Mod(module) = item else {
            continue;
        };
        if module.attrs.iter().any(|attr| attr.path().is_ident("path")) {
            return Err(LoadError::Unsupported {
                path: from.to_path_buf(),
                what: format!("`#[path]` on module `{}`", module.ident),
            });
        }
        let name = module.ident.to_string();
        let child_dir = dir.join(&name);
        if let Some((_, inner)) = &mut module.content {
            expand_items(inner, from, &child_dir)?;
        } else {
            let file_path = find_module_file(from, dir, &name)?;
            let mut parsed = parse_file(&file_path)?;
            tag_source_file(&mut parsed.items, &file_path);
            expand_items(&mut parsed.items, &file_path, &child_dir)?;
            module.content = Some((syn::token::Brace::default(), parsed.items));
            module.semi = None;
        }
    }
    Ok(())
}

/// The name of the attribute that records the file a function was loaded from.
/// The loader adds it, and the lowering reads it back into `Body::file`.
pub const SOURCE_FILE_ATTR: &str = "tpt_source_file";

/// Adds a [`SOURCE_FILE_ATTR`] attribute to every function in `items` and in
/// their inline modules. Modules declared as `mod x;` are tagged when their own
/// file is loaded.
fn tag_source_file(items: &mut [syn::Item], file: &Path) {
    let path = file.display().to_string();
    for item in items {
        match item {
            syn::Item::Fn(func) => {
                let lit = syn::LitStr::new(&path, proc_macro2::Span::call_site());
                func.attrs.push(syn::Attribute {
                    pound_token: syn::token::Pound::default(),
                    style: syn::AttrStyle::Outer,
                    bracket_token: syn::token::Bracket::default(),
                    meta: syn::Meta::NameValue(syn::MetaNameValue {
                        path: syn::parse_quote!(tpt_source_file),
                        eq_token: syn::token::Eq::default(),
                        value: syn::Expr::Lit(syn::ExprLit {
                            attrs: Vec::new(),
                            lit: syn::Lit::Str(lit),
                        }),
                    }),
                });
            }
            syn::Item::Mod(module) => {
                if let Some((_, inner)) = &mut module.content {
                    tag_source_file(inner, file);
                }
            }
            _ => {}
        }
    }
}

/// The file recorded by [`tag_source_file`], if the attributes carry one.
#[must_use]
pub fn source_file_of(attrs: &[syn::Attribute]) -> Option<String> {
    attrs.iter().find_map(|attr| {
        if !attr.path().is_ident(SOURCE_FILE_ATTR) {
            return None;
        }
        match &attr.meta {
            syn::Meta::NameValue(nv) => match &nv.value {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(text),
                    ..
                }) => Some(text.value()),
                _ => None,
            },
            _ => None,
        }
    })
}

/// Finds the single file for the module `name` declared in `dir`.
fn find_module_file(from: &Path, dir: &Path, name: &str) -> Result<PathBuf, LoadError> {
    let flat = dir.join(format!("{name}.rs"));
    let nested = dir.join(name).join("mod.rs");
    match (flat.is_file(), nested.is_file()) {
        (true, false) => Ok(flat),
        (false, true) => Ok(nested),
        (false, false) => Err(LoadError::Module {
            from: from.to_path_buf(),
            name: name.to_owned(),
            reason: format!(
                "no file found; tried `{}` and `{}`",
                flat.display(),
                nested.display()
            ),
        }),
        (true, true) => Err(LoadError::Module {
            from: from.to_path_buf(),
            name: name.to_owned(),
            reason: format!(
                "ambiguous: both `{}` and `{}` exist",
                flat.display(),
                nested.display()
            ),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower::contracted_fns;

    /// A scratch directory that is removed when dropped.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new(name: &str) -> Self {
            let dir = std::env::temp_dir().join(format!(
                "tpt-invariant-source-{}-{name}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).expect("create scratch dir");
            Self(dir)
        }

        fn write(&self, rel: &str, text: &str) {
            let path = self.0.join(rel);
            std::fs::create_dir_all(path.parent().expect("has parent")).expect("create dirs");
            std::fs::write(path, text).expect("write file");
        }

        fn root(&self) -> PathBuf {
            self.0.join("lib.rs")
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// The error from loading `root`. `syn::File` has no `Debug` here, so
    /// `Result::expect_err` cannot be used.
    fn load_error(root: &Path) -> LoadError {
        match load_crate(root) {
            Ok(_) => panic!("expected the crate to fail to load"),
            Err(err) => err,
        }
    }

    fn contracted_names(file: &syn::File) -> Vec<String> {
        contracted_fns(&file.items)
            .iter()
            .map(|func| func.sig.ident.to_string())
            .collect()
    }

    #[test]
    fn follows_flat_and_nested_module_files() {
        let scratch = Scratch::new("flat-and-nested");
        scratch.write(
            "lib.rs",
            "mod a; mod b;\n#[requires(x > 0)] fn top(x: i32) -> i32 { x }",
        );
        scratch.write(
            "a.rs",
            "mod inner;\n#[requires(x > 0)] fn in_a(x: i32) -> i32 { x }",
        );
        scratch.write(
            "a/inner.rs",
            "#[ensures(result > 0)] pub fn deep() -> i32 { 1 }",
        );
        scratch.write(
            "b/mod.rs",
            "#[requires(x > 0)] fn in_b(x: i32) -> i32 { x }",
        );

        let file = load_crate(&scratch.root()).expect("crate loads");
        // Items keep source order: `a` (its `inner` first), then `b`, then `top`.
        assert_eq!(contracted_names(&file), ["deep", "in_a", "in_b", "top"]);
    }

    #[test]
    fn each_function_records_the_file_it_was_loaded_from() {
        let scratch = Scratch::new("source-files");
        scratch.write("lib.rs", "mod a;\nfn top() {}");
        scratch.write("a/mod.rs", "mod inner;\nfn in_a() {}");
        scratch.write("a/inner.rs", "pub fn deep() {}");
        let file = load_crate(&scratch.root()).expect("crate loads");
        let mut found = Vec::new();
        collect_fns(&file.items, &mut found);
        let file_of = |name: &str| {
            found
                .iter()
                .find(|(n, _)| n == name)
                .and_then(|(_, f)| f.clone())
                .unwrap_or_default()
        };
        assert!(file_of("top").ends_with("lib.rs"), "{}", file_of("top"));
        assert!(file_of("in_a").ends_with("mod.rs"), "{}", file_of("in_a"));
        assert!(file_of("deep").ends_with("inner.rs"), "{}", file_of("deep"));
    }

    /// Every function in `items` with the file recorded on it.
    fn collect_fns(items: &[syn::Item], out: &mut Vec<(String, Option<String>)>) {
        for item in items {
            match item {
                syn::Item::Fn(func) => {
                    out.push((func.sig.ident.to_string(), source_file_of(&func.attrs)));
                }
                syn::Item::Mod(module) => {
                    if let Some((_, inner)) = &module.content {
                        collect_fns(inner, out);
                    }
                }
                _ => {}
            }
        }
    }

    #[test]
    fn inline_module_resolves_children_under_its_own_name() {
        let scratch = Scratch::new("inline");
        scratch.write("lib.rs", "mod outer { mod leaf; }");
        scratch.write("outer/leaf.rs", "#[requires(true)] fn leaf() {}");

        let file = load_crate(&scratch.root()).expect("crate loads");
        assert_eq!(contracted_names(&file), ["leaf"]);
    }

    #[test]
    fn missing_module_file_is_an_error() {
        let scratch = Scratch::new("missing");
        scratch.write("lib.rs", "mod absent;");

        let err = load_error(&scratch.root());
        assert!(matches!(err, LoadError::Module { ref name, .. } if name == "absent"));
        assert!(err.to_string().contains("no file found"));
    }

    #[test]
    fn ambiguous_module_file_is_an_error() {
        let scratch = Scratch::new("ambiguous");
        scratch.write("lib.rs", "mod dup;");
        scratch.write("dup.rs", "");
        scratch.write("dup/mod.rs", "");

        let err = load_error(&scratch.root());
        assert!(err.to_string().contains("ambiguous"));
    }

    #[test]
    fn path_attribute_is_rejected() {
        let scratch = Scratch::new("path-attr");
        scratch.write("lib.rs", "#[path = \"elsewhere.rs\"] mod moved;");
        scratch.write("elsewhere.rs", "");

        let err = load_error(&scratch.root());
        assert!(err.to_string().contains("`#[path]`"));
    }
}
