//! `cargo invariant`: command-line front end for tpt-invariant.
//!
//! Exit codes:
//! - `0`: verified (or bounded-verified) with no counterexample
//! - `1`: counterexample found
//! - `2`: strict-mode gate tripped, or the code is unsupported
//! - `3`: internal error (including "engine not implemented yet")

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Result, bail};
use clap::{Parser, Subcommand, ValueEnum};
use tpt_invariant_core::lower::{contracted_fns, lower_fn};
use tpt_invariant_core::solver::Enumerate;
use tpt_invariant_core::source::load_crate;
use tpt_invariant_core::symbolic::Options;
use tpt_invariant_core::verify::{Verdict, verify_body};

/// Exit code: verified, no counterexample.
pub const EXIT_OK: u8 = 0;
/// Exit code: a counterexample was found.
pub const EXIT_COUNTEREXAMPLE: u8 = 1;
/// Exit code: strict gate tripped or unsupported construct.
pub const EXIT_GATE_OR_UNSUPPORTED: u8 = 2;
/// Exit code: internal error.
pub const EXIT_INTERNAL: u8 = 3;

/// Default bounded-verification depth (`spec.txt`, section 5).
pub const DEFAULT_BOUND: u32 = 50;
/// Depth of the quick pass run under `--prove`.
pub const PROVE_QUICK_BOUND: u32 = 10;
/// Default wall-clock gate for the inductive step, in seconds.
pub const DEFAULT_TIMEOUT_SECS: u64 = 2;

#[derive(Parser, Debug)]
#[command(
    name = "cargo-invariant",
    bin_name = "cargo invariant",
    version,
    about = "Gated-unbounded logical verifier for Rust contracts"
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand, Debug)]
enum Command {
    /// Verify the contracts in the selected crate.
    Check(CheckArgs),
}

#[derive(clap::Args, Debug, Clone, PartialEq, Eq)]
struct CheckArgs {
    /// Run the bounded tier at k=10, then attempt k-induction under a timeout gate.
    #[arg(long)]
    prove: bool,

    /// Fail (exit 2) if the unbounded gate trips instead of degrading to a bounded result.
    #[arg(long, requires = "prove")]
    strict: bool,

    /// Bounded-verification depth.
    #[arg(long, value_name = "N", default_value_t = DEFAULT_BOUND, value_parser = clap::value_parser!(u32).range(1..))]
    bound: u32,

    /// Wall-clock gate for the inductive step, in seconds.
    #[arg(long, value_name = "SECS", default_value_t = DEFAULT_TIMEOUT_SECS, value_parser = clap::value_parser!(u64).range(1..))]
    timeout: u64,

    /// Package to check (workspace members are checked when omitted).
    #[arg(short = 'p', long, value_name = "SPEC")]
    package: Option<String>,

    /// Only check the function with this name.
    #[arg(long, value_name = "NAME")]
    function: Option<String>,

    /// Output format.
    #[arg(long, value_enum, default_value_t = Format::Text)]
    format: Format,
}

#[derive(ValueEnum, Clone, Copy, Debug, PartialEq, Eq)]
enum Format {
    Text,
    Json,
}

/// Removes the `invariant` word that `cargo` passes when it runs a
/// `cargo-invariant` binary as `cargo invariant ...`.
fn normalize_args(args: impl IntoIterator<Item = OsString>) -> Vec<OsString> {
    let mut args: Vec<OsString> = args.into_iter().collect();
    if args.get(1).is_some_and(|a| a == "invariant") {
        args.remove(1);
    }
    args
}

/// Verifies one lowered function with the configured backend.
#[cfg(feature = "tpt-solver")]
fn decide(body: &tpt_invariant_core::cfg::Body, opts: &Options) -> Verdict {
    verify_body(
        body,
        &mut tpt_invariant_core::backend_tpt::TptSolver::default(),
        opts,
    )
}

/// Verifies one lowered function with the configured backend. Without the
/// `tpt-solver` feature, the backend is exhaustive enumeration, which only
/// decides functions with few input bits.
#[cfg(not(feature = "tpt-solver"))]
fn decide(body: &tpt_invariant_core::cfg::Body, opts: &Options) -> Verdict {
    /// The enumerator's budget, in total variable bits.
    const ENUMERATE_MAX_BITS: u32 = 20;
    verify_body(
        body,
        &mut Enumerate {
            max_bits: ENUMERATE_MAX_BITS,
        },
        opts,
    )
}

/// The crate root that `check` reads: `src/lib.rs`, else `src/main.rs`.
fn find_crate_root() -> Result<PathBuf> {
    for candidate in ["src/lib.rs", "src/main.rs"] {
        let path = PathBuf::from(candidate);
        if path.is_file() {
            return Ok(path);
        }
    }
    bail!("no `src/lib.rs` or `src/main.rs` in the current directory")
}

/// One function's result, as the report prints it.
struct FnReport {
    name: String,
    verdict: Verdict,
}

/// The bound and mode that `check` runs at.
fn check_options(args: &CheckArgs) -> Options {
    let bound = if args.prove {
        PROVE_QUICK_BOUND
    } else {
        args.bound
    };
    Options {
        bound,
        max_paths: 10_000,
    }
}

fn verify_all(root: &Path, args: &CheckArgs) -> Result<Vec<FnReport>> {
    let file = load_crate(root)?;
    let opts = check_options(args);
    let mut reports = Vec::new();
    for func in contracted_fns(&file.items) {
        let name = func.sig.ident.to_string();
        if args.function.as_deref().is_some_and(|only| only != name) {
            continue;
        }
        let verdict = match lower_fn(func) {
            Ok(body) => decide(&body, &opts),
            Err(err) => Verdict::Unsupported(err.to_string()),
        };
        reports.push(FnReport { name, verdict });
    }
    Ok(reports)
}

/// Exit code for a set of reports. A counterexample wins over a gate or an
/// unsupported function, and strict mode treats bounded results as a gate.
fn exit_code(reports: &[FnReport], strict: bool) -> u8 {
    let mut code = EXIT_OK;
    for report in reports {
        match &report.verdict {
            Verdict::Counterexample { .. } => return EXIT_COUNTEREXAMPLE,
            Verdict::Unsupported(_) | Verdict::Unknown(_) => code = EXIT_GATE_OR_UNSUPPORTED,
            Verdict::VerifiedBounded { .. } if strict => code = EXIT_GATE_OR_UNSUPPORTED,
            Verdict::Proven | Verdict::VerifiedBounded { .. } => {}
        }
    }
    code
}

fn describe(verdict: &Verdict, prove: bool) -> String {
    match verdict {
        Verdict::Proven => "proven".to_owned(),
        Verdict::VerifiedBounded { bound } => {
            let note = if prove {
                "; unbounded result not established (k-induction is not implemented)"
            } else {
                "; a loop reached the bound"
            };
            format!("bounded verification up to k={bound}{note}")
        }
        Verdict::Counterexample { vc, .. } => format!("counterexample: {vc}"),
        Verdict::Unsupported(why) => format!("unsupported: {why}"),
        Verdict::Unknown(reason) => format!("unknown: {reason:?}"),
    }
}

fn print_text(reports: &[FnReport], prove: bool) {
    for report in reports {
        println!("fn {}: {}", report.name, describe(&report.verdict, prove));
        if let Verdict::Counterexample { witness, .. } = &report.verdict {
            for (name, value) in witness {
                println!("    {name} = {value}");
            }
        }
    }
    let proven = reports
        .iter()
        .filter(|r| matches!(r.verdict, Verdict::Proven))
        .count();
    println!(
        "{} function(s): {proven} proven, {} other",
        reports.len(),
        reports.len() - proven
    );
}

/// Escapes a string for a JSON literal.
fn json_string(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn print_json(reports: &[FnReport], prove: bool) {
    let items: Vec<String> = reports
        .iter()
        .map(|report| {
            let (status, witness) = match &report.verdict {
                Verdict::Proven => ("proven", String::new()),
                Verdict::VerifiedBounded { .. } => ("bounded", String::new()),
                Verdict::Counterexample { witness, .. } => {
                    let pairs: Vec<String> = witness
                        .iter()
                        .map(|(n, v)| {
                            format!(
                                "{{\"name\":{},\"value\":{}}}",
                                json_string(n),
                                json_string(v)
                            )
                        })
                        .collect();
                    (
                        "counterexample",
                        format!(",\"witness\":[{}]", pairs.join(",")),
                    )
                }
                Verdict::Unsupported(_) => ("unsupported", String::new()),
                Verdict::Unknown(_) => ("unknown", String::new()),
            };
            format!(
                "{{\"name\":{},\"status\":{},\"detail\":{}{witness}}}",
                json_string(&report.name),
                json_string(status),
                json_string(&describe(&report.verdict, prove)),
            )
        })
        .collect();
    println!("[{}]", items.join(","));
}

fn run_check(args: &CheckArgs) -> Result<u8> {
    if args.package.is_some() {
        bail!("selecting a package with `-p` is not implemented yet");
    }
    let root = find_crate_root()?;
    let reports = verify_all(&root, args)?;
    match args.format {
        Format::Text => print_text(&reports, args.prove),
        Format::Json => print_json(&reports, args.prove),
    }
    Ok(exit_code(&reports, args.strict))
}

fn main() -> ExitCode {
    let cli = Cli::parse_from(normalize_args(std::env::args_os()));
    let result = match &cli.command {
        Command::Check(args) => run_check(args),
    };
    match result {
        Ok(code) => ExitCode::from(code),
        Err(err) => {
            eprintln!("error: {err:#}");
            ExitCode::from(EXIT_INTERNAL)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cli_definition_is_valid() {
        use clap::CommandFactory;
        Cli::command().debug_assert();
    }

    #[test]
    fn strips_cargo_subcommand_name() {
        let args = normalize_args(["cargo-invariant", "invariant", "check"].map(OsString::from));
        assert_eq!(args, ["cargo-invariant", "check"].map(OsString::from));
        let args = normalize_args(["cargo-invariant", "check"].map(OsString::from));
        assert_eq!(args, ["cargo-invariant", "check"].map(OsString::from));
    }

    #[test]
    fn defaults_match_spec() {
        let cli = Cli::parse_from(["cargo-invariant", "check"]);
        let Command::Check(args) = cli.command;
        assert_eq!(args.bound, 50);
        assert_eq!(args.timeout, 2);
        assert!(!args.prove && !args.strict);
        assert_eq!(args.format, Format::Text);
    }

    #[test]
    fn strict_requires_prove() {
        assert!(Cli::try_parse_from(["cargo-invariant", "check", "--strict"]).is_err());
        assert!(Cli::try_parse_from(["cargo-invariant", "check", "--prove", "--strict"]).is_ok());
    }

    #[test]
    fn bound_must_be_positive() {
        assert!(Cli::try_parse_from(["cargo-invariant", "check", "--bound", "0"]).is_err());
        assert!(Cli::try_parse_from(["cargo-invariant", "check", "--bound", "100"]).is_ok());
    }
}
