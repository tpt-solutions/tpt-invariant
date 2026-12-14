//! `cargo invariant`: command-line front end for tpt-invariant.
//!
//! Exit codes:
//! - `0`: verified (or bounded-verified) with no counterexample
//! - `1`: counterexample found
//! - `2`: strict-mode gate tripped, or the code is unsupported
//! - `3`: internal error (including "engine not implemented yet")

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, SystemTime};

use anyhow::{Context, Result, bail};
use clap::{Parser, Subcommand, ValueEnum};
use tpt_invariant_core::cfg::IntTy;
use tpt_invariant_core::lower::{Contracts, Verifiable, lower_verifiable, verifiable_fns};
use tpt_invariant_core::solver::Enumerate;
use tpt_invariant_core::source::load_crate;
use tpt_invariant_core::symbolic::{Options, generate_vcs};
use tpt_invariant_core::verify::{Verdict, verify_body, verify_unbounded};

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
/// Most leaves (complete or cut-off paths) explored per function. Past this
/// the search is cut and the result is reported as bounded. Each leaf keeps
/// its path conditions, so this also bounds memory.
pub const MAX_PATHS: usize = 256;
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
    /// Run `check` now, then again each time a source file of the crate changes.
    /// Takes the same options as `check`. Stop it with Ctrl-C.
    Watch(CheckArgs),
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

    /// Write a Rust test module that reproduces each counterexample to this
    /// file. Needs one package (`-p`).
    #[arg(long, value_name = "PATH")]
    reproducers: Option<PathBuf>,

    /// For each counterexample, find an upper bound on one parameter that makes
    /// the function proven, and suggest it as a `requires` attribute. Costs
    /// extra verification runs.
    #[arg(long)]
    suggest: bool,

    /// Write a JSON summary of the run to this file: the backend, the options,
    /// and for each function its verdict, VC count and assumed callees.
    #[arg(long, value_name = "PATH")]
    proof_summary: Option<PathBuf>,

    /// Wall-clock limit for each solver query, in seconds. A query past it is
    /// reported as unknown. Under `--prove` it also gates the inductive step.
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

    /// When to colour the text output. `auto` colours a terminal unless
    /// `NO_COLOR` is set. Has no effect on `--format json`.
    #[arg(long, value_enum, default_value_t = ColorChoice::Auto)]
    color: ColorChoice,
}

#[derive(ValueEnum, Clone, Copy, Debug, PartialEq, Eq)]
enum Format {
    Text,
    Json,
    /// SARIF 2.1.0, for GitHub code scanning and other SARIF consumers.
    Sarif,
}

#[derive(ValueEnum, Clone, Copy, Debug, PartialEq, Eq)]
enum ColorChoice {
    Auto,
    Always,
    Never,
}

/// Whether the text output should use ANSI colour codes.
fn use_color(choice: ColorChoice) -> bool {
    use std::io::IsTerminal as _;
    match choice {
        ColorChoice::Always => true,
        ColorChoice::Never => false,
        ColorChoice::Auto => {
            std::env::var_os("NO_COLOR").is_none() && std::io::stdout().is_terminal()
        }
    }
}

/// Wraps `text` in an ANSI SGR code when `color` is set.
fn paint(text: &str, sgr: &str, color: bool) -> String {
    if color {
        format!("\x1b[{sgr}m{text}\x1b[0m")
    } else {
        text.to_owned()
    }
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

/// Verifies one lowered function with the configured backend. `gate` is the
/// inductive-step timeout under `--prove`, and `None` runs the bounded tier
/// only.
#[cfg(feature = "tpt-solver")]
fn decide(body: &tpt_invariant_core::cfg::Body, opts: &Options, gate: Option<Duration>) -> Verdict {
    let mut solver = tpt_invariant_core::backend_tpt::TptSolver::default();
    run_tiers(body, &mut solver, opts, gate)
}

/// Verifies one lowered function with the configured backend. Without the
/// `tpt-solver` feature, the backend is exhaustive enumeration, which only
/// decides functions with few input bits.
#[cfg(not(feature = "tpt-solver"))]
fn decide(body: &tpt_invariant_core::cfg::Body, opts: &Options, gate: Option<Duration>) -> Verdict {
    /// The enumerator's budget, in total variable bits.
    const ENUMERATE_MAX_BITS: u32 = 20;
    let mut solver = Enumerate {
        max_bits: ENUMERATE_MAX_BITS,
    };
    run_tiers(body, &mut solver, opts, gate)
}

/// The backend that `decide` uses, for the proof summary.
#[cfg(feature = "tpt-solver")]
const BACKEND: &str = "tpt-solver";
/// The backend that `decide` uses, for the proof summary.
#[cfg(not(feature = "tpt-solver"))]
const BACKEND: &str = "enumerate";

/// The status name of a verdict, as the JSON report uses it.
fn status_name(verdict: &Verdict) -> &'static str {
    match verdict {
        Verdict::Proven => "proven",
        Verdict::VerifiedBounded { .. } => "bounded",
        Verdict::Counterexample { .. } => "counterexample",
        Verdict::Unsupported(_) => "unsupported",
        Verdict::Unknown(_) => "unknown",
    }
}

/// The JSON proof summary of a run. It records what was run, not the code, so
/// it contains no absolute paths or timestamps.
fn proof_summary(reports: &[FnReport], args: &CheckArgs) -> serde_json::Value {
    let proven = reports
        .iter()
        .filter(|r| matches!(r.verdict, Verdict::Proven))
        .count();
    let functions: Vec<serde_json::Value> = reports
        .iter()
        .map(|report| {
            serde_json::json!({
                "name": report.name,
                "file": report.file,
                "status": status_name(&report.verdict),
                "vcs": report.vc_count,
                "assumes": report.callees,
            })
        })
        .collect();
    serde_json::json!({
        "tool": { "name": "tpt-invariant", "version": env!("CARGO_PKG_VERSION") },
        "backend": BACKEND,
        "options": {
            "bound": check_options(args).bound,
            "prove": args.prove,
            "strict": args.strict,
            "timeout_secs": args.timeout,
        },
        "summary": { "proven": proven, "other": reports.len() - proven },
        "functions": functions,
    })
}

/// Runs the bounded tier, and the inductive-step gate when `gate` is set.
fn run_tiers<S>(
    body: &tpt_invariant_core::cfg::Body,
    solver: &mut S,
    opts: &Options,
    gate: Option<Duration>,
) -> Verdict
where
    S: tpt_invariant_core::solver::Solver<
            Query = tpt_invariant_core::solver::Query,
            Model = tpt_invariant_core::solver::Assignment,
        >,
{
    match gate {
        Some(timeout) => verify_unbounded(body, solver, opts, Some(timeout)),
        None => verify_body(body, solver, opts),
    }
}

/// The crate roots that `check` reads, as `(package name, root file)` pairs.
///
/// The packages come from `cargo metadata`: the one named by `package`, or
/// every workspace member. Each package contributes its library target, or
/// its binary target when it has no library.
fn crate_roots(package: Option<&str>) -> Result<Vec<(String, PathBuf)>> {
    let output = std::process::Command::new("cargo")
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .output()
        .context("running `cargo metadata`")?;
    if !output.status.success() {
        bail!(
            "`cargo metadata` failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        );
    }
    let meta: serde_json::Value =
        serde_json::from_slice(&output.stdout).context("reading the `cargo metadata` output")?;
    let mut roots = Vec::new();
    for pkg in meta["packages"].as_array().into_iter().flatten() {
        let Some(name) = pkg["name"].as_str() else {
            continue;
        };
        if package.is_some_and(|wanted| wanted != name) {
            continue;
        }
        let targets: Vec<&serde_json::Value> =
            pkg["targets"].as_array().into_iter().flatten().collect();
        let has_kind = |t: &serde_json::Value, kind: &str| {
            t["kind"]
                .as_array()
                .is_some_and(|kinds| kinds.iter().any(|k| k == kind))
        };
        let target = targets
            .iter()
            .find(|t| has_kind(t, "lib"))
            .or_else(|| targets.iter().find(|t| has_kind(t, "bin")));
        if let Some(src) = target.and_then(|t| t["src_path"].as_str()) {
            roots.push((name.to_owned(), PathBuf::from(src)));
        }
    }
    match (package, roots.is_empty()) {
        (Some(wanted), true) => bail!("no workspace package named `{wanted}`"),
        (None, true) => bail!("no library or binary target in the workspace"),
        _ => Ok(roots),
    }
}

/// One function's result, as the report prints it.
struct FnReport {
    name: String,
    verdict: Verdict,
    /// The functions whose contracts this one's verdict assumes.
    callees: Vec<String>,
    /// The file the function is in, relative to the package directory.
    file: Option<String>,
    /// The file the function is in, as loaded, for reading source lines.
    source: Option<PathBuf>,
    /// The `(name, type)` of each parameter, when a reproducer test can call the
    /// function. `None` otherwise (see `reproducible_params`).
    params: Option<Vec<(String, String)>>,
    /// A `requires` attribute that makes the function proven, when `--suggest`
    /// finds one.
    suggestion: Option<String>,
    /// The number of VCs the function generated, when it lowered.
    vc_count: Option<usize>,
}

/// A file path for the report: relative to `base` when possible, with forward
/// slashes so the output does not depend on the platform.
fn display_path(file: &str, base: Option<&Path>) -> String {
    let path = Path::new(file);
    let relative = base.and_then(|b| path.strip_prefix(b).ok()).unwrap_or(path);
    relative.display().to_string().replace('\\', "/")
}

/// The `file:line` of a counterexample, when both are known.
fn location(report: &FnReport) -> Option<(String, u32)> {
    match (&report.verdict, &report.file) {
        (Verdict::Counterexample { line, .. }, Some(file)) if *line > 0 => {
            Some((file.clone(), *line))
        }
        _ => None,
    }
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
        max_paths: MAX_PATHS,
        // Every query gets the `--timeout` limit, so a slow query is reported
        // as unknown instead of hanging the run.
        query_timeout: Some(Duration::from_secs(args.timeout)),
    }
}

fn verify_all(root: &Path, args: &CheckArgs) -> Result<Vec<FnReport>> {
    let file = load_crate(root)?;
    // The package directory is two levels above `src/lib.rs` (or `src/main.rs`).
    let base = root.parent().and_then(Path::parent).or(root.parent());
    let opts = check_options(args);
    let gate = args.prove.then(|| Duration::from_secs(args.timeout));
    let contracted = verifiable_fns(&file.items);
    let contracts = Contracts::from_verifiable(&contracted);
    let root_fns: Vec<String> = file
        .items
        .iter()
        .filter_map(|item| match item {
            syn::Item::Fn(func) => Some(func.sig.ident.to_string()),
            _ => None,
        })
        .collect();
    // Every contracted function is verified, even under `--function`, since a
    // caller's verdict depends on its callees.
    let mut reports = Vec::new();
    for func in &contracted {
        let (verdict, callees, file, source, vc_count) = match lower_verifiable(func, &contracts) {
            Ok(body) => {
                let vc_count = generate_vcs(&body, &opts).ok().map(|set| set.vcs.len());
                let verdict = decide(&body, &opts, gate);
                let file = body.file.as_deref().map(|f| display_path(f, base));
                let source = body.file.as_deref().map(PathBuf::from);
                (verdict, body.assumed_callees, file, source, vc_count)
            }
            Err(err) => (
                Verdict::Unsupported(err.to_string()),
                Vec::new(),
                None,
                None,
                None,
            ),
        };
        let suggestion = match (&verdict, args.suggest) {
            (Verdict::Counterexample { .. }, true) => suggest_requires(func, &contracts, &opts),
            _ => None,
        };
        reports.push(FnReport {
            name: func.name.clone(),
            verdict,
            callees,
            file,
            source,
            params: reproducible_params(func, &root_fns),
            suggestion,
            vc_count,
        });
    }
    require_callees_proven(&mut reports);
    reports.retain(|report| {
        args.function
            .as_deref()
            .is_none_or(|only| only == report.name)
    });
    Ok(reports)
}

/// The `(name, type)` of each parameter of a crate-root free function whose
/// parameters are all plain integers or `bool`. `None` otherwise: a test can
/// only call a root-level function, with values of a type it can write down.
fn reproducible_params(func: &Verifiable, root_fns: &[String]) -> Option<Vec<(String, String)>> {
    if func.self_type.is_some() || !root_fns.contains(&func.name) {
        return None;
    }
    plain_params(func)
}

/// The `(name, type)` of each parameter when every parameter is a plain integer
/// or `bool`, which is what a witness can give a value to.
fn plain_params(func: &Verifiable) -> Option<Vec<(String, String)>> {
    func.item
        .sig
        .inputs
        .iter()
        .map(|arg| {
            let syn::FnArg::Typed(param) = arg else {
                return None;
            };
            let syn::Pat::Ident(pat) = &*param.pat else {
                return None;
            };
            let syn::Type::Path(ty) = &*param.ty else {
                return None;
            };
            let ty = ty.path.get_ident()?.to_string();
            let plain = ty == "bool"
                || matches!(
                    ty.as_str(),
                    "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize"
                );
            plain.then(|| (pat.ident.to_string(), ty))
        })
        .collect()
}

/// Whether `func` is proven with an extra `requires(param < bound)`. A proof
/// that relies on an unproven callee does not count, since the bound alone then
/// does not establish the result.
fn proves_with_bound(
    func: &Verifiable,
    contracts: &Contracts,
    opts: &Options,
    param: &str,
    bound: i128,
) -> bool {
    use syn::parse::Parser;
    let Ok(attrs) =
        syn::Attribute::parse_outer.parse_str(&format!("#[requires({param} < {bound})]"))
    else {
        return false;
    };
    let mut item = func.item.clone();
    item.attrs.splice(0..0, attrs);
    let variant = Verifiable {
        name: func.name.clone(),
        item,
        self_type: func.self_type.clone(),
    };
    match lower_verifiable(&variant, contracts) {
        Ok(body) => {
            body.assumed_callees.is_empty() && matches!(decide(&body, opts, None), Verdict::Proven)
        }
        Err(_) => false,
    }
}

/// A `requires` attribute that makes `func` proven, when one upper bound on a
/// single integer parameter is enough. For each parameter, the largest bound
/// that still proves the function is found by bisection, since proofs under a
/// larger bound imply proofs under a smaller one. The parameter with the largest
/// such bound is suggested. Parameters wider than 32 bits are skipped to keep
/// the number of checks small.
fn suggest_requires(func: &Verifiable, contracts: &Contracts, opts: &Options) -> Option<String> {
    const MAX_BITS: u32 = 32;
    let params = plain_params(func)?;
    let mut best: Option<(String, i128)> = None;
    for (name, ty) in &params {
        let Some(int) = IntTy::from_name(ty) else {
            continue;
        };
        if int.bits() > MAX_BITS {
            continue;
        }
        let bits = int.bits();
        let (min, max) = if ty.starts_with('i') {
            (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
        } else {
            (0, (1i128 << bits) - 1)
        };
        // `param < min + 1` admits only the minimum, which is the weakest bound
        // that can prove anything. If even that fails, this parameter is no use.
        let proven = |bound: i128| proves_with_bound(func, contracts, opts, name, bound);
        if !proven(min + 1) {
            continue;
        }
        // Invariant: `lo` is proven, and `hi` (one past the maximum, which the
        // counterexample rules out) is not.
        let (mut lo, mut hi) = (min + 1, max + 1);
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if proven(mid) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        if best.as_ref().is_none_or(|(_, bound)| lo > *bound) {
            best = Some((name.clone(), lo));
        }
    }
    best.map(|(name, bound)| format!("#[requires({name} < {bound})]"))
}

/// What a reproducer test checks for one counterexample.
enum Check {
    /// The call must not panic. Overflow, division by zero, a failed `assert!`
    /// and unreachable code are all panics at run time.
    NoPanic,
    /// The `ensures` expression must hold for the call's result.
    Ensures(String),
}

/// The check for a VC message, or why the VC has no reproducer.
fn check_for(vc: &str) -> std::result::Result<Check, &'static str> {
    let Some(inner) = vc
        .strip_prefix("assertion `")
        .and_then(|rest| rest.strip_suffix("` may fail"))
    else {
        return Ok(Check::NoPanic);
    };
    if inner.starts_with("invariant ") {
        return Err("a loop invariant has no run-time check to reproduce");
    }
    if inner.starts_with("requires ") {
        return Err("a callee's precondition, which the caller's test does not state");
    }
    match inner.strip_prefix("ensures ") {
        Some(expr) if expr.contains("old(") => Err("the ensures clause uses old()"),
        Some(expr) => Ok(Check::Ensures(expr.to_owned())),
        None => Ok(Check::NoPanic),
    }
}

/// The reproducer test for one counterexample, or the reason it has none.
fn reproducer(
    report: &FnReport,
    vc: &str,
    witness: &[(String, String)],
) -> std::result::Result<String, String> {
    let params = report
        .params
        .as_ref()
        .ok_or("not a crate-root function with integer or bool parameters")?;
    let check = check_for(vc).map_err(str::to_owned)?;
    let mut body = String::new();
    let mut args = Vec::new();
    for (name, ty) in params {
        let value = match witness.iter().find(|(n, _)| n == name) {
            Some((_, value)) => value.clone(),
            // A parameter the failing query does not constrain can take any value.
            None if ty == "bool" => "false".to_owned(),
            None => "0".to_owned(),
        };
        let valid = if ty == "bool" {
            value == "true" || value == "false"
        } else {
            value.parse::<i128>().is_ok()
        };
        if !valid {
            return Err(format!("the witness for `{name}` is not a {ty} value"));
        }
        let _ = writeln!(body, "    let {name}: {ty} = {value};");
        args.push(name.clone());
    }
    let call = format!("{}({})", report.name, args.join(", "));
    match check {
        Check::NoPanic => {
            let _ = writeln!(body, "    let _ = {call};");
        }
        Check::Ensures(expr) => {
            let _ = writeln!(body, "    let result = {call};");
            let _ = writeln!(
                body,
                "    assert!({expr}, \"the ensures clause should hold for this input\");"
            );
        }
    }
    let witness_text: Vec<String> = witness.iter().map(|(n, v)| format!("{n} = {v}")).collect();
    Ok(format!(
        "/// Counterexample: {vc}. Witness: {}.\n\
         /// Fails while the counterexample stands, and passes once the code is fixed.\n\
         #[test]\n\
         fn reproduce_{}() {{\n{body}}}\n",
        witness_text.join(", "),
        report.name,
    ))
}

/// The source of a test module with one reproducer per counterexample.
/// Functions that have no reproducer are listed as skipped, with the reason.
fn reproducer_source(reports: &[FnReport]) -> String {
    let mut out = String::from(
        "// Generated by `cargo invariant check --reproducers`. Each test reproduces the\n\
         // counterexample for one function. It fails while the counterexample stands,\n\
         // and passes once the code is fixed.\n\
         //\n\
         // Include this module under `#[cfg(test)]` at the crate root, for example in\n\
         // src/lib.rs:\n\
         //\n\
         //     #[cfg(test)]\n\
         //     mod invariant_reproducers;\n\n\
         #![allow(clippy::all, unused_imports)]\n\n\
         use crate::*;\n\n",
    );
    for report in reports {
        let Verdict::Counterexample { vc, witness, .. } = &report.verdict else {
            continue;
        };
        match reproducer(report, vc, witness) {
            Ok(test) => {
                out.push_str(&test);
                out.push('\n');
            }
            Err(reason) => {
                let _ = writeln!(out, "// skipped {}: {reason}", report.name);
            }
        }
    }
    out
}

/// A proof that assumes a callee's contract holds only if the callee is
/// proven. Each proven function that uses an unproven callee is downgraded to
/// unsupported. This repeats until nothing changes, so a chain of callers is
/// downgraded too.
fn require_callees_proven(reports: &mut [FnReport]) {
    loop {
        let proven: std::collections::BTreeMap<String, bool> = reports
            .iter()
            .map(|report| {
                (
                    report.name.clone(),
                    matches!(report.verdict, Verdict::Proven),
                )
            })
            .collect();
        let mut changed = false;
        for report in reports.iter_mut() {
            if !matches!(report.verdict, Verdict::Proven) {
                continue;
            }
            let unproven = report
                .callees
                .iter()
                .find(|callee| proven.get(*callee) == Some(&false));
            if let Some(callee) = unproven {
                report.verdict = Verdict::Unsupported(format!(
                    "relies on the contract of `{callee}`, which is not proven"
                ));
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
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

fn describe(report: &FnReport, prove: bool) -> String {
    match &report.verdict {
        Verdict::Proven => "proven".to_owned(),
        Verdict::VerifiedBounded { bound } => {
            let note = if prove {
                "; unbounded result not established (the inductive step did not hold)"
            } else {
                "; a loop reached the bound"
            };
            format!("bounded verification up to k={bound}{note}")
        }
        Verdict::Counterexample { vc, .. } => match location(report) {
            Some((file, line)) => format!("counterexample: {vc} (at {file}:{line})"),
            None => format!("counterexample: {vc}"),
        },
        Verdict::Unsupported(why) => format!("unsupported: {why}"),
        Verdict::Unknown(reason) => format!("unknown: {reason:?}"),
    }
}

/// The source lines around a counterexample's failing line, with a marker
/// under it. Two lines of context before and one after. `None` when the file
/// cannot be read or the line is outside it.
fn snippet(path: &Path, line: u32, color: bool) -> Option<String> {
    let text = std::fs::read_to_string(path).ok()?;
    let lines: Vec<&str> = text.lines().collect();
    let line = line as usize;
    if line == 0 || line > lines.len() {
        return None;
    }
    let first = line.saturating_sub(2).max(1);
    let last = (line + 1).min(lines.len());
    let width = last.to_string().len();
    let mut out = String::new();
    for n in first..=last {
        let body = lines[n - 1];
        if n == line {
            let number = paint(&format!("{n:>width$}"), "1", color);
            let code = paint(body, "1", color);
            let _ = writeln!(out, "    {number} | {code}");
            let caret = " ".repeat(body.len() - body.trim_start().len());
            let marker = paint(
                &format!("{caret}{}", "^".repeat(body.trim().len().max(1))),
                "31",
                color,
            );
            let _ = writeln!(out, "    {:>width$} | {marker}", "");
        } else {
            let _ = writeln!(out, "    {n:>width$} | {body}");
        }
    }
    Some(out)
}

fn print_text(reports: &[FnReport], prove: bool, color: bool) {
    for report in reports {
        let sgr = match report.verdict {
            Verdict::Proven => "32",
            Verdict::Counterexample { .. } => "31",
            Verdict::VerifiedBounded { .. } | Verdict::Unsupported(_) | Verdict::Unknown(_) => "33",
        };
        println!(
            "fn {}: {}",
            paint(&report.name, "1", color),
            paint(&describe(report, prove), sgr, color)
        );
        if let Verdict::Counterexample { witness, line, .. } = &report.verdict {
            if let (Some(path), true) = (&report.source, *line > 0) {
                if let Some(text) = snippet(path, *line, color) {
                    print!("{text}");
                }
            }
            for (name, value) in witness {
                println!("    {name} = {value}");
            }
            if let Some(suggestion) = &report.suggestion {
                println!("    suggestion: add {suggestion} to prove it");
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
            let location = match location(report) {
                Some((file, line)) => {
                    format!(",\"file\":{},\"line\":{line}", json_string(&file))
                }
                None => String::new(),
            };
            let suggestion = match &report.suggestion {
                Some(text) => format!(",\"suggestion\":{}", json_string(text)),
                None => String::new(),
            };
            format!(
                "{{\"name\":{},\"status\":{},\"detail\":{}{witness}{location}{suggestion}}}",
                json_string(&report.name),
                json_string(status),
                json_string(&describe(report, prove)),
            )
        })
        .collect();
    println!("[{}]", items.join(","));
}

/// The SARIF rule and level for a verdict. `None` for a proof, which is not a
/// finding.
fn sarif_rule(verdict: &Verdict) -> Option<(&'static str, &'static str)> {
    match verdict {
        Verdict::Proven => None,
        Verdict::Counterexample { .. } => Some(("counterexample", "error")),
        Verdict::Unknown(_) => Some(("unknown", "warning")),
        Verdict::Unsupported(_) => Some(("unsupported", "note")),
        Verdict::VerifiedBounded { .. } => Some(("bounded", "note")),
    }
}

/// A file as a SARIF URI: relative to the directory the command runs in, with
/// forward slashes. Run from the repository root, the URI matches the file in
/// the repository, which is what code scanning needs.
fn sarif_uri(path: &Path) -> String {
    let base = std::env::current_dir()
        .ok()
        .and_then(|dir| std::fs::canonicalize(dir).ok());
    let target = std::fs::canonicalize(path).ok();
    let relative = match (target, base) {
        (Some(target), Some(base)) => target
            .strip_prefix(&base)
            .map(Path::to_path_buf)
            .unwrap_or(target),
        (Some(target), None) => target,
        (None, _) => path.to_path_buf(),
    };
    let text = relative.display().to_string();
    // Windows canonical paths carry a `\\?\` prefix that is not part of the file.
    let text = text.strip_prefix(r"\\?\").unwrap_or(&text);
    text.replace('\\', "/")
}

/// One SARIF result for a finding. The message carries the verdict and, for a
/// counterexample, its witness. The location is the function's file, with the
/// failing line when it is known.
fn sarif_result(report: &FnReport, prove: bool) -> Option<serde_json::Value> {
    let (rule, level) = sarif_rule(&report.verdict)?;
    let mut message = format!("fn {}: {}", report.name, describe(report, prove));
    if let Verdict::Counterexample { witness, .. } = &report.verdict {
        if !witness.is_empty() {
            let pairs: Vec<String> = witness
                .iter()
                .map(|(name, value)| format!("{name} = {value}"))
                .collect();
            message.push_str(" (witness: ");
            message.push_str(&pairs.join(", "));
            message.push(')');
        }
    }
    if let Some(suggestion) = &report.suggestion {
        message.push_str(" (suggestion: ");
        message.push_str(suggestion);
        message.push(')');
    }
    let mut result = serde_json::json!({
        "ruleId": rule,
        "level": level,
        "message": { "text": message },
        "properties": { "function": report.name },
    });
    if let Some(source) = &report.source {
        let mut physical = serde_json::json!({
            "artifactLocation": { "uri": sarif_uri(source) },
        });
        if let Some((_, line)) = location(report) {
            physical["region"] = serde_json::json!({ "startLine": line });
        }
        result["locations"] = serde_json::json!([{ "physicalLocation": physical }]);
    }
    Some(result)
}

/// Prints the reports as a SARIF 2.1.0 log with one run. Proven functions are
/// not findings, so they do not appear as results.
fn print_sarif(reports: &[FnReport], prove: bool) {
    let rules: Vec<serde_json::Value> = [
        (
            "counterexample",
            "error",
            "A contract or overflow check fails for some input.",
        ),
        (
            "unknown",
            "warning",
            "The solver could not decide the query within its limits.",
        ),
        (
            "unsupported",
            "note",
            "The function uses a construct outside the verifier's subset.",
        ),
        (
            "bounded",
            "note",
            "No counterexample up to the bound, but the result is not a proof.",
        ),
    ]
    .iter()
    .map(|(id, level, text)| {
        serde_json::json!({
            "id": id,
            "shortDescription": { "text": text },
            "defaultConfiguration": { "level": level },
        })
    })
    .collect();
    let results: Vec<serde_json::Value> = reports
        .iter()
        .filter_map(|report| sarif_result(report, prove))
        .collect();
    let log = serde_json::json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "tpt-invariant",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/tpt-solutions/tpt-invariant",
                    "rules": rules,
                }
            },
            "results": results,
        }],
    });
    match serde_json::to_string_pretty(&log) {
        Ok(text) => println!("{text}"),
        Err(err) => eprintln!("error: writing the SARIF report: {err}"),
    }
}

fn run_check(args: &CheckArgs) -> Result<u8> {
    let roots = crate_roots(args.package.as_deref())?;
    let multiple = roots.len() > 1;
    if args.reproducers.is_some() && multiple {
        bail!("--reproducers needs one package: pass -p");
    }
    let mut reports = Vec::new();
    for (package, root) in &roots {
        for mut report in verify_all(root, args)? {
            if multiple {
                report.name = format!("{package}::{}", report.name);
            }
            reports.push(report);
        }
    }
    match args.format {
        Format::Text => print_text(&reports, args.prove, use_color(args.color)),
        Format::Json => print_json(&reports, args.prove),
        Format::Sarif => print_sarif(&reports, args.prove),
    }
    if let Some(path) = &args.reproducers {
        std::fs::write(path, reproducer_source(&reports))
            .with_context(|| format!("writing {}", path.display()))?;
        eprintln!("wrote reproducers to {}", path.display());
    }
    if let Some(path) = &args.proof_summary {
        let text = serde_json::to_string_pretty(&proof_summary(&reports, args))?;
        std::fs::write(path, text + "\n").with_context(|| format!("writing {}", path.display()))?;
        eprintln!("wrote proof summary to {}", path.display());
    }
    Ok(exit_code(&reports, args.strict))
}

/// How often `watch` looks at the source files for changes.
const WATCH_INTERVAL: Duration = Duration::from_millis(500);

/// Runs `check` now and after each change to a `.rs` file under the crate's
/// source directories. Errors are printed and the watch goes on, so a
/// syntax error in the middle of an edit does not end it.
fn run_watch(args: &CheckArgs) -> Result<()> {
    let roots = crate_roots(args.package.as_deref())?;
    let dirs: Vec<PathBuf> = roots
        .iter()
        .filter_map(|(_, root)| root.parent().map(Path::to_path_buf))
        .collect();
    println!(
        "watching {} for changes; press Ctrl-C to stop",
        dirs.iter()
            .map(|dir| dir.display().to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let excluded = args.reproducers.as_deref();
    let mut seen = source_times(&dirs, excluded);
    loop {
        println!("--- checking ---");
        match run_check(args) {
            Ok(code) => println!("--- exit {code} ---"),
            Err(err) => eprintln!("error: {err:#}"),
        }
        loop {
            std::thread::sleep(WATCH_INTERVAL);
            let now = source_times(&dirs, excluded);
            if now != seen {
                seen = now;
                break;
            }
        }
    }
}

/// The modification time of each `.rs` file under `dirs`. The file that
/// `--reproducers` writes is left out, since writing it would trigger a check.
fn source_times(dirs: &[PathBuf], excluded: Option<&Path>) -> BTreeMap<PathBuf, SystemTime> {
    let excluded = excluded.map(|path| {
        let dir = path
            .parent()
            .and_then(|dir| std::fs::canonicalize(dir).ok());
        (dir, path.file_name().map(std::ffi::OsStr::to_owned))
    });
    let mut out = BTreeMap::new();
    let mut stack: Vec<PathBuf> = dirs.to_vec();
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
                continue;
            }
            if path.extension().is_none_or(|ext| ext != "rs") {
                continue;
            }
            if let Some((excluded_dir, excluded_name)) = &excluded {
                let same_dir = excluded_dir.as_ref().is_some_and(|excluded_dir| {
                    path.parent()
                        .and_then(|dir| std::fs::canonicalize(dir).ok())
                        .as_ref()
                        == Some(excluded_dir)
                });
                if same_dir && path.file_name().map(std::ffi::OsStr::to_owned) == *excluded_name {
                    continue;
                }
            }
            if let Ok(modified) = entry.metadata().and_then(|meta| meta.modified()) {
                out.insert(path, modified);
            }
        }
    }
    out
}

fn main() -> ExitCode {
    let cli = Cli::parse_from(normalize_args(std::env::args_os()));
    let result = match &cli.command {
        Command::Check(args) => run_check(args),
        Command::Watch(args) => run_watch(args).map(|()| 0),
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
        let Command::Check(args) = cli.command else {
            panic!("`check` parses as the check command");
        };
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

#[cfg(test)]
mod watch_tests {
    use super::*;

    #[test]
    fn watch_sees_rust_sources_but_not_the_reproducer_file() {
        let dir = std::env::temp_dir().join(format!("tpt-watch-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("sub")).expect("temp directory");
        for name in ["a.rs", "sub/b.rs", "notes.txt", "invariant_reproducers.rs"] {
            std::fs::write(dir.join(name), "").expect("temp file");
        }
        let excluded = dir.join("invariant_reproducers.rs");
        let times = source_times(std::slice::from_ref(&dir), Some(&excluded));
        let mut names: Vec<String> = times
            .keys()
            .map(|path| {
                path.file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned()
            })
            .collect();
        names.sort();
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(names, vec!["a.rs".to_owned(), "b.rs".to_owned()]);
    }
}
