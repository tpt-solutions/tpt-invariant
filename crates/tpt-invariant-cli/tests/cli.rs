//! End-to-end tests of `cargo-invariant`: the exit codes, the text and JSON
//! reports, `--prove`, `--strict`, and package selection. Each test writes a
//! small crate under the test target directory and runs the binary in it.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// The verified example corpus, shared with `tpt-invariant`'s examples.
const CONTRACTS: &str = include_str!("../../tpt-invariant/examples/contracts.rs");
/// The known-bug corpus, shared with `tpt-invariant`'s examples.
const KNOWN_BUGS: &str = include_str!("../../tpt-invariant/examples/known_bugs.rs");
/// The array corpus, shared with `tpt-invariant`'s examples.
#[cfg(feature = "tpt-solver")]
const ARRAYS: &str = include_str!("../../tpt-invariant/examples/arrays.rs");

/// Writes a one-package crate named `name` whose `src/lib.rs` is `src`, and
/// returns its directory.
fn fixture(name: &str, src: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(dir.join("src")).expect("fixture directory");
    std::fs::write(
        dir.join("Cargo.toml"),
        // An empty `[workspace]` keeps cargo from looking for a parent workspace.
        format!(
            "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[workspace]\n"
        ),
    )
    .expect("fixture manifest");
    std::fs::write(dir.join("src/lib.rs"), src).expect("fixture source");
    dir
}

/// Runs `cargo-invariant check` with `args` in `dir`.
fn check(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_cargo-invariant"))
        .arg("check")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("the binary runs")
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn code(output: &Output) -> i32 {
    output.status.code().expect("the binary exits normally")
}

#[test]
fn a_verified_crate_exits_zero() {
    let dir = fixture(
        "verified",
        "#[ensures(result >= a && result >= b)] fn max(a: u8, b: u8) -> u8 { if a > b { a } else { b } }",
    );
    let output = check(&dir, &[]);
    assert_eq!(code(&output), 0, "{}", stdout(&output));
    assert!(stdout(&output).contains("fn max: proven"));
}

#[test]
fn a_counterexample_exits_one_with_its_witness() {
    let dir = fixture("buggy", KNOWN_BUGS);
    let output = check(&dir, &["--function", "increment"]);
    assert_eq!(code(&output), 1, "{}", stdout(&output));
    let text = stdout(&output);
    assert!(
        text.contains("fn increment: counterexample: arithmetic overflow in `+` on u8"),
        "{text}"
    );
    assert!(text.contains("    x = 255"), "{text}");
}

#[test]
fn a_counterexample_shows_its_source_line_with_a_marker() {
    let dir = fixture("snippet", KNOWN_BUGS);
    let output = check(&dir, &["--function", "increment", "--color", "never"]);
    let text = stdout(&output);
    assert!(text.contains("| "), "{text}");
    let marked = text
        .lines()
        .find(|l| l.contains('^'))
        .unwrap_or_else(|| panic!("no caret line in {text}"));
    assert!(marked.contains(" | "), "caret sits in the gutter: {text}");
    assert!(!text.contains('\x1b'), "colour off: {text}");
}

#[test]
fn colour_is_on_only_when_forced_or_on_a_terminal() {
    let dir = fixture("colour", KNOWN_BUGS);
    let forced = stdout(&check(
        &dir,
        &["--function", "increment", "--color", "always"],
    ));
    assert!(forced.contains("\x1b[31m"), "{forced}");
    // The captured output is a pipe, so `auto` must not colour it.
    let auto = stdout(&check(&dir, &["--function", "increment"]));
    assert!(!auto.contains('\x1b'), "{auto}");
    // JSON stays plain even when colour is forced.
    let json = stdout(&check(
        &dir,
        &[
            "--function",
            "increment",
            "--format",
            "json",
            "--color",
            "always",
        ],
    ));
    assert!(!json.contains('\x1b'), "{json}");
}

#[test]
fn the_text_report_for_the_known_bugs_is_stable() {
    let dir = fixture("known_bugs_text", KNOWN_BUGS);
    let output = check(&dir, &[]);
    assert_eq!(code(&output), 1);
    // Both witnesses for `add_ten` are valid (95 + 10 and 90 + 10 are both at least
    // 100). The solver backend picks a different one than enumeration does.
    let add_ten_witness = if cfg!(feature = "tpt-solver") {
        "95"
    } else {
        "90"
    };
    let golden = r"fn increment: counterexample: arithmetic overflow in `+` on u8 (at src/lib.rs:14)
    12 | #[requires(true)]
    13 | pub fn increment(x: u8) -> u8 {
    14 |     x + 1
       |     ^^^^^
    15 | }
    x = 255
fn add_ten: counterexample: assertion `ensures result < 100` may fail (at src/lib.rs:21)
    19 | #[ensures(result < 100)]
    20 | pub fn add_ten(x: u8) -> u8 {
    21 |     x + 10
       |     ^^^^^^
    22 | }
    x = 90
fn quotient: counterexample: division by zero in `/` (at src/lib.rs:27)
    25 | #[requires(true)]
    26 | pub fn quotient(a: i8, b: i8) -> i8 {
    27 |     a / b
       |     ^^^^^
    28 | }
    b = 0
fn stops_early: counterexample: assertion `invariant i < 10` may fail (at src/lib.rs:34)
    32 | pub fn stops_early() -> u8 {
    33 |     let mut i: u8 = 0;
    34 |     while i < 20 {
       |     ^^^^^^^^^^^^^^
    35 |         invariant!(i < 10);
4 function(s): 0 proven, 4 other
";
    let expected = golden.replace(
        "    x = 90\nfn quotient",
        &format!("    x = {add_ten_witness}\nfn quotient"),
    );
    assert_eq!(stdout(&output), expected);
}

/// Needs the engine backend: enumeration cannot search 64-bit indices.
#[cfg(feature = "tpt-solver")]
#[test]
fn the_array_corpus_is_proven_and_refuted_as_documented() {
    let dir = fixture("arrays_text", ARRAYS);
    let output = check(&dir, &["--prove"]);
    assert_eq!(code(&output), 1);
    let text = stdout(&output);
    assert!(text.contains("fn second: proven\n"), "{text}");
    assert!(text.contains("fn length: proven\n"), "{text}");
    assert!(
        text.contains("fn at: counterexample: assertion `a[i] index in bounds, length 3` may fail"),
        "{text}"
    );
    assert!(
        text.contains(
            "fn scribble: counterexample: assertion `a[i] index in bounds, length 4` may fail"
        ),
        "{text}"
    );
}

#[test]
fn the_default_report_for_the_example_corpus_is_stable() {
    let dir = fixture("contracts_text", CONTRACTS);
    let output = check(&dir, &[]);
    assert_eq!(code(&output), 0);
    assert_eq!(
        stdout(&output),
        "fn max: proven\n\
         fn abs: proven\n\
         fn cap: proven\n\
         fn double_capped: proven\n\
         fn count_up: bounded verification up to k=50; a loop reached the bound\n\
         fn gcd: bounded verification up to k=50; a loop reached the bound\n\
         6 function(s): 4 proven, 2 other\n"
    );
}

#[test]
fn prove_upgrades_the_loop_with_an_inductive_invariant() {
    let dir = fixture("contracts_prove", CONTRACTS);
    let output = check(&dir, &["--prove"]);
    assert_eq!(code(&output), 0, "{}", stdout(&output));
    assert!(stdout(&output).contains("fn count_up: proven"));
    assert!(stdout(&output).ends_with("6 function(s): 6 proven, 0 other\n"));
}

#[test]
fn strict_turns_a_bounded_result_into_a_gate_failure() {
    let dir = fixture(
        "strict",
        "#[ensures(result == 200)]\n\
         fn reach() -> u8 { let mut i: u8 = 0; while i < 200 { i += 1; } i }",
    );
    let output = check(&dir, &["--prove", "--strict"]);
    assert_eq!(code(&output), 2, "{}", stdout(&output));
    assert!(stdout(&output).contains("bounded verification up to k=10"));
}

#[test]
fn an_unsupported_function_exits_two() {
    let dir = fixture(
        "unsupported",
        "#[requires(true)] fn generic<T>(x: u8) -> u8 { x }",
    );
    let output = check(&dir, &[]);
    assert_eq!(code(&output), 2, "{}", stdout(&output));
    assert!(stdout(&output).contains("fn generic: unsupported"));
}

#[test]
fn json_reports_each_status_and_the_witness() {
    let dir = fixture("json", KNOWN_BUGS);
    let output = check(&dir, &["--format", "json"]);
    assert_eq!(code(&output), 1);
    let text = stdout(&output);
    assert!(text.starts_with("[{\"name\":\"increment\",\"status\":\"counterexample\""));
    assert!(
        text.contains("\"witness\":[{\"name\":\"x\",\"value\":\"255\"}]"),
        "{text}"
    );
    assert!(text.contains("\"name\":\"stops_early\",\"status\":\"counterexample\""));
    assert!(
        text.contains("\"file\":\"src/lib.rs\",\"line\":14}"),
        "{text}"
    );
}

#[test]
fn sarif_lists_each_finding_with_its_witness_and_location() {
    let dir = fixture("sarif", KNOWN_BUGS);
    let output = check(&dir, &["--format", "sarif"]);
    assert_eq!(code(&output), 1);
    let log: serde_json::Value = serde_json::from_str(&stdout(&output)).expect("valid JSON");
    assert_eq!(log["version"], "2.1.0");
    assert_eq!(log["runs"][0]["tool"]["driver"]["name"], "tpt-invariant");
    let results = log["runs"][0]["results"].as_array().expect("results");
    assert_eq!(results.len(), 4, "{log}");
    let first = &results[0];
    assert_eq!(first["ruleId"], "counterexample");
    assert_eq!(first["level"], "error");
    assert_eq!(first["properties"]["function"], "increment");
    let message = first["message"]["text"].as_str().unwrap_or_default();
    assert!(message.contains("(witness: x = 255)"), "{message}");
    let physical = &first["locations"][0]["physicalLocation"];
    assert_eq!(physical["artifactLocation"]["uri"], "src/lib.rs");
    assert_eq!(physical["region"]["startLine"], 14);
}

#[test]
fn sarif_has_no_results_for_a_verified_crate() {
    let dir = fixture(
        "sarif_verified",
        "#[ensures(result >= a && result >= b)] fn max(a: u8, b: u8) -> u8 { if a > b { a } else { b } }",
    );
    let output = check(&dir, &["--format", "sarif"]);
    assert_eq!(code(&output), 0, "{}", stdout(&output));
    let log: serde_json::Value = serde_json::from_str(&stdout(&output)).expect("valid JSON");
    assert_eq!(log["runs"][0]["results"], serde_json::json!([]));
}

#[test]
fn reproducers_test_each_counterexample_and_skip_the_rest() {
    let dir = fixture("reproducers", KNOWN_BUGS);
    let out = dir.join("reproducers.rs");
    let output = check(&dir, &["--reproducers", "reproducers.rs"]);
    assert_eq!(code(&output), 1, "{}", stdout(&output));
    let module = std::fs::read_to_string(&out).expect("the module is written");
    assert!(module.contains("fn reproduce_increment() {"), "{module}");
    assert!(module.contains("let x: u8 = 255;"), "{module}");
    assert!(module.contains("let _ = increment(x);"), "{module}");
    assert!(module.contains("fn reproduce_add_ten() {"), "{module}");
    assert!(module.contains("let result = add_ten(x);"), "{module}");
    assert!(module.contains("assert!(result < 100,"), "{module}");
    // The loop invariant has no run-time check, so it gets no test.
    assert!(
        module.contains("// skipped stops_early: a loop invariant"),
        "{module}"
    );
    assert!(!module.contains("fn reproduce_stops_early"), "{module}");
}

#[test]
fn suggest_names_a_bound_that_proves_the_function() {
    let dir = fixture(
        "suggest",
        "#[ensures(result < 100)] fn add_ten(x: u8) -> u8 { x + 10 }",
    );
    let output = check(&dir, &["--suggest", "--format", "json"]);
    assert_eq!(code(&output), 1, "{}", stdout(&output));
    let text = stdout(&output);
    // 89 + 10 is below 100 and 90 + 10 is not, so the largest bound is `x < 90`.
    assert!(
        text.contains("\"suggestion\":\"#[requires(x < 90)]\""),
        "{text}"
    );
    // The suggested bound is a proof: with it, the function verifies.
    let dir = fixture(
        "suggest_check",
        "#[requires(x < 90)] #[ensures(result < 100)] fn add_ten(x: u8) -> u8 { x + 10 }",
    );
    let output = check(&dir, &[]);
    assert_eq!(code(&output), 0, "{}", stdout(&output));
}

#[test]
fn proof_summary_records_the_run_and_each_function() {
    let dir = fixture(
        "summary",
        "#[ensures(result >= a && result >= b)] fn max(a: u8, b: u8) -> u8 { if a > b { a } else { b } }",
    );
    let output = check(&dir, &["--proof-summary", "summary.json"]);
    assert_eq!(code(&output), 0, "{}", stdout(&output));
    let text = std::fs::read_to_string(dir.join("summary.json")).expect("the summary is written");
    let summary: serde_json::Value = serde_json::from_str(&text).expect("valid JSON");
    let backend = if cfg!(feature = "tpt-solver") {
        "tpt-solver"
    } else {
        "enumerate"
    };
    assert_eq!(summary["backend"], backend);
    assert_eq!(summary["options"]["bound"], 50);
    assert_eq!(summary["summary"]["proven"], 1);
    assert_eq!(summary["functions"][0]["name"], "max");
    assert_eq!(summary["functions"][0]["status"], "proven");
    assert!(summary["functions"][0]["vcs"].is_number(), "{text}");
    // The summary records the run, not the machine: no absolute paths.
    assert!(!text.contains(&dir.display().to_string()), "{text}");
}

#[test]
fn an_unknown_package_is_an_internal_error() {
    let dir = fixture("package_select", CONTRACTS);
    let output = check(&dir, &["-p", "no-such-package"]);
    assert_eq!(code(&output), 3);
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("no workspace package named `no-such-package`"),
    );
}

#[test]
fn the_function_filter_checks_one_function() {
    let dir = fixture("filter", CONTRACTS);
    let output = check(&dir, &["--function", "max"]);
    assert_eq!(code(&output), 0);
    assert_eq!(
        stdout(&output),
        "fn max: proven\n1 function(s): 1 proven, 0 other\n"
    );
}

#[test]
fn a_proof_that_relies_on_an_unproven_callee_is_downgraded() {
    // `outer` has no VCs of its own, but it uses `inner`'s contract. `inner`
    // is only bounded (its loop runs 200 times), so `outer` is not proven.
    let dir = fixture(
        "downgrade",
        "#[requires(true)] fn inner(x: u8) -> u8 { let mut i: u8 = 0; while i < 200 { i += 1; } i }\n\
         #[requires(true)] fn outer(x: u8) -> u8 { inner(x) }",
    );
    let output = check(&dir, &[]);
    assert_eq!(code(&output), 2, "{}", stdout(&output));
    let text = stdout(&output);
    assert!(text.contains("fn inner: bounded"), "{text}");
    assert!(
        text.contains(
            "fn outer: unsupported: relies on the contract of `inner`, which is not proven"
        ),
        "{text}"
    );
}

#[test]
fn associated_functions_are_reported_and_called_by_their_path() {
    let src = "pub struct Counter;\n\
               impl Counter {\n\
               \x20   #[requires(x < 100)]\n\
               \x20   #[ensures(result > x)]\n\
               \x20   pub fn bump(x: u8) -> u8 { x + 1 }\n\
               }\n\
               #[requires(a < 100)]\n\
               pub fn outer(a: u8) -> u8 { Counter::bump(a) }\n";
    let dir = fixture("associated", src);
    let output = check(&dir, &[]);
    assert_eq!(code(&output), 0, "{}", stdout(&output));
    let text = stdout(&output);
    assert!(text.contains("fn Counter::bump: proven"), "{text}");
    assert!(text.contains("fn outer: proven"), "{text}");
}
