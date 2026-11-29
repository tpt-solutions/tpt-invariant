# tpt-invariant — Project TODO

Maintainer: Phillip / TPT Solutions · License: MIT OR Apache-2.0 · Spec: `spec.txt` (v2.0)

**Locked decisions**
- Dual-licensed MIT OR Apache-2.0. Dependencies must NOT be Apache-2.0-only (MIT, MIT OR Apache-2.0, BSD, ISC, Unlicense are fine).
- `tpt-solver` (GitHub) work is tracked here: CDCL, QF_LIA, QF_BV.
- Contracts: `#[requires]`, `#[ensures]`, `result`, `old()`, loop `#[invariant]`.
- MVP Rust subset: ints, bool, `if` / `while` / `for` over ranges, function calls. No heap, arrays or ADTs.
- Overflow is a verification failure (debug semantics). `wrapping_*` / `checked_*` are modeled exactly.
- `check` default bound = 50. `--prove` runs Tier 1 at k=10, then k-induction with a 2s gate.
- Public release on GitHub + crates.io (all 3 crates).

---

## Phase 0 — Project setup & licensing
- [ ] Create GitHub repo `tpt-invariant` (public when ready)
- [x] Add `LICENSE-MIT` (copyright TPT Solutions)
- [x] Add `LICENSE-APACHE` (copyright TPT Solutions)
- [x] Add license section to README ("MIT OR Apache-2.0", contribution clause)
- [x] Create workspace root `Cargo.toml` (shared `[workspace.package]`: license, authors, edition, repository, rust-version)
- [x] Scaffold `crates/tpt-invariant-macros` (plus facade crate `crates/tpt-invariant`, which the `tpt_invariant::contracts` re-export needs)
- [x] Scaffold `crates/tpt-invariant-core` (`lib.rs`, `cfg.rs`, `symbolic.rs`, `solver.rs`)
- [x] Scaffold `crates/tpt-invariant-cli` (`main.rs`)
- [x] Set `license = "MIT OR Apache-2.0"` in every crate manifest
- [x] Add `deny.toml` (cargo-deny): allow-list MIT, BSD, ISC, Unlicense, `MIT OR Apache-2.0`; deny Apache-2.0-only
- [ ] Audit `tpt-solver` and its dependency tree for Apache-only licenses
- [x] Decide MSRV and pin in `rust-toolchain` / manifests (MSRV 1.85)
- [x] Add `rustfmt.toml`, clippy config, `.gitignore`
- [x] CI (GitHub Actions): fmt, clippy, test, cargo-deny — Windows, Linux, macOS (workflow written; not yet run on GitHub)
- [x] Add CONTRIBUTING.md, CODE_OF_CONDUCT.md, SECURITY.md, issue templates
- [x] Write initial README (vision, install, usage placeholder)
- [ ] Reserve crate names on crates.io (`tpt-invariant-macros`, `-core`, `-cli`)
- [x] Resolve spec conflict: default bound 50 vs Tier 1 k=10 (documented in decisions above)

## Phase 1 — tpt-solver: CDCL SAT core
- [ ] Review the current tpt-solver architecture (QF_LRA) and plan the DPLL(T) refactor
- [ ] Define the theory-solver trait (assert, propagate, check, explain/conflict, backtrack)
- [x] CNF representation and Tseitin transform for the boolean skeleton (`&&`, `||`, `!`, ite) — `tpt-solver/src/parsers/smtlib2.rs` `Script::to_cnf`
- [x] CDCL core: unit propagation (2-watched literals) — `tpt-solver-core/src/sat.rs`
- [x] Conflict analysis (1-UIP) and clause learning — `sat.rs` `analyze`
- [x] Non-chronological backjumping — `sat.rs` `analyze` returns the backjump level; `cancel_until`
- [x] Decision heuristic (VSIDS) and phase saving — `sat.rs` `bump_var_activity`, `polarity`
- [~] Restarts and learned-clause deletion: deletion (`reduce_db`) done; restarts are geometric (×1.5), not Luby or glucose-style
- [ ] Incremental solving: push/pop or assumptions
- [ ] Integrate existing QF_LRA solver as a theory under DPLL(T)
- [x] Unit tests + DIMACS benchmark suite — unit and proptest tests in `sat.rs`; `bench/` corpus and runner. Official SAT-COMP run still open in tpt-solver's todo
- [x] Differential-test against a reference SAT solver — `tpt-solver/src/reference.rs`, `differential.rs`
- [x] Timeout / resource-limit support (wall clock + conflict budget) — `fuel.rs`, `cancel.rs`, `api.rs` timeout

## Phase 2 — tpt-solver: QF_LIA

_Checked against `tpt-solver` (local clone, master): no integer theory exists. `Int` is parsed and treated as real (`docs/src/formats.md`). All items below are open._
- [ ] Integer variables and linear-constraint representation
- [ ] Integer reasoning on top of simplex (branch & bound)
- [ ] Cutting planes (Gomory) or equivalent
- [ ] Bounds propagation and GCD/divisibility tests
- [ ] Support for `div` / `mod` by constants
- [ ] Theory conflict explanations for DPLL(T)
- [ ] Model extraction (integer assignments)
- [ ] Tests incl. i32 / usize range constraints; no real-number rounding false positives
- [ ] Differential-test vs a reference solver (e.g. Z3 offline, for testing only)

## Phase 3 — tpt-solver: QF_BV
- [~] Bitvector term representation (widths 8/16/32/64/128, signed + unsigned): widths 1..=128 now in `tpt-solver` branch `feat/bv-128` (uncommitted, not merged). No signed terms yet
- [~] Bit-blasting to CNF: add, sub, neg, eq, unsigned `<` done; signed comparisons missing
- [ ] Bit-blasting: mul, div, rem (signed + unsigned)
- [~] Bit-blasting: bitwise and/or/xor done, constant shifts done; rotates and variable shifts missing; `not` not verified
- [~] Extract / concat done; sign- and zero-extend not found in `bv.rs`
- [ ] Overflow-detection predicates (add/sub/mul overflow, signed + unsigned)
- [ ] Simplification / rewriting to shrink circuits
- [x] Model extraction for bitvectors — word model is evaluated against the assertions (`bv.rs`)
- [~] Tests against Rust integer semantics: `blast_bv_agrees_with_semantics` covers the ops that exist; none for the missing ops
- [~] Public solver API: one-shot `solve_str` / `solve_file` with timeout. No incremental assert / check-sat / get-model
- [ ] Publish a tpt-solver release with LIA + BV (version tag consumed by this project)

## Phase 4 — Macros crate (`tpt-invariant-macros`)
- [x] Define contract expression grammar (comparison, arithmetic, boolean ops, `result`, `old(..)`)
- [ ] Define the internal contract AST (shared type or serialized form; decide where it lives)
- [x] Parse `#[requires(..)]` with syn
- [x] Parse `#[ensures(..)]` with `result` binding
- [x] Support `old(expr)` in `ensures`
- [x] Parse loop `#[invariant(..)]` (decided: macro-form `invariant!(..)` inside loop body, expands to `()`)
- [x] Emit helpful compile errors with spans for malformed contracts
- [x] Ensure contracts are erased / zero-cost in normal builds (no runtime effect, original fn unchanged)
- [x] Re-export macros from `tpt_invariant::contracts`
- [x] Verify only syn / quote / proc-macro2 deps (license check passes)
- [x] trybuild tests for error messages; unit tests for parsing

## Phase 5 — Core: IR extraction & CFG (`cfg.rs`)
- [x] Define IR types: blocks, statements, terminators, expressions, types (ints, bool)
- [x] Locate verifiable functions in a source file / crate with syn (find fns carrying contracts) (free fns, incl. inline `mod`; `impl` methods pending)
- [~] Walk crate sources (`src/**`, module tree): loader done in core (`source.rs`, follows `mod x;` with 2018 rules); CLI wiring pending
- [x] Lower expressions: literals, vars, unary/binary ops, casts, method calls (`wrapping_*`, `abs`, `min`, `max`; `checked_*` not yet). Cast semantics wait on the source type (inference)
- [x] Lower `let` bindings, assignment, compound assignment
- [x] Lower `if` / `else`, `if let` (rejected or limited, with clear diagnostic)
- [x] Lower `while` loops
- [x] Lower `for` over integer ranges (`a..b`, `a..=b`)
- [x] Lower `loop` / `break` / `continue` / `return` / early `?`-less returns (unlabeled; `break` takes no value)
- [x] Lower `match` on integers/bools into branch chains (literal, negative literal, `|`, `_`, binding, guards)
- [x] Lower `assert!`, `assert_eq!`, `assert_ne!`, `debug_assert!`, `unreachable!`, `panic!`
- [ ] SSA conversion (phi nodes / versioned variables)
- [ ] Function-call handling: contract-based abstraction + optional inlining
- [x] Unsupported-construct detection with clear "not supported in MVP" diagnostics
- [x] CFG unit tests + DOT dump for debugging

## Phase 6 — Core: symbolic execution & VC generation (`symbolic.rs`)
- [x] Symbolic expression type and typed symbolic store — `Term`, `Val`, `infer_types` (integers up to 64 bits)
- [~] Path-condition accumulation and branch forking: forking done; state merging not done (paths are enumerated). Decided limits: every leaf, cut-off or complete, counts against the path budget (256 in the CLI), and a term over 1,000 nodes cuts its path. Both give a truncated (bounded) result, never a false proof
- [x] VC generation: `assert!` conditions
- [x] VC generation: arithmetic overflow / underflow (debug semantics) — `+ - *`, unary `-`, `abs`
- [x] VC generation: division / remainder by zero, `i32::MIN / -1`
- [x] VC generation: shift-amount range (`<<` discards out-of-width bits, as Rust does in debug)
- [x] VC generation: `ensures` at each return point (with `old()` snapshots) — `old(..)` arguments are copied at entry (`snapshot_old`)
- [x] Assume `requires` at function entry — contracts are lowered into the CFG (`lower_fn`)
- [ ] Callee contracts: assert callee `requires`, assume callee `ensures`
- [ ] FFI / external calls as uninterpreted functions returning arbitrary values — decided: calls stay unsupported until callee contracts land, since an arbitrary result gives false counterexamples
- [x] Non-linear arithmetic detection (var * var) — decided: no Tier 3 flag needed, because the solver bit-blasts multiplication (Phase 7)
- [~] Source-span tracking on each VC for reporting — VCs carry the assert text, not spans
- [x] Unit tests on small programs (known-valid and known-buggy) — each VC set is checked against a concrete interpreter over the full input domain of small types

## Phase 7 — Solver integration (`solver.rs`)
- [x] Solver abstraction trait (so tpt-solver is swappable / mockable in tests) — `solver.rs`, with `Outcome` and `UnknownReason`
- [~] Translate symbolic exprs -> constraints: neutral bit-vector IR (`solver.rs`, `vc_query`), checked against VC semantics on small domains. `backend_tpt.rs` lowers it to tpt-solver (Ite and extension via fresh variables). Multiplication is decided (overflow as a widened product). Division and remainder are decided, unsigned and signed (`a = q * b + r` in double width, guarded by a non-zero divisor and `MIN / -1`). Arithmetic shift right is decided (complement, logical shift, complement). Not done: LIA
- [x] Query: "Path ∧ ¬VC satisfiable?" -> UNSAT = proven, SAT = counterexample (`vc_query`, `verify_body`)
- [x] Counterexample extraction and mapping back to source variable names (witness per parameter, signed rendering)
- [~] Per-query timeout and complexity gate plumbing: the `timeout` argument is passed through; the enumerator uses a bit budget instead of a timer
- [x] Handle `unknown` / timeout results distinctly from SAT/UNSAT (`Verdict::Unknown`; the enumerator returns `ResourceLimit`)
- [~] Pin tpt-solver dependency: optional path dependency on the sibling checkout (`tpt-solver` feature). Not pinned to a version; license audit not run
- [x] Integration tests using real tpt-solver: engine agrees with enumeration on small functions; decides 64-bit overflow; every answer is checked by the kernel
- [ ] Soundness tests: translation matches Rust integer semantics

## Phase 8 — The 3-tier Gate
- [~] Tier 1: bounded loop unrolling (default 50; k=10 quick pass under `--prove`) — bounded exploration and truncation reporting in `symbolic.rs`; no verdict or CLI wiring yet
- [x] Early return on counterexample found (`verify_body` stops at the first Sat)
- [x] Tier 2: k-induction — base case is the bounded run (`verify_unbounded`)
- [x] Tier 2: inductive step — the loop is entered in an arbitrary state, with no havoc needed (`generate_step_vcs`, `Body::loop_entry`)
- [x] Use user `#[invariant]` as strengthening in the inductive step (invariants are asserted at each header arrival and assumed at the step entry)
- [x] 2-second timeout gate for the inductive step (`--timeout`, passed to each query). Configurable. The enumeration backend ignores timeouts
- [x] Tier 3: graceful fallback with message (bounded result with the k-induction note under `--prove`)
- [x] Result model: Proven / VerifiedBounded(k) / Counterexample / Unsupported / Unknown (`verify.rs`)
- [x] `--strict`: gate trip -> failing result (exit 2 on a bounded result)
- [x] Nested loops handling policy — decided: the inductive step applies only to a function with exactly one loop, not nested. Anything else stays bounded
- [x] Tests: loops proven unbounded, loops falling back, buggy loops (`verify::tests`, `cli.rs`)

## Phase 9 — CLI (`tpt-invariant-cli`)
- [x] `cargo-invariant` binary so `cargo invariant check` works as a cargo subcommand
- [x] clap definitions: `check`, `--prove`, `--strict`, `--bound N`, `--timeout`
- [x] Select package / file / function (`--function`, `-p`, and workspace members via `cargo metadata`)
- [x] Read `cargo metadata` to find sources (`crate_roots`)
- [~] Output formatting: plain-text pass / fail / bounded and counterexample with witness; no colour, no source snippet
- [x] Machine-readable output (`--format json`)
- [x] Exit codes: 0 ok, 1 counterexample, 2 strict gate trip / unsupported, other for internal errors (constants defined; clap usage errors also exit 2)
- [x] anyhow error handling; clear messages
- [ ] Verify `cargo install` works and measure binary size (~10MB target)
- [x] CLI integration tests (`crates/tpt-invariant-cli/tests/cli.rs`; uses the built binary directly, not assert_cmd)

## Phase 10 — Testing, quality & benchmarks
- [~] Example corpus of contracted functions: `crates/tpt-invariant/examples/contracts.rs` (max, abs, cap, count_up, gcd). Binary search is not there yet, since its three-variable queries exceed the enumeration budget
- [x] Golden-output tests for CLI (text and JSON)
- [~] Known-bug corpus (`examples/known_bugs.rs`): each bug is reported with a witness. Reproducing the witness by running the code is not done
- [ ] Soundness fuzzing: random programs, compare symbolic results vs concrete execution
- [ ] Property tests for IR lowering
- [ ] Performance benchmarks (criterion) and install-size / compile-time measurements
- [ ] Comparison write-up vs Kani / Creusot / Prusti on the same examples
- [ ] Coverage report in CI

## Phase 11 — Docs & release
- [x] README with quickstart, flags, scope & boundaries (what it does NOT do)
- [ ] Docs on the Gated Unbounded philosophy and the tiers
- [ ] Contract language reference
- [ ] Rustdoc for all public items; docs.rs build passes
- [x] `examples/` directory with runnable demos (`crates/tpt-invariant/examples/`)
- [x] CHANGELOG.md and versioning policy
- [ ] Final `cargo deny` + license audit before publishing
- [ ] Publish order: tpt-solver (if separate) -> macros -> core -> cli
- [ ] Tag v0.1.0, GitHub Release with binaries (optional) and announcement
- [ ] Website / landing page under TPT Solutions (optional)

## Phase 12 — Post-MVP backlog (V2+)
- [ ] MIR-based frontend for full fidelity (replace syn AST/CFG)
- [ ] Arrays / slices / `Vec` indexing and bounds checks (array theory)
- [ ] Structs, enums, `match` over ADTs
- [ ] Quantifiers (`forall` / `exists`) and ghost / pure functions
- [ ] Non-linear arithmetic support
- [ ] Floating-point reasoning
- [ ] Interpolation / IC3 / PDR for stronger unbounded proofs
- [ ] IDE integration (rust-analyzer diagnostics, VS Code extension)
- [ ] CI GitHub Action for `cargo invariant`
- [ ] Contract-aware `cargo test` runtime checks (optional)
