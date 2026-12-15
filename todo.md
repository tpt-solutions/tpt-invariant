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
- [x] Audit `tpt-solver` and its dependency tree for Apache-only licenses — `cargo deny --all-features check` passes, which covers the optional tree
- [x] Decide MSRV and pin in `rust-toolchain` / manifests (MSRV 1.85)
- [x] Add `rustfmt.toml`, clippy config, `.gitignore`
- [x] CI (GitHub Actions): fmt, clippy, test, cargo-deny — Windows, Linux, macOS (workflow written; not yet run on GitHub)
- [x] Add CONTRIBUTING.md, CODE_OF_CONDUCT.md, SECURITY.md, issue templates
- [x] Write initial README (vision, install, usage placeholder)
- [ ] Reserve crate names on crates.io (`tpt-invariant-macros`, `-core`, `-cli`)
- [x] Resolve spec conflict: default bound 50 vs Tier 1 k=10 (documented in decisions above)

## Phase 1 — tpt-solver: CDCL SAT core
- [x] Review the current tpt-solver architecture (QF_LRA) and plan the DPLL(T) refactor — `tpt-solver/docs/internal/dpllt.md` (uncommitted in tpt-solver)
- [x] Define the theory-solver trait (assert, propagate, check, explain/conflict, backtrack) — `tpt-solver-core/src/theory.rs`
- [x] CNF representation and Tseitin transform for the boolean skeleton (`&&`, `||`, `!`, ite) — `tpt-solver/src/parsers/smtlib2.rs` `Script::to_cnf`
- [x] CDCL core: unit propagation (2-watched literals) — `tpt-solver-core/src/sat.rs`
- [x] Conflict analysis (1-UIP) and clause learning — `sat.rs` `analyze`
- [x] Non-chronological backjumping — `sat.rs` `analyze` returns the backjump level; `cancel_until`
- [x] Decision heuristic (VSIDS) and phase saving — `sat.rs` `bump_var_activity`, `polarity`
- [~] Restarts and learned-clause deletion: deletion (`reduce_db`) done; restarts are geometric (×1.5), not Luby or glucose-style
- [x] Incremental solving: assumptions — `IncrementalSat` (`sat.rs`) keeps clauses and learnt clauses across calls and returns the failed assumptions. Tested against the one-shot solver on random sequences (`tests/incremental_sat.rs`). SMT-LIB push/pop is parsed and answered in the solver's library layer (see Phase 1/3 below)
- [x] Integrate existing QF_LRA solver as a theory under DPLL(T) — lazy scheme, `tpt-solver-core/src/dpllt.rs`; no theory propagation yet
- [x] Unit tests + DIMACS benchmark suite — unit and proptest tests in `sat.rs`; `bench/` corpus and runner. Official SAT-COMP run still open in tpt-solver's todo
- [x] Differential-test against a reference SAT solver — `tpt-solver/src/reference.rs`, `differential.rs`
- [x] Timeout / resource-limit support (wall clock + conflict budget) — `fuel.rs`, `cancel.rs`, `api.rs` timeout

## Phase 2 — tpt-solver: QF_LIA

_Done in `tpt-solver` (local clone, master, uncommitted). Before, `Int` was parsed as real. Now `Int` goes to the integer path (QF_LIA). Design note: `tpt-solver/docs/internal/dpllt.md`. Its tests are in `tpt-solver/tests/lia.rs`._
- [x] Integer variables and linear-constraint representation
- [x] Integer reasoning on top of simplex (branch & bound)
- [x] Cutting planes (Gomory) — Chvátal–Gomory cuts from the tableau row of a fractional coordinate, kernel-checked. Branch and bound remains the fallback, so unbounded problems can still end `unknown`
- [~] Bounds propagation and GCD/divisibility tests — GCD tightening of each literal is done. Bounds propagation is not
- [x] Support for `div` / `mod` by constants
- [x] Theory conflict explanations for DPLL(T) — minimal infeasible subset with a Farkas certificate
- [x] Model extraction (integer assignments) — kernel checks integrality
- [x] Tests incl. i32 / usize range constraints; no real-number rounding false positives
- [x] Differential-test vs a reference solver — brute force over a box (always) and Z3 (when on `PATH`)

## Phase 3 — tpt-solver: QF_BV
- [~] Bitvector term representation (widths 8/16/32/64/128, signed + unsigned): widths 1..=128 now in `tpt-solver` branch `feat/bv-128` (uncommitted, not merged). No signed terms yet
- [x] Bit-blasting to CNF: add, sub, neg, eq, unsigned and signed `<` done (`BvAssertion::Slt` in the solver)
- [x] Bit-blasting: mul, div, rem — unsigned `Udiv`/`Urem` circuits in the solver, checked against SMT-LIB on every pair at widths 1–4. The backend builds signed division from the unsigned circuit, by magnitude with the signs restored
- [x] Bit-blasting: bitwise and/or/xor, constant shifts, variable shifts (barrel shifter, `Shl`/`Lshr` in `BvBinOp`), and rotates (`bv_ops.rs`). `not` is still checked only through the random differential tests
- [x] Extract / concat done; zero- and sign-extend in `bv_ops.rs` (built from concat)
- [x] Overflow-detection predicates (add/sub/mul, signed + unsigned) in `bv_ops.rs`. Multiplication forms need width <= 64
- [x] Simplification / rewriting to shrink circuits — constant folding and sound identities before blasting (`tpt-solver-core/src/bv_simplify.rs`)
- [x] Model extraction for bitvectors — word model is evaluated against the assertions (`bv.rs`)
- [x] Tests against Rust integer semantics: `blast_bv_agrees_with_semantics` covers the older ops. `tests/bv_division.rs` covers division, remainder and signed `<` on every pair at widths 1–4. `tests/bv_ops.rs` covers variable shifts, rotates, extensions and overflow predicates on every input at small widths
- [~] Public solver API: one-shot `solve_str` / `solve_file` with timeout. `IncrementalBv` (`bv.rs`) gives assert / check under assumptions / model, and UNSAT answers carry a one-shot certificate. SMT-LIB `push`/`pop`, `check-sat` and `check-sat-assuming` now parse, and `reference::solve_bv_script` answers each check with its scope kernel-checked (`tpt-solver/tests/bv_script.rs`). Not done: the CLI prints one answer, so scripts with more than one check-sat are rejected there; the core still pins the old tpt-solver rev, so none of this is usable from the core until the sibling changes are committed and re-pinned
- [ ] Publish a tpt-solver release with LIA + BV (version tag consumed by this project) — the LIA and BV work is uncommitted in tpt-solver. A tag needs a commit, and the push is outward-facing, so both wait for your go-ahead

## Phase 4 — Macros crate (`tpt-invariant-macros`)
- [x] Define contract expression grammar (comparison, arithmetic, boolean ops, `result`, `old(..)`)
- [x] Define the internal contract AST — decided: contract expressions stay as `syn::Expr` in `tpt-invariant-core::lower` (`FnContract`, `Contracts`). No serialized form is needed, since the macros only check syntax and the core reads the attributes from source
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
- [x] Locate verifiable functions in a source file / crate with syn (find fns carrying contracts) — free fns, incl. inline `mod`, and associated fns of inherent `impl` blocks (named `Type::name`). Methods taking `self` are reported as unsupported. `Self::name` calls resolve to the impl's type. Trait impls are not resolved
- [x] Walk crate sources (`src/**`, module tree): loader in core (`source.rs`, follows `mod x;` with 2018 rules), wired into the CLI through `cargo metadata` (`crate_roots`, `load_crate`)
- [x] Lower expressions: literals, vars, unary/binary ops, casts, method calls (`wrapping_*`, `abs`, `min`, `max`; `checked_*` not yet). Cast semantics wait on the source type (inference)
- [x] Lower `let` bindings, assignment, compound assignment
- [x] Lower `if` / `else`, `if let` (rejected or limited, with clear diagnostic)
- [x] Lower `while` loops
- [x] Lower `for` over integer ranges (`a..b`, `a..=b`)
- [x] Lower `loop` / `break` / `continue` / `return` / early `?`-less returns (unlabeled; `break` takes no value)
- [x] Lower `match` on integers/bools into branch chains (literal, negative literal, `|`, `_`, binding, guards)
- [x] Lower `assert!`, `assert_eq!`, `assert_ne!`, `debug_assert!`, `unreachable!`, `panic!`
- [x] SSA conversion (phi nodes / versioned variables) — decided: not needed. `State::store` already holds one current term per local on each path, which is the single-assignment property SSA would give, and paths are enumerated, so no phi nodes arise. Revisit if state merging is added
- [~] Function-call handling: contract-based abstraction done (`lower_contract_call`). Optional inlining not done, and not needed for the current proofs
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
- [x] Callee contracts: assert callee `requires`, assume callee `ensures` — calls to contracted functions in the same crate are inlined as their contract, with a fresh result (`Rvalue::Havoc`). A proven caller that uses an unproven callee is downgraded (`require_callees_proven`). See [docs/contracts.md](docs/contracts.md#calls)
- [x] FFI / external calls as uninterpreted functions returning arbitrary values — decided: stays unsupported, as recorded. An arbitrary result gives false counterexamples, and no uninterpreted-function model is added
- [x] Non-linear arithmetic detection (var * var) — decided: no Tier 3 flag needed, because the solver bit-blasts multiplication (Phase 7)
- [x] Source-span tracking on each VC for reporting — each VC carries its statement's line (`Vc::line`, `Body::lines`), and each function records its file (`Body::file`, tagged by the loader). Granularity is the line of the statement. An `invariant!` failure reports the loop's line, and an `ensures` failure reports the tail expression's line. Columns are not tracked
- [x] Unit tests on small programs (known-valid and known-buggy) — each VC set is checked against a concrete interpreter over the full input domain of small types

## Phase 7 — Solver integration (`solver.rs`)
- [x] Solver abstraction trait (so tpt-solver is swappable / mockable in tests) — `solver.rs`, with `Outcome` and `UnknownReason`
- [~] Translate symbolic exprs -> constraints: neutral bit-vector IR (`solver.rs`, `vc_query`), checked against VC semantics on small domains. `backend_tpt.rs` lowers it to tpt-solver (Ite and extension via fresh variables). Multiplication is decided (overflow as a widened product). Division and remainder are decided, unsigned and signed (`a = q * b + r` in double width, guarded by a non-zero divisor and `MIN / -1`). Arithmetic shift right is decided (complement, logical shift, complement). Not done: LIA
- [x] Query: "Path ∧ ¬VC satisfiable?" -> UNSAT = proven, SAT = counterexample (`vc_query`, `verify_body`)
- [x] Counterexample extraction and mapping back to source variable names (witness per parameter, signed rendering)
- [x] Per-query timeout and complexity gate: the `timeout` argument is passed through to every backend. The enumerator checks the clock every 1024 assignments and returns `Unknown(Timeout)` past the limit, on top of its bit budget (`enumeration_gives_up_at_the_timeout`)
- [~] **Timeouts on the tpt-solver backend (found 2026-12-10):** a 64-bit linear function (`fn scaled(n: u64) -> u64 { let m = n * 2; m + 10 }`, `#[requires(n < 10^12)]`, `#[ensures(result <= 2*n + 10)]`) did not finish in 5 minutes without `--prove`, and two such functions took 42 minutes with `--prove`.
  - Done: every query gets the `--timeout` limit (`Options::query_timeout`), in plain `check` and under `--prove`. The tpt-solver backend runs each query on a worker thread and abandons it after the limit, so `scaled` returns `unknown: Timeout` in about 90 s in both modes (it used to run past five minutes). The abandoned worker keeps using CPU until its 50M-conflict budget runs out, which is why those runs take longer than the limit. `docs/tiers.md` says so.
  - Done: `tpt-solver-core` has a cancellable entry point, `solve_bv_formulas_cancellable` (engine `f31fb5c`, pushed). `TptSolver` requests cancellation on timeout (`c1de897`), so an abandoned bit-blast stops instead of running to its budget.
  - LIA measured (2026-12-14, not committed). The engine solves the linear `scaled` VC in about 0.3 ms (debug, hand-encoded, one bound of 10^12). The bit-vector backend does not finish it in five minutes. A full translator was written (linear fragment: `+`, `-`, negation, `!`, constant `*`, constant shifts, extraction, unsigned extension, `==`, `<`, with a carry per wrapping op) and kernel-checked, following the reference `solve_and_check_dpllt` in `tpt-solver/src/reference.rs`. It was not committed, for two reasons: (1) at 64-bit bounds the engine returns `Unknown` quickly, probably because `i128` rationals overflow, so the 64-bit VCs still fall back to bit-blasting; (2) some small u8 queries ran over 60 s. Diagnosed 2026-12-14: the cause is a theory variable that is a constant. The encoder gave each constant its own variable, pinned by two atoms. In integer mode the engine then does not terminate. The same `x + 1` overflow problem with the constant substituted into the bounds gives SAT in 1.3 ms, and in rational mode it gives SAT in 0.2 ms with the constant variable. The encoder is kept outside the repo.
  - Constant folding (constants folded into the right-hand sides, not given their own variables) fixes the `x + 1` overflow VC: it returns SAT in 2 ms. It does not fix every small query. A second engine problem remains: in integer mode, any problem whose clauses contain a negative atom literal does not finish, including a complementary positive pair. Positive-only problems and rational mode are fast on the same inputs. Both integer-mode problems are worth reporting upstream.
  - Rational mode result (2026-12-14, scratch copy): the small-function agreement test passes in 3 s against enumeration. Its UNSAT answers are sound, since UNSAT over the reals implies UNSAT over the integers. Its SAT answers are fractional, so they fall back to bit-blasting. Counterexamples therefore still come from bit-blasting. A 64-bit multiplication overflow VC needs a 128-bit widened product, which the encoder does not cover, so it falls back too.
  - Done (uncommitted): `lia::prove_unsat` runs first in `TptSolver::check`. Only a kernel-checked UNSAT is used. Every other answer, including a timeout, goes to bit-blasting. Carries of 0 or 1 are integral through a disjunction (`x <= 0 or x >= 1`), which stops the rational relaxation from taking a carry of 1/2. Single-carry overflow VCs are proven (`a_single_carry_overflow_is_proven`). The solver-feature suite passes (104 core lib tests) and the default suite passes.
  - Limit: chained overflow checks, such as `(n + n) + 10` on `u8`, are not proven. The shift that detects the second carry needs integrality the rational encoding lacks. A 64-bit proof falls back to bit-blasting because of the engine's `i128` rationals.
  - Tried and reverted: encoding shift quotients and remainders as exact binary digit sums (`exact()`). The engine still answers `unknown` on the chained `(n + n) + 10` VC, so the change was dropped. Diff kept at `scratchpad/exact-experiment.diff`. The first VC is `unsat` and the second is `unknown` in rational mode, so the blocker is in the engine, not the encoding alone.
  - Cause of the chained-VC `unknown`, verified with a probe in a scratch copy: `lra_model` returned `None` for a system with one strict constraint (a negated `<=` atom), whose feasible set has no interior, so every epsilon shift was infeasible. The theory then fell to Fourier–Motzkin, which cannot refute it. Fix: when the non-strict relaxation is infeasible, the strict system is infeasible too. Committed on a local branch `lra-strict-relaxation` in the sibling clone (`c:\Programming\2 WIP\tpt-solver`, commit `4e33f24`, on top of the pinned `4cb0d9b`). Engine lib, core and check suites pass (101 + the rest). With the patched engine, both `(n + n) + 10` overflow VCs prove in the scratch copy, and all five LIA tests pass. Pushed to origin `master` as `4e33f24`; this repo pins it.
  - Done: the engine fix is on origin `master` at `4e33f24`, this repo is re-pinned to it, and `chained_overflow_checks_are_proven` passes (commit `1c84814`). Done in the engine (commit `ee43ba3`, pushed; this repo is pinned to it): `Rational` is 256-bit, so 64-bit bounds and 128-bit products are exact. The 64-bit `scaled` VCs prove UNSAT in about 10 s in total. Remaining for LIA: bounds propagation, and the chained-overflow limit in rational mode.
- [x] Handle `unknown` / timeout results distinctly from SAT/UNSAT (`Verdict::Unknown`; the enumerator returns `ResourceLimit`)
- [x] Pin tpt-solver dependency: optional git dependency pinned to rev `4cb0d9b` (tpt-solver `master`, which holds the LIA and BV work) with `version = "0.1.0"`. Re-pinned from `c73921f`; the full suite passes with `--features tpt-invariant-core/tpt-solver` and without it. License audit run via `cargo deny --all-features` (re-run after the re-pin: advisories, bans, licenses and sources all pass)
- [x] Integration tests using real tpt-solver: engine agrees with enumeration on small functions; decides 64-bit overflow; every answer is checked by the kernel
- [~] Soundness tests: translation matches Rust integer semantics — differential tests on random `u8` and `i8` programs (`tests/soundness.rs`) and on the examples against a concrete interpreter (`tests/concrete.rs`). Not yet for wider types or the `tpt-solver` translation

## Phase 8 — The 3-tier Gate
- [x] Tier 1: bounded loop unrolling (default 50; k=10 quick pass under `--prove`) — bounded exploration and truncation reporting in `symbolic.rs`; CLI wiring done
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
- [x] Output formatting: plain-text pass / fail / bounded and counterexample with witness and `file:line`, a source snippet with a caret under the failing line, and `--color auto|always|never` (`auto` colours a terminal unless `NO_COLOR` is set)
- [x] Machine-readable output (`--format json`)
- [x] Exit codes: 0 ok, 1 counterexample, 2 strict gate trip / unsupported, other for internal errors (constants defined; clap usage errors also exit 2)
- [x] anyhow error handling; clear messages
- [x] Verify `cargo install` works and measure binary size (~10MB target) — `cargo install --path` into a temp root works; the stripped release binary is 2.74 MB
- [x] CLI integration tests (`crates/tpt-invariant-cli/tests/cli.rs`; uses the built binary directly, not assert_cmd)

## Phase 10 — Testing, quality & benchmarks
- [~] Example corpus of contracted functions: `crates/tpt-invariant/examples/contracts.rs` (max, abs, cap, double_capped, count_up, gcd). Binary search is in `examples/binary_search.rs`: proven with `--prove --features tpt-solver` in about 15 s under the default 2 s per-query limit (checked 2026-12-14 from a scratch crate with the same contracts). `check` does not walk `examples/`, so the example's doc comment now says how to check it instead of giving a command that checks nothing (fixed). The default backend cannot decide its three-variable queries, so it stays out of the default corpus
- [x] Golden-output tests for CLI (text and JSON)
- [x] Known-bug corpus (`examples/known_bugs.rs`): each bug is reported with a witness, and every witness fails when run. A CFG interpreter in `crates/tpt-invariant-core/tests/concrete.rs` checks this, and also runs each proven example on its whole input domain. `double_capped` is skipped, since its callee result is havoc and cannot be run
- [x] Soundness fuzzing: random programs, compare symbolic results vs concrete execution — `crates/tpt-invariant-core/tests/soundness.rs` (300 programs, exhaustive over the 16-bit domain, deterministic seed; checks verdicts and witness reproduction)
- [x] Property tests for IR lowering — `crates/tpt-invariant-core/tests/lowering.rs`: random bodies never panic, and every lowered body is well formed (jump targets, local ids, loop entry). The generator emits only supported forms, so the rejection path is not exercised
- [~] Performance benchmarks (criterion) and install-size / compile-time measurements — criterion bench `crates/tpt-invariant-core/benches/verify.rs` (default backend) done. Release CLI binary is 2.98 MB stripped (2.74 MB at the earlier measurement). Release rebuild of our crates takes about 31 s with dependencies cached. A clean release build of the whole workspace (empty target dir, Windows, dependencies already in the registry cache) takes 21.5 s
- [ ] Comparison write-up vs Kani / Creusot / Prusti on the same examples
- [x] Coverage report in CI — `coverage` job in `.github/workflows/ci.yml` (`cargo llvm-cov --summary-only`). Local run: 89% lines, 85% regions. Not yet run on GitHub

## Phase 11 — Docs & release
- [x] README with quickstart, flags, scope & boundaries (what it does NOT do)
- [x] Docs on the Gated Unbounded philosophy and the tiers — `docs/tiers.md`
- [x] Contract language reference — `docs/contracts.md`
- [x] Rustdoc for all public items; docs.rs build passes — `cargo doc --workspace --no-deps` has no warnings (docs.rs itself not run)
- [x] `examples/` directory with runnable demos (`crates/tpt-invariant/examples/`)
- [x] CHANGELOG.md and versioning policy
- [x] Final `cargo deny` + license audit before publishing — advisories, bans, licenses and sources all pass, with and without `--all-features` (serde_json bumped to 1.0.157 for RUSTSEC-2026-0650; wildcard ban fixed by giving the tpt-solver git deps a version). CI runs `cargo deny check --all-features`
- [ ] Publish order: tpt-solver (if separate) -> macros -> core -> cli
- [ ] Tag v0.1.0, GitHub Release with binaries (optional) and announcement
- [ ] Website / landing page under TPT Solutions (optional)

## Phase 12 — Post-MVP backlog (V2+)
- [ ] MIR-based frontend for full fidelity (replace syn AST/CFG)
- [~] Arrays / slices / `Vec` indexing and bounds checks (array theory). Fixed-size arrays of ints and `bool` (`[T; N]`, N <= 256) are done. Each element is a scalar local, and reads and writes are `Rvalue::Ite` chains, so no array theory was added to the solver. Example and tests: `examples/arrays.rs`, `symbolic::tests::array_*`, `cli.rs` (solver feature). Still open: slices, `Vec`, arrays as call arguments or results
- [ ] Structs, enums, `match` over ADTs
- [ ] Quantifiers (`forall` / `exists`) and ghost / pure functions
- [ ] Non-linear arithmetic support
- [ ] Floating-point reasoning
- [ ] Interpolation / IC3 / PDR for stronger unbounded proofs
- [ ] IDE integration (rust-analyzer diagnostics, VS Code extension)
- [x] CI GitHub Action for `cargo invariant` (`action.yml` at the repo root, installs the CLI from the action's own checkout; README section "Running in CI". Not yet exercised on a GitHub runner)
- [ ] Contract-aware `cargo test` runtime checks (optional)
