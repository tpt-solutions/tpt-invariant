# Verification tiers

`tpt-invariant` gives one of five verdicts per function. Each comes from one of
three tiers. The aim is to answer quickly, prove a loop unbounded when a simple
argument is enough, and be explicit about anything it cannot prove.

| Verdict | Meaning | Exit code |
|---|---|---|
| `proven` | Every path was explored, or the inductive step holds. No VC fails. | 0 |
| `bounded` | No VC fails within the explored depth. A loop reached the bound. | 0 (2 with `--strict`) |
| `counterexample` | A VC fails. The witness is a set of parameter values. | 1 |
| `unsupported` | The function is outside the subset (see [contracts.md](contracts.md)). | 2 |
| `unknown` | The backend gave up on some query. | 2 |

## Tier 1: bounded search

The executor walks the CFG path by path. It forks at each branch, and each
block may be visited at most `k` times on one path. That bounds loop unrolling.

- Default: `k = 50`, set with `--bound N`.
- With `--prove`: `k = 10`. A counterexample found here is reported at once.

Each assertion, overflow, division, shift and `ensures` clause becomes a VC.
A VC is violated when its path conditions hold and its goal fails.

The search is also cut off in two places, and either cut gives a `bounded`
result, never `proven`:

- **Path budget.** Every leaf counts, whether the path completes or is cut.
  The CLI allows 256 leaves per function.
- **Term size.** A value whose symbolic term passes 1,000 nodes ends its path.
  Terms are trees, so a loop that feeds each value into the next can double in
  size on every iteration.

## Tier 2: k-induction (`--prove`)

After the bounded run, `--prove` tries to make the result unbounded. The
argument is one-step k-induction on the loop header:

1. **Base case.** The bounded run checks every path up to the bound. In
   particular, each `invariant!` holds on the first arrival at the header.
2. **Inductive step.** The loop is entered in an arbitrary state that satisfies
   the invariants. The body runs once, and the invariants are checked on the
   second arrival at the header. Every exit is followed to the end of the
   function, so `ensures` clauses on the way out are checked too.

If every step VC is unsatisfiable, the function is `proven`. Each query has the
`--timeout` limit (default 2 seconds), in every tier. A query past it is
`unknown`, and it never counts as verified. A step that fails or times out is not a
counterexample, because the arbitrary start state may not be reachable. The
result stays `bounded`.

Limits:

- Only a function with exactly one loop, and no nested loops, gets the step.
  Other functions stay bounded.
- The step needs invariants that imply the postcondition. A loop with no
  invariant is only proven when its body is safe from any start state. For
  example, `gcd` is proven because it cannot overflow or divide by zero.
- With the default enumeration backend, a query may exceed the bit budget. The
  step is then inconclusive and the result is `bounded`.

## Tier 3: the fallback

When the gate does not trip, the result is `bounded`. Under `--prove`, the
message says that the inductive step did not hold. With `--strict`, a bounded
result exits with code 2, so a CI job can require full proofs.

## Callees

A proof can depend on callee contracts (see [contracts.md](contracts.md#calls)).
The CLI checks every contracted function first. A proven function that uses an
unproven callee is then reported as `unsupported`, so a proof never rests on an
unverified contract.

## Backends

- **Default:** exhaustive enumeration of every assignment. It is exact, but
  it gives `unknown` above 20 variable bits in one query. It suits small types.
- **`tpt-solver` feature** (`tpt-invariant-core/tpt-solver`): the `tpt-solver`
  backend, which decides the wider queries. It is a git dependency pinned to a
  revision in `crates/tpt-invariant-core/Cargo.toml`.
