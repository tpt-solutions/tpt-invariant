//! Solver abstraction (todo.md, Phase 7).
//!
//! [`Solver`] is the seam between symbolic execution and a backend. The
//! backend is `tpt-solver`, which is a local clone in this checkout but not yet
//! pinned or audited (todo.md, Phase 7). Tests use a scripted mock.
//!
//! Still planned: translation of symbolic expressions to BV / LIA constraints
//! (which needs the symbolic types from [`crate::symbolic`]), and the per-query
//! timeout plumbing.

use std::time::Duration;

/// Why a query gave no answer. It is never reported as `Sat` or `Unsat`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnknownReason {
    /// The wall-clock limit passed.
    Timeout,
    /// The backend ran out of its resource budget.
    ResourceLimit,
    /// The query uses something the backend cannot encode.
    Unsupported(String),
}

/// The answer to a satisfiability query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome<M> {
    /// Satisfiable, with a model.
    Sat(M),
    /// Unsatisfiable.
    Unsat,
    /// No answer. Callers must treat this as neither proof nor counterexample.
    Unknown(UnknownReason),
}

/// A satisfiability backend.
pub trait Solver {
    /// The query type, such as a conjunction of constraints.
    type Query;
    /// The model returned for `Sat`.
    type Model;

    /// Checks `query`, giving up after `timeout` when one is set.
    fn check(&mut self, query: &Self::Query, timeout: Option<Duration>) -> Outcome<Self::Model>;
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Returns its scripted answers in order, and `Unknown` once they run out.
    struct Scripted(Vec<Outcome<u32>>);

    impl Solver for Scripted {
        type Query = ();
        type Model = u32;

        fn check(&mut self, _query: &(), _timeout: Option<Duration>) -> Outcome<u32> {
            if self.0.is_empty() {
                Outcome::Unknown(UnknownReason::ResourceLimit)
            } else {
                self.0.remove(0)
            }
        }
    }

    #[test]
    fn mock_backend_returns_scripted_answers_in_order() {
        let mut solver = Scripted(vec![Outcome::Sat(7), Outcome::Unsat]);
        assert_eq!(solver.check(&(), None), Outcome::Sat(7));
        assert_eq!(solver.check(&(), None), Outcome::Unsat);
        assert_eq!(
            solver.check(&(), None),
            Outcome::Unknown(UnknownReason::ResourceLimit)
        );
    }

    #[test]
    fn unknown_is_distinct_from_sat_and_unsat() {
        let timeout: Outcome<u32> = Outcome::Unknown(UnknownReason::Timeout);
        assert_ne!(timeout, Outcome::Unsat);
        assert_ne!(timeout, Outcome::Sat(0));
    }
}
