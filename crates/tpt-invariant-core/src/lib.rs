//! The `tpt-invariant` verification engine.
//!
//! Pipeline (see `spec.txt`, section 3):
//!
//! 1. Contract ingestion: `tpt-invariant-macros` (syntax only).
//! 2. IR extraction and CFG generation: [`cfg`].
//! 3. Symbolic execution and VC generation: [`symbolic`].
//! 4. Solver integration: [`solver`].
//!
//! Done so far: the CFG IR and `syn` lowering for the MVP subset ([`lower`]),
//! and loading a crate's module tree ([`source`]).
//! [`symbolic`] and [`solver`] are still skeletons; each documents what remains.

#[cfg(feature = "tpt-solver")]
pub mod backend_tpt;
pub mod cfg;
#[cfg(feature = "tpt-solver")]
pub mod lia;
pub mod lower;
pub mod solver;
pub mod source;
pub mod symbolic;
pub mod verify;
