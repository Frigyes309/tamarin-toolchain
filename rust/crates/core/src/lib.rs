//! Verified core of bpmn2tamarin.
//!
//! * `model`: the numbered collaboration and its well-formedness (`wf`).
//! * `subset`: the supported BPMN subset (`subset_ok`) and its checker.
//! * `rules`: the abstract Tamarin rules and the proof of admissibility,
//!   coverage, locality and the shared slot of every split gateway.
//!
//! All code is inside `verus!` blocks. `cargo verus verify` proves the
//! functional specifications and the absence of panics (index bounds,
//! arithmetic overflow). Parsing and text output are in the cli crate.

pub mod model;
pub mod subset;
pub mod rules;
