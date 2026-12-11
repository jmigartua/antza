//! antza-crystal: the crystallography Antza's command line takes from diff-ref-struct's core (D30, 10 December 2026).
//!
//! The files are diff-ref-struct's, from one recorded commit, and are re-derived from it by
//! `ecosystem/tools/crystal_vendor.py check` (PROVENANCE.md lists each file and how it was taken). Written here: this
//! file and the two loaders of CrysFML's tables (`scattering_table`, `sg_fullprof`), which read `data/lgpl/` at run
//! time instead of compiling the tables in (D31). At R12 diff-ref-struct depends on this crate (D3).

pub mod cell;
pub mod cif;
pub mod isodistort;
mod lgpl;
pub mod lsq;
pub mod mat3;
pub mod mode_decomposition;
pub mod modes;
pub mod scattering;
pub mod scattering_table;
pub mod sg_fullprof;
pub mod sgtable;
pub mod site;
pub mod spacegroup;
pub mod structure_factor;
pub mod symop;
pub mod wyckoff_table;

/// CrysFML's tables handed over from memory instead of read from data/lgpl/ (the browser page, the Python package).
pub use lgpl::provide as provide_table;
