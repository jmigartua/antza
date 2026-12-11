//! The space-group symbols of CrysFML, the crystallographic library of FullProf: number, Hermann–Mauguin symbol as
//! FullProf writes it (upper case), Hall symbol.
//!
//! Source: CrysFML (J. Rodríguez-Carvajal, ILL; LGPL-3), as diff-ref-struct's generated `sg_fullprof.rs` holds them.
//! Read at run time from `data/lgpl/crysfml_fullprof_symbols.tsv` (D31), under the same name, so that `spacegroup.rs`
//! is diff-ref-struct's file unchanged. Used to read a CIF that gives only a Hermann–Mauguin symbol, as FullProf would
//! read it (`cif.rs`, `SpaceGroup::from_fullprof_symbol`). The test `lgpl_tables` checks the count and entries.

use crate::lgpl::{num, rows};
use std::sync::LazyLock;

const FILE: &str = "crysfml_fullprof_symbols.tsv";

/// (number, Hermann–Mauguin symbol in CrysFML's upper-case form, Hall symbol)
pub static FULLPROF_SYMBOLS: LazyLock<Vec<(u16, &'static str, &'static str)>> =
    LazyLock::new(|| rows(FILE, 3).into_iter().map(|r| (num(FILE, r[0]), r[1], r[2])).collect());
