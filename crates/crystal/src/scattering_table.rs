//! Scattering tables of CrysFML, the crystallographic library of FullProf: X-ray form factors (four Gaussians and a
//! constant), the anomalous terms f′ and f″ at five anodes, neutron coherent scattering lengths, and the anode lines.
//!
//! Source: CrysFML (J. Rodríguez-Carvajal, ILL; LGPL-3), as diff-ref-struct's generated `scattering_table.rs` holds
//! them. Here they are read at run time from `data/lgpl/` (D31), under the same names and types, so that
//! `scattering.rs` is diff-ref-struct's file unchanged. The test `lgpl_tables` checks the counts and entries.

use crate::lgpl::{num, rows};
use std::sync::LazyLock;

/// An X-ray form factor: (symbol in CrysFML's lower case, e.g. "fe+3"; Z; a1..a4; b1..b4; c).
pub type XrayForm = (&'static str, u8, [f64; 4], [f64; 4], f64);

const XRAY: &str = "crysfml_xray_form.tsv";
const ANOM: &str = "crysfml_anomalous.tsv";
const NEUT: &str = "crysfml_neutron_b.tsv";
const ANOD: &str = "crysfml_anodes.tsv";

/// X-ray form factors, f(s) = Σ a_i exp(−b_i s²) + c, s = sinθ/λ in Å⁻¹, f in electrons.
pub static XRAY_FORM: LazyLock<Vec<XrayForm>> = LazyLock::new(|| {
    rows(XRAY, 11)
        .into_iter()
        .map(|r| {
            let x = |i: usize| num::<f64>(XRAY, r[i]);
            (r[0], num(XRAY, r[1]), [x(2), x(3), x(4), x(5)], [x(6), x(7), x(8), x(9)], x(10))
        })
        .collect()
});

/// Anomalous scattering: (element in lower case; f′ at Cr, Fe, Cu, Mo, Ag Kα1; f″ at the same), in electrons.
pub static ANOMALOUS: LazyLock<Vec<(&'static str, [f64; 5], [f64; 5])>> = LazyLock::new(|| {
    rows(ANOM, 11)
        .into_iter()
        .map(|r| {
            let x = |i: usize| num::<f64>(ANOM, r[i]);
            (r[0], [x(1), x(2), x(3), x(4), x(5)], [x(6), x(7), x(8), x(9), x(10)])
        })
        .collect()
});

/// Neutron coherent scattering lengths: (symbol in CrysFML's upper case, e.g. "FE"; Z; b in 10⁻¹² cm).
pub static NEUTRON_B: LazyLock<Vec<(&'static str, u8, f64)>> =
    LazyLock::new(|| rows(NEUT, 3).into_iter().map(|r| (r[0], num(NEUT, r[1]), num(NEUT, r[2]))).collect());

/// Anode lines: (element in upper case; Kα1, Kα2, Kβ in Å). The first five are the columns of `ANOMALOUS`.
pub static ANODES: LazyLock<Vec<(&'static str, f64, f64, f64)>> = LazyLock::new(|| {
    rows(ANOD, 4).into_iter().map(|r| (r[0], num(ANOD, r[1]), num(ANOD, r[2]), num(ANOD, r[3]))).collect()
});
