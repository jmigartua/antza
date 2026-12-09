//! A structure's symmetry within a tolerance (M05, roadmap R5).
//!
//! moyo (Rust, in spglib's organisation; D4, 24 November 2026) finds the operations behind the feature `moyo`; this
//! crate turns them into the engine's operators (seventy-seconds) and checks them itself, without moyo: every
//! operator maps every atom onto an atom of the same species within the tolerance (`verify`, a numeric certificate,
//! in Å). Geometry here is floating point; the operators are exact, and how far moyo's translations were from the
//! grid of seventy-seconds is reported (`off_grid`).

pub mod niggli;
#[cfg(feature = "moyo")]
pub mod identify;
#[cfg(feature = "moyo")]
pub mod supergroups;
#[cfg(feature = "moyo")]
pub mod pseudo;
pub mod displace;
#[cfg(feature = "moyo")]
pub mod given;

use antza_group::{Op, DEN};

/// The basis vectors a, b, c as Cartesian rows (Å): a along x, b in the xy-plane.
pub fn lattice(a: f64, b: f64, c: f64, alpha: f64, beta: f64, gamma: f64) -> [[f64; 3]; 3] {
    let (al, be, ga) = (alpha.to_radians(), beta.to_radians(), gamma.to_radians());
    let cx = c * be.cos();
    let cy = c * (al.cos() - be.cos() * ga.cos()) / ga.sin();
    let cz = (c * c - cx * cx - cy * cy).max(0.0).sqrt();
    [[a, 0.0, 0.0], [b * ga.cos(), b * ga.sin(), 0.0], [cx, cy, cz]]
}

fn cart(lat: &[[f64; 3]; 3], d: [f64; 3]) -> [f64; 3] {
    [0, 1, 2].map(|j| (0..3).map(|i| d[i] * lat[i][j]).sum())
}

/// The largest distance (Å) between an image `R x + t` of an atom and the nearest atom of the same species, over
/// every operator and every atom: the numeric certificate that the operators are symmetries of the structure.
pub fn verify(lat: &[[f64; 3]; 3], pos: &[[f64; 3]], species: &[i32], ops: &[Op]) -> f64 {
    let mut worst: f64 = 0.0;
    for op in ops {
        for (k, x) in pos.iter().enumerate() {
            let y: [f64; 3] = [0, 1, 2].map(|i| (0..3).map(|j| op.r[i][j] as f64 * x[j]).sum::<f64>() + op.t[i] as f64 / DEN as f64);
            let best = pos.iter().zip(species).filter(|(_, s)| **s == species[k]).map(|(z, _)| {
                let d = [0, 1, 2].map(|i| {
                    let v = y[i] - z[i];
                    v - v.round()
                });
                let c = cart(lat, d);
                (c[0] * c[0] + c[1] * c[1] + c[2] * c[2]).sqrt()
            }).fold(f64::INFINITY, f64::min);
            worst = worst.max(best);
        }
    }
    worst
}

/// What the search found, in the engine's types.
pub struct Found {
    pub hall_number: u16,
    pub number: u16,
    pub hm: String,
    /// The operators in the input cell, translations rounded to seventy-seconds.
    pub ops: Vec<Op>,
    /// The largest distance (fraction of a lattice vector) between moyo's translation and its seventy-seconds.
    pub off_grid: f64,
    /// The tolerance moyo used in the end (it may tighten the one asked for).
    pub symprec_used: f64,
    /// Where the origin of moyo's standard setting falls, in the input's fractional coordinates (its
    /// `std_origin_shift`): a special position of the group, where its operators take their tabulated translations.
    pub origin: [f64; 3],
}

#[cfg(feature = "moyo")]
pub fn find(lat: &[[f64; 3]; 3], pos: &[[f64; 3]], species: &[i32], symprec: f64) -> Result<Found, String> {
    use moyo::base::{AngleTolerance, Cell, Lattice};
    use moyo::data::Setting;
    use nalgebra::{Matrix3, Vector3};
    let basis = Matrix3::new(lat[0][0], lat[0][1], lat[0][2], lat[1][0], lat[1][1], lat[1][2], lat[2][0], lat[2][1], lat[2][2]);
    let cell = Cell::new(Lattice::new(basis), pos.iter().map(|p| Vector3::new(p[0], p[1], p[2])).collect(), species.to_vec());
    let ds = moyo::MoyoDataset::new(&cell, symprec, AngleTolerance::Default, Setting::Spglib, false).map_err(|e| format!("moyo: {e:?}"))?;
    let mut off: f64 = 0.0;
    let mut ops: Vec<Op> = ds.operations.iter().map(|o| {
        let r = [0, 1, 2].map(|i| [0, 1, 2].map(|j| o.rotation[(i, j)]));
        let t = [0, 1, 2].map(|i| {
            let x = o.translation[i] * DEN as f64;
            off = off.max((x - x.round()).abs() / DEN as f64);
            x.round() as i32
        });
        Op::new(r, t)
    }).collect();
    ops.sort();
    ops.dedup();
    Ok(Found { hall_number: ds.hall_number as u16, number: ds.number as u16, hm: ds.hm_symbol.clone(), ops, off_grid: off, symprec_used: ds.symprec, origin: [0, 1, 2].map(|i| ds.std_origin_shift[i]) })
}

/// moyo's standardised cell of a structure (R8, N53): the conventional cell of its type's standard setting (Spglib's
/// choice, as `find`), its lattice (rows, Å) and atoms refined to the symmetry, and the transformation moyo reports from
/// the input cell to it (its linear part and origin shift, as moyo gives them; the loop checks which way they act).
pub struct Standard {
    pub hall_number: u16,
    pub number: u16,
    pub lat: [[f64; 3]; 3],
    pub pos: Vec<[f64; 3]>,
    pub sp: Vec<i32>,
    pub linear: [[f64; 3]; 3],
    pub origin_shift: [f64; 3],
}

#[cfg(feature = "moyo")]
pub fn standardize(lat: &[[f64; 3]; 3], pos: &[[f64; 3]], species: &[i32], symprec: f64) -> Result<Standard, String> {
    use moyo::base::{AngleTolerance, Cell, Lattice};
    use moyo::data::Setting;
    use nalgebra::{Matrix3, Vector3};
    let basis = Matrix3::new(lat[0][0], lat[0][1], lat[0][2], lat[1][0], lat[1][1], lat[1][2], lat[2][0], lat[2][1], lat[2][2]);
    let cell = Cell::new(Lattice::new(basis), pos.iter().map(|p| Vector3::new(p[0], p[1], p[2])).collect(), species.to_vec());
    let ds = moyo::MoyoDataset::new(&cell, symprec, AngleTolerance::Default, Setting::Spglib, false).map_err(|e| format!("moyo: {e:?}"))?;
    // moyo keeps the basis vectors as the matrix's columns (`Lattice::new` takes rows and transposes them): row i of
    // ours is column i of moyo's. Read the other way (until N92), a non-orthogonal standard cell came out transposed
    // (an R-3c parent with a = 5.75 and b = 4.46 Å, γ = 63.4°, for a = b = 5.15 Å, γ = 120°)
    let b = &ds.std_cell.lattice.basis;
    Ok(Standard {
        hall_number: ds.hall_number as u16,
        number: ds.number as u16,
        lat: [0, 1, 2].map(|i| [0, 1, 2].map(|j| b[(j, i)])),
        pos: ds.std_cell.positions.iter().map(|v| [v[0], v[1], v[2]]).collect(),
        sp: ds.std_cell.numbers.clone(),
        linear: [0, 1, 2].map(|i| [0, 1, 2].map(|j| ds.std_linear[(i, j)])),
        origin_shift: [0, 1, 2].map(|i| ds.std_origin_shift[i]),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rock_salt_is_fm3m_and_its_operators_check() {
        // NaCl, a = 5.64 Å, the conventional cell (8 atoms)
        let lat = lattice(5.64, 5.64, 5.64, 90.0, 90.0, 90.0);
        let f = [[0.0, 0.0, 0.0], [0.0, 0.5, 0.5], [0.5, 0.0, 0.5], [0.5, 0.5, 0.0]];
        let mut pos = Vec::new();
        let mut sp = Vec::new();
        for p in f {
            pos.push(p);
            sp.push(11);
            pos.push([(p[0] + 0.5) % 1.0, p[1], p[2]]);
            sp.push(17);
        }
        let found = find(&lat, &pos, &sp, 1e-3).unwrap();
        assert_eq!(found.number, 225);
        assert_eq!(found.ops.len(), 192);
        assert!(verify(&lat, &pos, &sp, &found.ops) < 1e-9);
        assert!(found.off_grid < 1e-9);
    }

    #[test]
    fn a_hexagonal_standard_cell_keeps_its_lengths_and_angle() {
        // N92: α-quartz's cell (P3₁21, a = 4.913, c = 5.405 Å); the standard cell's rows are its basis vectors
        let lat = lattice(4.913, 4.913, 5.405, 90.0, 90.0, 120.0);
        let pos = vec![[0.4697, 0.0, 1.0 / 3.0], [0.0, 0.4697, 2.0 / 3.0], [0.5303, 0.5303, 0.0],
                       [0.4135, 0.2669, 0.1191], [0.7331, 0.1466, 0.4524], [0.8534, 0.5865, 0.7858],
                       [0.2669, 0.4135, 0.8809], [0.1466, 0.7331, 0.5476], [0.5865, 0.8534, 0.2142]];
        let sp = vec![14, 14, 14, 8, 8, 8, 8, 8, 8];
        let s = standardize(&lat, &pos, &sp, 1e-3).unwrap();
        assert_eq!(s.number, 152);
        let len = |v: [f64; 3]| (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt();
        let (a, b, c) = (len(s.lat[0]), len(s.lat[1]), len(s.lat[2]));
        let gamma = ((0..3).map(|k| s.lat[0][k] * s.lat[1][k]).sum::<f64>() / a / b).acos().to_degrees();
        assert!((a - 4.913).abs() < 1e-6 && (b - 4.913).abs() < 1e-6 && (c - 5.405).abs() < 1e-6, "{a} {b} {c}");
        assert!((gamma - 120.0).abs() < 1e-6, "{gamma}");
    }
}
