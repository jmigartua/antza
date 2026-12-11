//! N92, second part: what SMODES (ISOTROPY suite) needs to list a parent's symmetry modes, so that its irrep names can be
//! attached to Antza's modes (ecosystem/data/analyses/2026-11-29_labels_design.md). SMODES uses ITA's settings with the
//! second origin choice, unique axis b (cell choice 1) and hexagonal axes; each site is given by its Wyckoff letter and
//! the x, y, z its coordinate form takes. The letters and forms are spglib's table as diff-ref-struct keeps it
//! (`wyckoff_table`, read only); the origin shift between the parent's setting and SMODES's is found from the two
//! settings' operators; each orbit's letter and parameters are found by fitting its images to the forms.

use drs::mode_decomposition as md;

/// One site as SMODES reads it.
pub struct Site {
    pub element: String,
    pub letter: char,
    pub xyz: [f64; 3],
}

/// SMODES's setting of a type: the second origin choice, hexagonal axes, unique axis b with cell choice 1, else the
/// standard one.
fn smodes_setting(number: u16) -> Option<&'static drs::sgtable::Setting> {
    let of: Vec<&drs::sgtable::Setting> = drs::sgtable::SETTINGS.iter().filter(|s| s.number == number).collect();
    for want in ["2", "H", "b1", "b", ""] {
        if let Some(s) = of.iter().find(|s| s.choice == want) {
            return Some(s);
        }
    }
    of.first().copied()
}

/// The coordinate form "x,2x,1/4" as x_i = Σ_j m_ij p_j + c_i.
fn form(coord: &str) -> Result<([[f64; 3]; 3], [f64; 3]), String> {
    let parts: Vec<&str> = coord.split(',').collect();
    if parts.len() != 3 {
        return Err(format!("not a coordinate form: {coord}"));
    }
    let mut m = [[0.0; 3]; 3];
    let mut c = [0.0; 3];
    for (i, part) in parts.iter().enumerate() {
        let s = part.replace(' ', "").replace('-', "+-");
        for term in s.split('+').filter(|t| !t.is_empty()) {
            let (neg, body) = term.strip_prefix('-').map(|b| (true, b)).unwrap_or((false, term));
            let sign = if neg { -1.0 } else { 1.0 };
            if let Some(v) = body.chars().last().filter(|ch| matches!(ch, 'x' | 'y' | 'z')) {
                let k = (v as u8 - b'x') as usize;
                let coef = &body[..body.len() - 1];
                let cf: f64 = if coef.is_empty() { 1.0 } else { coef.parse().map_err(|_| format!("not a coordinate form: {coord}"))? };
                m[i][k] += sign * cf;
            } else {
                let v: f64 = match body.split_once('/') {
                    Some((a, b)) => a.parse::<f64>().map_err(|_| format!("not a coordinate form: {coord}"))? / b.parse::<f64>().map_err(|_| format!("not a coordinate form: {coord}"))?,
                    None => body.parse().map_err(|_| format!("not a coordinate form: {coord}"))?,
                };
                c[i] += sign * v;
            }
        }
    }
    Ok((m, c))
}

/// Parameters p with m p + c ≡ y (mod 1), when there are: least squares over the lattice shifts −2…2 of y.
fn fit(m: &[[f64; 3]; 3], c: &[f64; 3], y: &[f64; 3]) -> Option<[f64; 3]> {
    // the normal equations on the variables the form uses
    let used: Vec<usize> = (0..3).filter(|&k| (0..3).any(|i| m[i][k] != 0.0)).collect();
    for s in 0..125 {
        let n = [s / 25 - 2, (s / 5) % 5 - 2, s % 5 - 2].map(|v| v as f64);
        let r: [f64; 3] = std::array::from_fn(|i| y[i] + n[i] - c[i]);
        let mut p = [0.0; 3];
        if !used.is_empty() {
            let k = used.len();
            let mut a = vec![vec![0.0; k]; k];
            let mut b = vec![0.0; k];
            for (u, &ku) in used.iter().enumerate() {
                for (v, &kv) in used.iter().enumerate() {
                    a[u][v] = (0..3).map(|i| m[i][ku] * m[i][kv]).sum();
                }
                b[u] = (0..3).map(|i| m[i][ku] * r[i]).sum();
            }
            let sol = solve(a, b)?;
            for (u, &ku) in used.iter().enumerate() {
                p[ku] = sol[u];
            }
        }
        let ok = (0..3).all(|i| ((0..3).map(|j| m[i][j] * p[j]).sum::<f64>() + c[i] - y[i] - n[i]).abs() < 1e-6);
        if ok {
            // the forms' coefficients are integers: the parameters are taken in [0, 1)
            return Some(p.map(|v| { let w = v - v.floor(); if w > 1.0 - 1e-9 { 0.0 } else { w } }));
        }
    }
    None
}

fn solve(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Option<Vec<f64>> {
    let n = b.len();
    for col in 0..n {
        let piv = (col..n).max_by(|&i, &j| a[i][col].abs().total_cmp(&a[j][col].abs()))?;
        if a[piv][col].abs() < 1e-12 {
            return None;
        }
        a.swap(col, piv);
        b.swap(col, piv);
        for r in 0..n {
            if r != col {
                let f = a[r][col] / a[col][col];
                for k in col..n {
                    a[r][k] -= f * a[col][k];
                }
                b[r] -= f * b[col];
            }
        }
    }
    Some((0..n).map(|i| b[i] / a[i][i]).collect())
}

/// The shift s (fractions) with x_SMODES = x_parent + s, when the two settings share their basis: every operator
/// (R, t) of the parent's is (R, t + (I − R) s) of SMODES's, modulo the lattice. Searched on the grid of 1/24.
fn origin_shift(parent: &drs::spacegroup::SpaceGroup, target: &drs::spacegroup::SpaceGroup) -> Option<[f64; 3]> {
    let den = drs::symop::DEN as f64;
    let has = |r: &[[i32; 3]; 3], t: [f64; 3]| target.ops.iter().any(|o| o.r == *r && (0..3).all(|i| { let d = o.t[i] as f64 / den - t[i]; (d - d.round()).abs() < 1e-9 }));
    for g in 0..24 * 24 * 24 {
        let s = [g / 576, (g / 24) % 24, g % 24].map(|v| v as f64 / 24.0);
        if parent.ops.iter().all(|o| {
            let t: [f64; 3] = std::array::from_fn(|i| o.t[i] as f64 / den + s[i] - (0..3).map(|j| o.r[i][j] as f64 * s[j]).sum::<f64>());
            has(&o.r, t)
        }) {
            return Some(s);
        }
    }
    None
}

/// SMODES's setting (its Hall symbol), the origin shift from the parent's, and each orbit as SMODES reads it.
pub fn sites(parent: &md::Structure) -> Result<(&'static str, [f64; 3], Vec<Site>), String> {
    let number = parent.group.setting.as_ref().map(|s| s.number).ok_or("the parent's setting is none of the 530")?;
    let target = smodes_setting(number).ok_or("no setting for SMODES")?;
    let tg = drs::spacegroup::SpaceGroup::from_hall(target.hall).map_err(|e| format!("{e:?}"))?;
    let s = origin_shift(&parent.group, &tg).ok_or(format!("the parent's setting and SMODES's ({}) differ by more than an origin shift", target.hall))?;
    let entries = drs::wyckoff_table::positions(target.hall_number);
    let mut out = Vec::new();
    for a in &parent.atoms {
        let x: [f64; 3] = std::array::from_fn(|i| { let v = a.position[i] + s[i]; v - v.floor() });
        let site = drs::site::Site::new(&tg, x)?;
        let mut found: Option<(char, [f64; 3])> = None;
        'entry: for e in entries.iter().filter(|e| e.multiplicity as usize == site.multiplicity) {
            let (m, c) = form(e.coord)?;
            for y in &site.orbit {
                if let Some(p) = fit(&m, &c, y) {
                    found = Some((e.letter, p));
                    break 'entry;
                }
            }
        }
        let (letter, xyz) = found.ok_or(format!("{}: no Wyckoff position of {} fits its orbit", a.label, target.hall))?;
        let element: String = a.species.chars().take_while(|ch| ch.is_ascii_alphabetic()).collect();
        out.push(Site { element, letter, xyz });
    }
    Ok((target.hall, s, out))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coordinate_forms() {
        assert_eq!(form("x,2x,1/4").unwrap(), ([[1.0, 0.0, 0.0], [2.0, 0.0, 0.0], [0.0, 0.0, 0.0]], [0.0, 0.0, 0.25]));
        assert_eq!(form("-x+y,y,-z+1/2").unwrap().1, [0.0, 0.0, 0.5]);
        let (m, c) = form("x,0,1/4").unwrap();
        let p = fit(&m, &c, &[0.290617, 0.0, 0.25]).unwrap();
        assert!((p[0] - 0.290617).abs() < 1e-9);
        assert!(fit(&m, &c, &[0.290617, 0.1, 0.25]).is_none());
    }

    #[test]
    fn linbo3_parent_sites() {
        // LiNbO₃'s parent R-3c as the loop prints it (COD 2311704): Nb on 6b, Li on 6a, O on 18e with x = 0.290617
        let cif = "data_p\n_space_group_name_Hall '-R 3 2\"c'\n_cell_length_a 5.146\n_cell_length_b 5.146\n_cell_length_c 13.859\n_cell_angle_alpha 90\n_cell_angle_beta 90\n_cell_angle_gamma 120\nloop_\n_atom_site_label\n_atom_site_type_symbol\n_atom_site_fract_x\n_atom_site_fract_y\n_atom_site_fract_z\nNb1 Nb 0 0 0\nO1 O 0.290617 -0.666667 0.083333\nLi1 Li 0.333333 -0.333333 -0.083333\n";
        let p = md::from_cif(cif).unwrap();
        let (_, s, sites) = sites(&p).unwrap();
        assert_eq!(s, [0.0; 3]);
        let got: Vec<(String, char)> = sites.iter().map(|x| (x.element.clone(), x.letter)).collect();
        assert_eq!(got, vec![("Nb".to_string(), 'b'), ("O".to_string(), 'e'), ("Li".to_string(), 'a')]);
        // the point the form gives, (x, 0, 1/4), is on O's orbit
        let x = sites[1].xyz[0];
        let tg = drs::spacegroup::SpaceGroup::from_hall("-R 3 2\"c").unwrap();
        let orbit = drs::site::Site::new(&tg, [0.290617, -0.666667 + 1.0, 0.083333]).unwrap().orbit;
        assert!((0.0..1.0).contains(&x));
        assert!(orbit.iter().any(|y| [x, 0.0, 0.25].iter().zip(y).all(|(a, b)| { let d = a - b; (d - d.round()).abs() < 1e-5 })), "({x}, 0, 1/4) is not on O's orbit");
    }
}
