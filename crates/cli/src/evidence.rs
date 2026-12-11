//! N72, `antza evidence FILE`: what a CIF says about its own reliability, read once, as `find` reads it (diff-ref-struct's
//! reader, dummy atoms left out, rules 1 and 2 of the printed precision). It replaces ecosystem/tools/evidence.py (F2,
//! L093) and does two things that script approximated:
//!
//! - a coordinate is free when the atom's site symmetry leaves it free: the stabiliser of the atom in the declared group
//!   (its operators g with g·x ≡ x modulo the lattice, within 10⁻³ Å after the reading's rules), whose rotations average
//!   to the projector P onto the invariant subspace; coordinate k is free when row k of P is not zero (x of (x, x, z) is
//!   free, 1/4 of (1/4, y, 1/4) is not). The script guessed «a multiple of 1/24 printed without an s.u.»;
//! - two rows of different species share a site when they lie within 0.1 Å through the full metric and the nearest
//!   lattice image (the script used the cell lengths alone).
//!
//! Everything else is read as printed: the cell and its s.u.'s, the temperature, the method (powder when any `_pd_` tag
//! is present), the radiation, R factors, parameters and reflections, embedded reflections, and per row the coordinates
//! with their s.u.'s, occupancy, Uiso (or Biso / 8π²), anisotropic U (or B / 8π²), disorder group and calc flag.

use std::f64::consts::PI;

const SITE_TOL_A: f64 = 1e-3; // Å: an operator fixes an atom when its image is this close (after rules 1 and 2)
const SHARED_A: f64 = 0.1; // Å: two rows of different species this close share one site

struct Row {
    label: String,
    element: String,
    xyz: [Option<f64>; 3],
    su: [Option<f64>; 3],
    free: Option<[bool; 3]>,
    occ: f64,
    su_occ: Option<f64>,
    uiso: Option<f64>,
    aniso: bool,
    disorder: Option<String>,
    calc: Option<String>,
}

/// Row i of a looped column, when the column and the row exist.
fn pick<'a>(c: &Option<Vec<&'a str>>, i: usize) -> Option<&'a str> {
    c.as_ref().and_then(|v| v.get(i).copied())
}

fn num(v: Option<f64>) -> String {
    match v {
        Some(x) if x.is_finite() => format!("{}", (x * 1e8).round() / 1e8),
        _ => "null".into(),
    }
}

fn s(v: Option<&str>) -> String {
    v.map(|x| format!("\"{}\"", antza_cert::esc(x))).unwrap_or_else(|| "null".into())
}

/// The element of a type symbol or label as the script read it: «O2-» → O, «CA» → Ca, «Sr1» → Sr.
fn element(sym: &str) -> String {
    let letters: String = sym.chars().take_while(|c| c.is_ascii_alphabetic()).collect();
    let mut cs = letters.chars();
    let Some(first) = cs.next() else { return sym.to_string() };
    let second = cs.next().filter(|c| c.is_ascii_lowercase() || (letters.len() == 2 && letters.chars().all(|c| c.is_ascii_uppercase())));
    match second {
        Some(c) => format!("{}{}", first.to_ascii_uppercase(), c.to_ascii_lowercase()),
        None => first.to_ascii_uppercase().to_string(),
    }
}

/// The value of a CIF number and its s.u. (None when none is printed); None, None for «?», «.» or text.
fn value_su(raw: Option<&str>) -> (Option<f64>, Option<f64>) {
    let Some(r) = raw else { return (None, None) };
    match drs::cif::number(r) {
        Some(v) => (Some(v), crate::su_of(r)),
        None => (None, None),
    }
}

/// The free coordinates of an atom at fractional x under the operators `ops` (R integral, t in twelfths): the rows of
/// the projector onto the site's invariant subspace that are not zero.
pub(crate) fn free_coordinates(x: &[f64; 3], ops: &[([[i32; 3]; 3], [i32; 3])], lat: &[[f64; 3]; 3]) -> [bool; 3] {
    let mut p = [[0.0f64; 3]; 3];
    let mut n = 0usize;
    for (r, t) in ops {
        let y = [0, 1, 2].map(|i| (0..3).map(|j| r[i][j] as f64 * x[j]).sum::<f64>() + t[i] as f64 / 12.0);
        let d = [0, 1, 2].map(|i| { let v = y[i] - x[i]; v - v.round() });
        let c = [0, 1, 2].map(|q| (0..3).map(|k| d[k] * lat[k][q]).sum::<f64>());
        if (c[0] * c[0] + c[1] * c[1] + c[2] * c[2]).sqrt() < SITE_TOL_A {
            for i in 0..3 {
                for j in 0..3 {
                    p[i][j] += r[i][j] as f64;
                }
            }
            n += 1;
        }
    }
    if n == 0 {
        return [true; 3];
    }
    [0, 1, 2].map(|i| (0..3).any(|j| (p[i][j] / n as f64).abs() > 1e-9))
}

pub fn run(args: &[String]) -> Result<String, String> {
    let path = args.get(1).cloned().ok_or("usage: antza evidence FILE.cif")?;
    let bytes = crate::sink::read(&path).map_err(|e| format!("{path}: {e}"))?;
    let (raw_text, latin1) = match String::from_utf8(bytes) {
        Ok(t) => (t, false),
        Err(e) => (e.into_bytes().iter().map(|&b| b as char).collect::<String>(), true),
    };
    let (text, dummies) = crate::strip_dummies(&raw_text);
    let blocks = drs::cif::parse(&text);
    let b = blocks.iter().find(|b| b.column("_atom_site_fract_x").is_some()).or_else(|| blocks.first()).ok_or("no data block")?;
    let g = |tags: &[&str]| tags.iter().find_map(|t| b.items.get(*t).map(String::as_str));
    let any_tag = |pre: &str| b.items.keys().any(|k| k.starts_with(pre)) || b.loops.iter().any(|(t, _)| t.iter().any(|k| k.starts_with(pre)));

    // the cell, as printed
    let cell_tags = ["_cell_length_a", "_cell_length_b", "_cell_length_c", "_cell_angle_alpha", "_cell_angle_beta", "_cell_angle_gamma"];
    let cell: Vec<(Option<f64>, Option<f64>)> = cell_tags.iter().map(|t| value_su(g(&[t]))).collect();

    // the rows of the atom-site loop, as printed
    let col = |t: &str| b.column(t);
    let n_rows = col("_atom_site_fract_x").map(|c| c.len()).unwrap_or(0);
    let (labels, types) = (col("_atom_site_label"), col("_atom_site_type_symbol"));
    let xyz = ["_atom_site_fract_x", "_atom_site_fract_y", "_atom_site_fract_z"].map(col);
    let (occ_c, uiso_c, biso_c) = (col("_atom_site_occupancy"), col("_atom_site_u_iso_or_equiv"), col("_atom_site_b_iso_or_equiv"));
    let (dis_c, calc_c) = (col("_atom_site_disorder_group"), col("_atom_site_calc_flag"));
    let aniso_labels: Vec<String> = {
        let lab = col("_atom_site_aniso_label");
        let u11 = col("_atom_site_aniso_u_11").or_else(|| col("_atom_site_aniso_b_11"));
        match (lab, u11) {
            (Some(l), Some(u)) => l.iter().zip(&u).filter(|(_, v)| drs::cif::number(v).is_some()).map(|(l, _)| l.to_string()).collect(),
            _ => Vec::new(),
        }
    };
    let mut rows: Vec<Row> = (0..n_rows).map(|i| {
        let label = pick(&labels, i).unwrap_or("").to_string();
        let typ = pick(&types, i).filter(|t| *t != "?" && *t != ".").unwrap_or(&label).to_string();
        let c = [0, 1, 2].map(|k| value_su(pick(&xyz[k], i)));
        let (occ, su_occ) = value_su(pick(&occ_c, i));
        let (u, _) = value_su(pick(&uiso_c, i));
        let (bv, _) = value_su(pick(&biso_c, i));
        let opt = |v: Option<&str>| v.filter(|x| *x != "." && *x != "?" && !x.is_empty()).map(str::to_string);
        Row {
            element: element(&typ),
            xyz: c.map(|x| x.0),
            su: c.map(|x| x.1),
            free: None,
            occ: occ.unwrap_or(1.0),
            su_occ,
            uiso: u.or(bv.map(|b| b / (8.0 * PI * PI))),
            aniso: aniso_labels.contains(&label),
            disorder: opt(pick(&dis_c, i)),
            calc: opt(pick(&calc_c, i)).map(|c| c.to_ascii_lowercase()),
            label,
        }
    }).collect();

    // the reading as `find` reads it, for the site symmetry: the declared operators and the coordinates after rules 1, 2
    let mut notes: Vec<String> = Vec::new();
    if latin1 {
        notes.push("read as Latin-1 (not UTF-8)".into());
    }
    if dummies > 0 {
        notes.push(format!("{dummies} dummy atom(s) (calc flag dum) left out"));
    }
    let mut declared: Option<(String, usize)> = None;
    let mut lat_opt: Option<[[f64; 3]; 3]> = None;
    match drs::cif::structure(&text) {
        Ok(mut st) => {
            crate::snap_special(&text, &mut st);
            crate::project_sites(&text, &mut st);
            let c = &st.cell;
            let lat = antza_find::lattice(c.a, c.b, c.c, c.alpha, c.beta, c.gamma);
            lat_opt = Some(lat);
            let ops: Vec<([[i32; 3]; 3], [i32; 3])> = st.group.ops.iter().map(|o| (o.r, o.t)).collect();
            declared = Some((st.group.setting.map(|s| s.hall_number.to_string()).unwrap_or_default(), ops.len()));
            // each reading atom to its row: by label when the labels are unique, else by order
            let row_labels: Vec<String> = rows.iter().map(|r| r.label.clone()).collect();
            let unique = |l: &str| row_labels.iter().filter(|r| *r == l).count() == 1;
            for (i, a) in st.atoms.iter().enumerate() {
                let j = if unique(&a.label) { row_labels.iter().position(|r| *r == a.label) } else { (i < rows.len()).then_some(i) };
                if let Some(j) = j {
                    rows[j].free = Some(free_coordinates(&a.x, &ops, &lat));
                }
            }
        }
        Err(e) => notes.push(format!("the site symmetry was not read: {e}")),
    }

    // the counts
    let placed: Vec<&Row> = rows.iter().filter(|r| r.xyz.iter().all(Option::is_some)).collect();
    let n_coords = placed.len() * 3;
    let (mut free, mut free_su, mut fixed_su, mut unknown) = (0, 0, 0, 0);
    for r in &placed {
        for k in 0..3 {
            match r.free {
                Some(f) if f[k] => { free += 1; if r.su[k].is_some() { free_su += 1; } }
                Some(_) => { if r.su[k].is_some() { fixed_su += 1; } }
                None => unknown += 1,
            }
        }
    }
    let mut shared = 0;
    if let Some(lat) = lat_opt.filter(|_| placed.len() < 2000) {
        for (i, a) in placed.iter().enumerate() {
            for c in &placed[i + 1..] {
                if a.element == c.element {
                    continue;
                }
                let d = [0, 1, 2].map(|k| { let v = a.xyz[k].unwrap() - c.xyz[k].unwrap(); v - v.round() });
                let v = [0, 1, 2].map(|q| (0..3).map(|k| d[k] * lat[k][q]).sum::<f64>());
                if (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt() < SHARED_A {
                    shared += 1;
                }
            }
        }
    }
    let t = value_su(g(&["_cell_measurement_temperature", "_diffrn_ambient_temperature"])).0;
    let powder = any_tag("_pd_");
    let hkl = b.items.contains_key("_shelx_hkl_file") || b.items.contains_key("_shelx_fcf_data") || col("_refln_index_h").is_some();
    let riding = rows.iter().filter(|r| matches!(r.calc.as_deref(), Some("calc" | "c" | "riding"))).count();

    let atoms: Vec<String> = rows.iter().map(|r| format!(
        "{{\"label\":{},\"element\":{},\"xyz\":[{}],\"su\":[{}],\"free\":{},\"occ\":{},\"su_occ\":{},\"uiso\":{},\"aniso\":{},\"disorder\":{},\"calc\":{}}}",
        s(Some(&r.label)), s(Some(&r.element)), r.xyz.iter().map(|v| num(*v)).collect::<Vec<_>>().join(","),
        r.su.iter().map(|v| num(*v)).collect::<Vec<_>>().join(","),
        r.free.map(|f| format!("[{},{},{}]", f[0], f[1], f[2])).unwrap_or_else(|| "null".into()),
        num(Some(r.occ)), num(r.su_occ), num(r.uiso), r.aniso, s(r.disorder.as_deref()), s(r.calc.as_deref()))).collect();
    let share = if free > 0 { Some(free_su as f64 / free as f64) } else { None };
    Ok(format!(
        "{{\"format\":\"antza-evidence/1\",\"engine\":\"antza {}\",\"file\":{},\"formula\":{},\"declared\":{},\
         \"T\":{},\"method\":\"{}\",\"radiation\":{},\"R_gt\":{},\"R_all\":{},\"wR\":{},\"n_params\":{},\"n_refl\":{},\"hkl_embedded\":{},\
         \"cell\":[{}],\"cell_su\":[{}],\
         \"sites\":{},\"coords\":{},\"free_coords\":{},\"free_with_su\":{},\"free_without_su\":{},\"fixed_with_su\":{},\"coords_symmetry_unknown\":{},\"su_share\":{},\
         \"adp_sites\":{},\"aniso_sites\":{},\"partial_sites\":{},\"shared_sites\":{},\"disorder_sites\":{},\"hydrogens\":{},\"riding\":{},\
         \"notes\":[{}],\"atoms\":[{}]}}",
        antza_cert::ENGINE_VERSION, s(Some(&path)), s(g(&["_chemical_formula_sum"])),
        declared.map(|(h, n)| format!("{{\"hall_number\":{},\"ops\":{n}}}", if h.is_empty() { "null".into() } else { h })).unwrap_or_else(|| "null".into()),
        num(t), if powder { "powder" } else { "single crystal or not stated" },
        s(g(&["_diffrn_radiation_type", "_diffrn_radiation_probe"])),
        num(value_su(g(&["_refine_ls_r_factor_gt", "_refine_ls_r_factor_obs"])).0), num(value_su(g(&["_refine_ls_r_factor_all"])).0),
        num(value_su(g(&["_refine_ls_wr_factor_ref", "_refine_ls_wr_factor_gt"])).0),
        num(value_su(g(&["_refine_ls_number_parameters"])).0), num(value_su(g(&["_refine_ls_number_reflns", "_reflns_number_total"])).0), hkl,
        cell.iter().map(|c| num(c.0)).collect::<Vec<_>>().join(","), cell.iter().map(|c| num(c.1)).collect::<Vec<_>>().join(","),
        rows.len(), n_coords, free, free_su, free - free_su, fixed_su, unknown, num(share),
        rows.iter().filter(|r| r.uiso.is_some() || r.aniso).count(), rows.iter().filter(|r| r.aniso).count(),
        rows.iter().filter(|r| r.occ < 0.98).count(), shared, rows.iter().filter(|r| r.disorder.is_some()).count(),
        rows.iter().filter(|r| r.element == "H" || r.element == "D").count(), riding,
        notes.iter().map(|n| s(Some(n))).collect::<Vec<_>>().join(","), atoms.join(","),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cubic(a: f64) -> [[f64; 3]; 3] {
        [[a, 0.0, 0.0], [0.0, a, 0.0], [0.0, 0.0, a]]
    }

    #[test]
    fn element_reads_symbols_and_labels() {
        assert_eq!(element("O2-"), "O");
        assert_eq!(element("CA"), "Ca");
        assert_eq!(element("Sr1"), "Sr");
        assert_eq!(element("Ti4+"), "Ti");
        assert_eq!(element("H12A"), "H");
    }

    #[test]
    fn a_mirror_fixes_one_coordinate() {
        // m perpendicular to z through the origin: (x, y, -z)
        let ops = vec![([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0, 0]), ([[1, 0, 0], [0, 1, 0], [0, 0, -1]], [0, 0, 0])];
        assert_eq!(free_coordinates(&[0.3, 0.2, 0.0], &ops, &cubic(5.0)), [true, true, false]);
        assert_eq!(free_coordinates(&[0.3, 0.2, 0.1], &ops, &cubic(5.0)), [true, true, true]);
    }

    #[test]
    fn a_diagonal_mirror_ties_x_and_y_without_fixing_them() {
        // (y, x, z): on the mirror x = y both stay free, tied
        let ops = vec![([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0, 0]), ([[0, 1, 0], [1, 0, 0], [0, 0, 1]], [0, 0, 0])];
        assert_eq!(free_coordinates(&[0.2, 0.2, 0.7], &ops, &cubic(5.0)), [true, true, true]);
    }

    #[test]
    fn a_fourfold_axis_with_a_translation_fixes_x_and_y() {
        // a fourfold axis along z through the origin: (-y, x, z) and its powers
        let ops = vec![([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0, 0]), ([[0, -1, 0], [1, 0, 0], [0, 0, 1]], [0, 0, 0]),
                       ([[-1, 0, 0], [0, -1, 0], [0, 0, 1]], [0, 0, 0]), ([[0, 1, 0], [-1, 0, 0], [0, 0, 1]], [0, 0, 0])];
        assert_eq!(free_coordinates(&[0.0, 0.0, 0.31], &ops, &cubic(4.0)), [false, false, true]);
        // (1/2, 1/2, z) is fixed by 4 only modulo the lattice: (-1/2, 1/2) ≡ (1/2, 1/2)
        assert_eq!(free_coordinates(&[0.5, 0.5, 0.31], &ops, &cubic(4.0)), [false, false, true]);
    }

    #[test]
    fn an_inversion_centre_fixes_everything() {
        let ops = vec![([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0, 0]), ([[-1, 0, 0], [0, -1, 0], [0, 0, -1]], [0, 0, 0])];
        assert_eq!(free_coordinates(&[0.5, 0.0, 0.5], &ops, &cubic(5.0)), [false, false, false]);
    }
}
