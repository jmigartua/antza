//! `antza pseudo` (N119; Josu, 10 December 2026: «include all those not so usual options»): the Bilbao server's
//! PSEUDO, its form and its tables, from Antza's own search, so that a user can compare the two line by line.
//!
//! Input: PSEUDO's text (the BCS format: type number, cell, number of atoms, then label, number, Wyckoff letter and
//! x y z, in the type's standard setting: origin choice 2 and hexagonal axes where there is a choice) or a CIF.
//! Cases: the minimal supergroups within the strain tolerance (0.1 by default, the smallest value under which every saved
//! PSEUDO page is reproduced without an extra case: PSEUDO's plain search hardly constrains the metric) and of k-index at
//! most K, every embedding tried and the smallest largest displacement kept for each type (an embedding of a chiral H may
//! be of the enantiomorphic type); the displacements by the given-supergroup path of
//! `displace-to` (PSEUDO's option 3, agreeing with PSEUDO step by step at gate G6), at the origin rule asked for
//! (minimax by default: the origin moved along H's polar directions to the smallest largest displacement).
//! (P, p): H's basis vectors and origin in G's standard setting, in PSEUDO's notation, found from the candidate's
//! operators by `identify_onto` and checked by carrying them back (the case is refused otherwise).
//! Δmax: the largest distance between two atoms G pairs (an atom and the image of another whose averaged positions G
//! carries onto each other), computed from the pairing, not as 2·umax (the two differ at index 3 and above).
//! The idealised coordinates and ux, uy, uz are given as PSEUDO gives them: in fractions of H's cell, u the original
//! position minus the idealised one; |u| in Å.

use antza_find::displace::Origin;
use antza_group::transform::Tr;
use antza_group::Op;

pub(crate) struct AtomRow {
    pub label: String,
    pub ideal: [f64; 3],
    pub u: [f64; 3],
    pub len: f64,
}

pub(crate) struct Case {
    pub number: u16,
    pub hm: String,
    pub index: usize,
    pub k_index: usize,
    pub tr: String,
    pub delta: f64,
    pub umax: f64,
    pub mean: f64,
    pub atoms: Vec<AtomRow>,
}

/// A printed value without the sign of a zero (−0.0000 printed as 0.0000).
fn nz(x: f64, decimals: i32) -> f64 {
    if x.abs() < 0.5 * 10f64.powi(-decimals) { 0.0 } else { x }
}

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

fn frac(n: i64, d: i64) -> String {
    let g = gcd(n, d).max(1);
    let (n, d) = (n / g, d / g);
    let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
    if d == 1 { n.to_string() } else { format!("{n}/{d}") }
}

/// A transformation in PSEUDO's notation, `2b,2a,2c ; 1/2,1,0`: the columns of P (H's basis vectors in G's basis) and
/// the origin p (in G's basis), the exact inverse of `antza_find::given::parse_transformation`.
pub(crate) fn tr_text(q: &Tr) -> String {
    let cols: Vec<String> = (0..3)
        .map(|j| {
            let mut s = String::new();
            for (i, l) in ['a', 'b', 'c'].iter().enumerate() {
                let n = q.m[i][j];
                if n == 0 {
                    continue;
                }
                let c = frac(n, q.d);
                let c = match c.as_str() {
                    "1" => String::new(),
                    "-1" => "-".into(),
                    _ => c,
                };
                if !s.is_empty() && !c.starts_with('-') {
                    s.push('+');
                }
                s.push_str(&c);
                s.push(*l);
            }
            s
        })
        .collect();
    let org: Vec<String> = q.u.iter().map(|&x| frac(x, 24)).collect();
    format!("{} ; {}", cols.join(","), org.join(","))
}

/// The type's standard setting, as `displace-to` takes it: the first of its number in the table, origin choice 2 (its
/// Hall symbol centred) where the type has two.
pub(crate) fn standard(gs: &[crate::G], n: u16) -> Option<&crate::G> {
    let of: Vec<&crate::G> = gs.iter().filter(|x| x.number == n).collect();
    let first = *of.first()?;
    Some(of.iter().copied().filter(|x| x.hm == first.hm).find(|x| x.hall.starts_with('-')).unwrap_or(first))
}

fn number(s: &str) -> Result<f64, String> {
    if let Some((a, b)) = s.split_once('/') {
        let (a, b): (f64, f64) = (a.trim().parse().map_err(|_| format!("not a number: {s}"))?, b.trim().parse().map_err(|_| format!("not a number: {s}"))?);
        return Ok(a / b);
    }
    s.parse().map_err(|_| format!("not a number: {s}"))
}

/// Whether a text is PSEUDO's (the BCS format) rather than a CIF: its first line is a type number alone.
pub(crate) fn is_bcs(text: &str) -> bool {
    text.lines().map(str::trim).find(|l| !l.is_empty()).is_some_and(|l| l.parse::<u16>().is_ok_and(|n| (1..=230).contains(&n)))
}

/// PSEUDO's text written as a CIF in the type's standard setting (labels: the element and the atom's number).
pub(crate) fn bcs_to_cif(text: &str, gs: &[crate::G]) -> Result<String, String> {
    let lines: Vec<&str> = text.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
    let n: u16 = lines.first().and_then(|l| l.parse().ok()).ok_or("the first line must be the space-group type's number")?;
    let g = standard(gs, n).ok_or(format!("no type {n}"))?;
    let cell: Vec<f64> = lines.get(1).ok_or("the second line must be the cell")?.split_whitespace().map(number).collect::<Result<_, _>>()?;
    if cell.len() != 6 {
        return Err(format!("the cell needs six numbers, not {}", cell.len()));
    }
    let k: usize = lines.get(2).and_then(|l| l.parse().ok()).ok_or("the third line must be the number of atoms")?;
    let mut cif = format!(
        "data_pseudo_input\n_cell_length_a {}\n_cell_length_b {}\n_cell_length_c {}\n_cell_angle_alpha {}\n_cell_angle_beta {}\n_cell_angle_gamma {}\n_space_group_name_Hall '{}'\nloop_\n_atom_site_label\n_atom_site_type_symbol\n_atom_site_fract_x\n_atom_site_fract_y\n_atom_site_fract_z\n",
        cell[0], cell[1], cell[2], cell[3], cell[4], cell[5], g.hall
    );
    for (i, l) in lines.iter().skip(3).take(k).enumerate() {
        let f: Vec<&str> = l.split_whitespace().collect();
        if f.len() < 6 {
            return Err(format!("atom {}: «{l}» needs a label, a number, a Wyckoff letter and x y z", i + 1));
        }
        let x: Vec<f64> = f[f.len() - 3..].iter().map(|s| number(s)).collect::<Result<_, _>>()?;
        cif.push_str(&format!("{}{} {} {} {} {}\n", f[0], f[1], f[0], x[0], x[1], x[2]));
    }
    if lines.len() < 3 + k {
        return Err(format!("{k} atoms announced, {} given", lines.len().saturating_sub(3)));
    }
    Ok(cif)
}

fn apply(o: &Op, x: &[f64; 3]) -> [f64; 3] {
    [0, 1, 2].map(|i| (0..3).map(|j| o.r[i][j] as f64 * x[j]).sum::<f64>() + o.t[i] as f64 / antza_group::DEN as f64)
}

fn wrap(d: [f64; 3]) -> [f64; 3] {
    d.map(|v| v - v.round())
}

/// Δmax: the largest distance between an atom's image under an operator of G and the atom it is paired with, the one
/// whose averaged position is the image of the first's (positions and operators in the working basis), with the origin
/// the displacement method removed along H's polar directions put back (`shift`), as `displace`'s certificate does.
pub(crate) fn delta_max(plat: &[[f64; 3]; 3], pos: &[[f64; 3]], avg: &[[f64; 3]], sp: &[i32], g_ops: &[Op], shift: &[f64; 3]) -> Option<f64> {
    let mut worst: f64 = 0.0;
    for j in 0..pos.len() {
        for o in g_ops {
            // G keeps the averaged structure moved by the origin removed (averaged + s, as the certificate checks it), and
            // pairs the structure moved alike (x + s)
            let ya = apply(o, &[0, 1, 2].map(|c| avg[j][c] + shift[c]));
            let k = (0..pos.len()).filter(|&k| sp[k] == sp[j]).find(|&k| wrap([0, 1, 2].map(|c| ya[c] - avg[k][c] - shift[c])).iter().all(|v| v.abs() < 1e-5))?;
            let yx = apply(o, &[0, 1, 2].map(|c| pos[j][c] + shift[c]));
            let d = crate::to_cart(plat, &wrap([0, 1, 2].map(|c| yx[c] - pos[k][c] - shift[c])));
            worst = worst.max((d[0] * d[0] + d[1] * d[1] + d[2] * d[2]).sqrt());
        }
    }
    Some(worst)
}

fn inv3(m: &[[f64; 3]; 3]) -> [[f64; 3]; 3] {
    let d = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    let c = |a: usize, b: usize, cc: usize, dd: usize| m[a][b] * m[cc][dd] - m[a][dd] * m[cc][b];
    [
        [c(1, 1, 2, 2) / d, -c(0, 1, 2, 2) / d, c(0, 1, 1, 2) / d],
        [-c(1, 0, 2, 2) / d, c(0, 0, 2, 2) / d, -c(0, 0, 1, 2) / d],
        [c(1, 0, 2, 1) / d, -c(0, 0, 2, 1) / d, c(0, 0, 1, 1) / d],
    ]
}

/// Cartesian (Å, the cell's frame) → fractions of the cell with rows `lat`.
fn to_frac(lat: &[[f64; 3]; 3], v: &[f64; 3]) -> [f64; 3] {
    let li = inv3(lat);
    [0, 1, 2].map(|c| (0..3).map(|i| v[i] * li[i][c]).sum())
}

/// The cases of the structure in `path` (a CIF), as PSEUDO lists them; `asym` the asymmetric unit's labels and
/// fractional coordinates (H's cell), for the table of displacements.
pub(crate) fn cases(path: &str, strain: f64, max_k: i64, origin: Origin, asym: &[(String, [f64; 3])]) -> Result<Vec<Case>, String> {
    let gs = crate::load();
    let (lat, _, _, _, _, _) = crate::read_cell_named(path)?;
    let (f, pos, sp, search, _, _) = crate::search_structure(path, strain, max_k)?;
    let basis_inv = search.basis.inverse().ok_or("H's change to its primitive cell has no inverse")?;
    let mut out = Vec::new();
    for cand in &search.candidates {
        if cand.strain > strain {
            continue;
        }
        let members: Vec<&Vec<Op>> = if cand.members.is_empty() { vec![&cand.ops] } else { cand.members.iter().collect() };
        // the best embedding of each type: an embedding of a chiral H may be of the candidate's type or of its
        // enantiomorph (P4₁2₁2 and P4₃2₁2), each named by its own type
        let mut best: std::collections::BTreeMap<u16, (antza_find::given::Embedding, antza_find::displace::Displacements, Tr)> = Default::default();
        for m in members {
            let Ok((n, _)) = antza_find::identify::type_of(m) else { continue };
            let Some(g) = standard(&gs, n) else { continue };
            let Ok((_, qc)) = antza_find::identify::identify_onto(m, &g.ops) else { continue };
            let Some(q) = qc.inverse().and_then(|qi| qi.then(&basis_inv)) else { continue };
            let Ok(e) = antza_find::given::embed(&lat, &pos, &sp, &f.ops, &g.ops, &q) else { continue };
            let Ok(d) = antza_find::given::displace(&e, origin) else { continue };
            if d.check >= 1e-6 {
                continue;
            }
            if best.get(&n).is_none_or(|(_, b, _)| d.max < b.max) {
                best.insert(n, (e, d, q));
            }
        }
        for (n, (e, d, q)) in best {
            let g = standard(&gs, n).ok_or(format!("no type {n}"))?;
            out.push(case(&lat, asym, g, &e, &d, &q)?);
        }
    }
    out.sort_by(|a, b| a.number.cmp(&b.number).then(a.umax.total_cmp(&b.umax)));
    Ok(out)
}

/// PSEUDO's option 3: one supergroup given by its type and (P, p), the displacements by `displace-to`'s path.
pub(crate) fn given(path: &str, g_number: u16, tr: &str, origin: Origin, asym: &[(String, [f64; 3])]) -> Result<Vec<Case>, String> {
    let gs = crate::load();
    let g = standard(&gs, g_number).ok_or(format!("no type {g_number}"))?;
    let q = antza_find::given::parse_transformation(tr)?;
    let (lat, pos, sp, _, _, _) = crate::read_cell_named(path)?;
    let f = antza_find::find(&lat, &pos, &sp, 1e-3)?;
    let e = antza_find::given::embed(&lat, &pos, &sp, &f.ops, &g.ops, &q)?;
    let d = antza_find::given::displace(&e, origin)?;
    if d.check >= 1e-6 {
        return Err(format!("the structure averaged onto {} is not kept by it (check {:.2e})", g.hm, d.check));
    }
    Ok(vec![case(&lat, asym, g, &e, &d, &q)?])
}

fn case(lat: &[[f64; 3]; 3], asym: &[(String, [f64; 3])], g: &crate::G, e: &antza_find::given::Embedding,
        d: &antza_find::displace::Displacements, q: &Tr) -> Result<Case, String> {
    let lat = *lat;
    let delta = delta_max(&e.plat, &e.pos, &d.averaged, &e.sp, &e.g_ops, &d.shift).ok_or("an atom's image has no partner in the averaged structure")?;
    // each atom of the asymmetric unit: the expanded atom at its place (modulo H's lattice), its displacement
    let atoms = asym
        .iter()
        .filter_map(|(label, x0)| {
            let c0 = crate::to_cart(&lat, x0);
            (0..e.pos.len()).find_map(|j| {
                let cj = crate::to_cart(&e.plat, &e.pos[j]);
                let df = wrap(to_frac(&lat, &[0, 1, 2].map(|c| cj[c] - c0[c])));
                if crate::to_cart(&lat, &df).iter().map(|v| v * v).sum::<f64>().sqrt() > 1e-3 {
                    return None;
                }
                let ucart = crate::to_cart(&e.plat, &wrap([0, 1, 2].map(|c| d.averaged[j][c] - e.pos[j][c])));
                let uf = to_frac(&lat, &ucart);
                Some(AtomRow { label: label.clone(), ideal: [0, 1, 2].map(|c| x0[c] + uf[c]), u: uf.map(|v| -v), len: d.per_atom[j] })
            })
        })
        .collect();
    Ok(Case { number: g.number, hm: g.hm.replace(' ', ""), index: e.index, k_index: e.k_index, tr: tr_text(q), delta, umax: d.max, mean: d.mean, atoms })
}

/// The cases as PSEUDO prints them: its input echoed, the summary table, and each case's idealised structure.
pub(crate) fn text(input: &str, tol: f64, cases: &[Case]) -> String {
    let mut s = String::from("Pseudosymmetry search (Antza, in the layout of the Bilbao Crystallographic Server's PSEUDO)\n\nInput of the program\nInitial structure:\n");
    s.push_str(input.trim_end());
    s.push_str(&format!("\n\nMaximum tolerance: {tol}\n\nSummary search results\nPseudosymmetry search among minimal supergroups.\n\nCase #\tSupergroup G\tIndex i\tIndex ik\t(P,p)\tΔmax\tumax\n"));
    let shown: Vec<&Case> = cases.iter().filter(|c| c.delta <= tol).collect();
    for (i, c) in shown.iter().enumerate() {
        s.push_str(&format!("{}\t{} ({:03})\t{}\t{}\t{}\t{:.4}\t{:.4}\n", i + 1, c.hm, c.number, c.index, c.k_index, c.tr, c.delta, c.umax));
    }
    if shown.is_empty() {
        s.push_str("(no minimal supergroup within the tolerance)\n");
    }
    s.push_str("\nIdealized structures\n");
    for (i, c) in shown.iter().enumerate() {
        s.push_str(&format!("{}# Supergroup {} ({}): {} and index {}\nDisplacements:\n\nAtom\tIdealized Coordinates\tux\tuy\tuz\t|u|\n", i + 1, c.hm, c.number, c.tr, c.index));
        for a in &c.atoms {
            s.push_str(&format!("{}\t({:.4}, {:.4}, {:.4})\t{:.6}\t{:.6}\t{:.6}\t{:.4}\n", a.label, nz(a.ideal[0], 4), nz(a.ideal[1], 4), nz(a.ideal[2], 4), nz(a.u[0], 6), nz(a.u[1], 6), nz(a.u[2], 6), a.len));
        }
        s.push('\n');
    }
    s.push_str("NOTE: ux, uy and uz are given in relative units. |u| is the absolute displacement given in Å\n");
    s
}

pub(crate) fn json(file: &str, tol: f64, strain: f64, max_k: i64, origin: Origin, cases: &[Case]) -> String {
    let cs: Vec<String> = cases
        .iter()
        .map(|c| {
            let at: Vec<String> = c.atoms.iter().map(|a| format!("{{\"label\":\"{}\",\"idealized\":[{:.4},{:.4},{:.4}],\"u\":[{:.6},{:.6},{:.6}],\"length\":{:.4}}}",
                antza_cert::esc(&a.label), nz(a.ideal[0], 4), nz(a.ideal[1], 4), nz(a.ideal[2], 4), nz(a.u[0], 6), nz(a.u[1], 6), nz(a.u[2], 6), a.len)).collect();
            format!("{{\"supergroup\":{{\"number\":{},\"hm\":\"{}\"}},\"index\":{},\"k_index\":{},\"transformation\":\"{}\",\"delta_max\":{:.4},\"umax\":{:.4},\"umean\":{:.4},\"within_tolerance\":{},\"atoms\":[{}]}}",
                c.number, antza_cert::esc(&c.hm), c.index, c.k_index, c.tr, c.delta, c.umax, c.mean, c.delta <= tol, at.join(","))
        })
        .collect();
    format!("{{\"format\":\"antza-pseudo/1\",\"file\":\"{}\",\"tolerance\":{tol},\"strain_tolerance\":{strain},\"max_k\":{max_k},\"origin\":\"{}\",\"cases\":[\n{}\n]}}",
        antza_cert::esc(file), origin.name(), cs.join(",\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transformations_read_back_as_written() {
        for t in ["a,b,c;0,0,0", "2b,2a,2c;1/2,1,0", "-1/2a+1/2b,-1/2b+1/2c,a+b+c;0,0,0", "a-b,a+b,c;1/4,0,1/8", "b,c,a;3/4,3/4,3/4"] {
            let q = antza_find::given::parse_transformation(t).unwrap();
            let back = tr_text(&q);
            assert_eq!(antza_find::given::parse_transformation(&back.replace(' ', "")).unwrap(), q, "{t} → {back}");
        }
        assert_eq!(tr_text(&antza_find::given::parse_transformation("a,b,c;0,0,0").unwrap()), "a,b,c ; 0,0,0");
    }

    #[test]
    fn pseudo_text_is_told_from_a_cif_and_written_as_one() {
        let bcs = "99\n3.999 3.999 4.02 90 90 90\n2\nBa 1 1a 0 0 0\nTi 2 1b 1/2 0.5 0.42\n";
        assert!(is_bcs(bcs));
        assert!(!is_bcs("data_x\n_cell_length_a 4\n"));
        let cif = bcs_to_cif(bcs, &crate::load()).unwrap();
        assert!(cif.contains("_space_group_name_Hall 'P 4 -2'") && cif.contains("Ti2 Ti 0.5 0.5 0.42"), "{cif}");
        assert!(bcs_to_cif("99\n3.999 3.999 4.02 90 90\n1\nBa 1 1a 0 0 0\n", &crate::load()).is_err());
    }

    #[test]
    fn the_standard_setting_takes_origin_choice_2() {
        let gs = crate::load();
        assert!(standard(&gs, 227).unwrap().hall.starts_with('-'));
        assert_eq!(standard(&gs, 62).unwrap().number, 62);
    }

    #[test]
    fn no_negative_zero_is_printed() {
        assert_eq!(format!("{:.4}", nz(-0.00004, 4)), "0.0000");
        assert_eq!(format!("{:.6}", nz(-0.08, 6)), "-0.080000");
    }
}
