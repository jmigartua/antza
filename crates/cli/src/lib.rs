//! `antza`: the command of Antza (M11). Version 0.1.0 has two subcommands, both for roadmap R1:
//!
//!   pseudo groups      the 530 settings: Hall number, type, symbols, a small generating set and every operator,
//!                      from diff-ref-struct's core (read only, D3); the input of differential test 1.
//!   pseudo inclusions  every inclusion H < G of prime index between two of the 530 settings that share a basis,
//!                      as `antza-cert/1` subgroup certificates; t or k by what is kept.
//!   pseudo transforms  for each setting, an exact (P, p) carrying it onto its type's reference setting (the first of
//!                      its number in the table), found by search and certified both ways (roadmap R2).
//!   pseudo normalisers for each of the 230 types (its reference setting), the Euclidean normaliser for a generic
//!                      metric of its family: every element {R|p} found (R in the family's holohedry, p in 24ths), the
//!                      free directions of the origin, and the index [N : G] (roadmap R3).
//!   pseudo maximal-t   for each of the 230 types (its reference setting), its maximal t-subgroups up to conjugacy, as
//!                      R1 subgroup certificates (roadmap R4).
//!   pseudo maximal-k [N]  for each of the 230 types, its maximal k-subgroups of index at most N (default 4) up to
//!                      conjugacy: the group written in the subgroup lattice's basis, with the transformation, and the
//!                      subgroup's generators there (roadmap R4).
//!   pseudo group-cards for the app's Groups module: one card per setting (530), every number and operator written as
//!                      text by the engine: operators, the transformation to the reference setting, and for the 230
//!                      reference settings the normaliser and the classes of maximal t- and k-subgroups (U1).
//!   pseudo find TOL FILE…  each CIF's symmetry within TOL (Å) by moyo (D4), as the engine's operators, with the
//!                      numeric certificate (`verify`, our own check), the group the CIF declares, and the expanded
//!                      cell (so that an oracle can be run on exactly the same atoms) (roadmap R5).
//!   pseudo sublattices [N]  for each setting, every sublattice of index n ≤ N (default 4) of the Z³ of its basis
//!                      kept by its point group, with the witness X of `R H = H X` for each generating rotation
//!                      (roadmap R2; the sublattices k-subgroups will be built on).
//!   pseudo sublattices-primitive [N]  the same family in a primitive basis P of each setting's translation lattice L
//!                      (Z³ and its centrings; the basis `maximal-k` uses): every sublattice of L of index n ≤ N kept by
//!                      the point group, the rotations written as P⁻¹ R P, with P per setting (DOM-1, D43).
//!   antza scene FILE   the structure as the app's 3D view draws it (U3): the expanded cell `find` reads, every atom
//!                      in Cartesian Å with its species and radius, the cell's edges, the centre and the radius to frame.
//!   antza displacement-field STRAIN FILE K N  the N-th candidate of `supergroups-of STRAIN FILE K` (from 0, the same
//!                      search and the same nearest embedding, so the same numbers): each atom's displacement vector
//!                      towards the averaged structure, arrows to draw, and the averaged structure as a CIF (U4).
//!   antza subgroup-graph CARD down|up TYPE [DEPTH] [MAX]  or  CARD chain H G [MAX] [DEPTH]  the subgroup graph read
//!                      from `antza supergroups`' card, laid out by the engine (levels by index), as the app draws it (U2).
//!
//! Output is JSON on standard output.

#[macro_use]
mod sink;
mod evidence;
mod irreps;
mod smodes;
mod significance;
mod pseudo_compat;

use drs::sgtable::SETTINGS;
use drs::spacegroup::SpaceGroup;
use antza_cert::{ops_json, subgroup, Kind, Side};
use antza_group::{centring, closure, generators, rotations, Op};
use std::collections::HashSet;

struct G {
    hall_number: u16,
    number: u16,
    hm: &'static str,
    hall: &'static str,
    ops: Vec<Op>,
    set: HashSet<Op>,
    gens: Vec<Op>,
}

fn load() -> Vec<G> {
    SETTINGS
        .iter()
        .map(|s| {
            let sg = SpaceGroup::from_setting(s);
            let ops: Vec<Op> = sg.ops.iter().map(|o| Op::new(o.r, o.t.map(|x| x * antza_group::FROM_TWELFTHS))).collect();
            let gens = generators(&ops);
            let (els, _) = closure(&gens, 1000).expect("a setting's generators close");
            assert_eq!(els.len(), ops.len(), "generators of {} regenerate its group", s.hall);
            G { hall_number: s.hall_number, number: s.number, hm: s.hm, hall: s.hall, set: ops.iter().copied().collect(), ops, gens }
        })
        .collect()
}

fn side(x: &G) -> Side<'_> {
    Side { hall_number: x.hall_number, number: x.number, hm: x.hm, hall: x.hall, gens: &x.gens }
}

fn is_prime(n: usize) -> bool {
    n >= 2 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0)
}

const PROVENANCE: &str = "antza 0.1.0; operators from diff-ref-struct core (drs 0.82.0, commit 83a8714f), read only";

/// A CIF read with diff-ref-struct's reader (read only), its asymmetric unit expanded by the declared group (images
/// closer than 1e-4 merged), coincident atoms of different species merged into mixture sites (L020): the cell (rows,
/// Å), the positions, the species, the number of merged sites and the declared Hall number.
fn read_cell(path: &str) -> Result<([[f64; 3]; 3], Vec<[f64; 3]>, Vec<i32>, usize, u16), String> {
    read_cell_named(path).map(|(lat, pos, sp, merged, declared, _)| (lat, pos, sp, merged, declared))
}

/// How each coordinate of each atom of `st` is printed in the file (L099, N82, N73): half of its last printed digit when
/// the printing bounds it, else 0 (the value taken as exact), its s.u. when it carries one, and half of its last digit
/// regardless. Four decimals or more bound it;
/// three only when the file gives s.u.'s elsewhere; two or fewer never (0.42 may be a free coordinate, 0.25 a special
/// one). The atom's row is found by label when the labels are unique, else by order.
fn printed(text: &str, st: &drs::structure_factor::Structure) -> Vec<[(f64, Option<f64>, f64); 3]> {
    let blocks = drs::cif::parse(text);
    let Some(b) = blocks.iter().find(|b| b.column("_atom_site_fract_x").is_some()) else { return vec![[(0.0, None, 0.0); 3]; st.atoms.len()] };
    let cols = ["_atom_site_fract_x", "_atom_site_fract_y", "_atom_site_fract_z"].map(|t| b.column(t));
    let labels = b.column("_atom_site_label");
    let file_has_su = cols.iter().flatten().any(|c| c.iter().any(|v| v.contains('(')));
    st.atoms.iter().enumerate().map(|(i, a)| {
        let row = labels.as_ref().and_then(|l| {
            let hits: Vec<usize> = l.iter().enumerate().filter(|(_, x)| **x == a.label).map(|(j, _)| j).collect();
            (hits.len() == 1).then(|| hits[0])
        }).unwrap_or(i);
        [0, 1, 2].map(|k| {
            let Some(raw) = cols[k].as_ref().and_then(|c| c.get(row).copied()) else { return (0.0, None, 0.0) };
            let dec = raw.split('.').nth(1).map(|f| f.chars().take_while(|c| c.is_ascii_digit()).count()).unwrap_or(0);
            let half = if dec >= 4 || (dec == 3 && file_has_su) { 0.5 * 10f64.powi(-(dec as i32)) } else { 0.0 };
            // the third: half of the last printed digit whatever the decimals (a number printed with an s.u. is a measured
            // value, its rounding a Type B input, N73)
            (half, su_of(raw), 0.5 * 10f64.powi(-(dec as i32)))
        })
    }).collect()
}

/// Each atom's chemical occupancy as printed (`_atom_site_occupancy`; 1 when the file gives none), its s.u. and half of
/// its last printed digit (N87). Rows found as `printed` finds them.
fn occupancies(text: &str, st: &drs::structure_factor::Structure) -> Vec<(f64, Option<f64>, f64)> {
    let blocks = drs::cif::parse(text);
    let Some(b) = blocks.iter().find(|b| b.column("_atom_site_fract_x").is_some()) else { return vec![(1.0, None, 0.0); st.atoms.len()] };
    let occ = b.column("_atom_site_occupancy");
    let labels = b.column("_atom_site_label");
    st.atoms.iter().enumerate().map(|(i, a)| {
        let row = labels.as_ref().and_then(|l| {
            let hits: Vec<usize> = l.iter().enumerate().filter(|(_, x)| **x == a.label).map(|(j, _)| j).collect();
            (hits.len() == 1).then(|| hits[0])
        }).unwrap_or(i);
        let Some(raw) = occ.as_ref().and_then(|c| c.get(row).copied()) else { return (1.0, None, 0.0) };
        let Some(v) = drs::cif::number(raw) else { return (1.0, None, 0.0) };
        let dec = raw.split('.').nth(1).map(|f| f.chars().take_while(|c| c.is_ascii_digit()).count()).unwrap_or(0);
        (v, su_of(raw), 0.5 * 10f64.powi(-(dec as i32)))
    }).collect()
}

/// One atom's displacement parameters as printed (N87): the six Uᵢⱼ (11, 22, 33, 12, 13, 23; Å²) or, isotropic, U in
/// the first place; each with its s.u. and half of its last printed digit. B forms are divided by 8π².
pub struct Adp {
    pub iso: bool,
    pub u: [f64; 6],
    pub su: [Option<f64>; 6],
    pub half: [f64; 6],
}

/// Each atom's displacement parameters (the aniso loop by label; else the atom-site loop's isotropic value); None
/// when the file gives neither.
fn adps(text: &str, st: &drs::structure_factor::Structure) -> Vec<Option<Adp>> {
    let blocks = drs::cif::parse(text);
    let Some(b) = blocks.iter().find(|b| b.column("_atom_site_fract_x").is_some()) else { return st.atoms.iter().map(|_| None).collect() };
    let read = |raw: &str, scale: f64| -> Option<(f64, Option<f64>, f64)> {
        let v = drs::cif::number(raw)?;
        let dec = raw.split('(').next().unwrap_or("").split('.').nth(1).map(|f| f.chars().take_while(|c| c.is_ascii_digit()).count()).unwrap_or(0);
        Some((v * scale, su_of(raw).map(|s| s * scale), 0.5 * 10f64.powi(-(dec as i32)) * scale))
    };
    let bscale = 1.0 / (8.0 * std::f64::consts::PI * std::f64::consts::PI);
    let aniso = blocks.iter().find(|b| b.column("_atom_site_aniso_label").is_some());
    let comps = ["11", "22", "33", "12", "13", "23"];
    let labels = b.column("_atom_site_label");
    st.atoms.iter().enumerate().map(|(i, a)| {
        if let Some(an) = aniso {
            let lab = an.column("_atom_site_aniso_label").unwrap_or_default();
            if let Some(r) = lab.iter().position(|x| *x == a.label) {
                // tags in lower case, as diff-ref-struct's parser stores them
                let (form, scale) = if an.column("_atom_site_aniso_u_11").is_some() { ("u", 1.0) } else { ("b", bscale) };
                let mut adp = Adp { iso: false, u: [0.0; 6], su: [None; 6], half: [0.0; 6] };
                for (k, c) in comps.iter().enumerate() {
                    let raw = an.column(&format!("_atom_site_aniso_{form}_{c}")).and_then(|col| col.get(r).copied())?;
                    let (v, s, h) = read(raw, scale)?;
                    adp.u[k] = v;
                    adp.su[k] = s;
                    adp.half[k] = h;
                }
                return Some(adp);
            }
        }
        let row = labels.as_ref().and_then(|l| {
            let hits: Vec<usize> = l.iter().enumerate().filter(|(_, x)| **x == a.label).map(|(j, _)| j).collect();
            (hits.len() == 1).then(|| hits[0])
        }).unwrap_or(i);
        let (raw, scale) = match (b.column("_atom_site_u_iso_or_equiv"), b.column("_atom_site_b_iso_or_equiv")) {
            (Some(c), _) => (c.get(row).copied()?, 1.0),
            (None, Some(c)) => (c.get(row).copied()?, bscale),
            _ => return None,
        };
        let (v, s, h) = read(raw, scale)?;
        Some(Adp { iso: true, u: [v, 0.0, 0.0, 0.0, 0.0, 0.0], su: [s, None, None, None, None, None], half: [h, 0.0, 0.0, 0.0, 0.0, 0.0] })
    }).collect()
}

/// The s.u. printed with a CIF number, «0.7418(7)» → 0.0007 (in the units of the number's last digit); None without one.
fn su_of(raw: &str) -> Option<f64> {
    let (num, rest) = raw.split_once('(')?;
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    let n: f64 = digits.parse().ok()?;
    let dec = num.split('.').nth(1).map(|f| f.chars().take_while(|c| c.is_ascii_digit()).count()).unwrap_or(0);
    Some(n * 10f64.powi(-(dec as i32)))
}

/// L099, rule 1: coordinates printed without an s.u. and within half of their last printed digit of k/24 set to k/24
/// (where `printed` bounds them); how many.
fn snap_special(text: &str, st: &mut drs::structure_factor::Structure) -> usize {
    let pr = printed(text, st);
    let mut n = 0;
    for (a, p) in st.atoms.iter_mut().zip(&pr) {
        for k in 0..3 {
            let (half, su, _) = p[k];
            if su.is_some() || half == 0.0 {
                continue;
            }
            let x = a.x[k];
            let r = (x * 24.0).round() / 24.0;
            if (x - r).abs() <= half + 1e-12 && (x - r).abs() > 1e-12 {
                a.x[k] = r;
                n += 1;
            }
        }
    }
    n
}

/// N82, rule 2: an atom whose image under a declared operator g = (R, t) coincides with it, modulo the lattice, within
/// what its printing allows (component k within Σⱼ |(R − I)ₖⱼ| δⱼ, δ from `printed`, with or without an s.u.) lies on
/// g's site; when those operators close as a group, the atom is replaced by the mean of its images under them, its
/// projection onto the site. The printed rounding is the bound, never an s.u. and never a tolerance: x − y = 2/3
/// printed 0.7418, 0.0752 is on its 2-fold axis. Returns how many atoms moved and the largest move (a fraction).
fn project_sites(text: &str, st: &mut drs::structure_factor::Structure) -> (usize, f64) {
    let pr = printed(text, st);
    // the declared operators exactly: R and t in twelfths (diff-ref-struct's)
    let ops: Vec<([[i32; 3]; 3], [i32; 3])> = st.group.ops.iter()
        .map(|o| ([0, 1, 2].map(|i| [0, 1, 2].map(|j| o.r[i][j] as i32)), [0, 1, 2].map(|i| o.t[i] as i32)))
        .collect();
    let image = |g: usize, x: &[f64; 3]| [0, 1, 2].map(|i| (0..3).map(|j| ops[g].0[i][j] as f64 * x[j]).sum::<f64>() + ops[g].1[i] as f64 / 12.0);
    // the operator equal to g∘h modulo the lattice
    let compose = |g: usize, h: usize| {
        let (rg, tg) = ops[g];
        let (rh, th) = ops[h];
        let r = [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| rg[i][k] * rh[k][j]).sum::<i32>()));
        let t = [0, 1, 2].map(|i| ((0..3).map(|k| rg[i][k] * th[k]).sum::<i32>() + tg[i]).rem_euclid(12));
        ops.iter().position(|(r2, t2)| *r2 == r && (0..3).all(|i| t2[i].rem_euclid(12) == t[i]))
    };
    let (mut n, mut worst) = (0usize, 0f64);
    for (a, p) in st.atoms.iter_mut().zip(&pr) {
        let delta = p.map(|(h, _, _)| h);
        if delta.iter().all(|d| *d == 0.0) {
            continue;
        }
        let x = a.x;
        let site: Vec<usize> = (0..ops.len()).filter(|&g| {
            let y = image(g, &x);
            (0..3).all(|k| {
                let e = y[k] - x[k];
                let bound: f64 = (0..3).map(|j| (ops[g].0[k][j] - i32::from(j == k)).abs() as f64 * delta[j]).sum();
                (e - e.round()).abs() <= bound + 1e-12
            })
        }).collect();
        if site.len() < 2 || !site.iter().all(|&g| site.iter().all(|&h| compose(g, h).is_some_and(|c| site.contains(&c)))) {
            continue;
        }
        let mean = [0, 1, 2].map(|k| site.iter().map(|&g| { let y = image(g, &x)[k]; y - (y - x[k]).round() }).sum::<f64>() / site.len() as f64);
        let moved = (0..3).map(|k| (mean[k] - x[k]).abs()).fold(0.0, f64::max);
        if moved > 1e-12 {
            a.x = mean;
            n += 1;
            worst = worst.max(moved);
        }
    }
    (n, worst)
}

/// S1 (L125): the rows of the atom-site loop whose calc flag is «dum» left out. A dummy atom is no atom (CIF core
/// dictionary: «dum», a dummy site with meaningless coordinates): COD 1007258 lists H1 at (−1, −1, −1), occupancy 27,
/// for its 27 hydrogens, and diff-ref-struct's reader took it for an atom. A row spread over several lines is left as
/// it is. The text without them and how many rows were left out.
pub(crate) fn strip_dummies(text: &str) -> (String, usize) {
    fn tokens(line: &str) -> Vec<&str> {
        let mut out = Vec::new();
        let mut rest = line.trim_start();
        while !rest.is_empty() {
            let q = rest.chars().next().unwrap();
            let end = if q == '\'' || q == '"' {
                rest[1..].find(|c| c == q).map(|i| i + 2).unwrap_or(rest.len())
            } else {
                rest.find(char::is_whitespace).unwrap_or(rest.len())
            };
            out.push(&rest[..end]);
            rest = rest[end..].trim_start();
        }
        out
    }
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let mut keep = vec![true; lines.len()];
    let mut dropped = 0;
    let mut i = 0;
    while i < lines.len() {
        if !lines[i].trim().eq_ignore_ascii_case("loop_") {
            i += 1;
            continue;
        }
        let mut tags: Vec<String> = Vec::new();
        let mut j = i + 1;
        while j < lines.len() && lines[j].trim_start().starts_with('_') {
            tags.push(lines[j].split_whitespace().next().unwrap_or("").to_ascii_lowercase());
            j += 1;
        }
        let flag = tags.iter().position(|t| t == "_atom_site_calc_flag");
        while j < lines.len() {
            let l = lines[j].trim();
            if l.eq_ignore_ascii_case("loop_") || l.starts_with('_') || l.to_ascii_lowercase().starts_with("data_") {
                break;
            }
            if let Some(f) = flag {
                let tk = tokens(l);
                if tk.len() == tags.len() && tk[f].eq_ignore_ascii_case("dum") {
                    keep[j] = false;
                    dropped += 1;
                }
            }
            j += 1;
        }
        i = j;
    }
    (lines.iter().zip(&keep).filter(|(_, k)| **k).map(|(l, _)| *l).collect(), dropped)
}

/// A text file as UTF-8, or as Latin-1 when it is not (N57); dummy atoms left out (`strip_dummies`).
fn read_text_latin1(path: &str) -> Result<String, String> {
    let bytes = crate::sink::read(path).map_err(|e| format!("{path}: {e}"))?;
    let text = match String::from_utf8(bytes) {
        Ok(t) => t,
        Err(e) => e.into_bytes().iter().map(|&b| b as char).collect(),
    };
    Ok(strip_dummies(&text).0)
}

/// `read_cell`, with each site species' name (a mixture's names joined by «/», L020), indexed by the species number
/// (U3, U4: the app's views name the atoms). The same reading, the same numbers.
fn read_cell_named(path: &str) -> Result<([[f64; 3]; 3], Vec<[f64; 3]>, Vec<i32>, usize, u16, Vec<String>), String> {
    read_reading(path).map(|(lat, pos, sp, merged, declared, names, _)| (lat, pos, sp, merged, declared, names))
}

/// What the reading saw beyond the cell (N82, the reading gate's card): the atoms the declared group's expansion gave
/// before mixed sites were merged, the declared group's operators, and the rows partly occupied. (The files' own
/// multiplicity column is not used: its meaning differs between the programs that write it.)
struct ReadingFacts {
    expanded: usize,
    declared_ops: usize,
    rows: usize,
    partial_rows: usize,
}

/// `read_cell_named` with the facts of the reading (one reading: `find`, the chain and the gate's card share it).
#[allow(clippy::type_complexity)]
fn read_reading(path: &str) -> Result<([[f64; 3]; 3], Vec<[f64; 3]>, Vec<i32>, usize, u16, Vec<String>, ReadingFacts), String> {
    // N57: a file that is not UTF-8 (ICSD's Latin-1) is read as Latin-1, and noted
    let bytes = crate::sink::read(path).map_err(|e| e.to_string())?;
    let (text, latin1) = match String::from_utf8(bytes) {
        Ok(t) => (t, false),
        Err(e) => (e.into_bytes().iter().map(|&b| b as char).collect::<String>(), true),
    };
    let mut notes: Vec<String> = Vec::new();
    if latin1 {
        notes.push("read as Latin-1 (not UTF-8)".into());
    }
    let (text, dummies) = strip_dummies(&text);
    if dummies > 0 {
        notes.push(format!("{dummies} dummy atom(s) (calc flag dum) left out"));
    }
    // diff-ref-struct's reader first (read only); when the operators it is given are none of the 530 settings, the
    // atoms are expanded by those operators themselves (N57: `expand_listed`), the group then found by moyo as always
    let (lat, names, pos, sp, declared, declared_ops) = match drs::cif::structure(&text) {
        Ok(mut st) => {
            // L099: a coordinate printed without an s.u. (a special position's) and within half of its last printed
            // digit of a multiple of 1/24 is that value: 0.0833 is 1/12 printed to four decimals. Images built from the
            // rounded value would disagree by up to twice its rounding (0.001 Å on a 16 Å axis), at the symmetry
            // search's tolerance; the printed precision says what the number is, no tolerance is widened.
            let snapped = snap_special(&text, &mut st);
            if snapped > 0 {
                notes.push(format!("{snapped} coordinate(s) printed without an s.u. read as the special value they round (k/24)"));
            }
            // N82, rule 2: an atom on a special position whose printed coordinates break its relation by rounding
            let (projected, worst) = project_sites(&text, &mut st);
            if projected > 0 {
                notes.push(format!("{projected} atom(s) on a special position, printed with its relation broken by rounding, projected onto it (largest move {worst:.6})"));
            }
            let c = &st.cell;
            let lat = antza_find::lattice(c.a, c.b, c.c, c.alpha, c.beta, c.gamma);
            // the asymmetric unit expanded by the declared group, images closer than 1e-4 merged
            let mut names: Vec<String> = Vec::new();
            let mut pos: Vec<[f64; 3]> = Vec::new();
            let mut sp: Vec<i32> = Vec::new();
            for a in &st.atoms {
                let k = names.iter().position(|n| *n == a.species).unwrap_or_else(|| { names.push(a.species.clone()); names.len() - 1 }) as i32;
                for o in &st.group.ops {
                    let y: [f64; 3] = [0, 1, 2].map(|i| {
                        let v = (0..3).map(|j| o.r[i][j] as f64 * a.x[j]).sum::<f64>() + o.t[i] as f64 / 12.0;
                        v - v.floor()
                    });
                    let dup = pos.iter().zip(&sp).any(|(z, s)| *s == k && (0..3).all(|i| { let d = y[i] - z[i]; (d - d.round()).abs() < 1e-4 }));
                    if !dup {
                        pos.push(y);
                        sp.push(k);
                    }
                }
            }
            (lat, names, pos, sp, st.group.setting.map(|s| s.hall_number).unwrap_or(0), st.group.ops.len())
        }
        Err(e) if e.contains("none of the 530 settings") => {
            let (lat, names, pos, sp, n_ops) = expand_listed(&text)?;
            notes.push(format!("its {n_ops} operators are none of the 530 settings: the atoms expanded by them as listed"));
            (lat, names, pos, sp, 0, n_ops)
        }
        Err(e) => return Err(e),
    };
    let (lat, mut names, mut pos, mut sp, declared, declared_ops) = (lat, names, pos, sp, declared, declared_ops);
    // the facts the reading gate reports (N82): the file's own multiplicities and occupancies, as printed
    let facts = {
        let blocks = drs::cif::parse(&text);
        let b = blocks.iter().find(|b| b.column("_atom_site_fract_x").is_some());
        let occ = b.and_then(|b| b.column("_atom_site_occupancy"));
        ReadingFacts {
            expanded: pos.len(),
            declared_ops,
            rows: b.and_then(|b| b.column("_atom_site_fract_x")).map(|c| c.len()).unwrap_or(0),
            partial_rows: occ.map(|c| c.iter().filter(|v| drs::cif::number(v).is_some_and(|o| o < 0.999)).count()).unwrap_or(0),
        }
    };
    if !notes.is_empty() {
        *READING_NOTE.lock().unwrap() = Some(notes.join("; "));
    }
    let _ = (&mut names, &mut pos, &mut sp);
    // A disordered site (several species at one position, e.g. Mn and Co sharing 2a) is one site whose
    // species is the mixture: atoms of different species closer than 0.001 Å are merged before the
    // search (moyo fails on coincident atoms of different species; spglib does not). L020.
    let mut merged_sites = 0usize;
    let site_names: Vec<String>;
    {
        let mut groups: Vec<(usize, Vec<i32>)> = Vec::new();   // (representative atom, its species)
        let mut keep = vec![true; pos.len()];
        for i in 0..pos.len() {
            if let Some(g) = groups.iter_mut().find(|(k, _)| {
                let d = [0, 1, 2].map(|t| { let v = pos[i][t] - pos[*k][t]; v - v.round() });
                let c = [0, 1, 2].map(|j| (0..3).map(|t| d[t] * lat[t][j]).sum::<f64>());
                (c[0] * c[0] + c[1] * c[1] + c[2] * c[2]).sqrt() < 1e-3
            }) {
                if !g.1.contains(&sp[i]) {
                    g.1.push(sp[i]);
                }
                keep[i] = false;
                merged_sites += 1;
            } else {
                groups.push((i, vec![sp[i]]));
            }
        }
        let mut mixtures: Vec<Vec<i32>> = Vec::new();
        let mut new_pos = Vec::new();
        let mut new_sp = Vec::new();
        for (k, mut spc) in groups {
            spc.sort();
            let id = mixtures.iter().position(|m| *m == spc).unwrap_or_else(|| { mixtures.push(spc.clone()); mixtures.len() - 1 });
            new_pos.push(pos[k]);
            new_sp.push(id as i32);
        }
        let _ = keep;
        pos = new_pos;
        sp = new_sp;
        site_names = mixtures.iter().map(|m| m.iter().map(|k| names[*k as usize].clone()).collect::<Vec<_>>().join("/")).collect();
    }
    Ok((lat, pos, sp, merged_sites, declared, site_names, facts))
}

/// N57: how the last file was read when it needed more than diff-ref-struct's reader (Latin-1, operators outside the
/// 530 settings); the chain's card says it.
static READING_NOTE: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

/// One operator written as x, y, z (`-x+1/2,y,-z+0.25`) in seventy-seconds: each component a sum of ±x, ±y, ±z and a
/// constant (a fraction or a decimal that is a multiple of 1/72 to 10⁻³).
fn parse_xyz72(s: &str) -> Result<Op, String> {
    let s = s.trim().trim_matches(['\'', '"']).to_ascii_lowercase().replace(' ', "");
    let parts: Vec<&str> = s.split(',').collect();
    if parts.len() != 3 {
        return Err(format!("not an operator: {s}"));
    }
    let mut r = [[0i32; 3]; 3];
    let mut t = [0i32; 3];
    for (i, part) in parts.iter().enumerate() {
        let spaced = part.replace('-', "+-");
        for term in spaced.split('+').filter(|x| !x.is_empty()) {
            let (neg, body) = term.strip_prefix('-').map(|b| (true, b)).unwrap_or((false, term));
            if let Some(ax) = body.chars().last().filter(|c| matches!(c, 'x' | 'y' | 'z')) {
                let coef = &body[..body.len() - 1];
                let c: i32 = if coef.is_empty() { 1 } else { coef.parse().map_err(|_| format!("not an operator: {s}"))? };
                r[i][(ax as u8 - b'x') as usize] += if neg { -c } else { c };
            } else {
                let v = if let Some((a, b)) = body.split_once('/') {
                    let (a, b): (i64, i64) = (a.parse().map_err(|_| format!("not an operator: {s}"))?, b.parse().map_err(|_| format!("not an operator: {s}"))?);
                    if b == 0 || (a * 72) % b != 0 { return Err(format!("{body} is not a multiple of 1/72")); }
                    (a * 72 / b) as i32
                } else {
                    let x: f64 = body.parse().map_err(|_| format!("not an operator: {s}"))?;
                    let y = x * 72.0;
                    if (y - y.round()).abs() > 1e-3 * 72.0 { return Err(format!("{body} is not a multiple of 1/72")); }
                    y.round() as i32
                };
                t[i] += if neg { -v } else { v };
            }
        }
    }
    Ok(Op::new(r, t))
}

/// N57: a CIF whose operators are none of the 530 settings (a cell or origin choice the table does not hold), read with
/// diff-ref-struct's tokenizer and expanded by its own operators (closed into a group in seventy-seconds): the cell,
/// the atoms of the cell, their species, and the number of operators. moyo then finds its symmetry as for any cell.
fn expand_listed(text: &str) -> Result<([[f64; 3]; 3], Vec<String>, Vec<[f64; 3]>, Vec<i32>, usize), String> {
    let blocks = drs::cif::parse(text);
    let b = blocks.iter().find(|b| b.column("_atom_site_fract_x").is_some()).ok_or("no block with atom sites (_atom_site_fract_x) in the CIF")?;
    let num = |tag: &str| -> Result<f64, String> { b.get(tag).and_then(drs::cif::number).ok_or(format!("{tag} missing or not a number")) };
    let lat = antza_find::lattice(num("_cell_length_a")?, num("_cell_length_b")?, num("_cell_length_c")?, num("_cell_angle_alpha")?, num("_cell_angle_beta")?, num("_cell_angle_gamma")?);
    let listed = b.column("_space_group_symop_operation_xyz").or_else(|| b.column("_symmetry_equiv_pos_as_xyz")).ok_or("no operators listed")?;
    let gens: Vec<Op> = listed.iter().map(|x| parse_xyz72(x)).collect::<Result<_, _>>()?;
    let (ops, _) = closure(&gens, 2000)?;
    let labels = b.column("_atom_site_label").ok_or("_atom_site_label missing")?;
    let xs = [b.column("_atom_site_fract_x"), b.column("_atom_site_fract_y"), b.column("_atom_site_fract_z")];
    let types = b.column("_atom_site_type_symbol");
    let mut names: Vec<String> = Vec::new();
    let mut pos: Vec<[f64; 3]> = Vec::new();
    let mut sp: Vec<i32> = Vec::new();
    for (i, label) in labels.iter().enumerate() {
        let mut x = [0.0; 3];
        for k in 0..3 {
            x[k] = xs[k].as_ref().and_then(|c| drs::cif::number(c[i])).ok_or(format!("atom {label}: coordinate {k} missing"))?;
        }
        let species = match types.as_ref().map(|t| t[i]).filter(|t| *t != "?" && *t != ".") {
            Some(t) => drs::cif::species_of(t),
            None => label.chars().take_while(|c| c.is_ascii_alphabetic()).collect(),
        };
        let k = names.iter().position(|n| *n == species).unwrap_or_else(|| { names.push(species.clone()); names.len() - 1 }) as i32;
        for o in &ops {
            let y: [f64; 3] = [0, 1, 2].map(|r| {
                let v = (0..3).map(|j| o.r[r][j] as f64 * x[j]).sum::<f64>() + o.t[r] as f64 / 72.0;
                v - v.floor()
            });
            let dup = pos.iter().zip(&sp).any(|(z, s)| *s == k && (0..3).all(|q| { let d = y[q] - z[q]; (d - d.round()).abs() < 1e-4 }));
            if !dup {
                pos.push(y);
                sp.push(k);
            }
        }
    }
    Ok((lat, names, pos, sp, ops.len()))
}

/// The displacement method on every embedding of a candidate's class (`members`, those H's normaliser carries onto
/// each other, which are not equivalent for the structure): the consistent one with the smallest largest displacement,
/// or, when none is consistent, the one nearest to consistency. Returns its operators with the result.
fn nearest_embedding(s: &antza_find::pseudo::Search, pos: &[[f64; 3]], sp: &[i32], c: &antza_find::pseudo::Candidate, origin: antza_find::displace::Origin) -> (Vec<antza_group::Op>, Result<antza_find::displace::Displacements, String>) {
    let mut best: Option<(Vec<antza_group::Op>, Result<antza_find::displace::Displacements, String>)> = None;
    for m in &c.members {
        let d = antza_find::displace::displacements(&s.plat, pos, sp, &s.h_ops, m, origin);
        let better = match (&best, &d) {
            (None, _) => true,
            (Some((_, Err(_))), Ok(_)) => true,
            (Some((_, Ok(b))), Ok(x)) => {
                let (xc, bc) = (x.check < 1e-6, b.check < 1e-6);
                if xc != bc { xc } else if xc { x.max < b.max - 1e-12 } else { x.check < b.check }
            }
            _ => false,
        };
        if better {
            best = Some((m.clone(), d));
        }
    }
    best.unwrap_or_else(|| (c.ops.clone(), Err("no embedding".into())))
}

/// A Cartesian point of fractional `x` in the cell `lat` (rows, Å).
fn to_cart(lat: &[[f64; 3]; 3], x: &[f64; 3]) -> [f64; 3] {
    [0, 1, 2].map(|c| (0..3).map(|i| x[i] * lat[i][c]).sum())
}

/// The radius an atom is drawn with (Å), by its species' element: small anions smaller (U3's view; a drawing choice,
/// not a physical radius).
fn draw_radius(name: &str) -> f64 {
    let el: String = name.split('/').next().unwrap_or("").chars().take_while(|c| c.is_ascii_alphabetic()).collect();
    match el.as_str() {
        "H" => 0.22,
        "O" | "N" | "F" => 0.34,
        "C" => 0.38,
        _ => 0.5,
    }
}

/// The parts of a scene shared by `scene` and `displacement-field`: the cell's lengths and angles as text, the atoms
/// (species number and name, fractional coordinates as text, Cartesian point, radius), the cell's twelve edges and its
/// three axes (Cartesian segments), the centre and the radius that frame the cell.
fn scene_parts(lat: &[[f64; 3]; 3], pos: &[[f64; 3]], sp: &[i32], names: &[String]) -> String {
    let len = |v: &[f64; 3]| (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt();
    let ang = |u: &[f64; 3], v: &[f64; 3]| ((u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) / (len(u) * len(v))).clamp(-1.0, 1.0).acos().to_degrees();
    let (a, b, c) = (&lat[0], &lat[1], &lat[2]);
    let cell = format!("{{\"a\":\"{:.4} Å\",\"b\":\"{:.4} Å\",\"c\":\"{:.4} Å\",\"alpha\":\"{:.3}°\",\"beta\":\"{:.3}°\",\"gamma\":\"{:.3}°\"}}", len(a), len(b), len(c), ang(b, c), ang(a, c), ang(a, b));
    let p3 = |v: [f64; 3]| format!("[{:.4},{:.4},{:.4}]", v[0], v[1], v[2]);
    let atoms: Vec<String> = pos.iter().zip(sp).enumerate().map(|(i, (x, s))| {
        let name = names.get(*s as usize).cloned().unwrap_or_else(|| format!("species {s}"));
        format!("{{\"n\":\"{}\",\"species\":{s},\"name\":\"{}\",\"frac\":[\"{:.5}\",\"{:.5}\",\"{:.5}\"],\"cart\":{},\"r\":{}}}",
            i + 1, antza_cert::esc(&name), x[0], x[1], x[2], p3(to_cart(lat, x)), draw_radius(&name))
    }).collect();
    let corner = |i: usize, j: usize, k: usize| to_cart(lat, &[i as f64, j as f64, k as f64]);
    let mut edges = Vec::new();
    for (p, q) in [((0, 0, 0), (1, 0, 0)), ((0, 0, 0), (0, 1, 0)), ((0, 0, 0), (0, 0, 1)), ((1, 0, 0), (1, 1, 0)), ((1, 0, 0), (1, 0, 1)), ((0, 1, 0), (1, 1, 0)),
        ((0, 1, 0), (0, 1, 1)), ((0, 0, 1), (1, 0, 1)), ((0, 0, 1), (0, 1, 1)), ((1, 1, 0), (1, 1, 1)), ((1, 0, 1), (1, 1, 1)), ((0, 1, 1), (1, 1, 1))] {
        let (u, v) = (corner(p.0, p.1, p.2), corner(q.0, q.1, q.2));
        edges.push(format!("[{:.4},{:.4},{:.4},{:.4},{:.4},{:.4}]", u[0], u[1], u[2], v[0], v[1], v[2]));
    }
    let axes: Vec<String> = ["a", "b", "c"].iter().enumerate().map(|(i, n)| { let e = to_cart(lat, &[(i == 0) as u8 as f64, (i == 1) as u8 as f64, (i == 2) as u8 as f64]); format!("{{\"name\":\"{n}\",\"end\":{}}}", p3(e)) }).collect();
    let centre = to_cart(lat, &[0.5, 0.5, 0.5]);
    let radius = [corner(1, 1, 1), to_cart(lat, &[-1.0, 1.0, 1.0]), to_cart(lat, &[1.0, -1.0, 1.0]), to_cart(lat, &[1.0, 1.0, -1.0])].iter().map(len).fold(0.0, f64::max) / 2.0 + 0.6;
    format!("\"cell\":{cell},\"count\":{},\"atoms\":[\n{}\n],\"edges\":[{}],\"axes\":[{}],\"centre\":{},\"radius\":{radius:.4}", atoms.len(), atoms.join(",\n"), edges.join(","), axes.join(","), p3(centre))
}

/// A structure as a CIF in P1 (every atom of the cell written out), readable by diff-ref-struct's reader and so by
/// `antza find`: the averaged structure U4 exports.
fn cif_p1(title: &str, lat: &[[f64; 3]; 3], pos: &[[f64; 3]], sp: &[i32], names: &[String]) -> String {
    let len = |v: &[f64; 3]| (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt();
    let ang = |u: &[f64; 3], v: &[f64; 3]| ((u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) / (len(u) * len(v))).clamp(-1.0, 1.0).acos().to_degrees();
    let mut out = format!("# {title}\n# written by antza {}\ndata_antza_averaged\n_symmetry_space_group_name_H-M 'P 1'\nloop_\n_symmetry_equiv_pos_as_xyz\n'x, y, z'\n", antza_cert::ENGINE_VERSION);
    out += &format!("_cell_length_a {:.6}\n_cell_length_b {:.6}\n_cell_length_c {:.6}\n_cell_angle_alpha {:.6}\n_cell_angle_beta {:.6}\n_cell_angle_gamma {:.6}\n",
        len(&lat[0]), len(&lat[1]), len(&lat[2]), ang(&lat[1], &lat[2]), ang(&lat[0], &lat[2]), ang(&lat[0], &lat[1]));
    out += "loop_\n_atom_site_label\n_atom_site_type_symbol\n_atom_site_fract_x\n_atom_site_fract_y\n_atom_site_fract_z\n_atom_site_occupancy\n";
    for (i, (x, s)) in pos.iter().zip(sp).enumerate() {
        let name = names.get(*s as usize).cloned().unwrap_or_else(|| "X".into());
        let el = name.split('/').next().unwrap_or("X").to_string();
        let label: String = name.chars().filter(|c| c.is_ascii_alphanumeric()).collect();
        out += &format!("{label}{} {el} {:.8} {:.8} {:.8} 1\n", i + 1, x[0], x[1], x[2]);
    }
    out
}

/// The structure in `path` read, its group found (1e-3) and its minimal supergroups searched (`supergroups_of`, metric
/// strain `strain`, k-index at most `max`), with the origin moved first where moyo's translations are off the grid of
/// seventy-seconds (N47, N48): the group found, the positions and species searched, the search, the move (JSON, or
/// `null`) and the species' names. `supergroups-of` and `displacement-field` (U4) share it, so that their numbers are one.
fn search_structure(path: &str, strain: f64, max: i64) -> Result<(antza_find::Found, Vec<[f64; 3]>, Vec<i32>, antza_find::pseudo::Search, String, Vec<String>), String> {
    let (lat, pos, sp, _, _, names) = read_cell_named(path)?;
    let f = antza_find::find(&lat, &pos, &sp, 1e-3)?;
    // a structure whose origin is off the grid of seventy-seconds has its origin moved to a special
    // position of its group first, verified, and the move reported: when moyo's translations are off the
    // grid beyond OFF_GRID_MAX (N48; rounded operators that still close would not quite keep it), or when
    // the rounded operators do not close (N47, as the chain does since N37)
    let (f, pos, premoved) = if f.off_grid > antza_find::pseudo::OFF_GRID_MAX {
        match antza_find::pseudo::origin_to_grid(&lat, &pos, &sp, 1e-3) {
            Ok(m) => {
                let mj = format!("{{\"shift\":[{:.6},{:.6},{:.6}],\"check\":{:.2e},\"off_grid\":{:.2e},\"off_grid_before\":{:.2e}}}",
                    m.shift[0], m.shift[1], m.shift[2], m.check, m.found.off_grid, f.off_grid);
                (m.found, m.pos, Some(mj))
            }
            Err(e) => {
                let mj = format!("{{\"error\":\"{}\",\"off_grid_before\":{:.2e}}}", antza_cert::esc(&e), f.off_grid);
                (f, pos, Some(mj))
            }
        }
    } else {
        (f, pos, None)
    };
    let (s, f, pos, moved) = match antza_find::pseudo::supergroups_of(&lat, &f.ops, max, strain) {
        Ok(s) if premoved.is_some() => (s, f, pos, premoved.clone().unwrap()),
        Ok(s) => (s, f, pos, "null".to_string()),
        Err(e) if !antza_find::pseudo::closes_on_grid(&f.ops) => {
            let m = antza_find::pseudo::origin_to_grid(&lat, &pos, &sp, 1e-3)
                .map_err(|e2| format!("{e}; the origin moved: {e2}"))?;
            let s = antza_find::pseudo::supergroups_of(&lat, &m.found.ops, max, strain)?;
            let mj = format!("{{\"shift\":[{:.6},{:.6},{:.6}],\"check\":{:.2e},\"off_grid\":{:.2e}}}",
                m.shift[0], m.shift[1], m.shift[2], m.check, m.found.off_grid);
            (s, m.found, m.pos, mj)
        }
        Err(e) => return Err(e),
    };
    Ok((f, pos, sp, s, moved, names))
}

/// The command, called with its arguments (without the program's name); returns its exit code. From the terminal
/// (`main.rs`) it prints as it always did; `run_captured` collects its output and serves its files.
pub fn run(mut args: Vec<String>) -> i32 {
    // `--origin mean-search|mean|minimax|fixed` (N36, L046, N38), for supergroups-of, chain and displace-to: where the
    // origin goes along H's polar directions. The default since N38 (L060) is mean-search: the mean convention, the
    // pairing tried first at every origin of the grid (at the origins the atoms point to when every direction is free)
    let origin_given = args.iter().any(|a| a == "--origin");
    let mut origin = antza_find::displace::Origin::MeanSearch;
    if let Some(i) = args.iter().position(|a| a == "--origin") {
        origin = match args.get(i + 1).map(String::as_str) {
            Some("mean") => antza_find::displace::Origin::Mean,
            Some("minimax") => antza_find::displace::Origin::Minimax,
            Some("fixed") => antza_find::displace::Origin::Fixed,
            Some("mean-search") => antza_find::displace::Origin::MeanSearch,
            other => {
                eprintln!("--origin takes mean-search, mean, minimax or fixed, not {}", other.unwrap_or("nothing"));
                return 2;
            }
        };
        args.drain(i..(i + 2).min(args.len()));
    }
    let cmd = args.first().map(String::as_str).unwrap_or("");
    match cmd {
        "groups" => {
            let gs = load();
            let rows: Vec<String> = gs
                .iter()
                .map(|g| {
                    format!(
                        "{{\"hall_number\":{},\"number\":{},\"hm\":\"{}\",\"hall\":\"{}\",\"gens\":{},\"ops\":{}}}",
                        g.hall_number,
                        g.number,
                        antza_cert::esc(g.hm),
                        antza_cert::esc(g.hall),
                        ops_json(&g.gens),
                        ops_json(&g.ops)
                    )
                })
                .collect();
            println!("{{\"format\":\"antza-groups/1\",\"provenance\":\"{PROVENANCE}\",\"groups\":[\n{}\n]}}", rows.join(",\n"));
        }
        "inclusions" => {
            let gs = load();
            let mut certs = Vec::new();
            for g in &gs {
                for h in &gs {
                    if h.ops.len() >= g.ops.len() || g.ops.len() % h.ops.len() != 0 || !is_prime(g.ops.len() / h.ops.len()) {
                        continue;
                    }
                    if !h.ops.iter().all(|o| g.set.contains(o)) {
                        continue;
                    }
                    let index = g.ops.len() / h.ops.len();
                    let kind = if centring(&g.ops) == centring(&h.ops) {
                        Kind::T
                    } else {
                        assert_eq!(rotations(&g.ops), rotations(&h.ops), "prime index keeps translations or rotations");
                        Kind::K
                    };
                    certs.push(subgroup(&side(g), &side(h), index, kind, PROVENANCE));
                }
            }
            println!("{{\"format\":\"antza-certs/1\",\"count\":{},\"certificates\":[\n{}\n]}}", certs.len(), certs.join(",\n"));
        }
        "sublattices" => {
            let max: i64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(4);
            let gs = load();
            let mut rows = Vec::new();
            let mut total = 0;
            for g in &gs {
                let mut rots: Vec<[[i64; 3]; 3]> = Vec::new();
                for o in &g.gens {
                    let r = o.r.map(|row| row.map(|x| x as i64));
                    if r != antza_exact::I3 && !rots.contains(&r) {
                        rots.push(r);
                    }
                }
                for n in 1..=max {
                    for h in antza_exact::sublattices(n) {
                        let xs: Option<Vec<_>> = rots.iter().map(|r| antza_exact::kept_by(&h, r)).collect();
                        if let Some(xs) = xs {
                            total += 1;
                            let m9 = |m: &[[i64; 3]; 3]| format!("[{}]", m.iter().flatten().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
                            let pairs: Vec<String> = rots.iter().zip(&xs).map(|(r, x)| format!("[{},{}]", m9(r), m9(x))).collect();
                            rows.push(format!(
                                "{{\"hall_number\":{},\"index\":{n},\"H\":{},\"kept\":[{}]}}",
                                g.hall_number,
                                m9(&h),
                                pairs.join(",")
                            ));
                        }
                    }
                }
            }
            println!("{{\"format\":\"antza-sublattices/1\",\"max_index\":{max},\"count\":{total},\"provenance\":\"{PROVENANCE}\",\"certificates\":[\n{}\n]}}", rows.join(",\n"));
        }
        // DOM-1 (D43): the same family in a primitive basis of each setting's translation lattice L (Z³ and its
        // centrings), the basis `maximal_k` enumerates in: H in P's coordinates, P = basis72 / 72; each generating
        // rotation written there as R′ = P⁻¹ R P (integral, asserted), with the witness X of R′ H = H X. «Index n»
        // is then [L : P H Z³] for all 530 settings; `sublattices` (conventional Z³) is kept as it is.
        "sublattices-primitive" => {
            let max: i64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(4);
            let gs = load();
            let m9 = |m: &[[i64; 3]; 3]| format!("[{}]", m.iter().flatten().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
            let den3 = (antza_group::DEN as i64).pow(3);
            let mut rows = Vec::new();
            let mut settings = Vec::new();
            let mut total = 0;
            for g in &gs {
                let bl = antza_group::subgroups::primitive_basis(&g.ops);
                let d = antza_exact::det(&bl);
                assert!(d > 0 && den3 % d == 0, "the primitive basis of {} spans 72 L", g.hall);
                settings.push(format!("{{\"hall_number\":{},\"basis72\":{},\"centring\":{}}}", g.hall_number, m9(&bl), den3 / d));
                let mut rots: Vec<[[i64; 3]; 3]> = Vec::new();
                for o in &g.gens {
                    let r = o.r.map(|row| row.map(|x| x as i64));
                    if r != antza_exact::I3 {
                        let rp = antza_exact::kept_by(&bl, &r).expect("P⁻¹ R P is integral: R keeps L");
                        if !rots.contains(&rp) {
                            rots.push(rp);
                        }
                    }
                }
                for n in 1..=max {
                    for h in antza_exact::sublattices(n) {
                        let xs: Option<Vec<_>> = rots.iter().map(|r| antza_exact::kept_by(&h, r)).collect();
                        if let Some(xs) = xs {
                            total += 1;
                            let pairs: Vec<String> = rots.iter().zip(&xs).map(|(r, x)| format!("[{},{}]", m9(r), m9(x))).collect();
                            rows.push(format!(
                                "{{\"hall_number\":{},\"index\":{n},\"H\":{},\"kept\":[{}]}}",
                                g.hall_number,
                                m9(&h),
                                pairs.join(",")
                            ));
                        }
                    }
                }
            }
            println!(
                "{{\"format\":\"antza-sublattices/2\",\"basis\":\"primitive: the columns of basis72 / 72 span the setting's translation lattice L (Z3 and its centrings); H and the rotations in that basis; index n = [L : P H Z3]\",\"max_index\":{max},\"count\":{total},\"provenance\":\"{PROVENANCE}\",\"settings\":[\n{}\n],\"certificates\":[\n{}\n]}}",
                settings.join(",\n"),
                rows.join(",\n")
            );
        }
        "transforms" => {
            let gs = load();
            let mut rows = Vec::new();
            let mut missing = Vec::new();
            let rhombo = [146u16, 148, 155, 160, 161, 166, 167];
            for g in &gs {
                let r = gs.iter().find(|x| x.number == g.number).expect("every type has a first setting");
                let m9 = |m: &[[i64; 3]; 3]| format!("[{}]", m.iter().flatten().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
                match antza_group::transform::find(&g.gens, &g.set, &r.gens, &r.set, rhombo.contains(&g.number)) {
                    Some(q) => rows.push(format!(
                        "{{\"hall_number\":{},\"number\":{},\"hall\":\"{}\",\"ref_hall_number\":{},\"ref_hall\":\"{}\",\"M\":{},\"d\":{},\"u24\":[{},{},{}],\"gens\":{},\"ref_gens\":{}}}",
                        g.hall_number, g.number, antza_cert::esc(g.hall), r.hall_number, antza_cert::esc(r.hall),
                        m9(&q.m), q.d, q.u[0], q.u[1], q.u[2], ops_json(&g.gens), ops_json(&r.gens)
                    )),
                    None => missing.push(g.hall_number.to_string()),
                }
            }
            println!(
                "{{\"format\":\"antza-transforms/1\",\"count\":{},\"missing\":[{}],\"provenance\":\"{PROVENANCE}\",\"transforms\":[\n{}\n]}}",
                rows.len(), missing.join(","), rows.join(",\n")
            );
        }
        "normalisers" => {
            let gs = load();
            let mut rows = Vec::new();
            for g in gs.iter().filter(|g| gs.iter().find(|x| x.number == g.number).unwrap().hall_number == g.hall_number) {
                let top = antza_group::normaliser::holohedry_type(g.number);
                let h = gs.iter().find(|x| x.number == top).unwrap();
                let mut holo: Vec<[[i32; 3]; 3]> = h.ops.iter().map(|o| o.r).collect();
                holo.sort();
                holo.dedup();
                let n = antza_group::normaliser::normaliser(&g.gens, &g.set, &holo);
                let els: Vec<String> = n.elements.iter().map(|q| {
                    format!("[{},{},{},{},{},{},{},{},{},{},{},{}]", q.m[0][0], q.m[0][1], q.m[0][2], q.m[1][0], q.m[1][1], q.m[1][2], q.m[2][0], q.m[2][1], q.m[2][2], q.u[0], q.u[1], q.u[2])
                }).collect();
                rows.push(format!(
                    "{{\"number\":{},\"hall_number\":{},\"hall\":\"{}\",\"hm\":\"{}\",\"index\":{},\"free\":[{},{},{}],\"gens\":{},\"elements\":[{}]}}",
                    g.number, g.hall_number, antza_cert::esc(g.hall), antza_cert::esc(g.hm), n.index, n.free[0], n.free[1], n.free[2], ops_json(&g.gens), els.join(",")
                ));
            }
            println!("{{\"format\":\"antza-normalisers/1\",\"count\":{},\"provenance\":\"{PROVENANCE}\",\"normalisers\":[\n{}\n]}}", rows.len(), rows.join(",\n"));
        }
        "maximal-t" => {
            let gs = load();
            let mut certs = Vec::new();
            let mut types = 0;
            for g in gs.iter().filter(|g| gs.iter().find(|x| x.number == g.number).unwrap().hall_number == g.hall_number) {
                types += 1;
                for (k, c) in antza_group::subgroups::maximal_t(&g.ops).iter().enumerate() {
                    let h = Side { hall_number: g.hall_number, number: g.number, hm: "", hall: "", gens: &c.gens };
                    let cert = subgroup(&side(g), &h, c.index, Kind::T, PROVENANCE);
                    // the class's place and size, after the certificate's own fields
                    certs.push(format!("{},\"class\":{k},\"class_size\":{},\"point_order\":{}}}", &cert[..cert.len() - 1], c.class_size, c.point_order));
                }
            }
            println!("{{\"format\":\"antza-certs/1\",\"what\":\"maximal t-subgroups of the 230 types, one per conjugacy class\",\"types\":{types},\"count\":{},\"certificates\":[\n{}\n]}}", certs.len(), certs.join(",\n"));
        }
        "domains" => {
            // R7 (N49): the domain states of every certified maximal subgroup, as coset representatives the Lean
            // checker verifies (`antzalean domains`): the 874 maximal t-classes of the 230 types (reference settings)
            // and the maximal k-classes up to index K (default 4), each in the basis where both groups are listed
            let max: i64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(4);
            let gs = load();
            let mut rows = Vec::new();
            for g in gs.iter().filter(|g| gs.iter().find(|x| x.number == g.number).unwrap().hall_number == g.hall_number) {
                for (k, c) in antza_group::subgroups::maximal_t(&g.ops).iter().enumerate() {
                    let reps = antza_group::coset_reps(&g.ops, &c.ops);
                    rows.push(format!("{{\"number\":{},\"kind\":\"t\",\"class\":{k},\"index\":{},\"states\":{},\"G\":{},\"H\":{},\"reps\":{}}}",
                        g.number, c.index, reps.len(), ops_json(&g.gens), ops_json(&c.gens), ops_json(&reps)));
                }
                let (classes, _) = antza_group::subgroups::maximal_k(&g.ops, &g.gens, max);
                for (k, c) in classes.iter().enumerate() {
                    let gl = antza_group::closure(&c.g_gens, 100_000).map(|x| x.0).unwrap_or_default();
                    let hl = antza_group::closure(&c.h_gens, 100_000).map(|x| x.0).unwrap_or_default();
                    let reps = antza_group::coset_reps(&gl, &hl);
                    rows.push(format!("{{\"number\":{},\"kind\":\"k\",\"class\":{k},\"index\":{},\"states\":{},\"G\":{},\"H\":{},\"reps\":{}}}",
                        g.number, c.index, reps.len(), ops_json(&c.g_gens), ops_json(&c.h_gens), ops_json(&reps)));
                }
            }
            println!("{{\"format\":\"antza-domains/1\",\"what\":\"the domain states of each maximal subgroup class: one representative per coset\",\"max_k\":{max},\"count\":{},\"provenance\":\"{PROVENANCE}\",\"items\":[\n{}\n]}}", rows.len(), rows.join(",\n"));
        }
        "modes" => {
            // R7 (N51): the symmetry-mode decomposition of a distorted structure against its parent, through
            // diff-ref-struct's table-free decomposition (read only, D3; checked there against AMPLIMODES and ISODISTORT):
            // `antza modes PARENT DISTORTED 'BASIS' [ox oy oz]`, BASIS the distorted cell in the parent's ("1/2a+1/2b,-1/2a+1/2b,c")
            use drs::mode_decomposition as md;
            let out = (|| -> Result<String, String> {
                let read = |f: &str| -> Result<md::Structure, String> {
                    md::from_cif(&crate::sink::read_to_string(f).map_err(|e| format!("{f}: {e}"))?).map_err(|e| format!("{f}: {e}"))
                };
                let parent_f = args.get(1).cloned().unwrap_or_default();
                let dist_f = args.get(2).cloned().unwrap_or_default();
                let basis = args.get(3).cloned().unwrap_or_else(|| "a,b,c".into());
                let o: Vec<f64> = (4..7).map(|i| args.get(i).and_then(|x| x.parse().ok()).unwrap_or(0.0)).collect();
                let (parent, distorted) = (read(&parent_f)?, read(&dist_f)?);
                let p = md::parse_basis(&basis)?;
                let d = md::decompose(&parent, &distorted, &p, [o[0], o[1], o[2]])?;
                let labels = irreps::label_all(&parent, &d)?;
                let f6 = |v: f64| format!("{v:.6}");
                let irreps: Vec<String> = d.irreps.iter().zip(&labels).map(|(ir, lb)| {
                    let star: Vec<String> = ir.star.iter().map(|k| format!("[{},{},{}]", f6(k[0]), f6(k[1]), f6(k[2]))).collect();
                    let orbits: Vec<String> = ir.orbits.iter().map(|o| format!("{{\"atom\":\"{}\",\"modes\":{},\"amplitude\":{},\"mode_amplitudes\":[{}]}}",
                        antza_cert::esc(&parent.atoms[o.orbit].label), o.modes.len(), f6(o.amplitude),
                        o.modes.iter().map(|m| f6(m.amplitude)).collect::<Vec<_>>().join(","))).collect();
                    format!("{{\"name\":\"{}\",{},\"star\":[{}],\"parity\":{},\"dimension\":{},\"modes\":{},\"amplitude\":{},\"orbits\":[{}]}}",
                        antza_cert::esc(&ir.name), label_json(lb), star.join(","), ir.parity.map(|x| x.to_string()).unwrap_or("null".into()), ir.dimension, ir.modes, f6(ir.amplitude), orbits.join(","))
                }).collect();
                Ok(format!("{{\"format\":\"antza-modes/1\",\"parent\":\"{}\",\"distorted\":\"{}\",\"basis\":\"{}\",\"origin\":[{},{},{}],\"engine\":\"diff-ref-struct's mode_decomposition (drs 0.82.0, read only)\",\"supercell\":{},\"order\":{},\"order_h\":{},\"global\":{},\"largest\":{},\"residual\":{:.3e},\"irreps\":[\n{}\n]}}",
                    antza_cert::esc(&parent_f), antza_cert::esc(&dist_f), antza_cert::esc(&basis), o[0], o[1], o[2], d.supercell, d.order, d.order_h, f6(d.global), f6(d.largest), d.residual, irreps.join(",\n")))
            })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("modes: {e}");
                    return 1;
                }
            }
        }
        "loop" => {
            // R8 (N53): the loop. `antza loop FILE [TARGET] [STRAIN DISP]`: from a distorted structure alone, the chain
            // (`run_chain`) up to the node of type TARGET (default: the highest point group reached, the smallest bound
            // among equals), that node's averaged structure standardised (moyo's conventional cell, refined), the
            // transformation (P, p) from it to the starting cell composed exactly along the chain, the parent written
            // with one atom per orbit, and the mode decomposition (diff-ref-struct's, D3) with labels (N52)
            // `--parent PARENT.cif` (D22): a given parent (a published one, ISODISTORT's) decomposed beside the loop's,
            // with the loop's (P, p); it must be in the same setting, its sites on the loop's orbits within 0.02
            let mut rest: Vec<String> = args[1..].to_vec();
            let given = rest.iter().position(|x| x == "--parent").map(|i| { let v = rest.get(i + 1).cloned().unwrap_or_default(); rest.drain(i..=(i + 1).min(rest.len() - 1)); v });
            // `--modes-out FILE` (N54): the modes written for diff-ref-struct (AMPLIMODES's text with its FullProf block,
            // the irreps named by their labels) and read back by diff-ref-struct's own reader; `--fold` (U5): the folding
            // summary on the card (one decomposition per coset of H in its normaliser: minutes in a supercell of three)
            let modes_out = rest.iter().position(|x| x == "--modes-out").map(|i| { let v = rest.get(i + 1).cloned().unwrap_or_default(); rest.drain(i..=(i + 1).min(rest.len() - 1)); v });
            let fold = rest.iter().position(|x| x == "--fold").map(|i| { rest.remove(i); }).is_some();
            let frames = rest.iter().position(|x| x == "--frames").map(|i| { rest.remove(i); }).is_some();
            // `--modes-json FILE` (N92): each irrep's modes as Cartesian fields over the supercell, for the labels
            let modes_json = rest.iter().position(|x| x == "--modes-json").map(|i| { let v = rest.get(i + 1).cloned().unwrap_or_default(); rest.drain(i..=(i + 1).min(rest.len() - 1)); v });
            let path = rest.first().cloned().unwrap_or_default();
            let target: Option<u16> = rest.get(1).and_then(|x| x.parse().ok());
            let strain: f64 = rest.get(2).and_then(|x| x.parse().ok()).unwrap_or(0.02);
            let disp: f64 = rest.get(3).and_then(|x| x.parse().ok()).unwrap_or(1.0);
            match loop_card(&path, target, strain, disp, origin, given.as_deref(), LoopExtras { modes_out: modes_out.as_deref(), fold, frames, modes_json: modes_json.as_deref() }) {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("loop: {e}");
                    return 1;
                }
            }
        }
        "tilts" => {
            // L076: the octahedral tilts of a rock-salt ordered double perovskite (parent Fm-3m), axis by axis, and its
            // Glazer symbol, computed from the decomposition (`irreps::tilts`): `antza tilts PARENT DISTORTED 'BASIS' [ox oy oz]`
            use drs::mode_decomposition as md;
            let out = (|| -> Result<String, String> {
                let read = |f: &str| -> Result<md::Structure, String> {
                    md::from_cif(&crate::sink::read_to_string(f).map_err(|e| format!("{f}: {e}"))?).map_err(|e| format!("{f}: {e}"))
                };
                let (pf, df) = (args.get(1).cloned().unwrap_or_default(), args.get(2).cloned().unwrap_or_default());
                let p = md::parse_basis(&args.get(3).cloned().unwrap_or_else(|| "a,b,c".into()))?;
                let o: [f64; 3] = [4, 5, 6].map(|i| args.get(i).and_then(|x| x.parse().ok()).unwrap_or(0.0));
                let parent = read(&pf)?;
                let d = md::decompose(&parent, &read(&df)?, &p, o)?;
                let labels = irreps::label_all(&parent, &d)?;
                let (t, on) = irreps::tilts(&parent, &d, &labels)?;
                let axes: Vec<String> = t.iter().zip(["x", "y", "z"]).map(|((o, i), a)| format!("{{\"axis\":\"{a}\",\"out_of_phase\":{o:.6},\"in_phase\":{i:.6}}}")).collect();
                Ok(format!("{{\"format\":\"antza-tilts/1\",\"distorted\":\"{}\",\"glazer\":\"{}\",\"same_axis\":{},\"axes\":[{}],\"irreps_on\":[{}]}}",
                    antza_cert::esc(&df), irreps::glazer(&t), irreps::glazer(&t).contains('±'), axes.join(","),
                    on.iter().map(|x| format!("\"{}\"", antza_cert::esc(x))).collect::<Vec<_>>().join(",")))
            })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("tilts: {e}");
                    return 1;
                }
            }
        }
        "labels-amplimodes" => {
            // R7 (N52, D21): the labels Antza computes (`irreps`) against AMPLIMODES's names, on every analysis of the
            // files given that has its structures, its transformation and a FullProf block of modes with the same
            // transformation (diff-ref-struct's `name_by_modes` reads the names from those modes; AMPLIMODES uses
            // ISODISTORT's labels)
            use drs::mode_decomposition as md;
            let mut rows = Vec::new();
            let (mut agree, mut differ, mut unnamed) = (0, 0, 0);
            for f in &args[1..] {
                let bytes = match crate::sink::read(f) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!("{f}: {e}");
                        return 1;
                    }
                };
                let text: String = bytes.iter().map(|&b| b as char).collect();
                let all = drs::modes::read_amplimodes(&text);
                for (i, a) in all.iter().enumerate() {
                    if a.high.is_none() || a.low.is_none() || a.transformation.is_none() {
                        continue;
                    }
                    let modes = all.iter().skip(i).find(|b| b.fullprof.is_some() && b.transformation == a.transformation).and_then(|b| b.modes());
                    if modes.is_none() && a.summary.is_empty() {
                        continue;
                    }
                    let res = (|| -> Result<String, String> {
                        let (parent, distorted, p, o) = md::from_amplimodes(a)?;
                        let mut d = md::decompose(&parent, &distorted, &p, o)?;
                        let labels = irreps::label_all(&parent, &d)?;
                        let computed: Vec<String> = d.irreps.iter().map(|r| r.name.clone()).collect();
                        // the summary's name: the one irrep of the same k (Γ or not) whose printed amplitude (four
                        // decimals) is this irrep's within 10⁻⁴ Å
                        let by_summary: Vec<Option<String>> = d.irreps.iter().map(|ir| {
                            let gamma = ir.star.len() == 1 && ir.star[0].iter().all(|x| x.abs() < 1e-9);
                            let hits: Vec<&drs::modes::AmpliIrrep> = a.summary.iter().filter(|x| (x.k.replace(' ', "") == "(0,0,0)") == gamma && (x.amplitude - ir.amplitude).abs() < 1e-4).collect();
                            let others = d.irreps.iter().filter(|y| (y.amplitude - ir.amplitude).abs() < 1e-4).count();
                            if hits.len() == 1 && others == 1 { Some(hits[0].irrep.clone()) } else { None }
                        }).collect();
                        if let Some(m) = &modes {
                            d.name_by_modes(m);
                        }
                        let mut items = Vec::new();
                        for (((ir, lb), c), bs) in d.irreps.iter().zip(&labels).zip(&computed).zip(&by_summary) {
                            let by_modes = if ir.name != *c { Some(ir.name.clone()) } else { None };
                            if let (Some(x), Some(y)) = (&by_modes, bs) {
                                if x != y {
                                    return Err(format!("{c}: AMPLIMODES's modes name it {x}, its summary {y}"));
                                }
                            }
                            let theirs = by_modes.or(bs.clone());
                            let ok = match (&lb.label, &theirs) {
                                (Some(x), Some(y)) => { if x == y { agree += 1; true } else { differ += 1; false } }
                                _ => { unnamed += 1; false }
                            };
                            items.push(format!("{{\"irrep\":\"{}\",\"amplitude\":{:.6},{},\"amplimodes\":{},\"agree\":{ok}}}", antza_cert::esc(c), ir.amplitude, label_json(lb),
                                theirs.map(|x| format!("\"{}\"", antza_cert::esc(&x))).unwrap_or("null".into())));
                        }
                        Ok(items.join(","))
                    })();
                    match res {
                        Ok(items) => rows.push(format!("{{\"file\":\"{}\",\"analysis\":{},\"irreps\":[{items}]}}", antza_cert::esc(f), i + 1)),
                        Err(e) => rows.push(format!("{{\"file\":\"{}\",\"analysis\":{},\"error\":\"{}\"}}", antza_cert::esc(f), i + 1, antza_cert::esc(&e))),
                    }
                }
            }
            println!("{{\"format\":\"antza-labels/1\",\"key\":\"D21: CDML labels as ISOTROPY 9.6.1 prints them (ecosystem/data/oracle/isotropy/2026-11-26)\",\"agree\":{agree},\"differ\":{differ},\"unnamed\":{unnamed},\"analyses\":[\n{}\n]}}", rows.join(",\n"));
        }
        "folding-sets" => {
            // R7 (N50, G7): `antza folding-sets PARENT DISTORTED 'BASIS' ox oy oz COUNT SEED` or `antza folding-sets
            // --amplimodes FILE K COUNT SEED`: COUNT random amplitude sets folded by N's matrices (`fold_sets`)
            use drs::mode_decomposition as md;
            let out = (|| -> Result<String, String> {
                if args.get(1).map(String::as_str) == Some("--amplimodes") {
                    let f = args.get(2).cloned().unwrap_or_default();
                    let k: usize = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(1);
                    let count: usize = args.get(4).and_then(|x| x.parse().ok()).unwrap_or(1000);
                    let seed: u64 = args.get(5).and_then(|x| x.parse().ok()).unwrap_or(20261126);
                    let bytes = crate::sink::read(&f).map_err(|e| format!("{f}: {e}"))?;
                    let text: String = bytes.iter().map(|&b| b as char).collect();
                    let all = drs::modes::read_amplimodes(&text);
                    let a = all.get(k.wrapping_sub(1)).ok_or(format!("{f}: no analysis {k}"))?;
                    let (parent, distorted, p, o) = md::from_amplimodes(a)?;
                    fold_sets(&parent, &distorted, &p, o, count, seed, &format!("{f} #{k}"))
                } else {
                    let read = |f: &str| -> Result<md::Structure, String> {
                        md::from_cif(&crate::sink::read_to_string(f).map_err(|e| format!("{f}: {e}"))?).map_err(|e| format!("{f}: {e}"))
                    };
                    let pf = args.get(1).cloned().unwrap_or_default();
                    let df = args.get(2).cloned().unwrap_or_default();
                    let p = md::parse_basis(&args.get(3).cloned().unwrap_or_else(|| "a,b,c".into()))?;
                    let o: [f64; 3] = [4, 5, 6].map(|i| args.get(i).and_then(|x| x.parse().ok()).unwrap_or(0.0));
                    let count: usize = args.get(7).and_then(|x| x.parse().ok()).unwrap_or(1000);
                    let seed: u64 = args.get(8).and_then(|x| x.parse().ok()).unwrap_or(20261126);
                    fold_sets(&read(&pf)?, &read(&df)?, &p, o, count, seed, &df)
                }
            })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("folding-sets: {e}");
                    return 1;
                }
            }
        }
        "folding-random" => {
            // R7 (N50, G7): random amplitude sets. `antza folding-random AMPLIMODES_FILE K N [SEED]`: the K-th analysis's
            // distorted structure, N times moved at random (each atom of the asymmetric unit by up to 0.02 of a cell edge,
            // the displacement projected onto its site symmetry so that H is kept exactly), each folded; the counts of
            // every run, T12 checked on each
            use drs::mode_decomposition as md;
            let out = (|| -> Result<String, String> {
                let f = args.get(1).cloned().unwrap_or_default();
                let k: usize = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(1);
                let n: usize = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(100);
                let mut seed: u64 = args.get(4).and_then(|x| x.parse().ok()).unwrap_or(20261126);
                let bytes = crate::sink::read(&f).map_err(|e| format!("{f}: {e}"))?;
                let text: String = bytes.iter().map(|&b| b as char).collect();
                let all = drs::modes::read_amplimodes(&text);
                let a = all.get(k.wrapping_sub(1)).ok_or(format!("{f}: no analysis {k}"))?;
                let (parent, distorted, p, o) = md::from_amplimodes(a)?;
                let mut rnd = || -> f64 {
                    // xorshift64*, a uniform number in [-1, 1)
                    seed ^= seed >> 12;
                    seed ^= seed << 25;
                    seed ^= seed >> 27;
                    (seed.wrapping_mul(0x2545F4914F6CDD1D) >> 11) as f64 / (1u64 << 52) as f64 - 1.0
                };
                let ops = &distorted.group.ops;
                let cen = &distorted.group.centring;
                let mut tally: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
                let mut bad = 0usize;
                for _ in 0..n {
                    let mut s = distorted.clone();
                    for at in s.atoms.iter_mut() {
                        let x = at.position;
                        // the site's stabiliser in H, and the projector onto the displacements it keeps
                        let mut proj = [[0.0f64; 3]; 3];
                        let mut count = 0.0;
                        for c in cen {
                            for op in ops {
                                let y: [f64; 3] = [0, 1, 2].map(|i| (0..3).map(|j| op.r[i][j] as f64 * x[j]).sum::<f64>() + (op.t[i] + c[i]) as f64 / 12.0);
                                if (0..3).all(|i| { let d = y[i] - x[i]; (d - d.round()).abs() < 1e-5 }) {
                                    for i in 0..3 {
                                        for j in 0..3 {
                                            proj[i][j] += op.r[i][j] as f64;
                                        }
                                    }
                                    count += 1.0;
                                }
                            }
                        }
                        let dvec = [rnd() * 0.02, rnd() * 0.02, rnd() * 0.02];
                        for i in 0..3 {
                            at.position[i] += (0..3).map(|j| proj[i][j] / count * dvec[j]).sum::<f64>();
                        }
                    }
                    match fold_card(&parent, &s, &p, o, "random", "random", "from AMPLIMODES") {
                        Ok(card) => {
                            let field = |key: &str| card.split(&format!("\"{key}\":")).nth(1).map(|r| r.split([',', '}']).next().unwrap_or("").to_string()).unwrap_or_default();
                            if field("t12") != "true" {
                                bad += 1;
                            }
                            *tally.entry(format!("N {} cosets {} sets {} S {}", field("normaliser_order"), field("cosets_of_H_in_N"), field("distinct_amplitude_sets"), field("stabiliser_order"))).or_default() += 1;
                        }
                        Err(e) => {
                            bad += 1;
                            *tally.entry(format!("error: {e}")).or_default() += 1;
                        }
                    }
                }
                let rows: Vec<String> = tally.iter().map(|(k, v)| format!("{{\"counts\":\"{}\",\"runs\":{v}}}", antza_cert::esc(k))).collect();
                Ok(format!("{{\"format\":\"antza-folding-random/1\",\"analysis\":\"{} #{k}\",\"runs\":{n},\"t12_failures\":{bad},\"outcomes\":[{}]}}", antza_cert::esc(&f), rows.join(",")))
            })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("folding-random: {e}");
                    return 1;
                }
            }
        }
        "subgroup-case" => {
            // R7 (N50, G7; I13): a subgroup H of a parent G given by its type, basis and origin (an oracle's, e.g. ISOTROPY's
            // isotropy subgroups): `antza subgroup-case PARENT NUMBER 'BASIS' ox oy oz [SEED AMP OUT.cif]`. The Hall setting of
            // the type whose operators and lattice, carried into the parent's frame, all lie in G (exact); the domain states
            // as cosets of H in G modulo a common supercell (n times the parent's cell, n the least with n·P⁻¹ integral), in
            // the format `antzalean domains` reads; and, when OUT.cif is given, a structure in H: the parent's atoms in the
            // supercell moved at random by up to AMP of an edge, the move averaged over H (the Reynolds projector), written in
            // H's setting with one atom per orbit.
            let out = (|| -> Result<String, String> { subgroup_case(&args) })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("subgroup-case: {e}");
                    return 1;
                }
            }
        }
        "folding-all" => {
            // R7 (N50): every analysis of the AMPLIMODES outputs given (FILE…), folded; one card with each case's counts
            // and every stabiliser's certificate, for `antzalean certs`
            use drs::mode_decomposition as md;
            let mut cases = Vec::new();
            let mut certs = Vec::new();
            let mut failed = Vec::new();
            for f in &args[1..] {
                let Ok(bytes) = crate::sink::read(f) else { failed.push(format!("{f}: unreadable")); continue };
                let text: String = bytes.iter().map(|&b| b as char).collect();
                for (k, a) in drs::modes::read_amplimodes(&text).iter().enumerate() {
                    let Ok((parent, distorted, p, o)) = md::from_amplimodes(a) else { continue };
                    let name = format!("{} #{}", std::path::Path::new(f).file_name().and_then(|x| x.to_str()).unwrap_or(f), k + 1);
                    match fold_card(&parent, &distorted, &p, o, &name, &name, "from AMPLIMODES") {
                        Ok(card) => {
                            let field = |key: &str| card.split(&format!("\"{key}\":")).nth(1).map(|r| r.split([',', '}']).next().unwrap_or("").to_string()).unwrap_or_default();
                            let hnum = card.split("\"H\":{\"number\":").nth(1).map(|r| r.split(',').next().unwrap_or("").to_string()).unwrap_or_default();
                            cases.push(format!("{{\"case\":\"{}\",\"H\":{hnum},\"normaliser_order\":{},\"cosets_of_H_in_N\":{},\"distinct_amplitude_sets\":{},\"stabiliser_order\":{},\"t12\":{}}}",
                                antza_cert::esc(&name), field("normaliser_order"), field("cosets_of_H_in_N"), field("distinct_amplitude_sets"), field("stabiliser_order"), field("t12")));
                            if let Some(c) = card.split("\"certificates\":[\n").nth(1).and_then(|r| r.rsplit_once("\n]")).map(|x| x.0.to_string()) {
                                certs.push(c);
                            }
                        }
                        Err(e) => failed.push(format!("{name}: {e}")),
                    }
                }
            }
            println!("{{\"format\":\"antza-folding-all/1\",\"count\":{},\"failed\":[{}],\"cases\":[\n{}\n],\"certificates\":[\n{}\n]}}",
                cases.len(), failed.iter().map(|x| format!("\"{}\"", antza_cert::esc(x))).collect::<Vec<_>>().join(","), cases.join(",\n"), certs.join(",\n"));
        }
        "folding" => {
            // R7 (N50): the folding of a distorted structure's mode amplitudes, `fold_card` below. Two ways in:
            // `antza folding PARENT DISTORTED 'BASIS' [ox oy oz]` (two CIFs), or `antza folding --amplimodes FILE K`
            // (the K-th analysis of an AMPLIMODES output, read with diff-ref-struct's reader, as its tests do)
            use drs::mode_decomposition as md;
            let out = (|| -> Result<String, String> {
                if args.get(1).map(String::as_str) == Some("--amplimodes") {
                    let f = args.get(2).cloned().unwrap_or_default();
                    let k: usize = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(1);
                    let bytes = crate::sink::read(&f).map_err(|e| format!("{f}: {e}"))?;
                    let text: String = bytes.iter().map(|&b| b as char).collect();
                    let all = drs::modes::read_amplimodes(&text);
                    let a = all.get(k.wrapping_sub(1)).ok_or(format!("{f}: no analysis {k} (it has {})", all.len()))?;
                    let (parent, distorted, p, o) = md::from_amplimodes(a)?;
                    fold_card(&parent, &distorted, &p, o, &format!("{f} #{k} (parent)"), &format!("{f} #{k} (distorted)"), "from AMPLIMODES")
                } else {
                    let pf = args.get(1).cloned().unwrap_or_default();
                    let df = args.get(2).cloned().unwrap_or_default();
                    let basis = args.get(3).cloned().unwrap_or_else(|| "a,b,c".into());
                    let o: [f64; 3] = [4, 5, 6].map(|i| args.get(i).and_then(|x| x.parse().ok()).unwrap_or(0.0));
                    let read = |f: &str| -> Result<md::Structure, String> {
                        md::from_cif(&crate::sink::read_to_string(f).map_err(|e| format!("{f}: {e}"))?).map_err(|e| format!("{f}: {e}"))
                    };
                    let p = md::parse_basis(&basis)?;
                    fold_card(&read(&pf)?, &read(&df)?, &p, o, &pf, &df, &basis)
                }
            })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("folding: {e}");
                    return 1;
                }
            }
        }
        "maximal-k" => {
            let max: i64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(4);
            let gs = load();
            let mut rows = Vec::new();
            let mut skipped = Vec::new();
            let mut types = 0;
            for g in gs.iter().filter(|g| gs.iter().find(|x| x.number == g.number).unwrap().hall_number == g.hall_number) {
                types += 1;
                let (classes, unrep) = antza_group::subgroups::maximal_k(&g.ops, &g.gens, max);
                for (n, _) in &unrep {
                    skipped.push(format!("{{\"number\":{},\"index\":{n}}}", g.number));
                }
                for (k, c) in classes.iter().enumerate() {
                    let m = c.q.m;
                    rows.push(format!(
                        "{{\"number\":{},\"hall_number\":{},\"hm\":\"{}\",\"class\":{k},\"index\":{},\"class_size\":{},\"Q\":{{\"M\":[{},{},{},{},{},{},{},{},{}],\"d\":{},\"u24\":[{},{},{}]}},\"G0\":{},\"G\":{},\"H\":{}}}",
                        g.number, g.hall_number, antza_cert::esc(g.hm), c.index, c.class_size,
                        m[0][0], m[0][1], m[0][2], m[1][0], m[1][1], m[1][2], m[2][0], m[2][1], m[2][2], c.q.d, c.q.u[0], c.q.u[1], c.q.u[2],
                        ops_json(&g.gens), ops_json(&c.g_gens), ops_json(&c.h_gens)
                    ));
                }
            }
            println!("{{\"format\":\"antza-kcerts/1\",\"max_index\":{max},\"types\":{types},\"count\":{},\"unrepresentable\":[{}],\"provenance\":\"{PROVENANCE}\",\"classes\":[\n{}\n]}}", rows.len(), skipped.join(","), rows.join(",\n"));
        }
        "group-cards" => {
            use antza_cert::esc;
            use antza_group::{crystal_system, fraction, hm_display, kind, xyz};
            let gs = load();
            let rhombo = [146u16, 148, 155, 160, 161, 166, 167];
            let mut refs: std::collections::HashMap<u16, String> = std::collections::HashMap::new();
            for g in gs.iter().filter(|g| gs.iter().find(|x| x.number == g.number).unwrap().hall_number == g.hall_number) {
                let top = antza_group::normaliser::holohedry_type(g.number);
                let h = gs.iter().find(|x| x.number == top).unwrap();
                let mut holo: Vec<[[i32; 3]; 3]> = h.ops.iter().map(|o| o.r).collect();
                holo.sort();
                holo.dedup();
                let n = antza_group::normaliser::normaliser(&g.gens, &g.set, &holo);
                let free: Vec<&str> = ["a", "b", "c"].iter().zip(n.free.iter()).filter(|(_, f)| **f).map(|(a, _)| *a).collect();
                let t: Vec<String> = antza_group::subgroups::maximal_t(&g.ops).iter().map(|c| format!(
                    "{{\"index\":\"{}\",\"point_order\":\"{}\",\"class_size\":\"{}\",\"operators\":\"{}\"}}", c.index, c.point_order, c.class_size, c.ops.len())).collect();
                let (k, _) = antza_group::subgroups::maximal_k(&g.ops, &g.gens, 4);
                let mut kc: std::collections::BTreeMap<usize, usize> = std::collections::BTreeMap::new();
                for c in &k {
                    *kc.entry(c.index).or_default() += 1;
                }
                let ktext: Vec<String> = kc.iter().map(|(i, c)| format!("{{\"index\":\"{i}\",\"classes\":\"{c}\"}}")).collect();
                refs.insert(g.number, format!(
                    "\"normaliser\":{{\"index\":\"{}\",\"free\":\"{}\",\"elements\":\"{}\",\"metric\":\"generic metric of the family\"}},\"maximal_t\":[{}],\"maximal_k\":[{}]",
                    n.index, if free.is_empty() { "none".to_string() } else { free.join(", ") }, n.elements.len(), t.join(","), ktext.join(",")));
            }
            let mut cards = Vec::new();
            for g in &gs {
                let r = gs.iter().find(|x| x.number == g.number).unwrap();
                let ops: Vec<String> = g.ops.iter().enumerate().map(|(i, o)| format!("{{\"n\":\"{}\",\"xyz\":\"{}\",\"kind\":\"{}\"}}", i + 1, xyz(o), kind(o))).collect();
                let q = antza_group::transform::find(&g.gens, &g.set, &r.gens, &r.set, rhombo.contains(&g.number)).expect("every setting has a transformation (R2)");
                let pm: Vec<String> = q.m.iter().map(|row| row.iter().map(|x| fraction(*x, q.d)).collect::<Vec<_>>().join(", ")).collect();
                let pv: Vec<String> = q.u.iter().map(|x| fraction(*x, 24)).collect();
                cards.push(format!(
                    "{{\"hall_number\":{},\"number\":{},\"hm\":\"{}\",\"hall\":\"{}\",\"system\":\"{}\",\"order\":\"{}\",\"is_reference\":{},\"reference\":{{\"hall_number\":{},\"hm\":\"{}\",\"hall\":\"{}\"}},\"hm_table\":\"{}\",\"transform\":{{\"P\":\"{}\",\"p\":\"{}\"}},\"operators\":[{}],{}}}",
                    g.hall_number, g.number, esc(&hm_display(g.hm)), esc(g.hall), crystal_system(g.number), g.ops.len(), r.hall_number == g.hall_number,
                    r.hall_number, esc(&hm_display(r.hm)), esc(r.hall), esc(g.hm), pm.join(" | "), pv.join(", "), ops.join(","), refs[&g.number]
                ));
            }
            println!("{{\"format\":\"antza-group-cards/1\",\"count\":{},\"engine\":\"antza {}\",\"trust\":{{\"operators\":\"checked: Lean's closure equals diff-ref-struct's operators for 530 of 530 settings\",\"transform\":\"checked both ways by the Lean checker (530 of 530)\",\"normaliser\":\"every element checked by the Lean checker; not yet compared with the Bilbao server (N18)\",\"maximal\":\"certified; GAP's Cryst agrees on 230 of 230 types (t, and k of index at most 4)\"}},\"cards\":[\n{}\n]}}", cards.len(), antza_cert::ENGINE_VERSION, cards.join(",\n"));
        }
        "find" => {
            let tol: f64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(1e-3);
            let mut rows = Vec::new();
            for path in &args[2..] {
                let row = (|| -> Result<String, String> {
                    let (lat, pos, sp, merged_sites, declared) = read_cell(path)?;
                    let fmt3c = |v: &[f64; 3]| format!("[{:.8},{:.8},{:.8}]", v[0], v[1], v[2]);
                    let f = match antza_find::find(&lat, &pos, &sp, tol) {
                        Ok(f) => f,
                        // moyo found nothing: the expanded cell is still given, so that the oracle can try it
                        Err(e) => return Ok(format!(
                            "{{\"file\":\"{}\",\"ok\":false,\"stage\":\"symmetry search\",\"error\":\"{}\",\"atoms\":{},\"lattice\":[{},{},{}],\"positions\":[{}],\"species\":[{}]}}",
                            antza_cert::esc(path), antza_cert::esc(&e), pos.len(), fmt3c(&lat[0]), fmt3c(&lat[1]), fmt3c(&lat[2]),
                            pos.iter().map(fmt3c).collect::<Vec<_>>().join(","), sp.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))),
                    };
                    let dev = antza_find::verify(&lat, &pos, &sp, &f.ops);
                    // the metric test: how far the cell's metric is from one the found rotations keep (relative strain)
                    let rots: Vec<[[i32; 3]; 3]> = f.ops.iter().map(|o| o.r).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
                    let strain = antza_find::niggli::metric_strain(&lat, &rots);
                    let fmt3 = |v: &[f64; 3]| format!("[{:.8},{:.8},{:.8}]", v[0], v[1], v[2]);
                    Ok(format!(
                        "{{\"file\":\"{}\",\"ok\":true,\"tolerance\":{tol},\"symprec_used\":{},\"hall_number\":{},\"number\":{},\"hm\":\"{}\",\"operators\":{},\"max_deviation\":{:.3e},\"metric_strain\":{strain:.3e},\"certificate\":\"{}\",\"off_grid\":{:.3e},\"declared_hall_number\":{declared},\"merged_sites\":{merged_sites},\"atoms\":{},\"lattice\":[{},{},{}],\"positions\":[{}],\"species\":[{}]}}",
                        antza_cert::esc(path), f.symprec_used, f.hall_number, f.number, antza_cert::esc(&f.hm), f.ops.len(), dev,
                        if dev <= tol { "every operator maps every atom onto an atom of its species within the tolerance" } else { "REFUSED: an image farther than the tolerance" },
                        f.off_grid, pos.len(), fmt3(&lat[0]), fmt3(&lat[1]), fmt3(&lat[2]),
                        pos.iter().map(fmt3).collect::<Vec<_>>().join(","), sp.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
                    ))
                })();
                rows.push(row.unwrap_or_else(|e| format!("{{\"file\":\"{}\",\"ok\":false,\"stage\":\"reading\",\"error\":\"{}\"}}", antza_cert::esc(path), antza_cert::esc(&e))));
            }
            println!("{{\"format\":\"antza-find/1\",\"engine\":\"antza {} with moyo 0.22.1\",\"count\":{},\"results\":[\n{}\n]}}", antza_cert::ENGINE_VERSION, rows.len(), rows.join(",\n"));
        }
        "identify" => {
            // the test of `identify_onto` on the 530 settings: each identified and carried onto its type's reference
            // setting, the transformation checked both ways (and written, for the Lean checker to check again)
            let gs = load();
            let (mut ok, mut rows, mut bad) = (0, Vec::new(), Vec::new());
            for g in &gs {
                let r = gs.iter().find(|x| x.number == g.number).unwrap();
                match antza_find::identify::identify_onto(&g.ops, &r.ops) {
                    Ok((n, q)) if n == g.number => {
                        ok += 1;
                        let m = q.m;
                        rows.push(format!("{{\"hall_number\":{},\"number\":{},\"M\":[{},{},{},{},{},{},{},{},{}],\"d\":{},\"u24\":[{},{},{}],\"gens\":{},\"ref_gens\":{}}}",
                            g.hall_number, g.number, m[0][0], m[0][1], m[0][2], m[1][0], m[1][1], m[1][2], m[2][0], m[2][1], m[2][2], q.d, q.u[0], q.u[1], q.u[2], ops_json(&g.gens), ops_json(&r.gens)));
                    }
                    Ok((n, _)) => bad.push(format!("{}: identified as {n}, declared {}", g.hall_number, g.number)),
                    Err(e) => bad.push(format!("{}: {}", g.hall_number, antza_cert::esc(&e))),
                }
            }
            eprintln!("identify: {ok} of {} settings identified and carried onto their reference setting (checked both ways)", gs.len());
            for b in bad.iter().take(10) {
                eprintln!("  {b}");
            }
            println!("{{\"format\":\"antza-transforms/1\",\"what\":\"identify_onto on the 530 settings\",\"count\":{},\"transforms\":[\n{}\n]}}", rows.len(), rows.join(",\n"));
        }
        "supergroups" => {
            // R6 (N29): the minimal supergroups of every type in its reference setting, from the maximal subgroup
            // tables inverted; one subgroup certificate per embedding (H in G, written in H's frame) for the checker
            let max: i64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(4);
            let gs = load();
            let refs: Vec<antza_find::supergroups::Reference> = gs.iter().filter(|g| gs.iter().find(|x| x.number == g.number).unwrap().hall_number == g.hall_number).map(|g| {
                let top = antza_group::normaliser::holohedry_type(g.number);
                let h = gs.iter().find(|x| x.number == top).unwrap();
                let mut holo: Vec<[[i32; 3]; 3]> = h.ops.iter().map(|o| o.r).collect();
                holo.sort();
                holo.dedup();
                antza_find::supergroups::Reference { number: g.number, ops: g.ops.clone(), norm: antza_group::normaliser::normaliser(&g.gens, &g.set, &holo) }
            }).collect();
            let (sups, failures) = antza_find::supergroups::minimal_supergroups(&refs, max);
            let rf = |n: u16| gs.iter().find(|x| x.number == n).unwrap();
            let mut summary = Vec::new();
            let mut certs = Vec::new();
            for s in &sups {
                let (h, g) = (rf(s.h), rf(s.g));
                summary.push(format!("{{\"h\":{},\"h_hm\":\"{}\",\"g\":{},\"g_hm\":\"{}\",\"kind\":\"{}\",\"index\":{}}}",
                    s.h, antza_cert::esc(&antza_group::hm_display(h.hm)), s.g, antza_cert::esc(&antza_group::hm_display(g.hm)), s.kind, s.index));
                for (k, e) in s.embeddings.iter().enumerate() {
                    let gside = Side { hall_number: g.hall_number, number: g.number, hm: g.hm, hall: "", gens: &e.gens };
                    let hside = Side { hall_number: h.hall_number, number: h.number, hm: h.hm, hall: h.hall, gens: &e.h_gens };
                    let cert = subgroup(&gside, &hside, s.index, if s.kind == 't' { Kind::T } else { Kind::K }, PROVENANCE);
                    let b = e.basis.m;
                    certs.push(format!("{},\"embedding\":{k},\"basis\":{{\"M\":[{},{},{},{},{},{},{},{},{}],\"d\":{}}}}}", &cert[..cert.len() - 1],
                        b[0][0], b[0][1], b[0][2], b[1][0], b[1][1], b[1][2], b[2][0], b[2][1], b[2][2], e.basis.d));
                }
            }
            // the round trip: every embedding, identified again, is of type G
            let back = sups.iter().filter(|s| s.embeddings.iter().all(|e| antza_find::identify::to_database(&e.ops).is_ok_and(|(n, _, _)| n == s.g))).count();
            eprintln!("supergroups: {} pairs (H, G, kind, index), each with a certified embedding; {} of them identified again as G; {} classes not carried", sups.len(), back, failures.len());
            for f in failures.iter().take(10) {
                eprintln!("  {f}");
            }
            println!("{{\"format\":\"antza-certs/1\",\"what\":\"minimal supergroups of the 230 types in their reference settings (t, and k of index at most {max}), the pairs of types, one certified embedding each (not every embedding: those depend on the cell, PSEUDO's metric test)\",\"count\":{},\"identified_again\":{back},\"failures\":{},\"provenance\":\"{PROVENANCE}\",\"supergroups\":[\n{}\n],\"certificates\":[\n{}\n]}}",
                certs.len(), failures.len(), summary.join(",\n"), certs.join(",\n"));
        }
        "supergroups-of" => {
            // R6 (N30): the minimal supergroups of a structure, every embedding: `antza supergroups-of STRAIN FILE [K]`
            let strain: f64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0.05);
            let path = args.get(2).cloned().unwrap_or_default();
            let max: i64 = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(4);
            let gs = load();
            let out = (|| -> Result<String, String> {
                let (f, pos, sp, s, moved, _) = search_structure(&path, strain, max)?;
                let hm = |h: u16| gs.iter().find(|x| x.hall_number == h).map(|x| antza_group::hm_display(x.hm)).unwrap_or_default();
                // the displacement method on each candidate (N31), the atoms in H's primitive basis
                let (pp_pos, pp_sp) = antza_find::pseudo::to_primitive(&s.basis, &pos, &sp);
                // each candidate's nearest embedding: its displacements, and its certificate below
                let nearest: Vec<(Vec<antza_group::Op>, Result<antza_find::displace::Displacements, String>)> =
                    s.candidates.iter().map(|c| nearest_embedding(&s, &pp_pos, &pp_sp, c, origin)).collect();
                let rows: Vec<String> = s.candidates.iter().zip(&nearest).map(|(c, (ops, d))| {
                    // only an averaged structure that G keeps (to 1e-6 Å, `verify`) gives displacements; otherwise the
                    // atoms cannot be paired consistently over the cosets (a site of one species sent onto another's)
                    let dj = match d {
                        Ok(d) if d.check < 1e-6 => format!("\"consistent\":true,\"max_displacement\":{:.4},\"mean_displacement\":{:.4},\"averaged_check\":{:.2e}", d.max, d.mean, d.check),
                        Ok(d) => format!("\"consistent\":false,\"averaged_check\":{:.2e}", d.check),
                        Err(e) => format!("\"consistent\":false,\"displacement_error\":\"{}\"", antza_cert::esc(e)),
                    };
                    format!("{{\"number\":{},\"hm\":\"{}\",\"kind\":\"{}\",\"index\":{},\"strain\":{:.4e},{dj},\"equivalent\":{},\"operators\":{},\"gens\":{}}}",
                        c.number, antza_cert::esc(&hm(c.hall_number)), c.kind, c.index, c.strain, c.equivalent, ops.len(), ops_json(&antza_group::generators(ops)))
                }).collect();
                // each candidate a subgroup certificate (H inside G, in the primitive basis), for `antzalean certs`
                let hs = Side { hall_number: f.hall_number, number: f.number, hm: &f.hm, hall: "", gens: &s.h_gens };
                let certs: Vec<String> = s.candidates.iter().zip(&nearest).map(|(c, (ops, _))| {
                    let gens = antza_group::generators(ops);
                    let gs_ = Side { hall_number: c.hall_number, number: c.number, hm: "", hall: "", gens: &gens };
                    subgroup(&gs_, &hs, c.index, if c.kind == 't' { Kind::T } else { Kind::K }, PROVENANCE)
                }).collect();
                // the unmerged candidates and the rotations the t-search was given, for the Lean checker (N32, piece 3)
                let rot9 = |r: &[[i32; 3]; 3]| format!("[{},{},{},{},{},{},{},{},{}]", r[0][0], r[0][1], r[0][2], r[1][0], r[1][1], r[1][2], r[2][0], r[2][1], r[2][2]);
                let raw_json = format!("{{\"holohedry\":[{}],\"h_ops\":{},\"candidates\":[{}]}}",
                    s.holo.iter().map(rot9).collect::<Vec<_>>().join(","), ops_json(&s.h_ops),
                    s.raw.iter().map(|(kind, index, ops)| format!("{{\"kind\":\"{kind}\",\"index\":{index},\"ops\":{}}}", ops_json(ops))).collect::<Vec<_>>().join(","));
                let b = s.basis.m;
                Ok(format!("{{\"format\":\"antza-supergroups-of/1\",\"file\":\"{}\",\"group\":{{\"number\":{},\"hm\":\"{}\"}},\"origin_moved\":{moved},\"strain_tolerance\":{strain},\"max_k\":{max},\"origin\":\"{}\",\"pseudo_holohedry\":{},\"basis\":{{\"M\":[{},{},{},{},{},{},{},{},{}],\"d\":{}}},\"h_gens\":{},\"count\":{},\"candidates\":[\n{}\n],\"certificates\":[\n{}\n],\"raw\":{}}}",
                    antza_cert::esc(&path), f.number, antza_cert::esc(&f.hm), origin.name(), s.holohedry, b[0][0], b[0][1], b[0][2], b[1][0], b[1][1], b[1][2], b[2][0], b[2][1], b[2][2], s.basis.d,
                    ops_json(&s.h_gens), rows.len(), rows.join(",\n"), certs.join(",\n"), raw_json))
            })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("supergroups-of: {e}");
                    return 1;
                }
            }
        }
        "chain" => {
            // R6 (N34): `antza chain STRAIN DISP FILE [DEPTH]`: from the structure upwards, through the consistent
            // candidates whose largest displacement is at most DISP Å, each averaged structure searched again
            // `--certs` (N70): also each step's subgroup certificate, for `antzalean certs`; without it the card is unchanged
            let with_certs = args.iter().any(|a| a == "--certs");
            let args: Vec<String> = args.iter().filter(|a| *a != "--certs").cloned().collect();
            let strain: f64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0.02);
            let disp: f64 = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(1.0);
            let path = args.get(3).cloned().unwrap_or_default();
            let depth_max: usize = args.get(4).and_then(|x| x.parse().ok()).unwrap_or(4);
            let out = (|| -> Result<String, String> {
                let ChainRun { nodes, stopped, moved, merged, certs, .. } = run_chain(&path, strain, disp, depth_max, origin, with_certs)?;
                let rows: Vec<String> = nodes.iter().enumerate().map(|(i, n)| format!(
                    "{{\"id\":{i},\"number\":{},\"hm\":\"{}\",\"parent\":{},\"kind\":\"{}\",\"index\":{},\"max_displacement\":{:.4},\"mean_displacement\":{:.4},\"bound_from_start\":{:.4},\"depth\":{}}}",
                    n.0, antza_cert::esc(&n.1), n.2.map(|p| p.to_string()).unwrap_or("null".into()), n.3, n.4, n.5, n.6, n.7, n.8)).collect();
                // N57: how the file was read, only when it needed more than diff-ref-struct's reader
                let reading = READING_NOTE.lock().unwrap().take().map(|n| format!("\"reading\":\"{}\",", antza_cert::esc(&n))).unwrap_or_default();
                // N70: each step's certificate, its id naming the node so that a refusal points at the step
                let cert_json = if with_certs {
                    let cs: Vec<String> = certs.iter().enumerate().filter_map(|(i, c)| c.as_ref().map(|c| c.replacen("\"id\":\"", &format!("\"id\":\"node {i}: "), 1))).collect();
                    format!(",\"certificates\":[\n{}\n]", cs.join(",\n"))
                } else {
                    String::new()
                };
                Ok(format!("{{\"format\":\"antza-chain/1\",\"file\":\"{}\",{reading}\"strain_tolerance\":{strain},\"displacement_tolerance\":{disp},\"depth\":{depth_max},\"origin\":\"{}\",\"note\":\"each step's displacements are from its parent's averaged structure; bound_from_start is their sum, an upper bound\",\"count\":{},\"stopped\":[{}],\"origin_moved\":[{}],\"sites_merged\":[{}],\"nodes\":[\n{}\n]{cert_json}}}",
                    antza_cert::esc(&path), origin.name(), rows.len(), stopped.join(","), moved.join(","), merged.join(","), rows.join(",\n")))
            })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("chain: {e}");
                    return 1;
                }
            }
        }
        "displace-to" => {
            // R6 (N42), PSEUDO's option 3: `antza displace-to STRAIN FILE G "P;p"`: the displacements to one given
            // supergroup G (a type number, in its standard setting with origin choice 2 as the BCS uses, or `hall:N`
            // for a setting), carried into the structure's frame by (P, p) in PSEUDO's notation (`2b,2a,2c;1/2,1,0`)
            // `--field` (R11, N95): also each atom's position and its displacement to the averaged structure, Cartesian Å
            // in the working basis (as `displacement-field` prints them), for the energy along the distortion
            let field = args.iter().any(|a| a == "--field");
            let args: Vec<String> = args.iter().filter(|a| *a != "--field").cloned().collect();
            let strain: f64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0.02);
            let path = args.get(2).cloned().unwrap_or_default();
            let g_arg = args.get(3).cloned().unwrap_or_default();
            let tr_arg = args.get(4).cloned().unwrap_or_else(|| "a,b,c;0,0,0".into());
            let gs = load();
            let out = (|| -> Result<String, String> {
                let g = if let Some(h) = g_arg.strip_prefix("hall:") {
                    let h: u16 = h.parse().map_err(|_| format!("not a Hall number: {h}"))?;
                    gs.iter().find(|x| x.hall_number == h).ok_or(format!("no setting with Hall number {h}"))?
                } else {
                    let n: u16 = g_arg.parse().map_err(|_| format!("G must be a type number or hall:N, not {g_arg:?}"))?;
                    let of: Vec<&G> = gs.iter().filter(|x| x.number == n).collect();
                    let first = of.first().ok_or(format!("no type {n}"))?;
                    // the standard setting: the first of the type, origin choice 2 (its Hall symbol centred) where two
                    of.iter().copied().filter(|x| x.hm == first.hm).find(|x| x.hall.starts_with('-')).unwrap_or(first)
                };
                let q = antza_find::given::parse_transformation(&tr_arg)?;
                let (lat, pos, sp, _, _, names) = read_cell_named(&path)?;
                let f = antza_find::find(&lat, &pos, &sp, 1e-3)?;
                let e = antza_find::given::embed(&lat, &pos, &sp, &f.ops, &g.ops, &q)?;
                let d = antza_find::given::displace(&e, origin);
                let field_json = |d: &antza_find::displace::Displacements| -> String {
                    let arrows: Vec<String> = e.pos.iter().zip(&d.averaged).zip(&d.per_atom).enumerate().map(|(j, ((x, y), n))| {
                        let from = to_cart(&e.plat, x);
                        let u = to_cart(&e.plat, &[0, 1, 2].map(|k| y[k] - x[k]));
                        format!("{{\"n\":\"{}\",\"name\":\"{}\",\"length\":\"{n:.6}\",\"u\":[\"{:.6}\",\"{:.6}\",\"{:.6}\"],\"from\":[{:.6},{:.6},{:.6}]}}",
                            j + 1, antza_cert::esc(names.get(e.sp[j] as usize).map(String::as_str).unwrap_or("")), u[0], u[1], u[2], from[0], from[1], from[2])
                    }).collect();
                    let axes: Vec<String> = (0..3).map(|i| { let v = to_cart(&e.plat, &[0, 1, 2].map(|k| if k == i { 1.0 } else { 0.0 })); format!("[{:.6},{:.6},{:.6}]", v[0], v[1], v[2]) }).collect();
                    // G's distinct rotations in the working basis (fractional, x' = R x), for G's own metric (E″)
                    let rots: std::collections::BTreeSet<[[i32; 3]; 3]> = e.g_ops.iter().map(|o| o.r).collect();
                    let rj: Vec<String> = rots.iter().map(|r| format!("[{},{},{},{},{},{},{},{},{}]", r[0][0], r[0][1], r[0][2], r[1][0], r[1][1], r[1][2], r[2][0], r[2][1], r[2][2])).collect();
                    format!(",\"field\":{{\"axes\":[{}],\"g_rotations\":[{}],\"arrows\":[\n{}\n]}}", axes.join(","), rj.join(","), arrows.join(",\n"))
                };
                let dj = match &d {
                    Ok(d) if d.check < 1e-6 => format!("\"consistent\":true,\"max_displacement\":{:.4},\"mean_displacement\":{:.4},\"averaged_check\":{:.2e},\"origin_shift\":[{:.6},{:.6},{:.6}]{}", d.max, d.mean, d.check, d.shift[0], d.shift[1], d.shift[2], if field { field_json(d) } else { String::new() }),
                    Ok(d) => format!("\"consistent\":false,\"averaged_check\":{:.2e}", d.check),
                    Err(err) => format!("\"consistent\":false,\"displacement_error\":\"{}\"", antza_cert::esc(err)),
                };
                // H inside G, in H's primitive basis: a subgroup certificate for `antzalean certs`
                let (h_gens, g_gens) = (generators(&e.h_ops), generators(&e.g_ops));
                let hs = Side { hall_number: f.hall_number, number: f.number, hm: &f.hm, hall: "", gens: &h_gens };
                let gs_ = Side { hall_number: g.hall_number, number: g.number, hm: g.hm, hall: g.hall, gens: &g_gens };
                let cert = subgroup(&gs_, &hs, e.index, if e.k_index == 1 { Kind::T } else { Kind::K }, PROVENANCE);
                Ok(format!("{{\"format\":\"antza-displace-to/1\",\"file\":\"{}\",\"group\":{{\"number\":{},\"hm\":\"{}\"}},\"supergroup\":{{\"number\":{},\"hm\":\"{}\",\"hall_number\":{}}},\"transformation\":\"{}\",\"strain_tolerance\":{strain},\"strain\":{:.4e},\"strain_within\":{},\"origin\":\"{}\",\"index\":{},\"k_index\":{},\"t_index\":{},\"supercell\":{},{dj},\"certificates\":[\n{cert}\n]}}",
                    antza_cert::esc(&path), f.number, antza_cert::esc(&f.hm), g.number, antza_cert::esc(g.hm), g.hall_number, antza_cert::esc(&tr_arg),
                    e.strain, e.strain <= strain, origin.name(), e.index, e.k_index, e.t_index, e.supercell))
            })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("displace-to: {e}");
                    return 1;
                }
            }
        }
        "scene" => {
            // U3: `antza scene FILE`, the structure the app's 3D view draws, as `find` reads it (the same expanded cell)
            let path = args.get(1).cloned().unwrap_or_default();
            match read_cell_named(&path) {
                Ok((lat, pos, sp, merged, declared, names)) => println!(
                    "{{\"format\":\"antza-scene/1\",\"engine\":\"antza {}\",\"file\":\"{}\",\"declared_hall_number\":{declared},\"merged_sites\":{merged},\"species\":[{}],{}}}",
                    antza_cert::ENGINE_VERSION, antza_cert::esc(&path), names.iter().map(|n| format!("\"{}\"", antza_cert::esc(n))).collect::<Vec<_>>().join(","), scene_parts(&lat, &pos, &sp, &names)),
                Err(e) => {
                    eprintln!("scene: {e}");
                    return 1;
                }
            }
        }
        "evidence" => match evidence::run(&args) {
            // N72: what a CIF says about its own reliability (evidence.rs); `antza evidence FILE`
            Ok(card) => println!("{card}"),
            Err(e) => {
                eprintln!("evidence: {e}");
                return 1;
            }
        },
        "significance" => match significance::run(&args, origin) {
            // N73: G1 by the GUM (significance.rs); `antza significance STRAIN FILE [K] [--calibrate M SEED]`
            Ok(card) => println!("{card}"),
            Err(e) => {
                eprintln!("significance: {e}");
                return 1;
            }
        },
        "read" => {
            // N82, the reading gate's card: `antza read FILE`. The group the file declares and the group the engine
            // reads from it (moyo at 10⁻³, as `find`), with what the reading did and saw; the answer (agree, higher,
            // lower) and its cause are the gate's (ecosystem/tools/gate.py), from these facts
            let path = args.get(1).cloned().unwrap_or_default();
            let out = (|| -> Result<String, String> {
                let (lat, pos, sp, merged, declared, _names, f) = read_reading(&path)?;
                let note = READING_NOTE.lock().unwrap().take();
                let dset = (declared > 0).then(|| drs::sgtable::SETTINGS[declared as usize - 1]);
                let found = antza_find::find(&lat, &pos, &sp, 1e-3);
                // the closest two atoms the search sees (after mixed sites are merged), of one species and of any
                let n = pos.len();
                let (mut same, mut any) = (f64::INFINITY, f64::INFINITY);
                if n <= 3000 {
                    for i in 0..n {
                        for j in i + 1..n {
                            let d = [0, 1, 2].map(|k| { let v = pos[i][k] - pos[j][k]; v - v.round() });
                            let c = [0, 1, 2].map(|q| (0..3).map(|k| d[k] * lat[k][q]).sum::<f64>());
                            let r = (c[0] * c[0] + c[1] * c[1] + c[2] * c[2]).sqrt();
                            any = any.min(r);
                            if sp[i] == sp[j] {
                                same = same.min(r);
                            }
                        }
                    }
                }
                let num = |x: f64| if x.is_finite() { format!("{x:.4}") } else { "null".into() };
                let declared_json = match dset {
                    Some(s) => format!("{{\"hall_number\":{},\"number\":{},\"hm\":\"{}\",\"ops\":{}}}", s.hall_number, s.number, antza_cert::esc(s.hm), f.declared_ops),
                    None => format!("{{\"hall_number\":null,\"number\":null,\"hm\":null,\"ops\":{}}}", f.declared_ops),
                };
                let found_json = match &found {
                    Ok(g) => format!("{{\"hall_number\":{},\"number\":{},\"hm\":\"{}\",\"ops\":{}}}", g.hall_number, g.number, antza_cert::esc(&g.hm), g.ops.len()),
                    Err(e) => format!("{{\"error\":\"{}\"}}", antza_cert::esc(e)),
                };
                Ok(format!(
                    "{{\"format\":\"antza-read/1\",\"engine\":\"antza {}\",\"file\":\"{}\",\"declared\":{declared_json},\"found\":{found_json},\"reading\":{},\"atoms_expanded\":{},\"atoms_searched\":{n},\"merged_sites\":{merged},\"rows\":{},\"partial_rows\":{},\"closest_same_species\":{},\"closest_any\":{}}}",
                    antza_cert::ENGINE_VERSION, antza_cert::esc(&path),
                    note.map(|s| format!("\"{}\"", antza_cert::esc(&s))).unwrap_or("null".into()),
                    f.expanded, f.rows, f.partial_rows, num(same), num(any)))
            })();
            match out {
                Ok(s) => println!("{s}"),
                Err(e) => {
                    eprintln!("read: {e}");
                    return 1;
                }
            }
        }
        "fcalc" => {
            // M2's third test (L099): `antza fcalc STRAIN FILE HKL [K]`. The deposited structure in H and the averaged
            // structure in G (the nearest consistent candidate, as `supergroups-of` lists it) set against the measured
            // reflections of HKL (a CIF with _refln_index_h/k/l and F² or F with their s.u.'s). Both models are
            // summed the same way over the conventional cell (x = P y + its centring vectors), with each species'
            // isotropic B and chemical occupancy averaged over its sites (diff-ref-struct's CIF reader, read only)
            // and its X-ray form factor (diff-ref-struct's tables) at the CIF's wavelength: so an approximation
            // weighs on both alike. The scale is fitted to each model; R1 (on F, I > 2σ) and wR2 (on F², all).
            let strain: f64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0.02);
            let path = args.get(2).cloned().unwrap_or_default();
            let hkl_path = args.get(3).cloned().unwrap_or_default();
            let max: i64 = args.get(4).and_then(|x| x.parse().ok()).unwrap_or(4);
            let out = (|| -> Result<String, String> {
                let (f, pos, sp, s, _moved, _names) = search_structure(&path, strain, max)?;
                let (pp_pos, pp_sp) = antza_find::pseudo::to_primitive(&s.basis, &pos, &sp);
                // the nearest consistent candidate
                let mut best: Option<(usize, antza_find::displace::Displacements)> = None;
                for (i, c) in s.candidates.iter().enumerate() {
                    if let (_, Ok(d)) = nearest_embedding(&s, &pp_pos, &pp_sp, c, origin) {
                        if d.check < 1e-6 && best.as_ref().is_none_or(|(_, b)| d.max < b.max) {
                            best = Some((i, d));
                        }
                    }
                }
                let (ci, d) = best.ok_or("no consistent supergroup")?;
                let c = &s.candidates[ci];
                let text = read_text_latin1(&path)?;
                let mut st = drs::cif::structure(&text)?;
                snap_special(&text, &mut st);
                project_sites(&text, &mut st);
                let blocks = drs::cif::parse(&text);
                let lambda = blocks.iter().find_map(|b| b.get("_diffrn_radiation_wavelength").and_then(drs::cif::number)).unwrap_or(0.71073);
                let rad = drs::scattering::Radiation::Xray { lambda, anomalous: false };
                let scat: Vec<drs::scattering::Scatterer> = st.atoms.iter().map(|a| drs::scattering::Scatterer::lookup_or_element(&a.species, rad).map(|x| x.0))
                    .collect::<Result<_, _>>()?;
                // the symmetrised model: each asymmetric-unit atom moved to its averaged position. Its image under
                // the identity is found among the primitive-cell atoms after the global shift the search may have
                // applied, and moved by that atom's displacement, carried back to the cell. The comparison is made in
                // the primitive basis (y = L⁻¹ x, as `to_primitive`), modulo its lattice: `to_primitive` keeps one image
                // per primitive-cell atom, which in a centred cell may lie a centring vector away from the CIF's atom
                let bm = &s.basis;
                let bi = bm.inverse().ok_or("the basis has no inverse")?;
                let to_y = |x: &[f64; 3]| [0, 1, 2].map(|i| (0..3).map(|j| bi.m[i][j] as f64 * x[j]).sum::<f64>() / bi.d as f64);
                let to_x = |y: &[f64; 3]| [0, 1, 2].map(|i| (0..3).map(|j| bm.m[i][j] as f64 * y[j]).sum::<f64>() / bm.d as f64);
                let lat = antza_find::lattice(st.cell.a, st.cell.b, st.cell.c, st.cell.alpha, st.cell.beta, st.cell.gamma);
                // the reduced difference of two primitive coordinates, in the cell's coordinates and in Å
                let red = |a: &[f64; 3], b: &[f64; 3]| to_x(&[0, 1, 2].map(|k| { let v = a[k] - b[k]; v - v.round() }));
                let len = |dx: &[f64; 3]| {
                    let c = [0, 1, 2].map(|j| (0..3).map(|k| dx[k] * lat[k][j]).sum::<f64>());
                    (c[0] * c[0] + c[1] * c[1] + c[2] * c[2]).sqrt()
                };
                let near = |y: &[f64; 3]| (0..pp_pos.len()).map(|j| (j, len(&red(y, &pp_pos[j])))).min_by(|a, b| a.1.total_cmp(&b.1)).unwrap_or((0, f64::INFINITY));
                // the global shift: the candidate shift (first atom to each primitive atom) under which every atom has an image nearest
                let mut shift = [0.0; 3];
                let mut best_err = f64::INFINITY;
                for c in pp_pos.iter().take(pp_pos.len().min(400)) {
                    let sh = red(c, &to_y(&st.atoms[0].x));
                    let err: f64 = st.atoms.iter().map(|a| near(&to_y(&[0, 1, 2].map(|k| a.x[k] + sh[k]))).1).fold(0.0, f64::max);
                    if err < best_err {
                        best_err = err;
                        shift = sh;
                    }
                }
                if best_err > 0.05 {
                    return Err(format!("the asymmetric unit does not map onto the engine's atoms (worst {best_err:.3} Å)"));
                }
                let mut sg = st.clone();
                for a in sg.atoms.iter_mut() {
                    let (j, _) = near(&to_y(&[0, 1, 2].map(|k| a.x[k] + shift[k])));
                    let dv = red(&d.averaged[j], &pp_pos[j]);
                    a.x = [0, 1, 2].map(|k| a.x[k] + dv[k]);
                }
                let atoms_n = st.atoms.len();
                // the reflections
                let hb = drs::cif::parse(&read_text_latin1(&hkl_path)?);
                let b = hb.iter().find(|b| b.column("_refln_index_h").is_some()).ok_or("no reflections in the HKL file")?;
                let col = |t: &str| b.column(t);
                let (hs, ks, ls) = (col("_refln_index_h").unwrap(), col("_refln_index_k").ok_or("no k")?, col("_refln_index_l").ok_or("no l")?);
                // an intensity on its own scale serves as F² (the fitted scale absorbs it)
                let f2 = col("_refln_f_squared_meas").or_else(|| col("_refln_intensity_meas"));
                let s2 = col("_refln_f_squared_sigma").or_else(|| col("_refln_intensity_sigma"));
                let f1 = col("_refln_f_meas");
                let s1 = col("_refln_f_sigma");
                let mut refl: Vec<([i32; 3], f64, f64)> = Vec::new();
                for i in 0..hs.len() {
                    let h = [hs[i], ks[i], ls[i]].map(|v| v.parse::<i32>().unwrap_or(i32::MIN));
                    if h.contains(&i32::MIN) {
                        continue;
                    }
                    let (io, so) = match (&f2, &s2, &f1, &s1) {
                        (Some(a), Some(b_), _, _) => (drs::cif::number(a[i]), drs::cif::number(b_[i])),
                        (_, _, Some(a), Some(b_)) => {
                            let (fo, sf) = (drs::cif::number(a[i]), drs::cif::number(b_[i]));
                            (fo.map(|v| v * v), fo.zip(sf).map(|(v, s_)| 2.0 * v.abs() * s_))
                        }
                        _ => (None, None),
                    };
                    if let (Some(io), Some(so)) = (io, so) {
                        if so > 0.0 {
                            refl.push((h, io, so));
                        }
                    }
                }
                if refl.len() < 20 {
                    return Err(format!("{} reflections with σ", refl.len()));
                }
                let icalc = |which: usize, h: [i32; 3]| -> f64 {
                    if which == 0 { st.intensity(&scat, h) } else { sg.intensity(&scat, h) }
                };
                // ANTZA_FCALC_DUMP=1: each reflection's h, I_obs and the deposited model's |F|², to standard error
                if std::env::var("ANTZA_FCALC_DUMP").is_ok() {
                    for (h, io, so) in &refl {
                        eprintln!("{} {} {} {io} {so} {}", h[0], h[1], h[2], icalc(0, *h));
                    }
                }
                let mut res = Vec::new();
                for which in 0..2 {
                    let ic: Vec<f64> = refl.iter().map(|(h, _, _)| icalc(which, *h)).collect();
                    let (mut num, mut den) = (0.0, 0.0);
                    for ((_, io, so), c_) in refl.iter().zip(&ic) {
                        let w = 1.0 / (so * so);
                        num += w * io * c_;
                        den += w * c_ * c_;
                    }
                    let k = if den > 0.0 { num / den } else { 0.0 };
                    let (mut wn, mut wd, mut r1n, mut r1d, mut n_obs) = (0.0, 0.0, 0.0, 0.0, 0usize);
                    for ((_, io, so), c_) in refl.iter().zip(&ic) {
                        let w = 1.0 / (so * so);
                        wn += w * (io - k * c_).powi(2);
                        wd += w * io * io;
                        if *io > 2.0 * so {
                            r1n += (io.sqrt() - (k * c_).sqrt()).abs();
                            r1d += io.sqrt();
                            n_obs += 1;
                        }
                    }
                    res.push(((wn / wd).sqrt(), if r1d > 0.0 { r1n / r1d } else { f64::NAN }, n_obs, k));
                }
                let moved = d.per_atom.iter().filter(|u| **u > 1e-4).count();
                let hm = SETTINGS.iter().find(|x| x.hall_number == c.hall_number).map(|x| antza_group::hm_display(x.hm)).unwrap_or_default();
                Ok(format!(
                    "{{\"format\":\"antza-fcalc/1\",\"engine\":\"antza {}\",\"file\":\"{}\",\"hkl\":\"{}\",\"group\":{{\"number\":{},\"hm\":\"{}\"}},\"candidate\":{{\"number\":{},\"hm\":\"{}\",\"kind\":\"{}\",\"index\":{}}},\"max_displacement\":{:.4},\"lambda\":{lambda},\"reflections\":{},\"atoms_asymmetric\":{},\"atoms_moved\":{moved},\"h_order\":{},\"H\":{{\"wR2\":{:.5},\"R1\":{:.5},\"observed\":{},\"scale\":{:.6e}}},\"G\":{{\"wR2\":{:.5},\"R1\":{:.5},\"observed\":{},\"scale\":{:.6e}}}}}",
                    antza_cert::ENGINE_VERSION, antza_cert::esc(&path), antza_cert::esc(&hkl_path), f.number, antza_cert::esc(&f.hm), c.number, antza_cert::esc(&hm), c.kind, c.index,
                    d.max, refl.len(), atoms_n, s.h_ops.len(), res[0].0, res[0].1, res[0].2, res[0].3, res[1].0, res[1].1, res[1].2, res[1].3))
            })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("fcalc: {e}");
                    return 1;
                }
            }
        }
        "displacement-field" => {
            // U4: `antza displacement-field STRAIN FILE K N`: candidate N of `supergroups-of STRAIN FILE K`, by the same
            // search and the same nearest embedding (so its largest and mean displacement are the list's), drawn
            let strain: f64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0.05);
            let path = args.get(2).cloned().unwrap_or_default();
            let max: i64 = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(4);
            let which: usize = args.get(4).and_then(|x| x.parse().ok()).unwrap_or(0);
            let out = (|| -> Result<String, String> {
                let (f, pos, sp, s, moved, names) = search_structure(&path, strain, max)?;
                let (pp_pos, pp_sp) = antza_find::pseudo::to_primitive(&s.basis, &pos, &sp);
                let c = s.candidates.get(which).ok_or(format!("no candidate {which}: the search found {}", s.candidates.len()))?;
                let (ops, d) = nearest_embedding(&s, &pp_pos, &pp_sp, c, origin);
                let hm = SETTINGS.iter().find(|x| x.hall_number == c.hall_number).map(|x| antza_group::hm_display(x.hm)).unwrap_or_default();
                let head = format!(
                    "\"format\":\"antza-displacement-field/1\",\"engine\":\"antza {}\",\"file\":\"{}\",\"group\":{{\"number\":{},\"hm\":\"{}\"}},\"origin_moved\":{moved},\"strain_tolerance\":{strain},\"max_k\":{max},\"origin\":\"{}\",\"candidate\":{{\"position\":{which},\"number\":{},\"hm\":\"{}\",\"kind\":\"{}\",\"index\":{},\"strain\":{:.4e}}}",
                    antza_cert::ENGINE_VERSION, antza_cert::esc(&path), f.number, antza_cert::esc(&f.hm), origin.name(), c.number, antza_cert::esc(&hm), c.kind, c.index, c.strain);
                let d = match d {
                    Ok(d) if d.check < 1e-6 => d,
                    Ok(d) => return Ok(format!("{{{head},\"consistent\":false,\"averaged_check\":{:.2e},{}}}", d.check, scene_parts(&s.plat, &pp_pos, &pp_sp, &names))),
                    Err(e) => return Ok(format!("{{{head},\"consistent\":false,\"displacement_error\":\"{}\",{}}}", antza_cert::esc(&e), scene_parts(&s.plat, &pp_pos, &pp_sp, &names))),
                };
                // each atom's displacement towards the averaged structure (Cartesian Å), and the arrow drawn for it,
                // magnified so that the largest is 1.5 Å long
                let scale = if d.max > 1e-9 { 1.5 / d.max } else { 1.0 };
                let arrows: Vec<String> = pp_pos.iter().zip(&d.averaged).zip(&d.per_atom).enumerate().map(|(j, ((x, y), n))| {
                    let from = to_cart(&s.plat, x);
                    let u = to_cart(&s.plat, &[0, 1, 2].map(|k| y[k] - x[k]));
                    format!("{{\"n\":\"{}\",\"name\":\"{}\",\"length\":\"{n:.4}\",\"u\":[\"{:.4}\",\"{:.4}\",\"{:.4}\"],\"from\":[{:.4},{:.4},{:.4}],\"to\":[{:.4},{:.4},{:.4}]}}",
                        j + 1, antza_cert::esc(names.get(pp_sp[j] as usize).map(String::as_str).unwrap_or("")), u[0], u[1], u[2],
                        from[0], from[1], from[2], from[0] + scale * u[0], from[1] + scale * u[1], from[2] + scale * u[2])
                }).collect();
                // the averaged structure G keeps (the origin shift put back, N46), in the cell made to keep G's
                // rotations, as the chain hands it to its next level; its group found again, and as a CIF
                let rots: Vec<[[i32; 3]; 3]> = ops.iter().map(|o| o.r).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
                let cell = antza_find::niggli::ideal_cell(&s.plat, &rots);
                let kept: Vec<[f64; 3]> = d.averaged.iter().map(|x| [0, 1, 2].map(|k| { let v = x[k] + d.shift[k]; v - v.floor() })).collect();
                let found = antza_find::find(&cell, &kept, &pp_sp, 1e-3);
                let (gn, ghm) = found.as_ref().map(|g| (g.number, g.hm.clone())).unwrap_or((0, String::new()));
                let title = format!("the averaged structure of {} towards {} ({}{}), origin {}, largest displacement {:.4} Å", path, hm, c.kind, c.index, origin.name(), d.max);
                let cif = cif_p1(&title, &cell, &kept, &pp_sp, &names);
                Ok(format!(
                    "{{{head},\"consistent\":true,\"max_displacement\":{:.4},\"mean_displacement\":{:.4},\"averaged_check\":{:.2e},\"origin_shift\":[{:.6},{:.6},{:.6}],\"scale\":{scale:.4},\"scale_text\":\"arrows drawn {scale:.1} times their length\",\"arrows\":[\n{}\n],{},\"averaged\":{{\"group\":{{\"number\":{gn},\"hm\":\"{}\"}},\"atoms\":{},\"cif\":\"{}\"}}}}",
                    d.max, d.mean, d.check, d.shift[0], d.shift[1], d.shift[2], arrows.join(",\n"), scene_parts(&s.plat, &pp_pos, &pp_sp, &names),
                    antza_cert::esc(&ghm), kept.len(), antza_cert::esc(&cif).replace('\n', "\\n")))
            })();
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("displacement-field: {e}");
                    return 1;
                }
            }
        }
        "subgroup-graph" => {
            // U2: `antza subgroup-graph CARD down|up TYPE [DEPTH] [MAX]` or `… CARD chain H G [MAX] [DEPTH]`
            let card = args.get(1).cloned().unwrap_or_default();
            let mode = args.get(2).cloned().unwrap_or_default();
            let num = |i: usize, d: usize| args.get(i).and_then(|x| x.parse::<usize>().ok()).unwrap_or(d);
            let text = crate::sink::read_to_string(&card).unwrap_or_default();
            let out = if mode == "chain" {
                antza_cert::graph::answer(&text, &card, &mode, num(3, 1) as u16, num(4, 1) as u16, num(6, 4), num(5, 48))
            } else {
                antza_cert::graph::answer(&text, &card, &mode, num(3, 1) as u16, 0, num(4, 1), num(5, 4))
            };
            match out {
                Ok(j) => println!("{j}"),
                Err(e) => {
                    eprintln!("subgroup-graph: {e}");
                    return 1;
                }
            }
        }
        "niggli" => {
            // one cell per line on standard input: the nine Cartesian components of a, b, c (rows); the reduced cell,
            // its Niggli parameters and the integer matrix P (columns: the reduced vectors in the input basis)
            let eps: f64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(1e-5);
            let mut rows = Vec::new();
            for line in std::io::stdin().lines().map_while(Result::ok) {
                let v: Vec<f64> = line.split_whitespace().filter_map(|x| x.parse().ok()).collect();
                if v.len() != 9 {
                    continue;
                }
                let lat = [[v[0], v[1], v[2]], [v[3], v[4], v[5]], [v[6], v[7], v[8]]];
                let (r, p) = antza_find::niggli::niggli(&lat, eps);
                let q = antza_find::niggli::params(&r);
                let f3 = |v: &[f64; 3]| format!("[{:.10},{:.10},{:.10}]", v[0], v[1], v[2]);
                rows.push(format!("{{\"lattice\":[{},{},{}],\"params\":[{}],\"P\":{:?}}}", f3(&r[0]), f3(&r[1]), f3(&r[2]),
                    q.iter().map(|x| format!("{x:.10}")).collect::<Vec<_>>().join(","), p));
            }
            println!("{{\"format\":\"antza-niggli/1\",\"engine\":\"antza {}\",\"eps\":{eps},\"count\":{},\"cells\":[\n{}\n]}}", antza_cert::ENGINE_VERSION, rows.len(), rows.join(",\n"));
        }
        "pseudo" => {
            // N119: `antza pseudo FILE [TOL] [--strain S] [--index K] [--to G 'P;p'] [--json]`, the Bilbao server's PSEUDO
            // in its own layout (pseudo_compat.rs): FILE is PSEUDO's text (the BCS format) or a CIF; TOL the largest Δmax
            // shown (default 2 Å); `--to` PSEUDO's option 3 (one supergroup and its transformation); the origin minimax
            // unless `--origin` says otherwise
            let json_out = args.iter().any(|a| a == "--json");
            let opt = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
            // the strain tolerance PSEUDO's listings need: 0.1, the smallest of 0.02, 0.03, 0.05 and 0.1 under which every
            // saved PSEUDO page is reproduced without an extra case (L191; GeF₂'s tetragonal supergroup is 10 % away)
            let strain: f64 = opt("--strain").and_then(|x| x.parse().ok()).unwrap_or(0.1);
            let max_k: i64 = opt("--index").and_then(|x| x.parse().ok()).unwrap_or(4);
            let to: Option<(u16, String)> = args.iter().position(|a| a == "--to")
                .and_then(|i| Some((args.get(i + 1)?.parse().ok()?, args.get(i + 2)?.clone())));
            let mut free: Vec<String> = Vec::new();
            let (mut skip, mut to_skip) = (false, 0usize);
            for a in args.iter().skip(1) {
                if skip {
                    skip = to_skip > 0;
                    to_skip = to_skip.saturating_sub(1);
                } else if a == "--strain" || a == "--index" {
                    skip = true;
                } else if a == "--to" {
                    skip = true;
                    to_skip = 1;
                } else if a != "--json" {
                    free.push(a.clone());
                }
            }
            let path = free.first().cloned().unwrap_or_default();
            let tol: f64 = free.get(1).and_then(|x| x.parse().ok()).unwrap_or(2.0);
            let porigin = if origin_given { origin } else { antza_find::displace::Origin::Minimax };
            let out = (|| -> Result<String, String> {
                let text = crate::sink::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
                let (cif_path, cif_text, echo) = if pseudo_compat::is_bcs(&text) {
                    let cif = pseudo_compat::bcs_to_cif(&text, &load())?;
                    (crate::sink::scratch(&format!("{path}.cif"), &cif).map_err(|e| e.to_string())?, cif, text.clone())
                } else {
                    (path.clone(), text.clone(), format!("(the CIF {path})"))
                };
                let st = drs::cif::structure(&cif_text)?;
                let asym: Vec<(String, [f64; 3])> = st.atoms.iter().map(|a| (a.label.clone(), a.x)).collect();
                let cs = match &to {
                    Some((g, tr)) => pseudo_compat::given(&cif_path, *g, tr, porigin, &asym)?,
                    None => pseudo_compat::cases(&cif_path, strain, max_k, porigin, &asym)?,
                };
                Ok(if json_out { pseudo_compat::json(&path, tol, strain, max_k, porigin, &cs) } else { pseudo_compat::text(&echo, tol, &cs) })
            })();
            match out {
                Ok(t) => println!("{}", t.trim_end()),
                Err(e) => {
                    eprintln!("pseudo: {e}");
                    return 1;
                }
            }
        }
        "glossary" => println!("{}", antza_cert::glossary::glossary_json()),
        "version" => println!("{{\"engine\":\"antza {}\"}}", antza_cert::ENGINE_VERSION),
        _ => {
            eprintln!("usage: antza groups | inclusions | transforms | normalisers | maximal-t | maximal-k [N] | group-cards | identify | supergroups [N] | supergroups-of STRAIN FILE [K] | chain STRAIN DISP FILE [DEPTH] | displace-to STRAIN FILE G 'P;p' (these three with --origin mean-search|mean|minimax|fixed) | domains [K] | modes PARENT DISTORTED 'BASIS' [ORIGIN] | folding PARENT DISTORTED 'BASIS' [ORIGIN] | folding --amplimodes FILE K | folding-all AMPLIMODES_FILE… | folding-random AMPLIMODES_FILE K N [SEED] | subgroup-case PARENT NUMBER 'BASIS' ox oy oz [SEED AMP OUT.cif] | find TOL FILE… | niggli [EPS] (cells on stdin) | sublattices [N] | sublattices-primitive [N] | scene FILE | evidence FILE | displacement-field STRAIN FILE K N | subgroup-graph CARD down|up TYPE [DEPTH] [MAX] | subgroup-graph CARD chain H G [MAX] [DEPTH] | pseudo FILE [TOL] [--strain S] [--index K] [--json] (PSEUDO's layout; FILE its text or a CIF) | glossary | version   (JSON on standard output)");
            return 2;
        }
    }
    0
}

/// The operators of a diff-ref-struct group in Antza's form: the general position times the centrings, twelfths × 6.
fn drs_ops(sg: &drs::spacegroup::SpaceGroup) -> Vec<Op> {
    let mut v: Vec<Op> = Vec::new();
    for c in &sg.centring {
        for op in &sg.ops {
            let o = Op::new(op.r, [0, 1, 2].map(|i| (op.t[i] + c[i]) * 6));
            if !v.contains(&o) {
                v.push(o);
            }
        }
    }
    v
}

/// A node of the chain as the loop needs it (R8, N53): its cell (rows, Å), its averaged structure in that cell's
/// fractional coordinates, and where its frame sits in the starting structure's: x₀ = M x + c (`cum`, M the product of
/// the levels' primitive bases, c the origin moves N37 and N48 made on the way).
#[derive(Clone)]
struct NodeStructure {
    lat: [[f64; 3]; 3],
    pos: Vec<[f64; 3]>,
    sp: Vec<i32>,
    cum: ([[f64; 3]; 3], [f64; 3]),
}

const IDENT_CUM: ([[f64; 3]; 3], [f64; 3]) = ([[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]], [0.0, 0.0, 0.0]);

/// The origin moved by `shift` (positions x' = x + shift): x₀ = M (x' − shift) + c.
fn cum_shift(cum: &([[f64; 3]; 3], [f64; 3]), shift: [f64; 3]) -> ([[f64; 3]; 3], [f64; 3]) {
    let (m, c) = cum;
    (*m, [0, 1, 2].map(|i| c[i] - (0..3).map(|j| m[i][j] * shift[j]).sum::<f64>()))
}

/// A change of basis x = B y (the level's primitive basis): M ← M B.
fn cum_basis(cum: &([[f64; 3]; 3], [f64; 3]), b: &antza_group::transform::Tr) -> ([[f64; 3]; 3], [f64; 3]) {
    let (m, c) = cum;
    let bf = b.m.map(|r| r.map(|x| x as f64 / b.d as f64));
    ([0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| m[i][k] * bf[k][j]).sum())), *c)
}

/// The chain's nodes (number, hm, parent, kind, index, largest, mean, bound, depth) with their structures (N53).
struct ChainRun {
    nodes: Vec<(u16, String, Option<usize>, char, usize, f64, f64, f64, usize)>,
    structures: Vec<NodeStructure>,
    stopped: Vec<String>,
    moved: Vec<String>,
    /// Averaged structures whose coincident atoms were merged into one site before their group was searched (N63).
    merged: Vec<String>,
    /// Per node, the types of the candidates whose averaged structure it is (N92): a candidate's average can be more
    /// symmetric than the candidate (COD 1101048: P4₂/nnm averages to I4/mmm), and the node is named by what is found.
    cands: Vec<Vec<u16>>,
    /// Per node, the subgroup certificate of the step that made it (N70): the parent level's group H inside the candidate
    /// supergroup G, of the step's index, in the level's primitive basis, as `supergroups-of` writes them (antza-cert/2)
    /// and `antzalean certs` checks them; none for the start. The node is named by the averaged structure's own group,
    /// which can be higher than the candidate (N92); the certificate is of the step taken, H in the candidate.
    certs: Vec<Option<String>>,
}

/// Atoms that the averaging put on one point (closer than 10⁻⁴ Å), merged into one site: a site shared by two
/// species in the structure (K and Na of (K,Na)NbO₃, split in the distorted phase) becomes one mixed site, its species
/// a code of the pair (100000 + 128 a + b, a ≤ b), as it is in the high-symmetry phase; moyo cannot search a structure
/// with two atoms on one point (N63). The merged positions, species and how many atoms were merged.
fn merge_coincident(lat: &[[f64; 3]; 3], pos: &[[f64; 3]], sp: &[i32]) -> (Vec<[f64; 3]>, Vec<i32>, usize) {
    let mut out_pos: Vec<[f64; 3]> = Vec::new();
    let mut out_sp: Vec<i32> = Vec::new();
    let mut merged = 0;
    for (x, &t) in pos.iter().zip(sp) {
        let near = out_pos.iter().position(|y| {
            let d = [0, 1, 2].map(|k| { let v = x[k] - y[k]; v - v.round() });
            let c = [0, 1, 2].map(|j| (0..3).map(|k| d[k] * lat[k][j]).sum::<f64>());
            (c[0] * c[0] + c[1] * c[1] + c[2] * c[2]).sqrt() < 1e-4
        });
        match near {
            Some(i) => {
                merged += 1;
                if out_sp[i] != t {
                    let (a, b) = (out_sp[i].min(t), out_sp[i].max(t));
                    out_sp[i] = 100000 + 128 * a + b;
                }
            }
            None => {
                out_pos.push(*x);
                out_sp.push(t);
            }
        }
    }
    (out_pos, out_sp, merged)
}

/// R6 (N34): the chain, from the structure upwards through the consistent candidates (`antza chain`); kept apart so
/// that the loop (N53) reads each node's structure and frame.
fn run_chain(path: &str, strain: f64, disp: f64, depth_max: usize, origin: antza_find::displace::Origin, with_certs: bool) -> Result<ChainRun, String> {
        let (lat, pos, sp, _, _) = read_cell(&path)?;
        let f = antza_find::find(&lat, &pos, &sp, 1e-3)?;
        // nodes: (number, hm, parent, kind, index, largest, mean, bound, depth)
        let mut nodes: Vec<(u16, String, Option<usize>, char, usize, f64, f64, f64, usize)> = vec![(f.number, f.hm.clone(), None, '-', 1, 0.0, 0.0, 0.0, 0)];
        let mut queue = vec![(lat, pos, sp, f.ops.clone(), f.off_grid, 0usize, IDENT_CUM)];
        let mut structures: Vec<NodeStructure> = vec![NodeStructure { lat, pos: queue[0].1.clone(), sp: queue[0].2.clone(), cum: IDENT_CUM }];
        let mut cands: Vec<Vec<u16>> = vec![Vec::new()];
        // N70: each node's Hall number (its group's setting) and the certificate of the step that made it
        let mut halls: Vec<u16> = vec![f.hall_number];
        let mut certs: Vec<Option<String>> = vec![None];
        let mut seen_at_depth: std::collections::BTreeMap<(usize, u16), usize> = std::collections::BTreeMap::new();
        let mut stopped: Vec<String> = Vec::new();
        let mut moved: Vec<String> = Vec::new();
        let mut merged: Vec<String> = Vec::new();
        while let Some((lat, pos, sp, ops, off, id, cum)) = (!queue.is_empty()).then(|| queue.remove(0)) {
            let depth = nodes[id].8;
            if depth >= depth_max {
                continue;
            }
            // moyo's translations off the grid beyond OFF_GRID_MAX: the origin moved first (N48)
            let (ops, pos, cum) = if off > antza_find::pseudo::OFF_GRID_MAX {
                match antza_find::pseudo::origin_to_grid(&lat, &pos, &sp, 1e-3) {
                    Ok(m) => {
                        moved.push(format!("{{\"id\":{id},\"shift\":[{:.6},{:.6},{:.6}],\"check\":{:.2e},\"off_grid\":{:.2e},\"off_grid_before\":{off:.2e}}}",
                            m.shift[0], m.shift[1], m.shift[2], m.check, m.found.off_grid));
                        let c = cum_shift(&cum, m.shift);
                        (m.found.ops, m.pos, c)
                    }
                    Err(e) => {
                        moved.push(format!("{{\"id\":{id},\"error\":\"{}\",\"off_grid_before\":{off:.2e}}}", antza_cert::esc(&e)));
                        (ops, pos, cum)
                    }
                }
            } else {
                (ops, pos, cum)
            };
            // a level that cannot be searched is recorded and the other branches go on; one whose origin is
            // off the grid of seventy-seconds (its rounded operators do not close) has its origin moved to a
            // special position of its group first, verified, and the move recorded (N37)
            let (s, pos, cum) = match antza_find::pseudo::supergroups_of(&lat, &ops, 4, strain) {
                Ok(s) => (s, pos, cum),
                Err(e) if !antza_find::pseudo::closes_on_grid(&ops) => {
                    let tried = antza_find::pseudo::origin_to_grid(&lat, &pos, &sp, 1e-3)
                        .and_then(|m| antza_find::pseudo::supergroups_of(&lat, &m.found.ops, 4, strain).map(|s| (s, m)));
                    match tried {
                        Ok((s, m)) => {
                            moved.push(format!("{{\"id\":{id},\"shift\":[{:.6},{:.6},{:.6}],\"check\":{:.2e},\"off_grid\":{:.2e}}}",
                                m.shift[0], m.shift[1], m.shift[2], m.check, m.found.off_grid));
                            let c = cum_shift(&cum, m.shift);
                            (s, m.pos, c)
                        }
                        Err(e2) => {
                            stopped.push(format!("{{\"id\":{id},\"error\":\"{}; the origin moved: {}\"}}", antza_cert::esc(&e), antza_cert::esc(&e2)));
                            continue;
                        }
                    }
                }
                Err(e) => {
                    stopped.push(format!("{{\"id\":{id},\"error\":\"{}\"}}", antza_cert::esc(&e)));
                    continue;
                }
            };
            let (pp_pos, pp_sp) = antza_find::pseudo::to_primitive(&s.basis, &pos, &sp);
            let cum = cum_basis(&cum, &s.basis);
            let mut steps: Vec<(f64, f64, char, usize, Vec<[f64; 3]>, Vec<[[i32; 3]; 3]>, u16, [f64; 3], String)> = Vec::new();
            for c in &s.candidates {
                if let (ops, Ok(d)) = nearest_embedding(&s, &pp_pos, &pp_sp, c, origin) {
                    if d.check < 1e-6 && d.max <= disp {
                        let rots: Vec<[[i32; 3]; 3]> = ops.iter().map(|o| o.r).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
                        // the next level gets the structure G keeps: the averaged one with the origin shift
                        // along H's polar directions put back (N46). Without it the next group is G seen from
                        // a shifted origin, its translations off the grid of seventy-seconds (L055, L058)
                        let kept: Vec<[f64; 3]> = d.averaged.iter().map(|x| [0, 1, 2].map(|k| {
                            let v = x[k] + d.shift[k];
                            v - v.floor()
                        })).collect();
                        // N70: the step's certificate, H (this level, s.h_gens) inside the candidate G (its operators), index n
                        // built only when asked for, so that the chain without `--certs` costs what it did
                        let cert = if with_certs {
                            let ggens = generators(&ops);
                            let gside = Side { hall_number: c.hall_number, number: c.number, hm: "", hall: "", gens: &ggens };
                            let hside = Side { hall_number: halls[id], number: nodes[id].0, hm: &nodes[id].1, hall: "", gens: &s.h_gens };
                            subgroup(&gside, &hside, c.index, if c.kind == 't' { Kind::T } else { Kind::K }, PROVENANCE)
                        } else {
                            String::new()
                        };
                        steps.push((d.max, d.mean, c.kind, c.index, kept, rots, c.number, d.shift, cert));
                    }
                }
            }
            steps.sort_by(|a, b| a.0.total_cmp(&b.0));
            for (mx, mn, kind, index, avg, rots, cnum, shift, cert) in steps {
                // the cell made to keep G's rotations (the strain removed), then the averaged structure's own
                // group (it may be higher than the candidate's, by accident); a step that does not rise is dropped
                let cell = antza_find::niggli::ideal_cell(&s.plat, &rots);
                let mut avg = avg;
                let mut node_sp = pp_sp.clone();
                let g = match antza_find::find(&cell, &avg, &pp_sp, 1e-3) {
                    Ok(g) => g,
                    Err(e) if merge_coincident(&cell, &avg, &pp_sp).2 > 0 => {
                        let (mp, ms, n) = merge_coincident(&cell, &avg, &pp_sp);
                        match antza_find::find(&cell, &mp, &ms, 1e-3) {
                            Ok(g) => {
                                merged.push(format!("{{\"parent\":{id},\"candidate\":{cnum},\"atoms_merged\":{n},\"sites\":{},\"before\":\"{}\"}}", mp.len(), antza_cert::esc(&e)));
                                avg = mp;
                                node_sp = ms;
                                g
                            }
                            Err(e2) => {
                                stopped.push(format!("{{\"id\":{id},\"candidate\":{cnum},\"kind\":\"{kind}\",\"max_displacement\":{mx:.4},\"error\":\"the averaged structure's group not identified: {}; with its coincident atoms merged: {}\"}}", antza_cert::esc(&e), antza_cert::esc(&e2)));
                                continue;
                            }
                        }
                    }
                    Err(e) => {
                        stopped.push(format!("{{\"id\":{id},\"candidate\":{cnum},\"kind\":\"{kind}\",\"max_displacement\":{mx:.4},\"error\":\"the averaged structure's group not identified: {}\"}}", antza_cert::esc(&e)));
                        continue;
                    }
                };
                // S1 (L129): the two counts compared in one volume. g's operators are counted in the primitive cell of the
                // candidates (|det m|/d³ of this level's cell), H's in this level's cell: an isomorphic supergroup of a centred
                // H (C2 → C2 with half the cell, COD 1547869) counted 4 against 4 and was dropped as no rise
                let (bm, bd) = (s.basis.m, s.basis.d as i128);
                let det = (bm[0][0] as i128 * (bm[1][1] as i128 * bm[2][2] as i128 - bm[1][2] as i128 * bm[2][1] as i128)
                    - bm[0][1] as i128 * (bm[1][0] as i128 * bm[2][2] as i128 - bm[1][2] as i128 * bm[2][0] as i128)
                    + bm[0][2] as i128 * (bm[1][0] as i128 * bm[2][1] as i128 - bm[1][1] as i128 * bm[2][0] as i128)).abs();
                if (g.ops.len() as i128) * bd * bd * bd <= (ops.len() as i128) * det && g.number == nodes[id].0 {
                    continue;
                }
                let bound = nodes[id].7 + mx;
                if let Some(&other) = seen_at_depth.get(&(depth + 1, g.number)) {
                    if nodes[other].5 <= mx {
                        if !cands[other].contains(&cnum) {
                            cands[other].push(cnum);
                        }
                        continue;
                    }
                }
                nodes.push((g.number, g.hm.clone(), Some(id), kind, index, mx, mn, bound, depth + 1));
                cands.push(vec![cnum]);
                halls.push(g.hall_number);
                certs.push(with_certs.then_some(cert));
                let nid = nodes.len() - 1;
                seen_at_depth.insert((depth + 1, g.number), nid);
                // the node is the G-symmetric structure at G's own origin; the level's structure sits off it by the
                // shift taken along H's polar directions (x_level = x_node − shift, up to displacements of zero mean
                // there), which the frame records (N92: unrecorded, the loop put a polar structure about 1 Å off its
                // parent along the axis and paired its atoms wrongly, LiNbO₃ COD 2311704)
                let node_cum = cum_shift(&cum, shift);
                structures.push(NodeStructure { lat: cell, pos: avg.clone(), sp: node_sp.clone(), cum: node_cum });
                queue.push((cell, avg, node_sp, g.ops.clone(), g.off_grid, nid, node_cum));
            }
        }
    Ok(ChainRun { nodes, structures, stopped, moved, merged, cands, certs })
}

/// R8 (N53): the loop (`antza loop`). See the subcommand's comment.
/// What the loop's card may carry besides the decomposition (N54, U5).
struct LoopExtras<'a> {
    modes_out: Option<&'a str>,
    fold: bool,
    /// The modes animated (U5): 16 frames per irrep of the supercell's atoms, with the cell to draw them in.
    frames: bool,
    /// N92: each irrep's modes H keeps, as Cartesian fields over the supercell's atoms, written to this file.
    modes_json: Option<&'a str>,
}

/// One value of a card written by this engine (a number, a boolean or a quoted string), by its key; the first match.
fn card_value(card: &str, key: &str) -> String {
    card.split(&format!("\"{key}\":")).nth(1).map(|r| {
        if let Some(q) = r.strip_prefix('"') { q.split('"').next().unwrap_or("").to_string() } else { r.split([',', '}', ']', '\n']).next().unwrap_or("").trim().to_string() }
    }).unwrap_or_default()
}

/// N92: the distorted structure for the decomposition, read as the chain read it: special values restored (rule 1,
/// L099) and rounded site relations projected (rule 2, L102). diff-ref-struct's raw reading of α-quartz (COD 1011097,
/// Si at x, 0, 0.3333) leaves the images unmerged, 12 atoms against the parent's 9. A file whose operators are none of
/// the 530 settings is read by diff-ref-struct as before. `split_within` (Å) is twice the chain's largest displacement
/// to the target, for split shared sites. Returns the structure and the reading's note, if any.
fn distorted_as_read(path: &str, same_parent_atom: Option<&dyn Fn(&[f64; 3], &[f64; 3]) -> bool>) -> Result<(drs::mode_decomposition::Structure, Option<String>), String> {
    use drs::mode_decomposition as md;
    let bytes = crate::sink::read(path).map_err(|e| format!("{path}: {e}"))?;
    let text = match String::from_utf8(bytes) {
        Ok(t) => t,
        Err(e) => e.into_bytes().iter().map(|&b| b as char).collect(),
    };
    let text = strip_dummies(&text).0;
    let mut st = match drs::cif::structure(&text) {
        Ok(st) => st,
        Err(e) if e.contains("none of the 530 settings") => return Ok((md::from_cif(&text)?, None)),
        Err(e) => return Err(e),
    };
    let snapped = snap_special(&text, &mut st);
    let (projected, _) = project_sites(&text, &mut st);
    // a shared site (species at one position, within 10⁻³ Å of an image) is one site, as the reader makes it (L020),
    // named as the reader names it: by the species of the mixture that appears first in the file (COD 1533651, Si and
    // Ga on two sites, Si listed first: both sites are Si; kept apart, two reference Si atoms met one distorted Si)
    let c = &st.cell;
    let lat = antza_find::lattice(c.a, c.b, c.c, c.alpha, c.beta, c.gamma);
    let mut order: Vec<String> = Vec::new();
    for a in &st.atoms {
        if !order.contains(&a.species) {
            order.push(a.species.clone());
        }
    }
    let rank = |s: &str| order.iter().position(|x| x == s).unwrap_or(usize::MAX);
    let mut kept: Vec<drs::structure_factor::Atom> = Vec::new();
    let mut shared = 0usize;
    for a in st.atoms.into_iter() {
        let on = kept.iter().position(|k| k.species != a.species && st.group.ops.iter().any(|o| {
            let d: [f64; 3] = [0, 1, 2].map(|i| { let v = (0..3).map(|j| o.r[i][j] as f64 * k.x[j]).sum::<f64>() + o.t[i] as f64 / 12.0 - a.x[i]; v - v.round() });
            let x: [f64; 3] = [0, 1, 2].map(|j| (0..3).map(|t| d[t] * lat[t][j]).sum::<f64>());
            (x[0] * x[0] + x[1] * x[1] + x[2] * x[2]).sqrt() < 1e-3
        }));
        match on {
            Some(k) => {
                shared += 1;
                // the site's occupancy is its rows' sum (S1, L129: the first row's alone weighted COD 1518890's merged
                // atom 0.246 for 0.876)
                kept[k].occ += a.occ;
                if rank(&a.species) < rank(&kept[k].species) {
                    kept[k].species = a.species.clone();
                }
            }
            None => kept.push(a),
        }
    }
    // a shared site split (N92, Josu's word, 29 November 2026): rows that the chain's averaging made one atom (it merges
    // them, `sites_merged`) are read as one atom at their occupancy-weighted mean, named by the species listed first.
    // K₀.₅Na₀.₅NbO₃ (COD 1563441): K1 and Na1, 0.50 each, 0.107 Å apart; kept apart, the distorted structure had 6 atoms
    // for the parent's 5. S1 (L129): which rows, the chain says, not a distance: two rows are merged when both land on one
    // atom of the parent that carries a merge code (`same_parent_atom`, from the loop), whatever their species (COD
    // 1518890, Mo7B with the V7/Mo7 site); their occupancies, when printed, add up to at most one (COD 2000290 prints
    // none). Merged by distance, rows the chain kept apart vanished (COD 4518350's Li3 and H1, 1.3 Å apart, 208 atoms
    // against 256). Without `same_parent_atom` nothing is merged.
    let occ_printed = text.contains("_atom_site_occupancy");
    let n_ops = st.group.ops.len() as f64;
    let chem = |a: &drs::structure_factor::Atom| -> f64 {
        let m = drs::site::Site::new(&st.group, a.x).map(|s| s.multiplicity).unwrap_or(st.group.ops.len()) as f64;
        a.occ * n_ops / m
    };
    let mut occ: Vec<f64> = kept.iter().map(chem).collect();
    let mut merged_split: Vec<String> = Vec::new();
    let mut i = 0;
    while i < kept.len() {
        let mut j = i + 1;
        while j < kept.len() {
            let (a, b) = (&kept[i], &kept[j]);
            let partial = !occ_printed || (occ[i] < 0.995 && occ[j] < 0.995 && occ[i] + occ[j] <= 1.0 + 0.01);
            let mut best: Option<(f64, [f64; 3])> = None;
            if partial && same_parent_atom.is_some() {
                for o in &st.group.ops {
                    let y: [f64; 3] = [0, 1, 2].map(|r| (0..3).map(|s| o.r[r][s] as f64 * b.x[s]).sum::<f64>() + o.t[r] as f64 / 12.0);
                    let d: [f64; 3] = [0, 1, 2].map(|r| { let v = y[r] - a.x[r]; v - v.round() });
                    let x: [f64; 3] = [0, 1, 2].map(|c| (0..3).map(|r| d[r] * lat[r][c]).sum::<f64>());
                    let dist = (x[0] * x[0] + x[1] * x[1] + x[2] * x[2]).sqrt();
                    if best.is_none_or(|(bd, _)| dist < bd) {
                        best = Some((dist, d));
                    }
                }
            }
            match best {
                Some((dist, d)) if same_parent_atom.is_some_and(|f| f(&kept[i].x, &[0, 1, 2].map(|r| kept[i].x[r] + d[r]))) => {
                    let (wa, wb) = (occ[i], occ[j]);
                    let x: [f64; 3] = [0, 1, 2].map(|r| kept[i].x[r] + d[r] * wb / (wa + wb));
                    merged_split.push(format!("{} and {} ({:.2} + {:.2}, {dist:.3} Å apart)", kept[i].label, kept[j].label, wa, wb));
                    let first = if rank(&kept[j].species) < rank(&kept[i].species) { kept[j].species.clone() } else { kept[i].species.clone() };
                    kept[i].x = x;
                    kept[i].species = first;
                    occ[i] = wa + wb;
                    kept.remove(j);
                    occ.remove(j);
                }
                _ => j += 1,
            }
        }
        i += 1;
    }
    let mut parts: Vec<String> = Vec::new();
    if !merged_split.is_empty() {
        parts.push(format!("split shared site(s) read as one atom at the occupancy-weighted mean: {}", merged_split.join("; ")));
    }
    if snapped + projected > 0 {
        parts.push(format!("{snapped} coordinate(s) read as special values, {projected} atom(s) projected onto their sites"));
    }
    if shared > 0 {
        parts.push(format!("{shared} row(s) of shared sites read as one site, named by the species listed first in the file"));
    }
    let note = (!parts.is_empty()).then(|| parts.join("; "));
    Ok((md::Structure { group: st.group, cell: st.cell, atoms: kept.into_iter().map(|a| md::Atom { label: a.label, species: a.species, position: a.x }).collect() }, note))
}

/// N92: the origin p of the distorted phase in the parent's frame, on the 1/24 grid the decomposition counts in,
/// except along the directions every rotation of H leaves fixed (a polar H's origin, free): there the chain's own
/// origin is kept, and the decomposition takes the uniform translation off (diff-ref-struct's `translation`). Rounding
/// it instead moved the distorted structure by up to 1/48 of an edge (LiNbO₃, COD 2311704: 17/72). Returns p and the
/// part of it off the grid (zero for a non-polar H).
fn loop_origin(p: [f64; 3], h_rots: &[[[f64; 3]; 3]]) -> Result<([f64; 3], [f64; 3]), String> {
    let wrapped = p.map(|v| { let w = v - v.floor(); if w >= 1.0 - 1e-9 { 0.0 } else { w } });
    let grid = wrapped.map(|v| { let r = (v * 24.0).round() / 24.0; if r >= 1.0 { r - 1.0 } else { r } });
    let delta: [f64; 3] = std::array::from_fn(|k| { let d = wrapped[k] - grid[k]; d - d.round() });
    if delta.iter().all(|d| d.abs() < 1e-6) {
        return Ok((grid.map(|v| if v == 0.0 { 0.0 } else { v }), [0.0; 3]));
    }
    let free = h_rots.iter().all(|r| (0..3).all(|i| ((0..3).map(|j| r[i][j] * delta[j]).sum::<f64>() - delta[i]).abs() < 1e-6));
    if !free {
        let k = (0..3).find(|&k| delta[k].abs() >= 1e-6).unwrap_or(0);
        return Err(format!("{} is not a multiple of 1/24, and not along a direction H leaves free", wrapped[k]));
    }
    Ok((wrapped, delta))
}

/// S1 (L125): when the distorted structure's atoms and the parent's disagree in number, the atoms printed within 0.01 Å
/// of one of their own images (a declared operator other than the identity): special positions printed off their sites
/// beyond their printing (COD 1560571, Sm at z = 0.33340 on (x, 0, 1/3), 1.7 mÅ from its image; P at 0.83334 on 5/6),
/// which the reading does not restore (rules 1 and 2 are bounded by the printing, never by a tolerance). Said, not mended.
fn off_site(st: &drs::mode_decomposition::Structure) -> Option<String> {
    let c = &st.cell;
    let lat = antza_find::lattice(c.a, c.b, c.c, c.alpha, c.beta, c.gamma);
    let mut found: Vec<String> = Vec::new();
    for a in &st.atoms {
        let mut best: Option<f64> = None;
        for op in st.group.ops.iter().filter(|o| o.r != [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) {
            let d: [f64; 3] = std::array::from_fn(|i| { let v = (0..3).map(|j| op.r[i][j] as f64 * a.position[j]).sum::<f64>() + op.t[i] as f64 / drs::symop::DEN as f64 - a.position[i]; v - v.round() });
            let x: [f64; 3] = std::array::from_fn(|j| (0..3).map(|i| d[i] * lat[i][j]).sum::<f64>());
            let r = (x[0] * x[0] + x[1] * x[1] + x[2] * x[2]).sqrt();
            if r > 1e-6 && r < 0.01 && best.is_none_or(|b| r < b) {
                best = Some(r);
            }
        }
        if let Some(r) = best {
            found.push(format!("{} {:.4} Å", a.label, r));
        }
    }
    (!found.is_empty()).then(|| format!("atoms printed this close to their own image, special positions printed off their sites beyond their printing: {}", found.join(", ")))
}

fn loop_card(path: &str, target: Option<u16>, strain: f64, disp: f64, origin: antza_find::displace::Origin, given: Option<&str>, extras: LoopExtras) -> Result<String, String> {
    use drs::mode_decomposition as md;
    let run = run_chain(path, strain, disp, 4, origin, false)?;
    // the target: the highest point group (rotations of the found group), then the smallest bound from the start
    let mut best: Option<(usize, usize)> = None;
    // N92: when no node is of the type asked, the node a candidate of that type averaged to (its own group higher)
    // (the start never counts as a node of that type: a candidate of H's own type that averaged higher, COD 1563204,
    // R-3m to Fm-3m, was refused as «no node of type 166», S1, L125)
    let by_candidate = target.is_some_and(|t| !run.nodes.iter().skip(1).any(|n| n.0 == t) && run.cands.iter().any(|c| c.contains(&t)));
    for (i, n) in run.nodes.iter().enumerate() {
        // never the starting structure itself: a supergroup of H's own type (P4/mmm → P4/mmm with a smaller cell, COD
        // 1000436) found the start first and decomposed it against itself, zero amplitude and no word (N92)
        if i == 0 || target.is_some_and(|t| if by_candidate { !run.cands[i].contains(&t) } else { t != n.0 }) {
            continue;
        }
        let st = &run.structures[i];
        let rots = antza_find::find(&st.lat, &st.pos, &st.sp, 1e-3).map(|f| rotations(&f.ops).len()).unwrap_or(0);
        let better = match best {
            None => true,
            Some((j, r)) => rots > r || (rots == r && n.7 < run.nodes[j].7),
        };
        if better {
            best = Some((i, rots));
        }
    }
    let (ti, _) = best.ok_or(format!("the chain reaches no node{}", target.map(|t| format!(" of type {t}")).unwrap_or_default()))?;
    let node = &run.nodes[ti];
    let st = &run.structures[ti];
    let sd = antza_find::standardize(&st.lat, &st.pos, &st.sp, 1e-3)?;
    // moyo's transformation, read both ways and kept the way that carries the node's atoms onto the standard cell's
    let inv = |m: &[[f64; 3]; 3]| -> [[f64; 3]; 3] {
        let d = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
        let c = |i: usize, j: usize| { let (r0, r1, c0, c1) = ((i + 1) % 3, (i + 2) % 3, (j + 1) % 3, (j + 2) % 3); m[r0][c0] * m[r1][c1] - m[r0][c1] * m[r1][c0] };
        std::array::from_fn(|i| std::array::from_fn(|j| c(j, i) / d))
    };
    let mv = |m: &[[f64; 3]; 3], x: &[f64; 3]| -> [f64; 3] { std::array::from_fn(|i| (0..3).map(|j| m[i][j] * x[j]).sum()) };
    let mm = |a: &[[f64; 3]; 3], b: &[[f64; 3]; 3]| -> [[f64; 3]; 3] { std::array::from_fn(|i| std::array::from_fn(|j| (0..3).map(|k| a[i][k] * b[k][j]).sum())) };
    let li = inv(&sd.linear);
    let o = sd.origin_shift;
    // candidates: x_std = A x_node + b
    let cands: [([[f64; 3]; 3], [f64; 3]); 4] = [
        (sd.linear, o),
        (li, mv(&li, &o).map(|v| -v)),
        (li, o),
        (sd.linear, mv(&sd.linear, &o).map(|v| -v)),
    ];
    let maps = |a: &[[f64; 3]; 3], b: &[f64; 3]| -> bool {
        st.pos.iter().zip(&st.sp).all(|(x, s)| {
            let y = mv(a, x);
            sd.pos.iter().zip(&sd.sp).any(|(z, t)| t == s && (0..3).all(|k| { let d = y[k] + b[k] - z[k]; (d - d.round()).abs() < 2e-3 }))
        })
    };
    // x₀ = M x_node + c, so x_std = A M⁻¹ (x₀ − c) + b: the parent's (P, p) of the starting structure, x_parent = P x₀ + p
    let (m, c) = st.cum;
    let round = |v: f64, den: f64| -> Result<f64, String> {
        let r = (v * den).round() / den;
        if (r - v).abs() > 1e-6 { Err(format!("{v} is not a multiple of 1/{den}")) } else { Ok(if r == 0.0 { 0.0 } else { r }) }
    };
    // the parent in diff-ref-struct's convention: (a', b', c') = (a, b, c) P with x_parent = P x_child + p, P = pf;
    // the distorted structure as the chain read it (N92), and H's rotations in the parent's frame for the origin
    // read first without merging split sites (its group is all the reading needs); the rows the chain merged are merged
    // once the parent is known (S1, L125, L129: COD 4123884's W/Mn pairs, never merged by the chain, were merged here)
    let (distorted0, _) = distorted_as_read(path, None)?;
    // the parent's group, in the standard setting moyo gives
    let setting = SETTINGS.iter().find(|x| x.hall_number == sd.hall_number).ok_or("moyo's Hall number is not one of the 530 settings")?;
    let g = drs::spacegroup::SpaceGroup::from_hall(setting.hall).map_err(|e| format!("{e:?}"))?;
    // S1 (L125): a reading that carries the atoms is not enough. When the node is small and symmetric, a wrong one carries
    // them too (A⁻¹ for A, COD 2002322 and the strain-only entries; another origin, COD 2100517), and its (P, p) is no
    // group–subgroup relation: every operator of H must come out an operator of G in the parent's frame (H ⊂ G), its
    // rotation integral and its translation, P t + p − R′p, one of G's for R′ modulo G's lattice and centring.
    let reading = |a: &[[f64; 3]; 3], b: &[f64; 3]| -> Option<([[f64; 3]; 3], [f64; 3], Vec<[[f64; 3]; 3]>)> {
        if !maps(a, b) {
            return None;
        }
        let pf = mm(a, &inv(&m));
        let mut p_ex = [[0.0; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                p_ex[i][j] = round(pf[i][j], 24.0).ok()?;
            }
        }
        let p_inv = inv(&p_ex);
        let h_rots: Vec<[[f64; 3]; 3]> = distorted0.group.ops.iter().map(|op| mm(&mm(&p_ex, &op.r.map(|r| r.map(|v| v as f64))), &p_inv)).collect();
        if h_rots.iter().flatten().flatten().any(|v| (v - v.round()).abs() > 1e-6) {
            return None;
        }
        let pv: [f64; 3] = std::array::from_fn(|i| b[i] - (0..3).map(|j| pf[i][j] * c[j]).sum::<f64>());
        let in_g = distorted0.group.ops.iter().zip(&h_rots).all(|(op, rp)| {
            let ri: [[i32; 3]; 3] = rp.map(|r| r.map(|v| v.round() as i32));
            let tp: [f64; 3] = std::array::from_fn(|i| (0..3).map(|j| p_ex[i][j] * op.t[j] as f64 / 12.0).sum::<f64>() + pv[i]
                - (0..3).map(|j| rp[i][j] * pv[j]).sum::<f64>());
            g.ops.iter().filter(|q| q.r == ri).any(|q| g.centring.iter().any(|cv| (0..3).all(|i| {
                let d = tp[i] - (q.t[i] + cv[i]) as f64 / 12.0;
                (d - d.round()).abs() < 1e-4
            })))
        });
        if !in_g {
            return None;
        }
        Some((p_ex, pv, h_rots))
    };
    let (a_ns, b_ns, (p_ex, pv, h_rots)) = cands.iter().find_map(|(a, b)| reading(a, b).map(|r| (*a, *b, r)))
        .ok_or("moyo's transformation, in none of the four readings, carries the node's atoms onto its standard cell with H's operators among G's in the parent's frame")?;
    let (p_ex_o, origin_free) = loop_origin(pv, &h_rots)?;
    // the folding counts in exact arithmetic: its origin is the grid's (the free part is a uniform translation)
    let p_grid_o: [f64; 3] = std::array::from_fn(|k| { let v = p_ex_o[k] - origin_free[k]; let w = v - v.floor(); if w >= 1.0 - 1e-9 { 0.0 } else { (w * 24.0).round() / 24.0 } });
    // the parent's CIF: the standard setting's Hall symbol, one atom per orbit
    // species numbers index the site names of `read_cell_named` (the same reading the chain started from)
    let names = read_cell_named(path)?.5;
    // a site the chain merged after averaging carries 100000 + 128 a + b (`merge_coincident`, a < b) (N92: unnamed, it
    // was «Z…»): named, among the species of the sites merged, by the one listed first in the file, as the distorted
    // structure names a shared or a split site (S1, L125: named by a, the lower site number, it was Ba where the
    // distorted structure had La, COD 1006074, «no ba in the distorted structure»)
    fn leaves(z: i32, out: &mut Vec<i32>) { if z >= 100000 { leaves((z - 100000) / 128, out); leaves((z - 100000) % 128, out) } else { out.push(z) } }
    let file_order: Vec<String> = {
        let mut o: Vec<String> = Vec::new();
        for a in read_text_latin1(path).ok().and_then(|t| drs::cif::structure(&t).ok()).map(|s| s.atoms).unwrap_or_default() {
            if !o.contains(&a.species) {
                o.push(a.species);
            }
        }
        o
    };
    let symbol = |z: i32| -> String {
        let mut ids = Vec::new();
        leaves(z, &mut ids);
        let species = ids.iter().filter_map(|&i| names.get(i as usize)).flat_map(|n| n.split('/'))
            .min_by_key(|s| file_order.iter().position(|o| o == s).unwrap_or(usize::MAX));
        species.map(|n| n.chars().take_while(|c| c.is_ascii_alphabetic()).collect()).unwrap_or(format!("Z{z}"))
    };
    let mut kept: Vec<([f64; 3], i32)> = Vec::new();
    for (x, z) in sd.pos.iter().zip(&sd.sp) {
        let seen = kept.iter().any(|(y, t)| t == z && g.ops.iter().any(|op| g.centring.iter().any(|ce| {
            (0..3).all(|i| {
                let v = (0..3).map(|j| op.r[i][j] as f64 * y[j]).sum::<f64>() + (op.t[i] + ce[i]) as f64 / drs::symop::DEN as f64 - x[i];
                (v - v.round()).abs() < 1e-4
            })
        })));
        if !seen {
            kept.push((*x, *z));
        }
    }
    let la = sd.lat;
    // S1 (L125): each representative projected onto its site in G, the mean of its images under the operators that fix
    // it within moyo's own tolerance (10⁻³ Å, at which it found the node's symmetry). moyo's standard positions are not
    // symmetrised: COD 2104386's O2 came out at z = 0.50005 on P4/mbm's 4h (z = ½), its orbit doubled for
    // diff-ref-struct, 112 reference atoms against 80
    for (x, _) in kept.iter_mut() {
        let mut sum = [0.0; 3];
        let mut n = 0usize;
        for op in &g.ops {
            for ce in &g.centring {
                let y: [f64; 3] = std::array::from_fn(|i| (0..3).map(|j| op.r[i][j] as f64 * x[j]).sum::<f64>() + (op.t[i] + ce[i]) as f64 / drs::symop::DEN as f64);
                let d: [f64; 3] = std::array::from_fn(|i| { let v = y[i] - x[i]; v - v.round() });
                let c: [f64; 3] = std::array::from_fn(|j| (0..3).map(|i| d[i] * la[i][j]).sum::<f64>());
                if (c[0] * c[0] + c[1] * c[1] + c[2] * c[2]).sqrt() < 1e-3 {
                    for i in 0..3 {
                        sum[i] += x[i] + d[i];
                    }
                    n += 1;
                }
            }
        }
        *x = sum.map(|s| s / n as f64);
    }
    let len = |v: [f64; 3]| (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt();
    let ang = |u: [f64; 3], v: [f64; 3]| ((u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) / len(u) / len(v)).acos().to_degrees();
    let mut cif = format!("# The parent found by antza loop (R8, N53) from {path}: node {ti} of the chain\ndata_parent\n_space_group_name_Hall '{}'\n_space_group_name_H-M_alt '{}'\n_cell_length_a {:.6}\n_cell_length_b {:.6}\n_cell_length_c {:.6}\n_cell_angle_alpha {:.6}\n_cell_angle_beta {:.6}\n_cell_angle_gamma {:.6}\nloop_\n_atom_site_label\n_atom_site_type_symbol\n_atom_site_fract_x\n_atom_site_fract_y\n_atom_site_fract_z\n",
        setting.hall, setting.hm, len(la[0]), len(la[1]), len(la[2]), ang(la[1], la[2]), ang(la[0], la[2]), ang(la[0], la[1]));
    let mut count: std::collections::HashMap<String, usize> = Default::default();
    for (x, z) in &kept {
        let el = symbol(*z);
        let k = count.entry(el.clone()).or_insert(0);
        *k += 1;
        cif.push_str(&format!("{el}{k} {el} {:.6} {:.6} {:.6}\n", x[0], x[1], x[2]));
    }
    let parent = md::from_cif(&cif)?;
    // the parent atom a row of the distorted structure lands on (x′ = P x + p): its representative and the image, the
    // nearest in the parent's metric; two rows are one atom when they land on the same one and it carries a merge code
    let land = |x: &[f64; 3]| -> Option<(usize, [f64; 3])> {
        let xp: [f64; 3] = std::array::from_fn(|i| (0..3).map(|j| p_ex[i][j] * x[j]).sum::<f64>() + p_ex_o[i]);
        let mut best: Option<(f64, usize, [f64; 3])> = None;
        for (k, (y0, _)) in kept.iter().enumerate() {
            for op in &g.ops {
                for ce in &g.centring {
                    let y: [f64; 3] = std::array::from_fn(|i| { let v = (0..3).map(|j| op.r[i][j] as f64 * y0[j]).sum::<f64>() + (op.t[i] + ce[i]) as f64 / drs::symop::DEN as f64; v - v.floor() });
                    let d: [f64; 3] = std::array::from_fn(|i| { let v = y[i] - xp[i]; v - v.round() });
                    let c: [f64; 3] = std::array::from_fn(|j| (0..3).map(|i| d[i] * la[i][j]).sum::<f64>());
                    let r = (c[0] * c[0] + c[1] * c[1] + c[2] * c[2]).sqrt();
                    if best.is_none_or(|(b, _, _)| r < b) {
                        best = Some((r, k, y));
                    }
                }
            }
        }
        best.map(|(_, k, y)| (k, y))
    };
    let same_parent_atom = |a: &[f64; 3], b: &[f64; 3]| -> bool {
        match (land(a), land(b)) {
            (Some((ka, ya)), Some((kb, yb))) => ka == kb && kept[ka].1 >= 100000 && (0..3).all(|i| { let d = ya[i] - yb[i]; (d - d.round()).abs() < 1e-6 }),
            _ => false,
        }
    };
    let (distorted, distorted_note) = distorted_as_read(path, Some(&same_parent_atom))?;
    // debug (N92): ANTZA_LOOP_DUMP=FILE writes what the decomposition is given, for a look outside the engine
    if let Ok(dump) = std::env::var("ANTZA_LOOP_DUMP") {
        let c = &distorted.cell;
        let atoms: String = distorted.atoms.iter().map(|a| format!("{} {} {:.10} {:.10} {:.10}\n", a.label, a.species, a.position[0], a.position[1], a.position[2])).collect();
        let dist_cif = format!("data_distorted\n_space_group_name_Hall '{}'\n_cell_length_a {}\n_cell_length_b {}\n_cell_length_c {}\n_cell_angle_alpha {}\n_cell_angle_beta {}\n_cell_angle_gamma {}\nloop_\n_atom_site_label\n_atom_site_type_symbol\n_atom_site_fract_x\n_atom_site_fract_y\n_atom_site_fract_z\n{atoms}",
            distorted.group.hall, c.a, c.b, c.c, c.alpha, c.beta, c.gamma);
        let _ = crate::sink::write(&dump, format!("{{\"parent\":\"{}\",\"distorted\":\"{}\",\"p\":{:?},\"origin\":{:?},\"node_lat\":{:?},\"node_pos\":{:?},\"node_sp\":{:?},\"cum_m\":{:?},\"cum_c\":{:?},\"a_ns\":{:?},\"b_ns\":{:?},\"std_pos\":{:?},\"std_sp\":{:?}}}",
            antza_cert::esc(&cif).replace('\n', "\\n"), antza_cert::esc(&dist_cif).replace('\n', "\\n"), p_ex, p_ex_o, st.lat, st.pos, st.sp, st.cum.0, st.cum.1, a_ns, b_ns, sd.pos, sd.sp));
    }
    let mut d = md::decompose(&parent, &distorted, &p_ex, p_ex_o).map_err(|e| if e.contains("atoms in the supercell") { off_site(&distorted).map(|s| format!("{e}: {s}")).unwrap_or(e) } else { e })?;
    let labels = irreps::label_all(&parent, &d)?;
    let f6 = |v: f64| format!("{v:.6}");
    // the domain states: the index of H in G, |G/nZ³| / |H| in the decomposition's supercell (N49's count)
    let domains = d.order / d.order_h.max(1);
    // the tilts, for a rock-salt ordered double perovskite (an Fm-3m parent with GM4+ or X3+), L076
    let tilts_json = if node.0 == 225 && labels.iter().any(|l| matches!(l.label.as_deref(), Some("GM4+" | "X3+"))) {
        let (t, on) = irreps::tilts(&parent, &d, &labels)?;
        format!("{{\"glazer\":\"{}\",\"same_axis\":{},\"axes\":[{}],\"irreps_on\":[{}]}}", irreps::glazer(&t), irreps::glazer(&t).contains('±'),
            t.iter().zip(["x", "y", "z"]).map(|((o, i), a)| format!("{{\"axis\":\"{a}\",\"out_of_phase\":{o:.6},\"in_phase\":{i:.6}}}")).collect::<Vec<_>>().join(","),
            on.iter().map(|x| format!("\"{}\"", antza_cert::esc(x))).collect::<Vec<_>>().join(","))
    } else {
        "null".to_string()
    };
    // the folding (N50), on request: its summary and the stabiliser's certificate count
    let basis_text: String = (0..3).map(|j| {
        let mut t = String::new();
        for (i, ax) in ["a", "b", "c"].iter().enumerate() {
            let v = p_ex[i][j];
            if v.abs() < 1e-12 { continue; }
            let f = antza_group::fraction((v.abs() * 24.0).round() as i64, 24);
            t.push_str(&format!("{}{}{ax}", if v < 0.0 { "-" } else { "+" }, if f == "1" { String::new() } else { f }));
        }
        t.trim_start_matches('+').to_string()
    }).collect::<Vec<_>>().join(",");
    let folding_json = if extras.fold {
        let fc = fold_card(&parent, &distorted, &p_ex, p_grid_o, "the loop's parent", path, &basis_text)?;
        format!("{{\"normaliser_order\":{},\"cosets_of_H_in_N\":{},\"distinct_amplitude_sets\":{},\"stabiliser_order\":{},\"t12\":{}}}",
            card_value(&fc, "normaliser_order"), card_value(&fc, "cosets_of_H_in_N"), card_value(&fc, "distinct_amplitude_sets"), card_value(&fc, "stabiliser_order"), card_value(&fc, "t12"))
    } else {
        "null".to_string()
    };
    // N54: the modes for diff-ref-struct, named by their labels, read back by its own reader
    let modes_json = match extras.modes_out {
        None => "null".to_string(),
        Some(out) => {
            for (ir, lb) in d.irreps.iter_mut().zip(&labels) {
                if let Some(l) = &lb.label {
                    ir.name = l.clone();
                }
            }
            let block = d.fullprof_block();
            let atoms: Vec<String> = parent.atoms.iter().map(|x| format!("{}\t1\t-\t{}\t{}\t{}", x.label, x.position[0], x.position[1], x.position[2])).collect();
            let num = distorted.group.setting.as_ref().map(|x| x.number).unwrap_or(0);
            let text = format!("Symmetry mode analysis\n# written by antza loop (R8, N54) from {path}: the parent found by the chain, (P, p) composed exactly, the irreps named by their labels (D21)\nHigh symmetry structure\n{}\n{} {} {} {} {} {}\n{}\n{}\nYou can copy and paste the following text on your .pcr file\n{num:03}                    <--Space group symbol\n{block}",
                node.0, f6(len(la[0])), f6(len(la[1])), f6(len(la[2])), f6(ang(la[1], la[2])), f6(ang(la[0], la[2])), f6(ang(la[0], la[1])), atoms.len(), atoms.join("\n"));
            crate::sink::write(out, &text).map_err(|e| format!("{out}: {e}"))?;
            let back = drs::modes::read_amplimodes(&crate::sink::read_to_string(out).map_err(|e| format!("{out}: {e}"))?);
            let m = back.first().and_then(|a| a.modes()).ok_or("diff-ref-struct's reader finds no modes in the file written")?;
            let ours: Vec<(String, f64)> = d.irreps.iter().flat_map(|ir| ir.orbits.iter().flat_map(move |ob| ob.modes.iter().map(move |x| (ir.name.clone(), x.amplitude)))).collect();
            let equal = m.modes.len() == ours.len() && m.modes.iter().zip(&ours).all(|(a, (n, v))| a.irrep == n.replace('[', "_").chars().filter(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '_')).collect::<String>() && (a.amplitude - v).abs() < 1e-6);
            format!("{{\"file\":\"{}\",\"modes\":{},\"read_back_by\":\"diff-ref-struct's read_amplimodes\",\"read_back_equal\":{equal}}}", antza_cert::esc(out), m.modes.len())
        }
    };
    // U5: the modes animated, frames from the engine (the window only places the atoms it is given)
    // N92: the modes for the labels (ecosystem/data/analyses/2026-11-29_labels_design.md): the supercell's atoms in
    // Cartesian coordinates (the parent's frame, a along x, b in the xy plane: diff-ref-struct's), each irrep's fields
    if let Some(out) = extras.modes_json {
        let ac = irreps::Action::new(&parent, d.supercell)?;
        let a = ac.frame;
        let cart = |x: &[f64; 3]| -> [f64; 3] { std::array::from_fn(|i| (0..3).map(|j| a[i][j] * x[j]).sum()) };
        let v3 = |v: &[f64; 3]| format!("[{:.8},{:.8},{:.8}]", v[0], v[1], v[2]);
        let atoms: Vec<String> = ac.atoms.iter().map(|(x, o)| format!("{{\"xyz\":{},\"element\":\"{}\",\"orbit\":{o}}}", v3(&cart(x)), antza_cert::esc(&parent.atoms[*o].species))).collect();
        let irr: Vec<String> = d.irreps.iter().map(|ir| {
            let fields: Vec<String> = ir.orbits.iter().flat_map(|ob| ob.fields.iter()).map(|f| format!("[{}]", f.iter().map(v3).collect::<Vec<_>>().join(","))).collect();
            format!("{{\"name\":\"{}\",\"star\":[{}],\"dimension\":{},\"amplitude\":{:.6},\"fields\":[{}]}}", antza_cert::esc(&ir.name),
                ir.star.iter().map(v3).collect::<Vec<_>>().join(","), ir.dimension, ir.amplitude, fields.join(","))
        }).collect();
        let lat_cart: Vec<String> = (0..3).map(|j| v3(&cart(&std::array::from_fn(|i| if i == j { 1.0 } else { 0.0 })))).collect();
        // what SMODES needs (crates/cli/src/smodes.rs): its setting, the origin shift to it, each orbit's letter and x, y, z
        let smodes_json = match smodes::sites(&parent) {
            Ok((hall, s, sites)) => format!("{{\"hall\":\"{}\",\"number\":{},\"shift\":{},\"cell\":[{:.6},{:.6},{:.6},{:.6},{:.6},{:.6}],\"sites\":[{}]}}",
                antza_cert::esc(hall), node.0, v3(&s), len(la[0]), len(la[1]), len(la[2]), ang(la[1], la[2]), ang(la[0], la[2]), ang(la[0], la[1]),
                sites.iter().map(|x| format!("{{\"element\":\"{}\",\"letter\":\"{}\",\"xyz\":{}}}", antza_cert::esc(&x.element), x.letter, v3(&x.xyz))).collect::<Vec<_>>().join(",")),
            Err(e) => format!("{{\"error\":\"{}\"}}", antza_cert::esc(&e)),
        };
        let text = format!("{{\"format\":\"antza-modes/1\",\"file\":\"{}\",\"parent_hall\":\"{}\",\"parent_cell\":[{}],\"supercell\":{},\"smodes\":{smodes_json},\"atoms\":[{}],\"irreps\":[{}]}}",
            antza_cert::esc(path), antza_cert::esc(setting.hall), lat_cart.join(","), d.supercell, atoms.join(","), irr.join(","));
        crate::sink::write(out, text).map_err(|e| format!("{out}: {e}"))?;
    }
    let anim_json = if extras.frames {
        let an = irreps::animation(&parent, &d, &labels, 16)?;
        let mut names: Vec<String> = Vec::new();
        let sp: Vec<i32> = an.atoms.iter().map(|(_, o)| {
            let el: String = parent.atoms[*o].species.chars().take_while(|c| c.is_ascii_alphabetic()).collect();
            names.iter().position(|n| *n == el).unwrap_or_else(|| { names.push(el); names.len() - 1 }) as i32
        }).collect();
        let pos: Vec<[f64; 3]> = an.atoms.iter().map(|(x, _)| *x).collect();
        let p3 = |v: &[f64; 3]| format!("[{:.4},{:.4},{:.4}]", v[0], v[1], v[2]);
        let rows: Vec<String> = an.irreps.iter().map(|(l, g, big, fr)| format!("{{\"label\":\"{}\",\"gain\":\"×{g:.2}\",\"largest\":\"{big:.4} Å\",\"frames\":[{}]}}",
            antza_cert::esc(l), fr.iter().map(|f| format!("[{}]", f.iter().map(p3).collect::<Vec<_>>().join(","))).collect::<Vec<_>>().join(","))).collect();
        format!("{{\"format\":\"antza-scene/1\",{},\"irreps\":[{}]}}", scene_parts(&an.lat, &pos, &sp, &names), rows.join(","))
    } else {
        "null".to_string()
    };
    let irr: Vec<String> = d.irreps.iter().zip(&labels).map(|(ir, lb)| {
        let gamma = ir.star.len() == 1 && ir.star[0].iter().all(|x| x.abs() < 1e-9);
        format!("{{\"name\":\"{}\",{},\"gamma\":{gamma},\"dimension\":{},\"modes\":{},\"amplitude\":{}}}", antza_cert::esc(&ir.name), label_json(lb), ir.dimension, ir.modes, f6(ir.amplitude))
    }).collect();
    // D22: a given parent, checked against the loop's (the same setting; each of the loop's sites on an orbit of the
    // given parent's, same element, within 0.02), decomposed with the loop's (P, p)
    let given_json = match given {
        None => "null".to_string(),
        Some(gf) => {
            let gp = md::from_cif(&crate::sink::read_to_string(gf).map_err(|e| format!("{gf}: {e}"))?).map_err(|e| format!("{gf}: {e}"))?;
            let gh = gp.group.setting.as_ref().map(|x| x.hall_number).unwrap_or(0);
            if gh != setting.hall_number {
                return Err(format!("the given parent is in setting {gh}, the loop's in {}", setting.hall_number));
            }
            let el = |s: &str| s.chars().take_while(|c| c.is_ascii_alphabetic()).collect::<String>().to_ascii_lowercase();
            let mut far: f64 = 0.0;
            for at in &parent.atoms {
                let mut best = f64::MAX;
                for gt in gp.atoms.iter().filter(|g| el(&g.species) == el(&at.species)) {
                    for op in &gp.group.ops {
                        for ce in &gp.group.centring {
                            let d = (0..3).map(|i| {
                                let v = (0..3).map(|j| op.r[i][j] as f64 * gt.position[j]).sum::<f64>() + (op.t[i] + ce[i]) as f64 / drs::symop::DEN as f64 - at.position[i];
                                (v - v.round()).abs()
                            }).fold(0.0, f64::max);
                            best = best.min(d);
                        }
                    }
                }
                far = far.max(best);
            }
            if far > 0.02 {
                return Err(format!("the given parent's sites are {far:.4} (fractional) from the loop's orbits: another origin or another structure"));
            }
            let dg = md::decompose(&gp, &distorted, &p_ex, p_ex_o)?;
            let lg = irreps::label_all(&gp, &dg)?;
            let rows: Vec<String> = dg.irreps.iter().zip(&lg).map(|(ir, lb)| format!("{{\"label\":{},\"modes\":{},\"amplitude\":{}}}",
                lb.label.as_ref().map(|x| format!("\"{x}\"")).unwrap_or("null".into()), ir.modes, f6(ir.amplitude))).collect();
            format!("{{\"file\":\"{}\",\"a\":{:.6},\"largest_site_difference\":{far:.4},\"global\":{},\"irreps\":[{}]}}", antza_cert::esc(gf), gp.cell.a, f6(dg.global), rows.join(","))
        }
    };
    let path_ids: Vec<String> = { let mut v = vec![ti]; let mut k = ti; while let Some(pk) = run.nodes[k].2 { v.push(pk); k = pk; } v.reverse(); v.iter().map(|i| format!("\"{} ({})\"", run.nodes[*i].1, i)).collect() };
    let pstr: Vec<String> = (0..3).map(|j| (0..3).map(|i| antza_group::fraction((p_ex[i][j] * 24.0).round() as i64, 24)).collect::<Vec<_>>().join(",")).collect();
    Ok(format!("{{\"format\":\"antza-loop/1\",\"file\":\"{}\",\"target\":{{\"node\":{ti},\"number\":{},\"hm\":\"{}\",\"bound_from_start\":{:.4},\"asked\":{},\"note\":{}}},\"path\":[{}],\"parent\":{{\"hall\":\"{}\",\"a\":{:.6},\"b\":{:.6},\"c\":{:.6},\"atoms\":{},\"cif\":\"{}\"}},\"P_columns\":[{}],\"origin\":[{},{},{}],\"origin_free\":[{},{},{}],\"distorted_reading\":{},\"supercell\":{},\"global\":{},\"largest\":{},\"translation\":[{},{},{}],\"residual\":{:.3e},\"given_parent\":{given_json},\"domain_states\":{domains},\"tilts\":{tilts_json},\"folding\":{folding_json},\"modes_file\":{modes_json},\"animation\":{anim_json},\"irreps\":[\n{}\n]}}",
        antza_cert::esc(path), node.0, antza_cert::esc(&node.1), node.7, target.map(|x| x.to_string()).unwrap_or("null".into()), if by_candidate { format!("\"the candidate of type {} averages to a structure of type {} (its group higher by accident): decomposed against the group it has\"", target.unwrap_or(0), node.0) } else { "null".to_string() }, path_ids.join(","), antza_cert::esc(setting.hall), len(la[0]), len(la[1]), len(la[2]), kept.len(), antza_cert::esc(&cif).replace('\n', "\\n"),
        pstr.iter().map(|x| format!("\"{x}\"")).collect::<Vec<_>>().join(","), f6(p_ex_o[0]), f6(p_ex_o[1]), f6(p_ex_o[2]), f6(origin_free[0]), f6(origin_free[1]), f6(origin_free[2]), distorted_note.as_ref().map(|x| format!("\"{}\"", antza_cert::esc(x))).unwrap_or("null".into()), d.supercell, f6(d.global), f6(d.largest), f6(d.translation[0]), f6(d.translation[1]), f6(d.translation[2]), d.residual, irr.join(",\n")))
}

/// The normaliser N of H in G for the folding (N50): G's operators, H's, N's elements in H's frame (identity first)
/// and, for each, the operator of G and the parent translation t it comes from (`fold_card`'s comment).
type NormIn = (Vec<Op>, Vec<Op>, Vec<Op>, std::collections::HashMap<Op, (Op, [i64; 3])>);

fn normaliser_in(parent: &drs::mode_decomposition::Structure, dist: &drs::mode_decomposition::Structure, p: &[[f64; 3]; 3], o: [f64; 3]) -> Result<NormIn, String> {
    use antza_group::transform::Tr;
    use std::collections::{HashMap, HashSet};
    let g_ops = drs_ops(&parent.group);
    let h_ops = drs_ops(&dist.group);
    let exact = |x: f64, n: f64| -> Result<i64, String> {
        let v = x * n;
        if (v - v.round()).abs() > 1e-6 { Err(format!("{x} is not a multiple of 1/{n}")) } else { Ok(v.round() as i64) }
    };
    let mut m = [[0i64; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            m[i][j] = exact(p[i][j], 72.0)?;
        }
    }
    let q = Tr { m, d: 72, u: [exact(o[0], 24.0)?, exact(o[1], 24.0)?, exact(o[2], 24.0)?] };
    let g0 = q.m.iter().flatten().fold(q.d, |a, &x| gcd_i(a, x));
    let q = Tr { m: q.m.map(|r| r.map(|x| x / g0)), d: q.d / g0, u: q.u };
    // G modulo H's lattice: each operator of G times the parent's translations t in [0, n)³, n the least with n·P⁻¹
    // integral (when P⁻¹ is not integral, a translation of the parent that is not one of H's gives another domain);
    // t is kept apart because the operators reduce their translations modulo the cell
    let qi = q.inverse().ok_or("the basis is singular")?;
    let mut n: i64 = 1;
    for x in qi.m.iter().flatten() {
        let dd = qi.d / gcd_i(qi.d, *x);
        n = n / gcd_i(n, dd) * dd;
    }
    let hset: HashSet<Op> = h_ops.iter().copied().collect();
    let mut n_of: HashMap<Op, (Op, [i64; 3])> = HashMap::new();
    for t in (0..n * n * n).map(|i| [i / (n * n), (i / n) % n, i % n]) {
        // {I|t} in H's frame is {I|P⁻¹t}, in seventy-seconds
        let v: Vec<i64> = (0..3).map(|i| (0..3).map(|k| qi.m[i][k] * t[k]).sum::<i64>() * 72).collect();
        if v.iter().any(|x| x % qi.d != 0) {
            return Err(format!("the translation {t:?} of the parent is not in seventy-seconds of H's cell"));
        }
        let tr = Op::new([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 1, 2].map(|i| (v[i] / qi.d) as i32));
        for g in &g_ops {
            if let Some(gd) = q.conj(g).map(|x| tr.mul(&x)) {
                if n_of.contains_key(&gd) {
                    continue;
                }
                let left: HashSet<Op> = h_ops.iter().map(|h| gd.mul(h)).collect();
                let right: HashSet<Op> = h_ops.iter().map(|h| h.mul(&gd)).collect();
                if left == right {
                    n_of.insert(gd, (*g, t));
                }
            }
        }
    }
    if !hset.iter().all(|h| n_of.contains_key(h)) {
        return Err("H is not inside G through the basis and origin given".into());
    }
    let mut n_list: Vec<Op> = n_of.keys().copied().collect();
    n_list.sort();
    if let Some(i) = n_list.iter().position(|x| *x == Op::one()) {
        n_list.swap(0, i);
    }
    Ok((g_ops, h_ops, n_list, n_of))
}

/// R7 (N50, G7): the folding on many amplitude sets at once. N's coset representatives r act on the amplitudes as
/// matrices M_r = ⟨b_i, D(g_r) b_j⟩ over the modes b (diff-ref-struct's fields, orthonormal in (1/N)Σu·v), D the action
/// of G/nZ³ on the supercell (`irreps::Action`). Three checks before any set is drawn: each M_r orthogonal; the matrices
/// an action of N/H (M_r M_s = M_c, c the coset of rs; every generator of H the identity); and M_r applied to the
/// structure's own amplitudes equal to diff-ref-struct's decomposition in the moved frame (`fold_card`'s sets), which
/// fixes whether the moved amplitudes are M_r a or M_rᵀ a. Then COUNT sets a, each drawn in the fixed space of a random
/// subgroup K of N/H (generated by 0 to 3 coset representatives drawn at random, the average over K of a random
/// vector), so that stabilisers of every size occur: the images y_r, the stabiliser {r : y_r = a} and the k distinct
/// images (to 10⁻⁹ of |a|); T12 on each (k times the stabiliser's cosets is |N : H|, the stabiliser closed). Each
/// distinct stabiliser S (with H) is written as a subgroup certificate of N of index k, for `antzalean certs`.
fn fold_sets(parent: &drs::mode_decomposition::Structure, dist: &drs::mode_decomposition::Structure, p: &[[f64; 3]; 3], o: [f64; 3],
             count: usize, mut seed: u64, name: &str) -> Result<String, String> {
    use drs::mode_decomposition as md;
    use std::collections::{BTreeMap, BTreeSet, HashMap};
    let (_, h_ops, n_list, n_of) = normaliser_in(parent, dist, p, o)?;
    let reps = antza_group::coset_reps(&n_list, &h_ops);
    let c = reps.len();
    let mut coset: HashMap<Op, usize> = HashMap::new();
    for (i, r) in reps.iter().enumerate() {
        for h in &h_ops {
            coset.insert(r.mul(h), i);
        }
    }
    if coset.len() != n_list.len() {
        return Err("the cosets of H do not partition N".into());
    }
    let table: Vec<Vec<usize>> = reps.iter().map(|r| reps.iter().map(|s| coset[&r.mul(s)]).collect()).collect();
    let d = md::decompose(parent, dist, p, o)?;
    let fields: Vec<&Vec<[f64; 3]>> = d.irreps.iter().flat_map(|ir| ir.orbits.iter().flat_map(|ob| ob.fields.iter())).collect();
    let a0: Vec<f64> = d.irreps.iter().flat_map(|ir| ir.orbits.iter().flat_map(|ob| ob.modes.iter().map(|m| m.amplitude))).collect();
    let m = fields.len();
    let ac = irreps::Action::new(parent, d.supercell)?;
    let nu = d.supercell as i64 * 24;
    let ip = |x: &[[f64; 3]], y: &[[f64; 3]]| x.iter().zip(y).map(|(p, q)| p[0] * q[0] + p[1] * q[1] + p[2] * q[2]).sum::<f64>() / d.primitive_cells;
    let matrix = |g: &Op, t: [i64; 3]| -> Result<Vec<Vec<f64>>, String> {
        if g.t.iter().any(|x| x % 3 != 0) {
            return Err(format!("the operator {g:?} has a translation off diff-ref-struct's grid of 1/24"));
        }
        let t24: [i64; 3] = std::array::from_fn(|k| (g.t[k] as i64 / 3 + 24 * t[k]).rem_euclid(nu));
        let gi = *ac.index.get(&(g.r, t24)).ok_or(format!("the operator {g:?} is not in the supercell's group"))?;
        let moved: Vec<Vec<[f64; 3]>> = fields.iter().map(|f| ac.act(gi, f)).collect();
        Ok((0..m).map(|i| (0..m).map(|j| ip(fields[i], &moved[j])).collect()).collect())
    };
    let mats: Vec<Vec<Vec<f64>>> = reps.iter().map(|r| { let (g, t) = n_of[r]; matrix(&g, t) }).collect::<Result<_, _>>()?;
    let mul = |a: &Vec<Vec<f64>>, b: &Vec<Vec<f64>>| -> Vec<Vec<f64>> { (0..m).map(|i| (0..m).map(|j| (0..m).map(|k| a[i][k] * b[k][j]).sum()).collect()).collect() };
    let diff = |a: &Vec<Vec<f64>>, b: &Vec<Vec<f64>>| a.iter().flatten().zip(b.iter().flatten()).map(|(x, y)| (x - y).abs()).fold(0.0, f64::max);
    let eye: Vec<Vec<f64>> = (0..m).map(|i| (0..m).map(|j| if i == j { 1.0 } else { 0.0 }).collect()).collect();
    let tr = |a: &Vec<Vec<f64>>| -> Vec<Vec<f64>> { (0..m).map(|i| (0..m).map(|j| a[j][i]).collect()).collect() };
    let orth = mats.iter().map(|a| diff(&mul(a, &tr(a)), &eye)).fold(0.0, f64::max);
    let mut homo: f64 = 0.0;
    for r in 0..c {
        for s in 0..c {
            homo = homo.max(diff(&mul(&mats[r], &mats[s]), &mats[table[r][s]]));
        }
    }
    let mut h_triv: f64 = 0.0;
    for h in antza_group::generators(&h_ops) {
        let (g, t) = n_of[&h];
        h_triv = h_triv.max(diff(&matrix(&g, t)?, &eye));
    }
    // the decomposition in each moved frame (as `fold_card`), against M a₀ and Mᵀ a₀
    let (mut res_m, mut res_t) = (0.0f64, 0.0f64);
    for (r, a) in reps.iter().zip(&mats) {
        let (g, t) = n_of[r];
        let rf = g.r.map(|row| row.map(|x| x as f64));
        let pp: [[f64; 3]; 3] = std::array::from_fn(|i| std::array::from_fn(|j| (0..3).map(|k| rf[i][k] * p[k][j]).sum()));
        let oo: [f64; 3] = std::array::from_fn(|i| (0..3).map(|k| rf[i][k] * o[k]).sum::<f64>() + g.t[i] as f64 / 72.0 + t[i] as f64);
        let dr = md::decompose(parent, dist, &pp, oo)?;
        let set: Vec<f64> = dr.irreps.iter().flat_map(|ir| ir.orbits.iter().flat_map(|ob| ob.modes.iter().map(|x| x.amplitude))).collect();
        if set.len() != m {
            return Err("a moved decomposition has another number of modes".into());
        }
        for i in 0..m {
            let ym: f64 = (0..m).map(|j| a[i][j] * a0[j]).sum();
            let yt: f64 = (0..m).map(|j| a[j][i] * a0[j]).sum();
            res_m = res_m.max((ym - set[i]).abs());
            res_t = res_t.max((yt - set[i]).abs());
        }
    }
    let transpose = if res_m < 1e-6 { false } else if res_t < 1e-6 { true } else {
        return Err(format!("the matrices do not reproduce the moved decompositions (M a: {res_m:.2e}, Mᵀ a: {res_t:.2e})"));
    };
    if orth > 1e-9 || homo > 1e-9 || h_triv > 1e-9 {
        return Err(format!("the matrices are no action of N/H (orthogonality {orth:.2e}, products {homo:.2e}, H {h_triv:.2e})"));
    }
    let act: Vec<Vec<Vec<f64>>> = if transpose { mats.iter().map(&tr).collect() } else { mats.clone() };
    let mut rnd = || -> f64 {
        seed ^= seed >> 12;
        seed ^= seed << 25;
        seed ^= seed >> 27;
        (seed.wrapping_mul(0x2545F4914F6CDD1D) >> 11) as f64 / (1u64 << 52) as f64 - 1.0
    };
    let mut hist: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut stabs: BTreeSet<Vec<usize>> = BTreeSet::new();
    let mut failures = 0usize;
    let mut drawn = 0usize;
    while drawn < count {
        // K generated by 0 to 3 coset representatives drawn at random (0: K trivial, a generic set)
        let mut k_set: Vec<usize> = vec![0];
        let ngen = (((rnd() + 1.0) * 2.0) as usize).min(3);
        for _ in 0..ngen {
            if c > 1 {
                let i = 1 + ((((rnd() + 1.0) / 2.0) * (c - 1) as f64) as usize).min(c - 2);
                if !k_set.contains(&i) {
                    k_set.push(i);
                }
            }
        }
        loop {
            let mut grew = false;
            for x in k_set.clone() {
                for y in k_set.clone() {
                    let z = table[x][y];
                    if !k_set.contains(&z) {
                        k_set.push(z);
                        grew = true;
                    }
                }
            }
            if !grew {
                break;
            }
        }
        let x: Vec<f64> = (0..m).map(|_| rnd()).collect();
        let a: Vec<f64> = (0..m).map(|i| k_set.iter().map(|&k| (0..m).map(|j| act[k][i][j] * x[j]).sum::<f64>()).sum::<f64>() / k_set.len() as f64).collect();
        let na = a.iter().map(|v| v * v).sum::<f64>().sqrt();
        if na < 1e-6 {
            continue;
        }
        drawn += 1;
        let tol = 1e-9 * na.max(1.0);
        let ys: Vec<Vec<f64>> = act.iter().map(|g| (0..m).map(|i| (0..m).map(|j| g[i][j] * a[j]).sum()).collect()).collect();
        let close = |u: &[f64], v: &[f64]| u.iter().zip(v).all(|(p, q)| (p - q).abs() < tol);
        let stab: Vec<usize> = (0..c).filter(|&r| close(&ys[r], &a)).collect();
        let mut classes: Vec<usize> = Vec::new();
        for r in 0..c {
            if !classes.iter().any(|&q| close(&ys[q], &ys[r])) {
                classes.push(r);
            }
        }
        let closed = stab.iter().all(|&x| stab.iter().all(|&y| stab.contains(&table[x][y])));
        if classes.len() * stab.len() != c || !closed {
            failures += 1;
        }
        *hist.entry((classes.len(), stab.len())).or_insert(0) += 1;
        stabs.insert(stab);
    }
    let n_gens = antza_group::generators(&n_list);
    let num = |sg: &drs::spacegroup::SpaceGroup| sg.setting.as_ref().map(|x| x.number).unwrap_or(0);
    let mut certs = Vec::new();
    for st in &stabs {
        let mut gens = antza_group::generators(&h_ops);
        gens.extend(st.iter().map(|&i| reps[i]));
        let s_list = antza_group::closure(&gens, 100_000)?.0;
        if s_list.len() != st.len() * h_ops.len() {
            return Err("a stabiliser's closure is not its cosets times H".into());
        }
        let s_gens = antza_group::generators(&s_list);
        let side_n = antza_cert::Side { hall_number: 0, number: num(&dist.group), hm: "", hall: "", gens: &n_gens };
        let side_s = antza_cert::Side { hall_number: 0, number: num(&dist.group), hm: "", hall: "", gens: &s_gens };
        certs.push(subgroup(&side_n, &side_s, c / st.len(), Kind::T, PROVENANCE));
    }
    let hist_rows: Vec<String> = hist.iter().map(|((k, s), n)| format!("{{\"sets\":{k},\"stabiliser_cosets\":{s},\"count\":{n}}}")).collect();
    Ok(format!("{{\"format\":\"antza-folding-sets/1\",\"case\":\"{}\",\"normaliser_order\":{},\"cosets\":{c},\"modes\":{m},\"moved_amplitudes\":\"{}\",\"orthogonality\":{orth:.2e},\"products\":{homo:.2e},\"h_identity\":{h_triv:.2e},\"decomposition\":{:.2e},\"count\":{count},\"failures\":{failures},\"histogram\":[{}],\"stabilisers\":{},\"certificates\":[\n{}\n]}}",
        antza_cert::esc(name), n_list.len(), if transpose { "M^T a" } else { "M a" }, if transpose { res_t } else { res_m }, hist_rows.join(","), stabs.len(), certs.join(",\n")))
}

/// R7 (N50): the folding. G and H are the groups the two structures declare (diff-ref-struct's, in their settings);
/// each element g of G is written in the distorted basis by the exact transformation (P in seventy-seconds, the origin
/// in twenty-fourths) and kept when integral there and gH = Hg: the normaliser N of H in G. One representative per
/// coset of H in N (`coset_reps`, N49). For each, the distortion moved by g, decomposed by diff-ref-struct's
/// decomposition with the basis R·P and the origin R·p + t (moving the structure by {R|t} is that change of frame).
/// Equal amplitude sets (mode by mode, to 10⁻⁶ Å) are grouped. T12: the number k of distinct sets times the
/// stabiliser's order is |N|; the stabiliser S, a subgroup of N of index k, is written as a subgroup certificate.
fn fold_card(parent: &drs::mode_decomposition::Structure, dist: &drs::mode_decomposition::Structure, p: &[[f64; 3]; 3], o: [f64; 3],
             pname: &str, dname: &str, basis: &str) -> Result<String, String> {
    use drs::mode_decomposition as md;
    let (g_ops, h_ops, n_list, n_of) = normaliser_in(parent, dist, p, o)?;
    let reps = antza_group::coset_reps(&n_list, &h_ops);
    let mut sets: Vec<(String, Vec<f64>)> = Vec::new();
    for r in &reps {
        let (g, t) = n_of[r];
        let rf = g.r.map(|row| row.map(|x| x as f64));
        let mut pp = [[0.0f64; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                pp[i][j] = (0..3).map(|k| rf[i][k] * p[k][j]).sum();
            }
        }
        let oo: [f64; 3] = [0, 1, 2].map(|i| (0..3).map(|k| rf[i][k] * o[k]).sum::<f64>() + g.t[i] as f64 / 72.0 + t[i] as f64);
        let d = md::decompose(parent, dist, &pp, oo)?;
        let names: Vec<String> = d.irreps.iter().map(|ir| format!("{}:{}", ir.name, ir.modes)).collect();
        let amps: Vec<f64> = d.irreps.iter().flat_map(|ir| ir.orbits.iter().flat_map(|ob| ob.modes.iter().map(|x| x.amplitude))).collect();
        sets.push((names.join(" "), amps));
    }
    let same = |a: &(String, Vec<f64>), b: &(String, Vec<f64>)| a.0 == b.0 && a.1.len() == b.1.len() && a.1.iter().zip(&b.1).all(|(x, y)| (x - y).abs() < 1e-6);
    let mut classes: Vec<usize> = Vec::new();
    for i in 0..sets.len() {
        if !classes.iter().any(|&c| same(&sets[c], &sets[i])) {
            classes.push(i);
        }
    }
    let k = classes.len();
    let mut s_gens: Vec<Op> = antza_group::generators(&h_ops);
    for (i, r) in reps.iter().enumerate() {
        if i > 0 && same(&sets[0], &sets[i]) {
            s_gens.push(*r);
        }
    }
    let s_list = antza_group::closure(&s_gens, 100_000)?.0;
    let ok = s_list.len() * k == n_list.len();
    let n_gens = antza_group::generators(&n_list);
    let s_gens2 = antza_group::generators(&s_list);
    let num = |sg: &drs::spacegroup::SpaceGroup| sg.setting.as_ref().map(|x| x.number).unwrap_or(0);
    let side_n = antza_cert::Side { hall_number: 0, number: num(&dist.group), hm: "", hall: "", gens: &n_gens };
    let side_s = antza_cert::Side { hall_number: 0, number: num(&dist.group), hm: "", hall: "", gens: &s_gens2 };
    let cert = subgroup(&side_n, &side_s, k, Kind::T, PROVENANCE);
    let set_rows: Vec<String> = classes.iter().map(|&c| format!("[{}]", sets[c].1.iter().map(|x| format!("{x:.6}")).collect::<Vec<_>>().join(","))).collect();
    Ok(format!("{{\"format\":\"antza-folding/1\",\"parent\":\"{}\",\"distorted\":\"{}\",\"basis\":\"{}\",\"G\":{{\"number\":{},\"operators\":{}}},\"H\":{{\"number\":{},\"operators\":{}}},\"normaliser_order\":{},\"cosets_of_H_in_N\":{},\"distinct_amplitude_sets\":{k},\"stabiliser_order\":{},\"t12\":{ok},\"irreps\":\"{}\",\"sets\":[\n{}\n],\"certificates\":[\n{cert}\n]}}",
        antza_cert::esc(pname), antza_cert::esc(dname), antza_cert::esc(basis), num(&parent.group), g_ops.len(), num(&dist.group), h_ops.len(),
        n_list.len(), reps.len(), s_list.len(), antza_cert::esc(&sets[0].0), set_rows.join(",\n")))
}

/// An irrep's label, characters and copies as JSON fields (N52).
fn label_json(lb: &irreps::Labelled) -> String {
    format!("\"label\":{},\"label_why\":{},\"characters\":[{}],\"copies\":{}",
        lb.label.as_ref().map(|x| format!("\"{x}\"")).unwrap_or("null".into()),
        lb.why.as_ref().map(|x| format!("\"{}\"", antza_cert::esc(x))).unwrap_or("null".into()),
        lb.characters.iter().map(|c| format!("{c:.6}")).collect::<Vec<_>>().join(","), lb.copies)
}

fn gcd_i(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd_i(b, a % b) }
}

/// `antza subgroup-case`: see the subcommand's comment.
fn subgroup_case(args: &[String]) -> Result<String, String> {
    use antza_group::transform::{unit_translations, Tr};
    use drs::mode_decomposition as md;
    use std::collections::HashSet;
    let pf = args.get(1).cloned().unwrap_or_default();
    let number: u16 = args.get(2).and_then(|x| x.parse().ok()).ok_or("the subgroup's type number")?;
    let basis = args.get(3).cloned().ok_or("the basis")?;
    let o: [f64; 3] = [4, 5, 6].map(|i| args.get(i).and_then(|x| x.parse().ok()).unwrap_or(0.0));
    let mut seed: u64 = args.get(7).and_then(|x| x.parse().ok()).unwrap_or(20261126);
    let amp: f64 = args.get(8).and_then(|x| x.parse().ok()).unwrap_or(0.01);
    let out_cif = args.get(9).cloned();
    let parent = md::from_cif(&crate::sink::read_to_string(&pf).map_err(|e| format!("{pf}: {e}"))?)?;
    let g_ops = drs_ops(&parent.group);
    let gset: HashSet<Op> = g_ops.iter().copied().collect();
    let p = md::parse_basis(&basis)?;
    let exact = |x: f64, n: f64| -> Result<i64, String> {
        let v = x * n;
        if (v - v.round()).abs() > 1e-6 { Err(format!("{x} is not a multiple of 1/{n}")) } else { Ok(v.round() as i64) }
    };
    let mut m = [[0i64; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            m[i][j] = exact(p[i][j], 72.0)?;
        }
    }
    let u = [exact(o[0], 24.0)?, exact(o[1], 24.0)?, exact(o[2], 24.0)?];
    // P as m/d with the common factor taken out, so that inverting and conjugating stay far from overflow
    let reduce = |t: Tr| -> Tr {
        let g = t.m.iter().flatten().fold(t.d, |a, &x| gcd_i(a, x));
        let g = if g == 0 { 1 } else { g };
        Tr { m: t.m.map(|r| r.map(|x| x / g)), d: t.d / g, u: t.u }
    };
    let q = reduce(Tr { m, d: 72, u });
    let qi = q.inverse().ok_or("the basis is singular")?;
    // the setting: every operator and lattice translation of H, carried into the parent's frame, in G
    let gs = load();
    let setting = gs.iter().filter(|g| g.number == number).find(|g| {
        g.ops.iter().chain(unit_translations().iter()).all(|h| qi.conj(h).map_or(false, |x| gset.contains(&x)))
    }).ok_or(format!("no setting of type {number} lies in the parent's group through this basis and origin"))?;
    // the common supercell: n times the parent's cell, n·P⁻¹ integral (P⁻¹ = qi.m / qi.d)
    let mut n: i64 = 1;
    for row in &qi.m {
        for &x in row {
            n = n / gcd_i(n, qi.d / gcd_i(qi.d, x)) * (qi.d / gcd_i(qi.d, x));
        }
    }
    if 72 % n != 0 {
        return Err(format!("the supercell factor {n} does not divide 72"));
    }
    let s_tr = Tr { m: [[n, 0, 0], [0, n, 0], [0, 0, n]], d: 1, u: [0, 0, 0] };
    // H's frame → the supercell's: x_s = (P x_H + p) / n
    if u.iter().any(|x| x % n != 0) {
        return Err("the origin is not in twenty-fourths of the supercell".into());
    }
    let t_hs = reduce(Tr { m: q.m, d: q.d * n, u: u.map(|x| x / n) });
    let ti = t_hs.inverse().ok_or("singular")?;
    let mut g_gens: Vec<Op> = Vec::new();
    for g in g_ops.iter().chain(unit_translations().iter()) {
        g_gens.push(s_tr.conj(g).ok_or("a parent operator is not in seventy-seconds of the supercell")?);
    }
    let mut h_gens: Vec<Op> = Vec::new();
    for h in setting.gens.iter().chain(unit_translations().iter()) {
        h_gens.push(ti.conj(h).ok_or(format!("an operator of H ({:?}, setting {}) is not in seventy-seconds of the supercell (n = {n}, P = {:?}/{})", h.ints(), setting.hall, q.m, q.d))?);
    }
    let gs_list = antza_group::closure(&g_gens, 200_000)?.0;
    let hs_list = antza_group::closure(&h_gens, 200_000)?.0;
    let gs_set: HashSet<Op> = gs_list.iter().copied().collect();
    if !hs_list.iter().all(|x| gs_set.contains(x)) {
        return Err("H is not inside G in the supercell".into());
    }
    let reps = antza_group::coset_reps(&gs_list, &hs_list);
    let item = format!("{{\"number\":{number},\"kind\":\"isotropy\",\"class\":0,\"index\":{},\"states\":{},\"G\":{},\"H\":{},\"reps\":{}}}",
        reps.len(), reps.len(), ops_json(&antza_group::generators(&gs_list)), ops_json(&antza_group::generators(&hs_list)), ops_json(&reps));
    // the structure in H
    let mut written = String::from("null");
    if let Some(path) = out_cif {
        let mut rnd = || -> f64 {
            seed ^= seed >> 12;
            seed ^= seed << 25;
            seed ^= seed >> 27;
            (seed.wrapping_mul(0x2545F4914F6CDD1D) >> 11) as f64 / (1u64 << 52) as f64 - 1.0
        };
        let wrap = |v: f64| { let w = v - v.floor(); if w > 1.0 - 1e-9 { 0.0 } else { w } };
        let near = |a: &[f64; 3], b: &[f64; 3]| (0..3).all(|i| { let d = a[i] - b[i]; (d - d.round()).abs() < 1e-6 });
        // the parent's atoms in its conventional cell
        let mut cell_atoms: Vec<([f64; 3], String)> = Vec::new();
        for at in &parent.atoms {
            for g in &g_ops {
                let y = [0, 1, 2].map(|i| wrap((0..3).map(|j| g.r[i][j] as f64 * at.position[j]).sum::<f64>() + g.t[i] as f64 / 72.0));
                if !cell_atoms.iter().any(|(z, sp)| *sp == at.species && near(z, &y)) {
                    cell_atoms.push((y, at.species.clone()));
                }
            }
        }
        // in the supercell
        let nf = n as f64;
        let mut sc: Vec<([f64; 3], String)> = Vec::new();
        for (x, sp) in &cell_atoms {
            for a in 0..n {
                for b in 0..n {
                    for c in 0..n {
                        sc.push(([(x[0] + a as f64) / nf, (x[1] + b as f64) / nf, (x[2] + c as f64) / nf], sp.clone()));
                    }
                }
            }
        }
        // a random move, averaged over H in the supercell (the Reynolds projector): H-symmetric
        let d0: Vec<[f64; 3]> = sc.iter().map(|_| [rnd() * amp, rnd() * amp, rnd() * amp]).collect();
        let mut acc = vec![[0.0f64; 3]; sc.len()];
        for h in &hs_list {
            for (j, (x, sp)) in sc.iter().enumerate() {
                let y = [0, 1, 2].map(|i| wrap((0..3).map(|k| h.r[i][k] as f64 * x[k]).sum::<f64>() + h.t[i] as f64 / 72.0));
                let k = sc.iter().position(|(z, s2)| s2 == sp && near(z, &y)).ok_or("an atom's image under H is not an atom")?;
                for i in 0..3 {
                    acc[k][i] += (0..3).map(|l| h.r[i][l] as f64 * d0[j][l]).sum::<f64>();
                }
            }
        }
        let hn = hs_list.len() as f64;
        let moved: Vec<([f64; 3], String)> = sc.iter().zip(&acc).map(|((x, sp), a)| ([0, 1, 2].map(|i| x[i] + a[i] / hn), sp.clone())).collect();
        // into H's frame: x_H = P⁻¹ (n x_s − p)
        let pinv = {
            let det = p[0][0] * (p[1][1] * p[2][2] - p[1][2] * p[2][1]) - p[0][1] * (p[1][0] * p[2][2] - p[1][2] * p[2][0]) + p[0][2] * (p[1][0] * p[2][1] - p[1][1] * p[2][0]);
            let c = |i: usize, j: usize| p[(i + 1) % 3][(j + 1) % 3] * p[(i + 2) % 3][(j + 2) % 3] - p[(i + 1) % 3][(j + 2) % 3] * p[(i + 2) % 3][(j + 1) % 3];
            [0, 1, 2].map(|i| [0, 1, 2].map(|j| c(j, i) / det))
        };
        let mut hat: Vec<([f64; 3], String)> = Vec::new();
        for (x, sp) in &moved {
            let v = [0, 1, 2].map(|i| nf * x[i] - o[i]);
            let y = [0, 1, 2].map(|i| wrap((0..3).map(|j| pinv[i][j] * v[j]).sum::<f64>()));
            if !hat.iter().any(|(z, s2)| s2 == sp && near(z, &y)) {
                hat.push((y, sp.clone()));
            }
        }
        // one atom per orbit of H (its own setting)
        let mut reps_at: Vec<([f64; 3], String)> = Vec::new();
        let mut covered = vec![false; hat.len()];
        for j in 0..hat.len() {
            if covered[j] {
                continue;
            }
            reps_at.push(hat[j].clone());
            for h in &setting.ops {
                let y = [0, 1, 2].map(|i| wrap((0..3).map(|k| h.r[i][k] as f64 * hat[j].0[k]).sum::<f64>() + h.t[i] as f64 / 72.0));
                if let Some(k) = hat.iter().position(|(z, s2)| *s2 == hat[j].1 && near(z, &y)) {
                    covered[k] = true;
                }
            }
        }
        // H's cell: G_H = Pᵀ G_p P
        let c0 = &parent.cell;
        let (ca, cb, cg) = (c0.alpha.to_radians().cos(), c0.beta.to_radians().cos(), c0.gamma.to_radians().cos());
        let gp = [[c0.a * c0.a, c0.a * c0.b * cg, c0.a * c0.c * cb], [c0.a * c0.b * cg, c0.b * c0.b, c0.b * c0.c * ca], [c0.a * c0.c * cb, c0.b * c0.c * ca, c0.c * c0.c]];
        let gh = [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| (0..3).map(|l| p[k][i] * gp[k][l] * p[l][j]).sum::<f64>()).sum::<f64>()));
        let (a, b, c) = (gh[0][0].sqrt(), gh[1][1].sqrt(), gh[2][2].sqrt());
        let ang = |x: f64| x.clamp(-1.0, 1.0).acos().to_degrees();
        let mut cif = format!("# Generated by antza subgroup-case (R7, N50, I13): {pf}, type {number} ({}), basis {basis}, origin ({}, {}, {}), seed {}, amplitude {amp}\ndata_generated\n_space_group_name_Hall '{}'\n_space_group_name_H-M_alt '{}'\n_cell_length_a {a:.6}\n_cell_length_b {b:.6}\n_cell_length_c {c:.6}\n_cell_angle_alpha {:.6}\n_cell_angle_beta {:.6}\n_cell_angle_gamma {:.6}\nloop_\n_space_group_symop_operation_xyz\n",
            setting.hm, o[0], o[1], o[2], args.get(7).cloned().unwrap_or("20261126".into()), setting.hall, setting.hm, ang(gh[1][2] / (b * c)), ang(gh[0][2] / (a * c)), ang(gh[0][1] / (a * b)));
        for h in &setting.ops {
            cif.push_str(&format!("{}\n", antza_group::xyz(h).replace(' ', "")));
        }
        cif.push_str("loop_\n_atom_site_label\n_atom_site_type_symbol\n_atom_site_fract_x\n_atom_site_fract_y\n_atom_site_fract_z\n");
        for (k, (x, sp)) in reps_at.iter().enumerate() {
            cif.push_str(&format!("{sp}{} {sp} {:.8} {:.8} {:.8}\n", k + 1, x[0], x[1], x[2]));
        }
        crate::sink::write(&path, cif).map_err(|e| format!("{path}: {e}"))?;
        written = format!("{{\"cif\":\"{}\",\"atoms_in_cell\":{},\"orbits\":{}}}", antza_cert::esc(&path), hat.len(), reps_at.len());
    }
    Ok(format!("{{\"format\":\"antza-subgroup-case/1\",\"parent\":\"{}\",\"number\":{number},\"setting\":{{\"hall_number\":{},\"hm\":\"{}\",\"hall\":\"{}\"}},\"basis\":\"{}\",\"origin\":[{},{},{}],\"supercell\":{n},\"G_in_supercell\":{},\"H_in_supercell\":{},\"domain_states\":{},\"structure\":{written},\"items\":[\n{item}\n]}}",
        antza_cert::esc(&pf), setting.hall_number, antza_cert::esc(setting.hm), antza_cert::esc(setting.hall), antza_cert::esc(&basis), o[0], o[1], o[2],
        gs_list.len(), hs_list.len(), reps.len()))
}

/// What a captured call gives back (N121, N122): the exit code, the lines printed, and the files the command wrote.
pub struct Output {
    pub code: i32,
    pub stdout: String,
    pub stderr: String,
    pub written: Vec<(String, Vec<u8>)>,
}

/// The command called as a library (the Python package, the browser page): `files` are the paths its arguments name,
/// with their bytes; nothing is read from or written to the disk, and the output is returned, not printed.
pub fn run_captured(args: Vec<String>, files: Vec<(String, Vec<u8>)>) -> Output {
    sink::begin(files.into_iter().collect());
    let code = run(args);
    let cap = sink::end();
    let written = cap.written.iter().map(|p| (p.clone(), cap.files.get(p).cloned().unwrap_or_default())).collect();
    Output { code, stdout: cap.out, stderr: cap.err, written }
}

/// CrysFML's tables handed over from memory (D31: read at run time, never compiled in), for callers with no `data/`
/// folder beside an executable: the browser page fetches them, the Python package reads them from its own files.
pub fn provide_table(file: &str, text: String) {
    drs::provide_table(file, text);
}
