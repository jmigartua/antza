//! The minimal supergroups of a given structure, every embedding (roadmap R6, N30; PSEUDO's candidates).
//!
//! H is the structure's group, its operators in the structure's cell. Everything is written in a primitive basis of
//! H's translations, where H modulo its lattice is its point group and every lattice symmetry is an integer matrix.
//!
//! * k-supergroups (the same point group, more translations): G = H·T for every superlattice T of H's lattice that H's
//!   rotations keep, of index at most `max_k`, with no kept lattice strictly between (then H is maximal in G). The
//!   superlattices of index n are the duals of the sublattices of index n. Metric-free and complete.
//! * t-supergroups (the same translations, more rotations): the rotations come from the cell's pseudo-holohedry, the
//!   integer matrices that keep the metric within `strain` (found on the Niggli cell, where they have entries −1, 0, 1).
//!   For each point group K in it with H's point group maximal in K, G = ⟨H, {R|t}⟩ for one R of K outside H's, every
//!   t in seventy-seconds with {R|t}ᵐ a lattice translation, and the closure exactly |K| operators (no new translation).
//!
//! Each candidate is identified (moyo proposes, as in `identify`), gets its strain (`metric_strain`), and candidates
//! that an element of H's Euclidean normaliser for this cell carries onto each other are counted as one class. The
//! normaliser is not a symmetry of the structure: the embeddings of a class are kept (`members`), and the displacement
//! method tries each and keeps the nearest (Pb₂MgWO₆'s Immm reaches I4/mmm only through the embedding shifted by
//! (½, 0, 0), as PSEUDO lists it, S17).

use crate::identify::{primitive, type_of};
use crate::niggli::{metric_strain, niggli};
use crate::supergroups::canonical;
use antza_group::normaliser::{try_normaliser, Normaliser};
use antza_group::transform::{Tr, IDENTITY};
use antza_group::{closure, generators, Op, DEN};
use std::collections::{BTreeMap, BTreeSet, HashSet};

type R = [[i32; 3]; 3];
type M = [[i64; 3]; 3];

/// A candidate supergroup, written in the primitive basis `basis` of H (H's cell → primitive).
pub struct Candidate {
    pub number: u16,
    pub hall_number: u16,
    pub kind: char,
    pub index: usize,
    pub strain: f64,
    pub ops: Vec<Op>,
    pub gens: Vec<Op>,
    /// How many embeddings this one stands for (those H's Euclidean normaliser carries onto it).
    pub equivalent: usize,
    /// Those embeddings' operators (`ops` among them), for the displacement method to try each.
    pub members: Vec<Vec<Op>>,
}

pub struct Search {
    pub basis: Tr,
    /// The primitive cell (rows, Å) and H's operators modulo its lattice.
    pub plat: [[f64; 3]; 3],
    pub h_ops: Vec<Op>,
    pub h_gens: Vec<Op>,
    pub holohedry: usize,
    /// The rotations the t-search was given (the pseudo-holohedry, primitive basis), and every candidate before the
    /// merging by H's normaliser: (kind, index, all operators). For the Lean checker's completeness proof (N32, piece 3).
    pub holo: Vec<R>,
    pub raw: Vec<(char, usize, Vec<Op>)>,
    /// Whether equivalent embeddings were merged by H's Euclidean normaliser (false when it could not be found).
    pub merged_by_normaliser: bool,
    pub candidates: Vec<Candidate>,
}

fn rmul(a: &R, b: &R) -> R {
    [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| a[i][k] * b[k][j]).sum()))
}
fn mmul(a: &M, b: &M) -> M {
    [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| a[i][k] * b[k][j]).sum()))
}
fn transpose(a: &M) -> M {
    [0, 1, 2].map(|i| [0, 1, 2].map(|j| a[j][i]))
}
const I3: R = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];

/// The group of rotations generated, or None above 48.
fn rclose(gens: &[R]) -> Option<BTreeSet<R>> {
    let mut set: BTreeSet<R> = BTreeSet::from([I3]);
    let mut frontier = vec![I3];
    while let Some(a) = frontier.pop() {
        for g in gens {
            let b = rmul(&a, g);
            if set.insert(b) {
                if set.len() > 48 {
                    return None;
                }
                frontier.push(b);
            }
        }
    }
    Some(set)
}

/// The largest relative change of the metric `g` under `r` (in the basis of `g`).
fn strain_of(g: &[[f64; 3]; 3], r: &M) -> f64 {
    let top = g.iter().flatten().fold(0.0f64, |m, v| m.max(v.abs()));
    let mut worst = 0.0f64;
    for i in 0..3 {
        for j in 0..3 {
            let v: f64 = (0..3).map(|k| (0..3).map(|l| r[k][i] as f64 * g[k][l] * r[l][j] as f64).sum::<f64>()).sum();
            worst = worst.max((v - g[i][j]).abs());
        }
    }
    worst / top
}

/// The cell's pseudo-holohedry in the basis `lat` (rows): the integer matrices keeping its metric within `tol`.
pub fn pseudo_holohedry(lat: &[[f64; 3]; 3], tol: f64) -> Vec<R> {
    let (red, p) = niggli(lat, 1e-5);
    let g: [[f64; 3]; 3] = [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|c| red[i][c] * red[j][c]).sum()));
    let det = |m: &M| m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    let pi = antza_group::transform::adj(&p);
    let dp = det(&p);
    let mut out = BTreeSet::new();
    for code in 0..3i64.pow(9) {
        let mut c = code;
        let mut m: M = [[0; 3]; 3];
        for row in m.iter_mut() {
            for x in row.iter_mut() {
                *x = c % 3 - 1;
                c /= 3;
            }
        }
        if det(&m).abs() != 1 || strain_of(&g, &m) > tol {
            continue;
        }
        // reduced → the given basis: x = P x_red, so R = P R_red P⁻¹
        let r = mmul(&mmul(&p, &m), &pi);
        out.insert(r.map(|row| row.map(|x| (x / dp) as i32)));
    }
    out.into_iter().collect()
}

/// The atoms in the primitive basis `pp` of H: x = P⁻¹ x (fractional, reduced), images closer than 1e-4 merged.
pub fn to_primitive(pp: &Tr, pos: &[[f64; 3]], sp: &[i32]) -> (Vec<[f64; 3]>, Vec<i32>) {
    let pi = pp.inverse().expect("a basis has an inverse");
    let mut out: Vec<[f64; 3]> = Vec::new();
    let mut spo = Vec::new();
    for (x, s) in pos.iter().zip(sp) {
        let y = [0, 1, 2].map(|i| {
            let v = (0..3).map(|j| pi.m[i][j] as f64 * x[j]).sum::<f64>() / pi.d as f64;
            v - v.floor()
        });
        let dup = out.iter().zip(&spo).any(|(z, t): (&[f64; 3], &i32)| *t == *s && (0..3).all(|i| {
            let d = y[i] - z[i];
            (d - d.round()).abs() < 1e-4
        }));
        if !dup {
            out.push(y);
            spo.push(*s);
        }
    }
    (out, spo)
}

/// Whether H's operators (moyo's, rounded to seventy-seconds by `find`) are exact in H's primitive basis and close
/// there as a group: the test `supergroups_of` makes before it searches.
pub fn closes_on_grid(h_ops: &[Op]) -> bool {
    let pp = primitive(h_ops);
    let Some(mut hp) = h_ops.iter().map(|o| pp.conj(o)).collect::<Option<Vec<Op>>>() else { return false };
    hp.sort();
    hp.dedup();
    closure(&hp, hp.len()).map(|(c, _)| c.len()) == Ok(hp.len())
}

/// How far moyo's translations may be from the grid of seventy-seconds (fraction of a lattice vector) before the
/// structure's origin is moved (N48). A CIF's few digits put them up to 4·10⁻⁵ away (0.3333 for 1/3; 15 of the 609
/// structures of the sample, the other 594 within 10⁻¹⁵); an origin off the grid puts them up to 1/144 away. Below the
/// threshold the rounding moves no atom by more than 10⁻⁴ of a cell edge.
pub const OFF_GRID_MAX: f64 = 1e-4;

/// A structure whose origin was moved onto the grid of seventy-seconds (N37).
pub struct OriginMoved {
    /// The shift added to every fractional coordinate (the input's basis): minus moyo's standard origin.
    pub shift: [f64; 3],
    /// The positions moved (reduced to [0, 1)).
    pub pos: Vec<[f64; 3]>,
    /// The group found again on the moved positions, its operators rounded to seventy-seconds.
    pub found: crate::Found,
    /// `verify` of the moved positions under those rounded operators (Å).
    pub check: f64,
}

/// N37: when a structure's origin falls off the grid of seventy-seconds (an averaged structure whose origin was placed
/// along a polar direction of the group below, L034, L041), its operators, rounded, need not close. Its origin is moved
/// to a special position of its group, the origin of moyo's standard setting (computed in floating point, as the
/// coordinates are), and the group found again there; the move is accepted only when it is verified exactly: the same
/// type and order, the rounded operators closing as a group (`closes_on_grid`), and keeping the moved structure within
/// the tolerance the group was found with (`verify` ≤ `symprec`). Otherwise an error says which test failed.
pub fn origin_to_grid(lat: &[[f64; 3]; 3], pos: &[[f64; 3]], sp: &[i32], symprec: f64) -> Result<OriginMoved, String> {
    let before = crate::find(lat, pos, sp, symprec)?;
    let shift = before.origin.map(|x| -x);
    let moved: Vec<[f64; 3]> = pos.iter().map(|x| [0, 1, 2].map(|c| {
        let v = x[c] + shift[c];
        v - v.floor()
    })).collect();
    let found = crate::find(lat, &moved, sp, symprec)?;
    if found.number != before.number || found.ops.len() != before.ops.len() {
        return Err(format!("with its origin moved to moyo's standard origin the group is no. {} of order {}, not no. {} of order {}", found.number, found.ops.len(), before.number, before.ops.len()));
    }
    if !closes_on_grid(&found.ops) {
        return Err("H's operators, rounded to seventy-seconds, do not close, at moyo's standard origin either".into());
    }
    let check = crate::verify(lat, &moved, sp, &found.ops);
    if !(check <= symprec) {
        return Err(format!("at moyo's standard origin the rounded operators keep the structure only to {check:.2e} Å, beyond {symprec}"));
    }
    Ok(OriginMoved { shift, pos: moved, found, check })
}

/// The supergroups of the structure whose group has operators `h_ops` (in the cell `lat`, rows in Å).
pub fn supergroups_of(lat: &[[f64; 3]; 3], h_ops: &[Op], max_k: i64, strain: f64) -> Result<Search, String> {
    let den = DEN as i64;
    let pp = primitive(h_ops);
    let mut hp: Vec<Op> = h_ops.iter().map(|o| pp.conj(o)).collect::<Option<_>>().ok_or("H is not exact in its primitive basis")?;
    hp.sort();
    hp.dedup();
    // moyo's operators rounded to seventy-seconds: a group only if the structure's origin is on that grid
    if closure(&hp, hp.len()).map(|(c, _)| c.len()) != Ok(hp.len()) {
        return Err("H's operators, rounded to seventy-seconds, do not close (the origin is off the grid)".into());
    }
    let h_gens = generators(&hp);
    let h_set: HashSet<Op> = hp.iter().copied().collect();
    let pg: BTreeSet<R> = hp.iter().map(|o| o.r).collect();
    // the primitive cell (rows): vector i = Σ_j P[j][i] a_j
    let plat: [[f64; 3]; 3] = [0, 1, 2].map(|i| [0, 1, 2].map(|c| (0..3).map(|j| pp.m[j][i] as f64 / pp.d as f64 * lat[j][c]).sum()));
    let holo = pseudo_holohedry(&plat, strain);
    let holo_set: BTreeSet<R> = holo.iter().copied().collect();
    let mut found: BTreeMap<Vec<Op>, (char, usize)> = BTreeMap::new();
    // H's Euclidean normaliser for this cell (its exact lattice symmetries), to count equivalent embeddings once
    // H's own rotations are lattice symmetries by definition: kept even when the cell's rounding (a CIF's few digits)
    // puts them beyond 1e-6, and the whole closed into a group
    let mut exact = pseudo_holohedry(&plat, 1e-6);
    exact.extend(pg.iter().copied());
    let exact: Vec<R> = rclose(&exact).map(|g| g.into_iter().collect()).ok_or("the cell's lattice symmetries do not form a group")?;
    // when H's translations are off the normaliser's grid of 24ths, no normaliser: equivalent embeddings are then
    // counted apart, not merged (`merged_by_normaliser` says so)
    let norm_opt = try_normaliser(&h_gens, &h_set, &exact);
    let merged_by_normaliser = norm_opt.is_some();
    let norm = norm_opt.unwrap_or(Normaliser { elements: Vec::new(), free: [false; 3], index: 1 });
    // when every direction is free (P1, P-1's origin aside), an origin shift can move every operator's location part:
    // embeddings with the same intrinsic parts (S t / m for each operator, unchanged by any shift) are one
    let all_free = norm.free.iter().all(|&f| f);
    let mut intrinsic_seen: BTreeSet<Vec<(R, [i64; 3])>> = BTreeSet::new();
    let intrinsic = |ops: &[Op]| -> Vec<(R, [i64; 3])> {
        let mut key: Vec<(R, [i64; 3])> = ops.iter().map(|o| {
            let (mut sm, mut pw, mut m) = ([[0i64; 3]; 3], I3, 0i64);
            loop {
                for i in 0..3 {
                    for j in 0..3 {
                        sm[i][j] += pw[i][j] as i64;
                    }
                }
                m += 1;
                pw = rmul(&pw, &o.r);
                if pw == I3 {
                    break;
                }
            }
            (o.r, [0, 1, 2].map(|i| (0..3).map(|j| sm[i][j] * o.t[j] as i64).sum::<i64>().rem_euclid(den * m)))
        }).collect();
        key.sort();
        key
    };

    // t-supergroups
    let mut ks: BTreeSet<Vec<R>> = BTreeSet::new();
    let pg_v: Vec<R> = pg.iter().copied().collect();
    for r in holo.iter().filter(|r| !pg.contains(*r)) {
        let mut gens = pg_v.clone();
        gens.push(*r);
        let Some(k) = rclose(&gens) else { continue };
        if !k.is_subset(&holo_set) {
            continue;
        }
        let maximal = k.iter().filter(|x| !pg.contains(*x)).all(|x| {
            let mut g2 = pg_v.clone();
            g2.push(*x);
            rclose(&g2).as_ref() == Some(&k)
        });
        if maximal {
            ks.insert(k.into_iter().collect());
        }
    }
    // the shifts along H's free directions, in 144ths (not used when all three are free: the intrinsic parts do it)
    let free: Vec<usize> = (0..3).filter(|&i| norm.free[i]).collect();
    let step: i64 = if free.len() == 3 { 6 } else { 1 };
    let nsh = 144 / step;
    let free_shifts: Vec<[i64; 3]> = if free.is_empty() { Vec::new() } else {
        (0..nsh.pow(free.len() as u32)).map(|mut c| {
            let mut sh = [0i64; 3];
            for &i in &free {
                sh[i] = (c % nsh) * step;
                c /= nsh;
            }
            sh
        }).collect()
    };
    let mut shift_seen: HashSet<(R, [i64; 3])> = HashSet::new();
    for k in &ks {
        let r0 = *k.iter().find(|x| !pg.contains(*x)).unwrap();
        // S = I + R + … + R^(m−1), m the order of R: {R|t}^m = {I | S t}
        let mut s: M = [[0; 3]; 3];
        let mut pw = I3;
        loop {
            for i in 0..3 {
                for j in 0..3 {
                    s[i][j] += pw[i][j] as i64;
                }
            }
            pw = rmul(&pw, &r0);
            if pw == I3 {
                break;
            }
        }
        // index 2: H is normal in G, so {R|t} h = h' {R|t} with h' the operator of H whose rotation is R h R⁻¹ (in the
        // primitive basis H has one operator per rotation): a lookup that refuses almost every t before any closure
        let normal = k.len() == 2 * pg.len();
        let r0i = *k.iter().find(|x| rmul(&r0, x) == I3).unwrap();
        let by_rot: BTreeMap<R, Op> = hp.iter().map(|o| (o.r, *o)).collect();
        let partners: Vec<(Op, Op)> = if normal { h_gens.iter().map(|h| (*h, by_rot[&rmul(&rmul(&r0, &h.r), &r0i)])).collect() } else { Vec::new() };
        for code in 0..den * den * den {
            let t = [code / (den * den), code / den % den, code % den];
            if (0..3).any(|i| (0..3).map(|j| s[i][j] * t[j]).sum::<i64>() % den != 0) {
                continue;
            }
            let g = Op::new(r0, t.map(|x| x as i32));
            if partners.iter().any(|(h, h2)| g.mul(h) != h2.mul(&g)) {
                continue;
            }
            // a shift along H's free directions moves t to t + (R - I) s and gives an equivalent embedding: the
            // operator brought to its smallest form under those shifts, and each form tried once
            if !free_shifts.is_empty() && !all_free {
                let key = free_shifts.iter().filter_map(|sh| {
                    let mut t2 = [0i64; 3];
                    for i in 0..3 {
                        let v: i64 = (0..3).map(|j| (r0[i][j] as i64 - if i == j { 1 } else { 0 }) * sh[j]).sum();
                        if v % 2 != 0 {
                            return None;
                        }
                        t2[i] = (t[i] + v / 2).rem_euclid(den);
                    }
                    Some(t2)
                }).min().unwrap();
                if !shift_seen.insert((r0, key)) {
                    continue;
                }
            }
            let mut gens = h_gens.clone();
            gens.push(g);
            let Ok((els, _)) = closure(&gens, k.len()) else { continue };
            if els.len() == k.len() {
                if all_free && !intrinsic_seen.insert(intrinsic(&els)) {
                    continue;
                }
                let mut v = els;
                v.sort();
                found.entry(v).or_insert(('t', k.len() / pg.len()));
            }
        }
    }

    // k-supergroups: T = S⁻ᵀ Z³ for S a sublattice of index n, kept by H's rotations, none kept in between
    let kept = |s: &M, n: i64| pg.iter().all(|r| {
        let r64: M = r.map(|x| x.map(|y| y as i64));
        mmul(&mmul(&transpose(s), &r64), &transpose(&antza_group::transform::adj(s))).iter().flatten().all(|x| x % n == 0)
    });
    for n in 2..=max_k {
        for s in antza_exact::sublattices(n) {
            if !kept(&s, n) {
                continue;
            }
            let between = (2..n).filter(|d| n % d == 0).any(|d| antza_exact::sublattices(d).iter().any(|s2| {
                kept(s2, d) && mmul(&transpose(&s), &transpose(&antza_group::transform::adj(s2))).iter().flatten().all(|x| x % d == 0)
            }));
            if between {
                continue;
            }
            let b = transpose(&antza_group::transform::adj(&s));
            let mut gens = h_gens.clone();
            for col in 0..3 {
                gens.push(Op::new(I3, [0, 1, 2].map(|i| (b[i][col] * den / n) as i32)));
            }
            let Ok((els, _)) = closure(&gens, 100_000) else { continue };
            let mut v = els;
            v.sort();
            found.entry(v).or_insert(('k', n as usize));
        }
    }

    let raw: Vec<(char, usize, Vec<Op>)> = found.iter().map(|(ops, (kind, index))| (*kind, *index, ops.clone())).collect();
    let mut groups: BTreeMap<Vec<Op>, (Vec<Op>, char, usize, usize, Vec<Vec<Op>>)> = BTreeMap::new();
    for (ops, (kind, index)) in found {
        let c = canonical(&ops, &norm, &IDENTITY);
        groups.entry(c).and_modify(|e| {
            e.3 += 1;
            e.4.push(ops.clone());
        }).or_insert((ops.clone(), kind, index, 1, vec![ops]));
    }
    let mut candidates = Vec::new();
    for (_, (ops, kind, index, equivalent, members)) in groups {
        let (number, hall_number) = type_of(&ops)?;
        let rots: Vec<R> = ops.iter().map(|o| o.r).collect::<BTreeSet<_>>().into_iter().collect();
        candidates.push(Candidate { number, hall_number, kind, index, strain: metric_strain(&plat, &rots), gens: generators(&ops), ops, equivalent, members });
    }
    candidates.sort_by(|a, b| a.strain.total_cmp(&b.strain).then(a.index.cmp(&b.index)).then(b.number.cmp(&a.number)));
    Ok(Search { basis: pp, plat, h_ops: hp, h_gens, holohedry: holo.len(), holo, raw, merged_by_normaliser, candidates })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A structure of group P6/mmm (a = 4 Å, c = 5 Å): a general orbit and the orbit of (⅓, ⅔, ¼), every coordinate
    /// moved by `s` (its origin then off the group's special positions).
    fn hexagonal(s: [f64; 3]) -> ([[f64; 3]; 3], Vec<[f64; 3]>, Vec<i32>) {
        let lat = crate::lattice(4.0, 4.0, 5.0, 90.0, 90.0, 120.0);
        let gens: [R; 3] = [[[1, -1, 0], [1, 0, 0], [0, 0, 1]], [[0, 1, 0], [1, 0, 0], [0, 0, -1]], [[-1, 0, 0], [0, -1, 0], [0, 0, -1]]];
        let rots: Vec<R> = rclose(&gens).unwrap().into_iter().collect();
        assert_eq!(rots.len(), 24);
        let (mut pos, mut sp): (Vec<[f64; 3]>, Vec<i32>) = (Vec::new(), Vec::new());
        for (x, t) in [([0.13, 0.31, 0.21], 1), ([1.0 / 3.0, 2.0 / 3.0, 0.25], 2)] {
            for r in &rots {
                let y = [0, 1, 2].map(|i| {
                    let v: f64 = (0..3).map(|j| r[i][j] as f64 * x[j]).sum::<f64>() + s[i];
                    v - v.floor()
                });
                if !pos.iter().zip(&sp).any(|(z, q)| *q == t && (0..3).all(|i| ((y[i] - z[i]) - (y[i] - z[i]).round()).abs() < 1e-9)) {
                    pos.push(y);
                    sp.push(t);
                }
            }
        }
        (lat, pos, sp)
    }

    #[test]
    fn an_origin_off_the_grid_is_moved_to_a_special_position_and_the_search_goes_on() {
        // N37: moved by s (half to a third of a seventy-second in each direction), moyo's operators rounded to
        // seventy-seconds do not close and the search refuses, as four chains of the survey did (L047)
        let s = [0.0091, 0.0203, 0.0049];
        let (lat, pos, sp) = hexagonal(s);
        let f = crate::find(&lat, &pos, &sp, 1e-3).unwrap();
        assert_eq!((f.number, f.ops.len()), (191, 24));
        assert!(!closes_on_grid(&f.ops));
        assert!(supergroups_of(&lat, &f.ops, 4, 0.02).is_err());
        // at moyo's standard origin (a 6/mmm site) the group is the same, exact on the grid, and keeps the structure
        let m = origin_to_grid(&lat, &pos, &sp, 1e-3).unwrap();
        assert_eq!((m.found.number, m.found.ops.len()), (191, 24));
        assert!(closes_on_grid(&m.found.ops));
        assert!(m.found.ops.iter().all(|o| o.t == [0, 0, 0]), "every operator through the new origin");
        assert!(m.check < 1e-9 && m.found.off_grid < 1e-9, "check {:.2e}, off grid {:.2e}", m.check, m.found.off_grid);
        // the shift undoes s up to a lattice vector and a move along c by 0 or ½ (both origins are 6/mmm sites)
        let back = [0, 1, 2].map(|i| m.shift[i] + s[i]);
        let on = |x: f64, q: f64| (x / q - (x / q).round()).abs() < 1e-9;
        assert!(on(back[0], 1.0) && on(back[1], 1.0) && on(back[2], 0.5), "shift {:?}", m.shift);
        assert!(supergroups_of(&lat, &m.found.ops, 4, 0.02).is_ok());
        // a structure whose origin is on the grid is left to the search as it was
        let (lat0, pos0, sp0) = hexagonal([0.0; 3]);
        assert!(closes_on_grid(&crate::find(&lat0, &pos0, &sp0, 1e-3).unwrap().ops));
    }
}
