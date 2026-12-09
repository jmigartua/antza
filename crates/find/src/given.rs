//! The displacements to a given supergroup (roadmap R6, N42; PSEUDO's option 3, S10, S17): the structure's group H, a
//! supergroup G in its standard setting and the transformation (P, p) between them in PSEUDO's convention, that is,
//! ITA's: the basis of H's setting is G's basis times P, and H's origin sits at p in G's basis (Tr, `transform`). G's
//! operators and lattice translations are carried into H's frame (Q⁻¹ g Q, exact or refused), closed modulo H's
//! lattice, checked to hold every operator of H, written in H's primitive basis with H, and handed to the displacement
//! method (`displace`) on that one embedding: no minimal-supergroup chain, so a supergroup of any index is measured in
//! one step (β-NbO₂'s P4₂/mnm, index 16, L048). When G's rotations do not keep H's lattice (Pnma → Fm-3m), the work is
//! done in the largest sublattice of it they keep, the structure repeated in that supercell (N43).

use crate::displace::{displacements, Displacements, Origin};
use crate::identify::primitive;
use crate::niggli::metric_strain;
use crate::pseudo::to_primitive;
use antza_group::transform::{unit_translations, Tr};
use antza_group::{closure, generators, Op, IDENTITY};
use std::collections::{BTreeSet, HashSet};

/// A rational a / b, b > 0.
type Q = (i64, i64);

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

fn rational(s: &str) -> Result<Q, String> {
    let s = s.trim();
    let (n, d) = match s.split_once('/') {
        Some((n, d)) => (n.trim().parse::<i64>().map_err(|_| format!("not a number: {s}"))?, d.trim().parse::<i64>().map_err(|_| format!("not a number: {s}"))?),
        None => (s.parse::<i64>().map_err(|_| format!("not a number: {s}"))?, 1),
    };
    if d == 0 {
        return Err(format!("zero denominator: {s}"));
    }
    let g = gcd(n, d).max(1) * d.signum();
    Ok((n / g, d / g))
}

/// One column of P from an expression such as `2b`, `a-b`, `-1/2a+1/2b`, `c`: its coefficients on a, b, c.
fn column(expr: &str) -> Result<[Q; 3], String> {
    let mut col = [(0i64, 1i64); 3];
    let e: String = expr.chars().filter(|c| !c.is_whitespace()).collect();
    if e.is_empty() {
        return Err("an empty column".into());
    }
    let mut terms: Vec<String> = Vec::new();
    let mut cur = String::new();
    for (i, ch) in e.chars().enumerate() {
        if (ch == '+' || ch == '-') && i > 0 {
            terms.push(cur.clone());
            cur.clear();
        }
        cur.push(ch);
    }
    terms.push(cur);
    for t in terms {
        let letter = t.chars().last().ok_or("an empty term")?;
        let k = match letter {
            'a' => 0,
            'b' => 1,
            'c' => 2,
            _ => return Err(format!("a term must end in a, b or c: {t}")),
        };
        let coef = &t[..t.len() - 1];
        let q = match coef {
            "" | "+" => (1, 1),
            "-" => (-1, 1),
            c => rational(c)?,
        };
        let (a, b) = col[k];
        let (n, d) = (a * q.1 + q.0 * b, b * q.1);
        let g = gcd(n, d).max(1);
        col[k] = (n / g, d / g);
    }
    Ok(col)
}

/// `"P;p"` in PSEUDO's notation, e.g. `2b,2a,2c;1/2,1,0`: the columns of P (H's basis vectors in G's basis) and the
/// origin p (in G's basis), as an exact `Tr` (P = M / d; p in 24ths, refused otherwise).
pub fn parse_transformation(s: &str) -> Result<Tr, String> {
    let (lin, org) = s.split_once(';').unwrap_or((s, "0,0,0"));
    let cols: Vec<[Q; 3]> = lin.split(',').map(column).collect::<Result<_, _>>()?;
    if cols.len() != 3 {
        return Err(format!("P needs three columns, not {}", cols.len()));
    }
    let ps: Vec<Q> = org.split(',').map(rational).collect::<Result<_, _>>()?;
    if ps.len() != 3 {
        return Err(format!("p needs three numbers, not {}", ps.len()));
    }
    let d = cols.iter().flatten().fold(1i64, |l, q| l / gcd(l, q.1) * q.1);
    let mut m = [[0i64; 3]; 3];
    for (j, col) in cols.iter().enumerate() {
        for i in 0..3 {
            m[i][j] = col[i].0 * (d / col[i].1);
        }
    }
    let mut u = [0i64; 3];
    for i in 0..3 {
        if (24 * ps[i].0) % ps[i].1 != 0 {
            return Err(format!("the origin {}/{} is not in 24ths", ps[i].0, ps[i].1));
        }
        u[i] = 24 * ps[i].0 / ps[i].1;
    }
    Ok(Tr { m, d, u })
}

/// G written with H in a common basis, ready for the displacement method and the certificate: H's primitive basis
/// when G's rotations keep H's lattice, otherwise the largest sublattice of it that they all keep (N43).
pub struct Embedding {
    /// H's cell → the working basis (H's primitive basis, or the supercell), and the supercell's index over H's
    /// primitive cell (1 when none is needed).
    pub basis: Tr,
    pub supercell: i64,
    /// The working cell (rows, Å) and the atoms in it.
    pub plat: [[f64; 3]; 3],
    pub pos: Vec<[f64; 3]>,
    pub sp: Vec<i32>,
    /// H's and G's operators modulo the working lattice.
    pub h_ops: Vec<Op>,
    pub g_ops: Vec<Op>,
    /// [G : H], and its two factors: the k-index (translations) and the t-index (point groups).
    pub index: usize,
    pub k_index: usize,
    pub t_index: usize,
    /// The metric strain G's rotations need of the cell (`metric_strain`).
    pub strain: f64,
}

type M = [[i64; 3]; 3];

fn mmul(a: &M, b: &M) -> M {
    [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| a[i][k] * b[k][j]).sum()))
}

/// The largest sublattice of Z³ (H's primitive lattice) that every rotation `W` of G keeps, the rotations written in
/// G's basis and carried by the integer matrix `m` (H's primitive basis in G's, up to a scale): with R = M⁻¹ W M, the
/// lattice is ∩ R Z³, found through its dual, Σ Rᵀ Z³ (a Hermite basis S of D·Σ, D = |det M|), as D (S⁻¹)ᵀ. Its basis
/// (columns, integer, in H's primitive basis).
fn kept_sublattice(m: &M, rots: &[[[i32; 3]; 3]]) -> Result<M, String> {
    let dm = antza_group::transform::det(m);
    let a = antza_group::transform::adj(m);
    let d = dm.abs();
    let mut vecs: Vec<[i64; 3]> = vec![[d, 0, 0], [0, d, 0], [0, 0, d]];
    for w in rots {
        let w: M = w.map(|r| r.map(|x| x as i64));
        let rn = mmul(&mmul(&a, &w), m); // R · dm
        // the columns of Rᵀ are the rows of R; in units of 1/|dm|
        for row in rn.iter() {
            vecs.push(row.map(|x| x * dm.signum()));
        }
    }
    let s = antza_exact::lattice_hnf(&vecs);
    let ds = antza_group::transform::det(&s);
    let adj_s = antza_group::transform::adj(&s);
    let mut b = [[0i64; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            // (D S⁻¹)ᵀ = D adj(S)ᵀ / det S
            let v = d * adj_s[j][i];
            if v % ds != 0 {
                return Err("the kept sublattice is not integral (a fault of the arithmetic)".into());
            }
            b[i][j] = v / ds;
        }
    }
    Ok(b)
}

/// G (its operators `g_conv` modulo its conventional lattice, in its standard setting) carried by `q` into the frame of
/// the structure (cell `lat`, rows in Å; atoms `pos`, `sp`; its group's operators `h_ops` in that cell), then written
/// with H in H's primitive basis, or, when G's rotations do not keep H's lattice (Pnma → Fm-3m), in the largest
/// sublattice of it they keep, the structure repeated in that supercell (N43). Refused when an operator is not exact in
/// seventy-seconds of the working basis or when H is not inside G.
pub fn embed(lat: &[[f64; 3]; 3], pos: &[[f64; 3]], sp: &[i32], h_ops: &[Op], g_conv: &[Op], q: &Tr) -> Result<Embedding, String> {
    let pp = primitive(h_ops);
    // G's basis → H's primitive basis, then the supercell its rotations keep
    let q1 = q.then(&pp).ok_or("the change of basis to H's primitive cell is not exact")?;
    let g_rots: Vec<[[i32; 3]; 3]> = g_conv.iter().map(|o| o.r).collect::<BTreeSet<_>>().into_iter().collect();
    let b = kept_sublattice(&q1.m, &g_rots)?;
    let n_super = antza_group::transform::det(&b).abs();
    let to_super = Tr { m: b, d: 1, u: [0, 0, 0] };
    let total = q1.then(&to_super).ok_or("the change of basis to the supercell is not exact")?;
    let h_to = pp.then(&to_super).ok_or("H's change of basis to the supercell is not exact")?;
    let sorted = |v: Vec<Op>| {
        let mut v = v;
        v.sort();
        v.dedup();
        v
    };
    // G: its generators and lattice translations carried into the working basis, closed modulo its lattice
    let mut gens: Vec<Op> = Vec::new();
    for g in generators(g_conv).iter().chain(unit_translations().iter()) {
        gens.push(total.conj(g).ok_or_else(|| "an operator of G is not exact in seventy-seconds of the working basis with this (P, p)".to_string())?);
    }
    let (gw, _) = closure(&gens, 200_000).map_err(|e| format!("G does not close in the working basis: {e:?}"))?;
    // H: its operators and its lattice translations (H's primitive cell's, fractions of the supercell) likewise
    let mut hg: Vec<Op> = Vec::new();
    for h in generators(h_ops).iter().chain(unit_translations().iter()) {
        hg.push(h_to.conj(h).ok_or("an operator of H is not exact in the working basis")?);
    }
    for t in unit_translations().iter() {
        hg.push(to_super.conj(t).ok_or("H's primitive translations are not exact in the supercell")?);
    }
    let (hw, _) = closure(&hg, 200_000).map_err(|e| format!("H does not close in the working basis: {e:?}"))?;
    let (gp, hp) = (sorted(gw), sorted(hw));
    let g_set: HashSet<Op> = gp.iter().copied().collect();
    if let Some(h) = hp.iter().find(|h| !g_set.contains(h)) {
        return Err(format!("H is not inside G with this (P, p): the operator {:?} of H is not in G", h));
    }
    if gp.len() % hp.len() != 0 {
        return Err(format!("|G| = {} is not a multiple of |H| = {} in the working basis", gp.len(), hp.len()));
    }
    let trans = |ops: &[Op]| ops.iter().filter(|o| o.r == IDENTITY).count();
    let rots = |ops: &[Op]| ops.iter().map(|o| o.r).collect::<BTreeSet<_>>();
    // the working cell, and the atoms: H's primitive cell's, repeated over the supercell (x + t for t in Z³ / B Z³)
    let prim: [[f64; 3]; 3] = [0, 1, 2].map(|i| [0, 1, 2].map(|c| (0..3).map(|j| pp.m[j][i] as f64 / pp.d as f64 * lat[j][c]).sum()));
    let plat: [[f64; 3]; 3] = [0, 1, 2].map(|i| [0, 1, 2].map(|c| (0..3).map(|j| b[j][i] as f64 * prim[j][c]).sum()));
    let (ppos, psp) = to_primitive(&pp, pos, sp);
    let ab = antza_group::transform::adj(&b);
    let db = antza_group::transform::det(&b) as f64;
    let inv = |v: [f64; 3]| -> [f64; 3] { [0, 1, 2].map(|i| (0..3).map(|j| ab[i][j] as f64 * v[j]).sum::<f64>() / db) };
    let mut shifts: Vec<[f64; 3]> = Vec::new();
    let n = n_super;
    for x in 0..n {
        for y in 0..n {
            for z in 0..n {
                let f = inv([x as f64, y as f64, z as f64]).map(|v| v - v.floor());
                if !shifts.iter().any(|s| (0..3).all(|i| ((s[i] - f[i]) - (s[i] - f[i]).round()).abs() < 1e-9)) {
                    shifts.push(f);
                }
            }
        }
    }
    if shifts.len() as i64 != n_super {
        return Err(format!("the supercell's {} translations were not all found ({})", n_super, shifts.len()));
    }
    let mut spos = Vec::new();
    let mut ssp = Vec::new();
    for (x, s) in ppos.iter().zip(&psp) {
        let y = inv(*x);
        for t in &shifts {
            spos.push([0, 1, 2].map(|i| { let v = y[i] + t[i]; v - v.floor() }));
            ssp.push(*s);
        }
    }
    let g_rots_w: Vec<[[i32; 3]; 3]> = rots(&gp).into_iter().collect();
    Ok(Embedding {
        basis: h_to,
        supercell: n_super,
        index: gp.len() / hp.len(),
        k_index: trans(&gp) / trans(&hp).max(1),
        t_index: rots(&gp).len() / rots(&hp).len(),
        strain: metric_strain(&plat, &g_rots_w),
        plat,
        pos: spos,
        sp: ssp,
        h_ops: hp,
        g_ops: gp,
    })
}

/// The displacement method on the embedding, the origin placed by `origin`.
pub fn displace(e: &Embedding, origin: Origin) -> Result<Displacements, String> {
    displacements(&e.plat, &e.pos, &e.sp, &e.h_ops, &e.g_ops, origin)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pseudo_s_notation_is_read_exactly() {
        let q = parse_transformation("2b,2a,2c;1/2,1,0").unwrap();
        assert_eq!(q.m, [[0, 2, 0], [2, 0, 0], [0, 0, 2]]);
        assert_eq!((q.d, q.u), (1, [12, 24, 0]));
        let q = parse_transformation("-1/2a+1/2b,-1/2b+1/2c,a+b+c;0,0,0").unwrap();
        assert_eq!(q.d, 2);
        assert_eq!(q.m, [[-1, 0, 2], [1, -1, 2], [0, 1, 2]]);
        let q = parse_transformation("c,b,-a-c").unwrap();
        assert_eq!((q.m, q.d, q.u), ([[0, 0, -1], [0, 1, 0], [1, 0, -1]], 1, [0, 0, 0]));
        assert!(parse_transformation("2b,2a;0,0,0").is_err());
        assert!(parse_transformation("a,b,c;1/5,0,0").is_err());
    }
}
