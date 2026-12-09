//! The displacement method (roadmap R6, N31; Capillas et al. 2011, S10): how far a structure of group H is from a
//! structure of a supergroup G.
//!
//! Everything is in a primitive basis of H's translations (as in `pseudo`). G is split into cosets gH. For each coset
//! representative g, the images g(x_j) of the atoms are paired with the atoms of their species by an optimal
//! assignment on periodic distances (the Hungarian method), giving for atom j the point g⁻¹(x_π(j)) near x_j. Their
//! mean over the cosets is the first averaged structure; it is then made exactly G-symmetric by averaging over every
//! operator of G, the pairings found again on the current structure, until it no longer moves (the pairings of a
//! distant candidate may not be consistent, and the check then says so); a uniform shift
//! along H's polar directions (the subspace every rotation of H fixes) is an origin choice, not a displacement, and is
//! removed (the origin optimised over the free directions). The numeric certificate is our own `verify` of the
//! averaged structure under G's operators; the answer is the largest and the mean displacement, in Å.
//!
//! Two conventions for that origin (N36): `Origin::Mean` removes the mean displacement's part along the polar
//! directions; `Origin::Minimax` is PSEUDO's (S10, S27: it searches a grid of origin shifts for the smallest largest
//! displacement), here found exactly: the shift s along the polar subspace V that minimises max_j |u_j − s|. With
//! u_j = a_j + b_j split (Cartesian, orthogonally) along V and across it, that is max_j (|b_j|² + |a_j − s|²), the
//! smallest enclosing ball in power distance, a convex problem in dim V ≤ 3 solved by Welzl's algorithm.

use antza_group::{Op, DEN};

/// Where the origin is put along H's polar directions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Origin {
    /// The mean displacement's polar part removed (Antza's convention since N31), paired at the origin as given.
    Mean,
    /// The largest displacement made smallest (PSEUDO's convention), found exactly.
    Minimax,
    /// The origin as given, nothing removed: to measure at another program's origin (PSEUDO's grid point, L046).
    Fixed,
    /// As `Mean`, the pairing first tried at every origin of the grid along H's polar directions, as under `Minimax`
    /// (N38): a polar structure given with an arbitrary origin is not paired against the wrong place. When that grid
    /// would exceed 64 origins (two or three free directions), at the origins the atoms point to (`pair_origins`). The
    /// CLI's default since L060.
    MeanSearch,
}

impl Origin {
    pub fn name(self) -> &'static str {
        match self {
            Origin::Mean => "mean",
            Origin::Minimax => "minimax",
            Origin::Fixed => "fixed",
            Origin::MeanSearch => "mean-search",
        }
    }
}

/// The point at which every element of `r` has the same value c_j + |a_j − s|², nearest to a_{r0} (the equal-value
/// conditions are linear: 2 (a_k − a_0)·s = c_k − c_0 + |a_k|² − |a_0|²); a least-norm solve by Gauss–Jordan with
/// pivoting, rows that vanish (coincident points) dropped.
fn equal_point(a: &[Vec<f64>], c: &[f64], r: &[usize], k: usize) -> Option<Vec<f64>> {
    let a0 = &a[r[0]];
    if r.len() == 1 {
        return Some(a0.clone());
    }
    let sq = |p: &Vec<f64>| p.iter().map(|x| x * x).sum::<f64>();
    // rows M (m × k) and right-hand side b; s = a0 + Mᵀ y with (M Mᵀ) y = b − M a0
    let mut m: Vec<Vec<f64>> = Vec::new();
    let mut b: Vec<f64> = Vec::new();
    for &j in &r[1..] {
        let row: Vec<f64> = (0..k).map(|i| 2.0 * (a[j][i] - a0[i])).collect();
        let rhs = c[j] - c[r[0]] + sq(&a[j]) - sq(a0) - row.iter().zip(a0).map(|(x, y)| x * y).sum::<f64>();
        if row.iter().map(|x| x * x).sum::<f64>().sqrt() < 1e-12 {
            if rhs.abs() > 1e-12 {
                return None;
            }
            continue;
        }
        m.push(row);
        b.push(rhs);
    }
    let n = m.len();
    if n == 0 {
        return Some(a0.clone());
    }
    let mut g: Vec<Vec<f64>> = (0..n).map(|p| {
        let mut row: Vec<f64> = (0..n).map(|q| m[p].iter().zip(&m[q]).map(|(x, y)| x * y).sum()).collect();
        row.push(b[p]);
        row
    }).collect();
    for col in 0..n {
        let piv = (col..n).max_by(|&x, &y| g[x][col].abs().total_cmp(&g[y][col].abs()))?;
        if g[piv][col].abs() < 1e-14 {
            return None;
        }
        g.swap(col, piv);
        let p = g[col][col];
        for v in g[col].iter_mut() {
            *v /= p;
        }
        for row in 0..n {
            if row != col {
                let f = g[row][col];
                let pivot_row = g[col].clone();
                for (v, w) in g[row].iter_mut().zip(&pivot_row) {
                    *v -= f * w;
                }
            }
        }
    }
    let y: Vec<f64> = (0..n).map(|p| g[p][n]).collect();
    Some((0..k).map(|i| a0[i] + (0..n).map(|p| m[p][i] * y[p]).sum::<f64>()).collect())
}

/// Welzl's algorithm for the smallest power-distance ball: `p` the points still to place, `r` those on its boundary.
fn welzl(a: &[Vec<f64>], c: &[f64], p: &[usize], r: &mut Vec<usize>, k: usize) -> Vec<f64> {
    if p.is_empty() || r.len() == k + 1 {
        if r.is_empty() {
            return vec![0.0; k];
        }
        return equal_point(a, c, r, k).unwrap_or_else(|| a[r[0]].clone());
    }
    let (last, rest) = p.split_last().unwrap();
    let s = welzl(a, c, rest, r, k);
    // the ball of the points placed so far (`r` and `rest`); `last` lies inside it, or on the boundary of the new one
    let at = |j: usize| c[j] + a[j].iter().zip(&s).map(|(x, y)| (x - y) * (x - y)).sum::<f64>();
    let ball = r.iter().chain(rest).map(|&j| at(j)).fold(0.0f64, f64::max);
    if at(*last) <= ball * (1.0 + 1e-12) + 1e-24 {
        return s;
    }
    r.push(*last);
    let s2 = welzl(a, c, rest, r, k);
    r.pop();
    s2
}

/// The shift (fractional, the basis of `plat`) along the subspace `proj` projects onto that makes the largest of the
/// displacements `du` (fractional) smallest.
fn minimax_shift(plat: &[[f64; 3]; 3], du: &[[f64; 3]], proj: &[[f64; 3]; 3]) -> [f64; 3] {
    // an orthonormal Cartesian basis of V, from the columns of the projector (fractional vectors) by Gram–Schmidt
    let mut basis: Vec<[f64; 3]> = Vec::new();
    for j in 0..3 {
        let mut v = cart(plat, [proj[0][j], proj[1][j], proj[2][j]]);
        for e in &basis {
            let d: f64 = (0..3).map(|i| v[i] * e[i]).sum();
            for i in 0..3 {
                v[i] -= d * e[i];
            }
        }
        let n = (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt();
        if n > 1e-9 {
            basis.push(v.map(|x| x / n));
        }
    }
    let k = basis.len();
    if k == 0 || du.is_empty() {
        return [0.0; 3];
    }
    let xs: Vec<[f64; 3]> = du.iter().map(|d| cart(plat, *d)).collect();
    let a: Vec<Vec<f64>> = xs.iter().map(|x| basis.iter().map(|e| (0..3).map(|i| x[i] * e[i]).sum()).collect()).collect();
    let c: Vec<f64> = xs.iter().zip(&a).map(|(x, p)| x.iter().map(|v| v * v).sum::<f64>() - p.iter().map(|v| v * v).sum::<f64>()).collect();
    let idx: Vec<usize> = (0..a.len()).collect();
    let s = welzl(&a, &c, &idx, &mut Vec::new(), k);
    // back to fractional: S (Cartesian) = Σ s_i e_i, and cart(d) = d · plat, so d = S · plat⁻¹
    let sc: [f64; 3] = [0, 1, 2].map(|i| (0..k).map(|q| s[q] * basis[q][i]).sum());
    let m = plat;
    let det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    let inv = [
        [(m[1][1] * m[2][2] - m[1][2] * m[2][1]) / det, (m[0][2] * m[2][1] - m[0][1] * m[2][2]) / det, (m[0][1] * m[1][2] - m[0][2] * m[1][1]) / det],
        [(m[1][2] * m[2][0] - m[1][0] * m[2][2]) / det, (m[0][0] * m[2][2] - m[0][2] * m[2][0]) / det, (m[0][2] * m[1][0] - m[0][0] * m[1][2]) / det],
        [(m[1][0] * m[2][1] - m[1][1] * m[2][0]) / det, (m[0][1] * m[2][0] - m[0][0] * m[2][1]) / det, (m[0][0] * m[1][1] - m[0][1] * m[1][0]) / det],
    ];
    [0, 1, 2].map(|j| (0..3).map(|i| sc[i] * inv[i][j]).sum())
}

/// What the method gives for one candidate.
pub struct Displacements {
    /// Per atom (in the primitive cell), the displacement from the averaged, G-symmetric structure, in Å.
    pub per_atom: Vec<f64>,
    pub max: f64,
    pub mean: f64,
    /// The averaged structure (fractional, primitive basis), and how far G is from keeping it (`verify`, Å).
    pub averaged: Vec<[f64; 3]>,
    pub check: f64,
    /// The origin shift removed along H's polar directions (fractional, primitive basis).
    pub shift: [f64; 3],
    /// The origin of the search grid the result was found at (fractional, primitive basis; zero for a single origin):
    /// `displacements_at` with it reproduces the result, the pairing then held for small moves (N73).
    pub origin: [f64; 3],
}

fn cart(lat: &[[f64; 3]; 3], d: [f64; 3]) -> [f64; 3] {
    [0, 1, 2].map(|c| (0..3).map(|i| d[i] * lat[i][c]).sum())
}

/// The shortest lattice-equivalent of the fractional difference `d` and its length in Å (27 neighbours).
fn nearest(lat: &[[f64; 3]; 3], d: [f64; 3]) -> ([f64; 3], f64) {
    let base = d.map(|x| x - x.round());
    let mut best = (base, f64::INFINITY);
    for a in -1..=1 {
        for b in -1..=1 {
            for c in -1..=1 {
                let v = [base[0] + a as f64, base[1] + b as f64, base[2] + c as f64];
                let x = cart(lat, v);
                let n = (x[0] * x[0] + x[1] * x[1] + x[2] * x[2]).sqrt();
                if n < best.1 {
                    best = (v, n);
                }
            }
        }
    }
    best
}

/// The Hungarian method on a square cost matrix: for each row, its column in an assignment of least total cost.
pub fn assignment(cost: &[Vec<f64>]) -> Vec<usize> {
    let n = cost.len();
    if n == 0 {
        return Vec::new();
    }
    let (mut u, mut v) = (vec![0.0; n + 1], vec![0.0; n + 1]);
    let (mut p, mut way) = (vec![0usize; n + 1], vec![0usize; n + 1]);
    for i in 1..=n {
        p[0] = i;
        let mut j0 = 0;
        let mut minv = vec![f64::INFINITY; n + 1];
        let mut used = vec![false; n + 1];
        loop {
            used[j0] = true;
            let i0 = p[j0];
            let (mut delta, mut j1) = (f64::INFINITY, 0);
            for j in 1..=n {
                if !used[j] {
                    let cur = cost[i0 - 1][j - 1] - u[i0] - v[j];
                    if cur < minv[j] {
                        minv[j] = cur;
                        way[j] = j0;
                    }
                    if minv[j] < delta {
                        delta = minv[j];
                        j1 = j;
                    }
                }
            }
            for j in 0..=n {
                if used[j] {
                    u[p[j]] += delta;
                    v[j] -= delta;
                } else {
                    minv[j] -= delta;
                }
            }
            j0 = j1;
            if p[j0] == 0 {
                break;
            }
        }
        loop {
            let j1 = way[j0];
            p[j0] = p[j1];
            j0 = j1;
            if j0 == 0 {
                break;
            }
        }
    }
    let mut out = vec![0; n];
    for j in 1..=n {
        if p[j] > 0 {
            out[p[j] - 1] = j - 1;
        }
    }
    out
}

fn apply(op: &Op, x: &[f64; 3]) -> [f64; 3] {
    [0, 1, 2].map(|i| (0..3).map(|j| op.r[i][j] as f64 * x[j]).sum::<f64>() + op.t[i] as f64 / DEN as f64)
}

fn inverse_rot(r: &[[i32; 3]; 3]) -> [[f64; 3]; 3] {
    // a rotation of a lattice has determinant ±1: its inverse is its adjugate times the determinant
    let m = r.map(|row| row.map(|x| x as i64));
    let a = antza_group::transform::adj(&m);
    let d = antza_group::transform::det(&m) as f64;
    a.map(|row| row.map(|x| x as f64 / d))
}

/// The projector (1/|H|) Σ W onto what every rotation of H fixes: H's polar directions.
fn projector(h_ops: &[Op]) -> [[f64; 3]; 3] {
    let mut proj = [[0.0f64; 3]; 3];
    for h in h_ops {
        for i in 0..3 {
            for j in 0..3 {
                proj[i][j] += h.r[i][j] as f64 / h_ops.len() as f64;
            }
        }
    }
    proj
}

/// The origin shifts tried before pairing (PSEUDO's grid, S17): none for `Origin::Mean` and `Origin::Fixed`, or when
/// every operator of G keeps H's polar directions (the pairing then does not depend on the origin along them);
/// otherwise a grid along lattice vectors spanning those directions, steps of at most 0.25 Å, at most 40 points along
/// each and 4 096 in all (under `Minimax` and `MeanSearch`).
fn origin_grid(plat: &[[f64; 3]; 3], proj: &[[f64; 3]; 3], h_order: usize, g_ops: &[Op], origin: Origin) -> Vec<[f64; 3]> {
    if origin != Origin::Minimax && origin != Origin::MeanSearch {
        return vec![[0.0; 3]];
    }
    // integer lattice vectors along the polar subspace, from the projector's columns (multiples of 1/|H|)
    let mut basis: Vec<[i64; 3]> = Vec::new();
    for j in 0..3 {
        let v: [i64; 3] = [0, 1, 2].map(|i| (proj[i][j] * h_order as f64).round() as i64);
        let g = v.iter().fold(0i64, |a, &b| gcd(a, b.abs()));
        if g == 0 {
            continue;
        }
        let v = v.map(|x| x / g);
        let independent = match basis.len() {
            0 => true,
            1 => cross(basis[0], v) != [0, 0, 0],
            _ => dot(cross(basis[0], basis[1]), v) != 0,
        };
        if independent {
            basis.push(v);
        }
    }
    let moves = g_ops.iter().any(|g| basis.iter().any(|u| (0..3).any(|i| (0..3).map(|j| g.r[i][j] as i64 * u[j]).sum::<i64>() != u[i])));
    if basis.is_empty() || !moves {
        return vec![[0.0; 3]];
    }
    let len = |u: &[i64; 3]| {
        let x = cart(plat, u.map(|v| v as f64));
        (x[0] * x[0] + x[1] * x[1] + x[2] * x[2]).sqrt()
    };
    let mut n: Vec<usize> = basis.iter().map(|u| ((len(u) / 0.25).ceil() as usize).clamp(1, 40)).collect();
    while n.iter().product::<usize>() > 4096 {
        for x in n.iter_mut() {
            *x = (*x * 3 / 4).max(1);
        }
    }
    let total: usize = n.iter().product();
    (0..total).map(|mut m| {
        let mut s = [0.0f64; 3];
        for (u, &nk) in basis.iter().zip(&n) {
            let t = (m % nk) as f64 / nk as f64;
            m /= nk;
            for i in 0..3 {
                s[i] += t * u[i] as f64;
            }
        }
        s
    }).collect()
}

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn cross(a: [i64; 3], b: [i64; 3]) -> [i64; 3] {
    [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
}

fn dot(a: [i64; 3], b: [i64; 3]) -> i64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

/// The origins tried before pairing when H leaves two or three directions free and the grid would be large (N38):
/// where one operator `g = {R|t}` of G outside H sends an atom of the rarest species exactly onto another, projected
/// onto H's free directions. For atoms i, j that is (R − I) s = u with
/// u = x_j − (R x_i + t) + k, k over {0,1}³ (the classes of the lattice modulo (R − I)'s image, for every crystallographic
/// R); s = (Σ_{j<m} j Rʲ u) / m solves it, since (R − I) Σ j Rʲ = m I − S (S = Σ Rʲ), up to the part S u / m along R's
/// axis, which no origin changes. Origins closer than 0.05 Å are tried once, and so are origins that give G the same
/// operators (I17, L085): when (R − I)(o − p) is a lattice vector for every rotation R of G, moving the origin from p to
/// o leaves every operator of G as it is modulo the lattice, so the pairing at o is the pairing at p moved by o − p, with
/// the same displacements (for P1 → P-1, the eight inversion centres half a lattice vector apart). A heuristic in what it leaves out (an
/// origin no pair points to), checked against the whole grid on the sample (L060); `ANTZA_ORIGIN_GRID=full` restores
/// the grid, for that comparison.
fn pair_origins(plat: &[[f64; 3]; 3], pos: &[[f64; 3]], sp: &[i32], h_ops: &[Op], g_ops: &[Op], proj: &[[f64; 3]; 3]) -> Vec<[f64; 3]> {
    let hr: Vec<[[i32; 3]; 3]> = h_ops.iter().map(|o| o.r).collect();
    let Some(g) = g_ops.iter().find(|o| !hr.contains(&o.r)) else { return vec![[0.0; 3]] };
    let r = g.r.map(|row| row.map(|x| x as f64));
    let t = g.t.map(|x| x as f64 / DEN as f64);
    let app = |m: &[[f64; 3]; 3], v: [f64; 3]| [0, 1, 2].map(|i| (0..3).map(|j| m[i][j] * v[j]).sum::<f64>());
    let mul = |a: &[[f64; 3]; 3], b: &[[f64; 3]; 3]| [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| a[i][k] * b[k][j]).sum::<f64>()));
    // the order m of R and W = Σ_{j<m} j Rʲ
    let id = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]];
    let (mut w, mut pw, mut m) = ([[0.0f64; 3]; 3], id, 0usize);
    loop {
        for i in 0..3 {
            for j in 0..3 {
                w[i][j] += m as f64 * pw[i][j];
            }
        }
        m += 1;
        pw = mul(&pw, &r);
        if pw == id || m > 6 {
            break;
        }
    }
    let mut count: std::collections::BTreeMap<i32, usize> = std::collections::BTreeMap::new();
    for x in sp {
        *count.entry(*x).or_default() += 1;
    }
    let rare = *count.iter().min_by_key(|(_, n)| **n).map(|(s, _)| s).unwrap_or(&0);
    let atoms: Vec<[f64; 3]> = pos.iter().zip(sp).filter(|(_, s)| **s == rare).map(|(x, _)| *x).collect();
    // G's distinct rotations: an origin is the same as another when (R − I) carries their difference into the lattice
    let mut rots: Vec<[[f64; 3]; 3]> = Vec::new();
    for o in g_ops {
        let rf = o.r.map(|row| row.map(|x| x as f64));
        if !rots.contains(&rf) {
            rots.push(rf);
        }
    }
    // the class of an origin: (R − I) o modulo the lattice, for every rotation, on a grid of 10⁻⁶ (a key, so that the
    // equivalent origins are found without comparing each with all)
    let class = |o: &[f64; 3]| -> Vec<i64> {
        rots.iter().flat_map(|rr| {
            let v = app(rr, *o);
            (0..3).map(move |c| { let d = v[c] - o[c]; ((d - d.floor()) * 1e6).round() as i64 % 1_000_000 })
        }).collect()
    };
    let mut seen: std::collections::HashSet<Vec<i64>> = std::collections::HashSet::new();
    let mut out: Vec<[f64; 3]> = vec![[0.0; 3]];
    seen.insert(class(&[0.0; 3]));
    for xi in &atoms {
        let gx = app(&r, *xi);
        for xj in &atoms {
            for k in 0..8 {
                let u = [0, 1, 2].map(|c| xj[c] - gx[c] - t[c] + ((k >> c) & 1) as f64);
                // along H's free directions only, so that H itself is left as it is
                let o = app(proj, app(&w, u).map(|v| v / m as f64)).map(|v| v - v.floor());
                if seen.contains(&class(&o)) {
                    continue;
                }
                if !out.iter().any(|p| nearest(plat, [0, 1, 2].map(|c| o[c] - p[c])).1 < 0.05) {
                    seen.insert(class(&o));
                    out.push(o);
                }
            }
        }
    }
    out
}

/// The displacements of the structure (primitive cell `plat`, rows in Å; positions `pos` fractional in that basis;
/// species `sp`) towards the supergroup with operators `g_ops`, of which `h_ops` (H's, both modulo the primitive
/// lattice) are a subgroup; the origin along H's polar directions placed by `origin`. Under `Origin::Minimax` and
/// `Origin::MeanSearch` the pairing is tried at every origin of `origin_grid` (of `pair_origins` under `MeanSearch` when
/// that grid would exceed 64 origins), split over the cores (a polar structure given with an arbitrary origin is otherwise
/// paired against the wrong place, L043) and the consistent result with the smallest largest displacement is kept,
/// its origin then found exactly; the averaged structure and `shift` are in the input's frame either way.
pub fn displacements(plat: &[[f64; 3]; 3], pos: &[[f64; 3]], sp: &[i32], h_ops: &[Op], g_ops: &[Op], origin: Origin) -> Result<Displacements, String> {
    let proj = projector(h_ops);
    // under `MeanSearch`, a grid of more than 64 origins (two or three free directions) is replaced by the origins the
    // atoms point to, projected onto H's free directions (N38); one free direction keeps its grid (at most 40)
    let full = std::env::var("ANTZA_ORIGIN_GRID").map(|v| v == "full").unwrap_or(false);
    let mut grid = origin_grid(plat, &proj, h_ops.len(), g_ops, origin);
    if origin == Origin::MeanSearch && grid.len() > 64 && !full {
        grid = pair_origins(plat, pos, sp, h_ops, g_ops, &proj);
    }
    // the strict improvement of the sequential search: the first of equals kept
    let better = |d: &Displacements, b: &Displacements| {
        let (dc, bc) = (d.check < 1e-6, b.check < 1e-6);
        if dc != bc { dc } else if dc { d.max < b.max - 1e-12 } else { d.check < b.check }
    };
    let run = |chunk: &[[f64; 3]]| -> Result<Option<Displacements>, String> {
        let mut best: Option<Displacements> = None;
        for s in chunk {
            let moved: Vec<[f64; 3]> = pos.iter().map(|x| [0, 1, 2].map(|c| x[c] + s[c])).collect();
            let mut d = attempt(plat, &moved, sp, h_ops, g_ops, origin, &proj)?;
            d.averaged = d.averaged.iter().map(|x| [0, 1, 2].map(|c| x[c] - s[c])).collect();
            d.shift = [0, 1, 2].map(|c| d.shift[c] + s[c]);
            d.origin = *s;
            if best.as_ref().map_or(true, |b| better(&d, b)) {
                best = Some(d);
            }
        }
        Ok(best)
    };
    // a grid of many origins split over the cores, the chunks' bests then taken in order: the same result as one loop
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1).min(grid.len().max(1));
    let chunks: Vec<&[[f64; 3]]> = if threads > 1 && grid.len() >= 8 { grid.chunks(grid.len().div_ceil(threads)).collect() } else { vec![&grid[..]] };
    let results: Vec<Result<Option<Displacements>, String>> = if chunks.len() > 1 {
        std::thread::scope(|sc| {
            let hs: Vec<_> = chunks.iter().map(|c| sc.spawn(|| run(c))).collect();
            hs.into_iter().map(|h| h.join().unwrap_or_else(|_| Err("a search thread panicked".into()))).collect()
        })
    } else {
        vec![run(chunks[0])]
    };
    let mut best: Option<Displacements> = None;
    for r in results {
        if let Some(d) = r? {
            if best.as_ref().map_or(true, |b| better(&d, b)) {
                best = Some(d);
            }
        }
    }
    best.ok_or_else(|| "no origin to try".to_string())
}

/// The displacements at one origin of the search grid, `s` (as `displacements` finds them there): for N73's
/// propagation, which moves the positions slightly and recomputes at the origin the search chose.
pub fn displacements_at(plat: &[[f64; 3]; 3], pos: &[[f64; 3]], sp: &[i32], h_ops: &[Op], g_ops: &[Op], origin: Origin, s: [f64; 3]) -> Result<Displacements, String> {
    let proj = projector(h_ops);
    let moved: Vec<[f64; 3]> = pos.iter().map(|x| [0, 1, 2].map(|c| x[c] + s[c])).collect();
    let mut d = attempt(plat, &moved, sp, h_ops, g_ops, origin, &proj)?;
    d.averaged = d.averaged.iter().map(|x| [0, 1, 2].map(|c| x[c] - s[c])).collect();
    d.shift = [0, 1, 2].map(|c| d.shift[c] + s[c]);
    d.origin = s;
    Ok(d)
}

/// One pairing and average at the origin the positions are given in.
fn attempt(plat: &[[f64; 3]; 3], pos: &[[f64; 3]], sp: &[i32], h_ops: &[Op], g_ops: &[Op], origin: Origin, proj: &[[f64; 3]; 3]) -> Result<Displacements, String> {
    // coset representatives of H in G
    let mut reps: Vec<Op> = Vec::new();
    let mut covered: std::collections::HashSet<Op> = std::collections::HashSet::new();
    for g in g_ops {
        if covered.contains(g) {
            continue;
        }
        reps.push(*g);
        for h in h_ops {
            covered.insert(g.mul(h));
        }
    }
    let n_at = pos.len();
    let mut sum = vec![[0.0f64; 3]; n_at];
    let mut species: Vec<i32> = sp.to_vec();
    species.sort();
    species.dedup();
    for g in &reps {
        let wi = inverse_rot(&g.r);
        let img: Vec<[f64; 3]> = pos.iter().map(|x| apply(g, x)).collect();
        for s in &species {
            let idx: Vec<usize> = (0..n_at).filter(|&k| sp[k] == *s).collect();
            let cost: Vec<Vec<f64>> = idx.iter().map(|&j| idx.iter().map(|&k| {
                let d = nearest(plat, [0, 1, 2].map(|c| pos[k][c] - img[j][c])).1;
                d * d
            }).collect()).collect();
            let a = assignment(&cost);
            for (r, &j) in idx.iter().enumerate() {
                let k = idx[a[r]];
                // δ = x_k − g(x_j) (nearest image); g⁻¹(x_k) − x_j = W⁻¹ δ
                let (delta, _) = nearest(plat, [0, 1, 2].map(|c| pos[k][c] - img[j][c]));
                for c in 0..3 {
                    sum[j][c] += (0..3).map(|e| wi[c][e] * delta[e]).sum::<f64>();
                }
            }
        }
    }
    let n = reps.len() as f64;
    let first: Vec<[f64; 3]> = pos.iter().zip(&sum).map(|(x, s)| [0, 1, 2].map(|c| x[c] + s[c] / n)).collect();
    // then made exactly G-symmetric: averaged over every operator of G (the Reynolds projector), each pairing found
    // again by optimal assignment on the current structure, until it no longer moves
    let mut cur = first;
    for _ in 0..8 {
        let mut acc = vec![[0.0f64; 3]; n_at];
        for g in g_ops {
            let wi = inverse_rot(&g.r);
            let img: Vec<[f64; 3]> = cur.iter().map(|x| apply(g, x)).collect();
            for s in &species {
                let idx: Vec<usize> = (0..n_at).filter(|&k| sp[k] == *s).collect();
                let cost: Vec<Vec<f64>> = idx.iter().map(|&j| idx.iter().map(|&k| {
                    let d = nearest(plat, [0, 1, 2].map(|c| cur[k][c] - img[j][c])).1;
                    d * d
                }).collect()).collect();
                let a = assignment(&cost);
                for (r, &j) in idx.iter().enumerate() {
                    let k = idx[a[r]];
                    let (delta, _) = nearest(plat, [0, 1, 2].map(|c| cur[k][c] - img[j][c]));
                    for c in 0..3 {
                        acc[j][c] += (0..3).map(|e| wi[c][e] * delta[e]).sum::<f64>();
                    }
                }
            }
        }
        let next: Vec<[f64; 3]> = cur.iter().zip(&acc).map(|(x, a)| [0, 1, 2].map(|c| x[c] + a[c] / g_ops.len() as f64)).collect();
        let moved = cur.iter().zip(&next).map(|(a, b)| nearest(plat, [0, 1, 2].map(|c| b[c] - a[c])).1).fold(0.0, f64::max);
        cur = next;
        if moved < 1e-12 {
            break;
        }
    }
    let mut du: Vec<[f64; 3]> = pos.iter().zip(&cur).map(|(x, y)| nearest(plat, [0, 1, 2].map(|c| y[c] - x[c])).0).collect();
    // remove a uniform part along H's polar directions (`proj`, onto what every rotation of H fixes)
    let shift: [f64; 3] = match origin {
        Origin::Mean | Origin::MeanSearch => {
            let mean: [f64; 3] = [0, 1, 2].map(|c| du.iter().map(|d| d[c]).sum::<f64>() / n_at.max(1) as f64);
            [0, 1, 2].map(|i| (0..3).map(|j| proj[i][j] * mean[j]).sum())
        }
        Origin::Minimax => minimax_shift(plat, &du, proj),
        Origin::Fixed => [0.0; 3],
    };
    for d in du.iter_mut() {
        for c in 0..3 {
            d[c] -= shift[c];
        }
    }
    let averaged: Vec<[f64; 3]> = pos.iter().zip(&du).map(|(x, d)| [0, 1, 2].map(|c| x[c] + d[c])).collect();
    let per_atom: Vec<f64> = du.iter().map(|d| {
        let x = cart(plat, *d);
        (x[0] * x[0] + x[1] * x[1] + x[2] * x[2]).sqrt()
    }).collect();
    let max = per_atom.iter().copied().fold(0.0, f64::max);
    let mean_d = per_atom.iter().sum::<f64>() / n_at.max(1) as f64;
    // the certificate: G keeps the averaged structure (shifted back by the origin removed, which G need not keep)
    let back: Vec<[f64; 3]> = averaged.iter().map(|x| [0, 1, 2].map(|c| x[c] + shift[c])).collect();
    let check = crate::verify(plat, &back, sp, g_ops);
    Ok(Displacements { per_atom, max, mean: mean_d, averaged, check, shift, origin: [0.0; 3] })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_hungarian_method_finds_the_cheapest_assignment() {
        let c = vec![vec![4.0, 1.0, 3.0], vec![2.0, 0.0, 5.0], vec![3.0, 2.0, 2.0]];
        let a = assignment(&c);
        let total: f64 = a.iter().enumerate().map(|(i, &j)| c[i][j]).sum();
        assert_eq!(total, 5.0);
    }

    fn largest(plat: &[[f64; 3]; 3], du: &[[f64; 3]], s: [f64; 3]) -> f64 {
        du.iter().map(|d| {
            let x = cart(plat, [0, 1, 2].map(|c| d[c] - s[c]));
            (x[0] * x[0] + x[1] * x[1] + x[2] * x[2]).sqrt()
        }).fold(0.0, f64::max)
    }

    #[test]
    fn the_minimax_origin_of_batio3_is_pseudo_s() {
        // BaTiO₃ in P4mm towards P4/mmm (S27): displacements along c only, in fractions of c = 4.02 Å
        let plat = [[3.999, 0.0, 0.0], [0.0, 3.999, 0.0], [0.0, 0.0, 4.02]];
        let du: Vec<[f64; 3]> = [0.0, -0.08, 0.03, 0.08, 0.08].iter().map(|&z| [0.0, 0.0, z]).collect();
        let proj = [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 1.0]];
        let s = minimax_shift(&plat, &du, &proj);
        assert!((largest(&plat, &du, s) - 0.3216).abs() < 1e-9, "{}", largest(&plat, &du, s));
        // the mean convention gives Ti 0.41 Å (L037)
        let mean = du.iter().map(|d| d[2]).sum::<f64>() / du.len() as f64;
        assert!((largest(&plat, &du, [0.0, 0.0, mean]) - 0.41004).abs() < 1e-4);
    }

    #[test]
    fn a_polar_structure_given_with_a_shifted_origin_is_paired_where_it_belongs() {
        // H = P2 (twofold along c, polar along c), G = P2/m (the mirror z → −z added). Species 1 at z = 0.21, 0.81
        // (symmetric about z = 0.01), species 2 at 0.1, 0.9 (about z = 0): no one mirror fits both, the best one at
        // z = 0.005 leaves each atom 0.005 c = 0.04 Å away. Given with the origin moved by a quarter of c.
        let plat = [[4.0, 0.0, 0.0], [0.0, 4.0, 0.0], [0.0, 0.0, 8.0]];
        let id = Op { r: [[1, 0, 0], [0, 1, 0], [0, 0, 1]], t: [0, 0, 0] };
        let two = Op { r: [[-1, 0, 0], [0, -1, 0], [0, 0, 1]], t: [0, 0, 0] };
        let m = Op { r: [[1, 0, 0], [0, 1, 0], [0, 0, -1]], t: [0, 0, 0] };
        let inv = Op { r: [[-1, 0, 0], [0, -1, 0], [0, 0, -1]], t: [0, 0, 0] };
        let (h, g) = (vec![id, two], vec![id, two, m, inv]);
        let pos = vec![[0.0, 0.0, 0.46], [0.0, 0.0, 0.06], [0.0, 0.0, 0.35], [0.0, 0.0, 0.15]];
        let sp = vec![1, 1, 2, 2];
        let d = displacements(&plat, &pos, &sp, &h, &g, Origin::Minimax).unwrap();
        assert!(d.check < 1e-9);
        assert!((d.max - 0.04).abs() < 1e-9, "{}", d.max);
        // at the given origin alone (no search) the pairing sends the atoms to the mirror planes instead
        let at = attempt(&plat, &pos, &sp, &h, &g, Origin::Minimax, &projector(&h)).unwrap();
        assert!(at.max > 0.4, "{}", at.max);
        // N38: the default convention with the search finds it too; without it, it pairs consistently but far
        let dm = displacements(&plat, &pos, &sp, &h, &g, Origin::MeanSearch).unwrap();
        assert!(dm.check < 1e-9);
        assert!(dm.max < 0.1, "{}", dm.max);
        let d0 = displacements(&plat, &pos, &sp, &h, &g, Origin::Mean).unwrap();
        assert!(d0.check < 1e-9 && d0.max > 0.4, "{} {}", d0.check, d0.max);
    }

    #[test]
    fn the_minimax_origin_beats_every_shift_of_a_fine_grid() {
        // a monoclinic cell, displacements with parts across V too; V of dimension 1, 2 and 3
        let plat = [[5.1, 0.0, 0.0], [0.0, 6.3, 0.0], [-1.2, 0.0, 7.4]];
        let mut seed = 12345u64;
        let mut rnd = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) as f64 / (1u64 << 31) as f64) - 0.5
        };
        let du: Vec<[f64; 3]> = (0..9).map(|_| [0.1 * rnd(), 0.1 * rnd(), 0.1 * rnd()]).collect();
        let projs = [
            [[0.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 0.0]],
            [[1.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 1.0]],
            [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
        ];
        for proj in &projs {
            let s = minimax_shift(&plat, &du, proj);
            // s lies in V
            let ps: [f64; 3] = [0, 1, 2].map(|i| (0..3).map(|j| proj[i][j] * s[j]).sum());
            assert!((0..3).all(|i| (ps[i] - s[i]).abs() < 1e-12));
            let best = largest(&plat, &du, s);
            let steps = 24;
            let free: Vec<usize> = (0..3).filter(|&i| proj[i][i] > 0.5).collect();
            let mut grid_best = f64::INFINITY;
            let total = (steps + 1usize).pow(free.len() as u32);
            for n in 0..total {
                let mut t = [0.0; 3];
                let mut m = n;
                for &i in &free {
                    t[i] = -0.1 + 0.2 * (m % (steps + 1)) as f64 / steps as f64;
                    m /= steps + 1;
                }
                grid_best = grid_best.min(largest(&plat, &du, t));
            }
            assert!(best <= grid_best + 1e-12, "dim {}: {best} > grid {grid_best}", free.len());
            // and no small step from s does better (it is a minimum, not just better than the grid)
            for &i in &free {
                for dir in [-1e-6, 1e-6] {
                    let mut t = s;
                    t[i] += dir;
                    assert!(largest(&plat, &du, t) >= best - 1e-12);
                }
            }
        }
    }
}
