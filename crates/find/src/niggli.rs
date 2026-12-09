//! Cell reduction and the metric test (roadmap R5; moved from R2 on 24 November 2026, L011).
//!
//! `niggli`: the Niggli-reduced basis by Křivý and Gruber's algorithm (S25: Acta Cryst. A32 (1976) 297; the tolerance
//! handling of Grosse-Kunstleve, Sauter and Adams, S26: Acta Cryst. A60 (2004) 1), carried out on the basis vectors
//! themselves, so that the integer matrix taking the input basis to the reduced one is kept exactly.
//! `metric_strain`: PSEUDO's metric test: how far a cell's metric is from one a set of rotations keeps
//! (the metric averaged over them), as a relative strain.

type V = [f64; 3];

fn dot(a: &V, b: &V) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}
fn comb(x: &[V; 3], m: &[[i64; 3]; 3]) -> [V; 3] {
    // the new basis vector k is Σ_j m[j][k] x_j (columns of m are the new vectors in the old basis)
    [0, 1, 2].map(|k| [0, 1, 2].map(|c| (0..3).map(|j| m[j][k] as f64 * x[j][c]).sum()))
}
fn mmul(a: &[[i64; 3]; 3], b: &[[i64; 3]; 3]) -> [[i64; 3]; 3] {
    [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| a[i][k] * b[k][j]).sum()))
}

/// The Niggli parameters (A, B, C, ξ, η, ζ) = (a·a, b·b, c·c, 2b·c, 2a·c, 2a·b).
pub fn params(x: &[V; 3]) -> [f64; 6] {
    [dot(&x[0], &x[0]), dot(&x[1], &x[1]), dot(&x[2], &x[2]), 2.0 * dot(&x[1], &x[2]), 2.0 * dot(&x[0], &x[2]), 2.0 * dot(&x[0], &x[1])]
}

/// The Niggli-reduced basis (Cartesian rows) and the integer matrix P (columns: the reduced vectors in the input
/// basis). `eps` is relative to the cell's size.
pub fn niggli(lat: &[[f64; 3]; 3], eps_rel: f64) -> ([[f64; 3]; 3], [[i64; 3]; 3]) {
    let mut x = *lat;
    let mut p: [[i64; 3]; 3] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
    let scale = (params(&x)[0] + params(&x)[1] + params(&x)[2]) / 3.0;
    let e = eps_rel * scale;
    let lt = |a: f64, b: f64| a < b - e;
    let gt = |a: f64, b: f64| a > b + e;
    let eq = |a: f64, b: f64| !lt(a, b) && !gt(a, b);
    let apply = |x: &mut [V; 3], p: &mut [[i64; 3]; 3], m: [[i64; 3]; 3]| {
        *x = comb(x, &m);
        *p = mmul(p, &m);
    };
    for _ in 0..1000 {
        let [a, b, c, xi, eta, zeta] = params(&x);
        // 1
        if gt(a, b) || (eq(a, b) && gt(xi.abs(), eta.abs())) {
            apply(&mut x, &mut p, [[0, -1, 0], [-1, 0, 0], [0, 0, -1]]);
            continue;
        }
        // 2
        if gt(b, c) || (eq(b, c) && gt(eta.abs(), zeta.abs())) {
            apply(&mut x, &mut p, [[-1, 0, 0], [0, 0, -1], [0, -1, 0]]);
            continue;
        }
        // 3 and 4: the signs of ξ, η, ζ all positive, or all non-positive
        let sgn = |v: f64| if gt(v, 0.0) { 1 } else if lt(v, 0.0) { -1 } else { 0 };
        let (s1, s2, s3) = (sgn(xi), sgn(eta), sgn(zeta));
        if s1 * s2 * s3 > 0 {
            let (i, j, k) = (if s1 < 0 { -1 } else { 1 }, if s2 < 0 { -1 } else { 1 }, if s3 < 0 { -1 } else { 1 });
            if (i, j, k) != (1, 1, 1) {
                apply(&mut x, &mut p, [[i, 0, 0], [0, j, 0], [0, 0, k]]);
            }
        } else {
            let mut d = [1i64, 1, 1];
            if s1 > 0 { d[0] = -1; }
            if s2 > 0 { d[1] = -1; }
            if s3 > 0 { d[2] = -1; }
            if d[0] * d[1] * d[2] < 0 {
                // flip the one whose parameter is zero as well, so that the determinant stays +1
                if s1 == 0 { d[0] = -1 } else if s2 == 0 { d[1] = -1 } else if s3 == 0 { d[2] = -1 }
            }
            if d != [1, 1, 1] {
                apply(&mut x, &mut p, [[d[0], 0, 0], [0, d[1], 0], [0, 0, d[2]]]);
            }
        }
        let [a, b, _c, xi, eta, zeta] = params(&x);
        // 5
        if gt(xi.abs(), b) || (eq(xi, b) && lt(2.0 * eta, zeta)) || (eq(xi, -b) && lt(zeta, 0.0)) {
            let s = if xi > 0.0 { 1 } else { -1 };
            apply(&mut x, &mut p, [[1, 0, 0], [0, 1, -s], [0, 0, 1]]);
            continue;
        }
        // 6
        if gt(eta.abs(), a) || (eq(eta, a) && lt(2.0 * xi, zeta)) || (eq(eta, -a) && lt(zeta, 0.0)) {
            let s = if eta > 0.0 { 1 } else { -1 };
            apply(&mut x, &mut p, [[1, 0, -s], [0, 1, 0], [0, 0, 1]]);
            continue;
        }
        // 7
        if gt(zeta.abs(), a) || (eq(zeta, a) && lt(2.0 * xi, eta)) || (eq(zeta, -a) && lt(eta, 0.0)) {
            let s = if zeta > 0.0 { 1 } else { -1 };
            apply(&mut x, &mut p, [[1, -s, 0], [0, 1, 0], [0, 0, 1]]);
            continue;
        }
        // 8
        let sum = xi + eta + zeta + a + b;
        if lt(sum, 0.0) || (eq(sum, 0.0) && gt(2.0 * (a + eta) + zeta, 0.0)) {
            apply(&mut x, &mut p, [[1, 0, 1], [0, 1, 1], [0, 0, 1]]);
            continue;
        }
        let _ = c;
        return (x, p);
    }
    (x, p)
}

/// PSEUDO's metric test: the metric G = L Lᵀ (rows of L the basis vectors) averaged over the rotations R (in this
/// basis), G′ = ⟨Rᵀ G R⟩, a metric they all keep; the strain is the largest |G′ − G| over the largest |G|.
pub fn metric_strain(lat: &[[f64; 3]; 3], rotations: &[[[i32; 3]; 3]]) -> f64 {
    let g = [0, 1, 2].map(|i| [0, 1, 2].map(|j| dot(&lat[i], &lat[j])));
    let mut avg = [[0.0; 3]; 3];
    for r in rotations {
        for i in 0..3 {
            for j in 0..3 {
                avg[i][j] += (0..3).map(|k| (0..3).map(|l| r[k][i] as f64 * g[k][l] * r[l][j] as f64).sum::<f64>()).sum::<f64>();
            }
        }
    }
    let n = rotations.len().max(1) as f64;
    let top = g.iter().flatten().fold(0.0f64, |m, v| m.max(v.abs()));
    (0..3).flat_map(|i| (0..3).map(move |j| (i, j))).map(|(i, j)| (avg[i][j] / n - g[i][j]).abs()).fold(0.0, f64::max) / top
}

/// The cell made to keep the rotations exactly: its metric averaged over them, G′ = ⟨Rᵀ G R⟩ (the metric the strain of
/// `metric_strain` is measured against), and a basis with that metric (its Cholesky factor, rows); fractional
/// coordinates are unchanged. Used before a structure is searched again (the chain, N34).
pub fn ideal_cell(lat: &[[f64; 3]; 3], rotations: &[[[i32; 3]; 3]]) -> [[f64; 3]; 3] {
    let g = [0, 1, 2].map(|i| [0, 1, 2].map(|j| dot(&lat[i], &lat[j])));
    let mut avg = [[0.0; 3]; 3];
    for r in rotations {
        for i in 0..3 {
            for j in 0..3 {
                avg[i][j] += (0..3).map(|k| (0..3).map(|l| r[k][i] as f64 * g[k][l] * r[l][j] as f64).sum::<f64>()).sum::<f64>() / rotations.len() as f64;
            }
        }
    }
    let mut c = [[0.0f64; 3]; 3];
    for i in 0..3 {
        for j in 0..=i {
            let s = avg[i][j] - (0..j).map(|k| c[i][k] * c[j][k]).sum::<f64>();
            c[i][j] = if i == j { s.sqrt() } else { s / c[j][j] };
        }
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lattice;

    #[test]
    fn a_scrambled_cell_reduces_to_the_same_parameters() {
        let lat = lattice(5.1, 6.3, 7.7, 81.0, 97.0, 103.0);
        let (r0, _) = niggli(&lat, 1e-8);
        let p0 = params(&r0);
        for m in [[[1, 1, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 2], [0, 1, -1], [0, 0, 1]], [[2, 1, 0], [1, 1, 0], [3, 1, 1]], [[0, 1, 0], [0, 0, 1], [1, 0, 0]]] {
            let x = comb(&lat, &m);
            let (r, p) = niggli(&x, 1e-8);
            let q = params(&r);
            for k in 0..6 {
                assert!((q[k] - p0[k]).abs() < 1e-6 * (1.0 + p0[k].abs()), "{m:?}: {q:?} vs {p0:?}");
            }
            let det = p[0][0] * (p[1][1] * p[2][2] - p[1][2] * p[2][1]) - p[0][1] * (p[1][0] * p[2][2] - p[1][2] * p[2][0]) + p[0][2] * (p[1][0] * p[2][1] - p[1][1] * p[2][0]);
            assert_eq!(det.abs(), 1);
        }
    }

    #[test]
    fn the_metric_strain_of_a_cube_under_cubic_rotations_is_zero() {
        let cube = lattice(4.0, 4.0, 4.0, 90.0, 90.0, 90.0);
        let rots = [[[0, 1, 0], [0, 0, 1], [1, 0, 0]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]];
        assert!(metric_strain(&cube, &rots) < 1e-12);
        let tetra = lattice(4.0, 4.0, 4.1, 90.0, 90.0, 90.0);
        let s = metric_strain(&tetra, &rots);
        assert!(s > 0.01 && s < 0.05, "{s}");
    }
}
