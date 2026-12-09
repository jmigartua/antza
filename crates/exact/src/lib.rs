//! Exact arithmetic for the symmetry engine (M01, roadmap R2): 3 × 3 integer matrices, their Hermite and Smith
//! normal forms, and the sublattices of a lattice. No floating point, no dependency.
//!
//! A lattice is given by a basis written as the **columns** of an integer matrix `B` (in the coordinates of the
//! parent lattice, which is Z³). Two bases give the same lattice when `B' = B U` with `U` unimodular. The Hermite
//! normal form used here is the unique `H = B U` that is upper triangular with a positive diagonal and, in each row,
//! the entries right of the diagonal reduced: `0 ≤ h[i][j] < h[i][i]` for `j > i`. Its determinant is the index of
//! the sublattice. The same convention is checked in Lean (`lean/Antza/Lattice.lean`, `isHNF`).

pub type M = [[i64; 3]; 3];

pub const I3: M = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];

pub fn mul(a: &M, b: &M) -> M {
    let mut c = [[0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            c[i][j] = (0..3).map(|k| a[i][k] * b[k][j]).sum();
        }
    }
    c
}

pub fn det(m: &M) -> i64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}

/// The adjugate: `adj(m) · m = det(m) · I`.
pub fn adj(m: &M) -> M {
    let c = |i: usize, j: usize| {
        let r: Vec<usize> = (0..3).filter(|&x| x != i).collect();
        let s: Vec<usize> = (0..3).filter(|&x| x != j).collect();
        let minor = m[r[0]][s[0]] * m[r[1]][s[1]] - m[r[0]][s[1]] * m[r[1]][s[0]];
        if (i + j) % 2 == 0 { minor } else { -minor }
    };
    let mut a = [[0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            a[j][i] = c(i, j);
        }
    }
    a
}

fn col_swap(m: &mut M, u: &mut M, a: usize, b: usize) {
    for r in 0..3 {
        m[r].swap(a, b);
        u[r].swap(a, b);
    }
}

/// col_a ← col_a − q · col_b (on the matrix and on the accumulated unimodular transform).
fn col_sub(m: &mut M, u: &mut M, a: usize, b: usize, q: i64) {
    for r in 0..3 {
        m[r][a] -= q * m[r][b];
        u[r][a] -= q * u[r][b];
    }
}

fn col_neg(m: &mut M, u: &mut M, a: usize) {
    for r in 0..3 {
        m[r][a] = -m[r][a];
        u[r][a] = -u[r][a];
    }
}

/// The Hermite normal form `H = B U` of a nonsingular basis `B`, and `U` (unimodular).
pub fn hnf(b: &M) -> (M, M) {
    assert!(det(b) != 0, "hnf: singular basis");
    let mut h = *b;
    let mut u = I3;
    // Row by row from the bottom: gather the row's gcd into the pivot column with Euclid's column operations.
    for p in (0..3).rev() {
        loop {
            // the columns 0..=p still free; pick the nonzero entry of row p with the smallest absolute value
            let nz: Vec<usize> = (0..=p).filter(|&c| h[p][c] != 0).collect();
            let piv = *nz.iter().min_by_key(|&&c| h[p][c].abs()).expect("nonsingular");
            if piv != p {
                col_swap(&mut h, &mut u, piv, p);
            }
            let mut done = true;
            for c in 0..p {
                if h[p][c] != 0 {
                    let q = h[p][c].div_euclid(h[p][p]);
                    col_sub(&mut h, &mut u, c, p, q);
                    if h[p][c] != 0 {
                        done = false;
                    }
                }
            }
            if done {
                break;
            }
        }
        if h[p][p] < 0 {
            col_neg(&mut h, &mut u, p);
        }
    }
    // Reduce right of the diagonal, row 1 before row 0 (a column operation by column i changes only rows ≤ i).
    for i in (0..2).rev() {
        for j in (i + 1)..3 {
            let q = h[i][j].div_euclid(h[i][i]);
            col_sub(&mut h, &mut u, j, i, q);
        }
    }
    (h, u)
}

pub fn is_hnf(h: &M) -> bool {
    h[1][0] == 0 && h[2][0] == 0 && h[2][1] == 0 && (0..3).all(|i| h[i][i] > 0)
        && (0..3).all(|i| ((i + 1)..3).all(|j| 0 <= h[i][j] && h[i][j] < h[i][i]))
}

/// Every sublattice of Z³ of index `n`, as its Hermite basis, in a fixed order.
pub fn sublattices(n: i64) -> Vec<M> {
    let mut out = Vec::new();
    for a in 1..=n {
        if n % a != 0 {
            continue;
        }
        for d in 1..=(n / a) {
            if (n / a) % d != 0 {
                continue;
            }
            let f = n / a / d;
            for b in 0..a {
                for c in 0..a {
                    for e in 0..d {
                        out.push([[a, b, c], [0, d, e], [0, 0, f]]);
                    }
                }
            }
        }
    }
    out
}

/// The number of sublattices of index n of a three-dimensional lattice by the closed formula Σ_{d|n} d σ(d)
/// (OEIS A001001), independent of the enumeration above.
pub fn sublattice_count_formula(n: i64) -> i64 {
    let sigma = |m: i64| (1..=m).filter(|k| m % k == 0).sum::<i64>();
    (1..=n).filter(|d| n % d == 0).map(|d| d * sigma(d)).sum()
}

/// `R` keeps the lattice `H Z³`: `H⁻¹ R H` is an integer matrix, returned as the witness X with `R H = H X`.
pub fn kept_by(h: &M, r: &M) -> Option<M> {
    let rh = mul(r, h);
    let num = mul(&adj(h), &rh); // = det(h) · H⁻¹ R H
    let dt = det(h);
    let mut x = [[0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            if num[i][j] % dt != 0 {
                return None;
            }
            x[i][j] = num[i][j] / dt;
        }
    }
    debug_assert_eq!(mul(h, &x), rh);
    Some(x)
}

/// The Smith normal form `D = U B V`: diagonal, positive, d1 | d2 | d3; returns (D, U, V).
pub fn snf(b: &M) -> (M, M, M) {
    let mut d = *b;
    let mut u = I3;
    let mut v = I3;
    let row_op = |d: &mut M, u: &mut M, a: usize, c: usize, q: i64| {
        for k in 0..3 {
            d[a][k] -= q * d[c][k];
            u[a][k] -= q * u[c][k];
        }
    };
    for t in 0..3 {
        loop {
            // smallest nonzero entry of the lower-right block to (t, t)
            let mut best: Option<(usize, usize)> = None;
            for i in t..3 {
                for j in t..3 {
                    if d[i][j] != 0 && best.is_none_or(|(bi, bj)| d[i][j].abs() < d[bi][bj].abs()) {
                        best = Some((i, j));
                    }
                }
            }
            let Some((bi, bj)) = best else { break };
            d.swap(t, bi);
            u.swap(t, bi);
            for r in 0..3 {
                d[r].swap(t, bj);
                v[r].swap(t, bj);
            }
            let mut clean = true;
            for i in (t + 1)..3 {
                let q = d[i][t].div_euclid(d[t][t]);
                row_op(&mut d, &mut u, i, t, q);
                if d[i][t] != 0 {
                    clean = false;
                }
            }
            for j in (t + 1)..3 {
                let q = d[t][j].div_euclid(d[t][t]);
                for r in 0..3 {
                    d[r][j] -= q * d[r][t];
                    v[r][j] -= q * v[r][t];
                }
                if d[t][j] != 0 {
                    clean = false;
                }
            }
            if !clean {
                continue;
            }
            // divisibility: if d[t][t] does not divide some later entry, fold that row in and repeat
            let bad = ((t + 1)..3).flat_map(|i| ((t + 1)..3).map(move |j| (i, j))).find(|&(i, j)| d[i][j] % d[t][t] != 0);
            match bad {
                Some((i, _)) => {
                    for k in 0..3 {
                        d[t][k] += d[i][k];
                        u[t][k] += u[i][k];
                    }
                }
                None => break,
            }
        }
        if d[t][t] < 0 {
            for k in 0..3 {
                d[t][k] = -d[t][k];
                u[t][k] = -u[t][k];
            }
        }
    }
    (d, u, v)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A small deterministic generator of unimodular matrices (products of elementary column operations).
    fn unimodular(seed: u64) -> M {
        let mut s = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut u = I3;
        for _ in 0..6 {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let a = (s >> 33) as usize % 3;
            let b = (a + 1 + (s >> 40) as usize % 2) % 3;
            let q = ((s >> 50) % 5) as i64 - 2;
            for r in 0..3 {
                u[r][a] += q * u[r][b];
            }
        }
        assert_eq!(det(&u).abs(), 1);
        u
    }

    #[test]
    fn hnf_recovers_every_sublattice_from_a_scrambled_basis() {
        for n in 1..=24 {
            for (k, h) in sublattices(n).iter().enumerate() {
                assert!(is_hnf(h));
                let scrambled = mul(h, &unimodular(n as u64 * 1000 + k as u64));
                let (h2, u) = hnf(&scrambled);
                assert_eq!(&h2, h, "n = {n}");
                assert_eq!(mul(&scrambled, &u), h2);
                assert_eq!(det(&u).abs(), 1);
            }
        }
    }

    #[test]
    fn sublattice_counts_equal_the_closed_formula_up_to_64() {
        for n in 1..=64 {
            assert_eq!(sublattices(n).len() as i64, sublattice_count_formula(n), "n = {n}");
        }
    }

    #[test]
    fn smith_forms_are_diagonal_dividing_and_unimodular() {
        for n in 1..=12 {
            for (k, h) in sublattices(n).iter().enumerate() {
                let b = mul(&unimodular(k as u64 + 7), &mul(h, &unimodular(k as u64 + 11)));
                let (d, u, v) = snf(&b);
                assert_eq!(mul(&mul(&u, &b), &v), d);
                assert_eq!(det(&u).abs(), 1);
                assert_eq!(det(&v).abs(), 1);
                assert!(d[0][1] == 0 && d[0][2] == 0 && d[1][0] == 0 && d[1][2] == 0 && d[2][0] == 0 && d[2][1] == 0);
                assert!(d[0][0] > 0 && d[1][1] % d[0][0] == 0 && d[2][2] % d[1][1] == 0);
                assert_eq!(d[0][0] * d[1][1] * d[2][2], n);
            }
        }
    }
}

/// The Hermite basis (columns, the convention of `hnf`) of the lattice spanned by any number of integer vectors of
/// full rank: each vector is folded into the current basis by column operations on the 3 × 4 matrix [basis | v].
pub fn lattice_hnf(vectors: &[[i64; 3]]) -> M {
    assert!(vectors.len() >= 3, "lattice_hnf: at least three vectors");
    let mut b: M = [[0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            b[i][j] = vectors[j][i];
        }
    }
    let mut b = if det(&b) != 0 { hnf(&b).0 } else { fold_singular(vectors) };
    for v in &vectors[3..] {
        b = fold(&b, v);
    }
    b
}

/// The Hermite basis of the lattice spanned by the columns of `b` (nonsingular) and the vector `v`.
fn fold(b: &M, v: &[i64; 3]) -> M {
    // 3 × 4 matrix; gather each row's gcd into the pivot column from the bottom, as in `hnf`
    let mut m = [[0i64; 4]; 3];
    for i in 0..3 {
        for j in 0..3 {
            m[i][j] = b[i][j];
        }
        m[i][3] = v[i];
    }
    for p in (0..3).rev() {
        loop {
            let nz: Vec<usize> = (0..=3).filter(|&c| (c <= p || c == 3) && m[p][c] != 0).collect();
            let piv = *nz.iter().min_by_key(|&&c| m[p][c].abs()).expect("full rank");
            if piv != p {
                for r in 0..3 {
                    m[r].swap(piv, p);
                }
            }
            let mut done = true;
            for c in (0..p).chain(std::iter::once(3)) {
                if m[p][c] != 0 {
                    let q = m[p][c].div_euclid(m[p][p]);
                    for r in 0..3 {
                        m[r][c] -= q * m[r][p];
                    }
                    if m[p][c] != 0 {
                        done = false;
                    }
                }
            }
            if done {
                break;
            }
        }
    }
    let mut out = [[0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            out[i][j] = m[i][j];
        }
    }
    hnf(&out).0
}

fn fold_singular(vectors: &[[i64; 3]]) -> M {
    // start from a large multiple of the unit cell, then fold every vector in
    let mut b = [[0i64; 3]; 3];
    let big = vectors.iter().flatten().map(|x| x.abs()).max().unwrap_or(1).max(1) * 1_000_003;
    for (i, row) in b.iter_mut().enumerate() {
        row[i] = big;
    }
    for v in vectors {
        b = fold(&b, v);
    }
    b
}

#[cfg(test)]
mod lattice_tests {
    use super::*;

    #[test]
    fn the_face_centred_lattice_has_index_four_in_its_cell() {
        // Z³ (in twelfths: 12 e_i) and the F centrings (0, ½, ½) …
        let v = [[12, 0, 0], [0, 12, 0], [0, 0, 12], [0, 6, 6], [6, 0, 6], [6, 6, 0]];
        let b = lattice_hnf(&v);
        assert!(is_hnf(&b));
        assert_eq!(det(&b), 12 * 12 * 12 / 4);
        // … and the body-centred one has index two
        let b = lattice_hnf(&[[12, 0, 0], [0, 12, 0], [0, 0, 12], [6, 6, 6]]);
        assert_eq!(det(&b), 12 * 12 * 12 / 2);
    }
}
