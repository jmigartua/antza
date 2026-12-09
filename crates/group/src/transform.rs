//! Transformations between settings (roadmap R2): an affine change of basis `Q = (P, p)`, kept exactly as
//! `P = M / d` (integer M, positive integer d) and `p = u / 24` (integer u, in 24ths so that origin shifts of 1/8 are
//! exact). An operator `g = {W|w}` of one setting becomes `Q⁻¹ g Q = {P⁻¹ W P | P⁻¹ (W p + w − p)}` in the other.
//!
//! In integers: with `A = adj(M)` and `D = det(M)`, `P⁻¹ W P = A W M / D` and, with `w` in seventy-seconds and p = u/24
//! (3u seventy-seconds), `P⁻¹(W p + w − p)` in seventy-seconds is `d A (3 W u + w − 3 u) / D`. `conj` returns `None`
//! when a division is not exact: the image is then not an operator in seventy-seconds of the target basis. The same arithmetic is written in Lean
//! (`lean/Antza/Transform.lean`), whose checker verifies the certificates.

use crate::Op;

pub type M = [[i64; 3]; 3];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tr {
    pub m: M,
    pub d: i64,
    pub u: [i64; 3],
}

fn mul(a: &M, b: &M) -> M {
    let mut c = [[0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            c[i][j] = (0..3).map(|k| a[i][k] * b[k][j]).sum();
        }
    }
    c
}
fn app(a: &M, v: &[i64; 3]) -> [i64; 3] {
    [0, 1, 2].map(|i| (0..3).map(|k| a[i][k] * v[k]).sum())
}
pub fn det(m: &M) -> i64 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
/// The adjugate, written entry by entry as in Lean's `M3.adj`.
pub fn adj(m: &M) -> M {
    [
        [m[1][1] * m[2][2] - m[1][2] * m[2][1], m[0][2] * m[2][1] - m[0][1] * m[2][2], m[0][1] * m[1][2] - m[0][2] * m[1][1]],
        [m[1][2] * m[2][0] - m[1][0] * m[2][2], m[0][0] * m[2][2] - m[0][2] * m[2][0], m[0][2] * m[1][0] - m[0][0] * m[1][2]],
        [m[1][0] * m[2][1] - m[1][1] * m[2][0], m[0][1] * m[2][0] - m[0][0] * m[2][1], m[0][0] * m[1][1] - m[0][1] * m[1][0]],
    ]
}

pub const IDENTITY: Tr = Tr { m: [[1, 0, 0], [0, 1, 0], [0, 0, 1]], d: 1, u: [0, 0, 0] };

impl Tr {
    /// `Q⁻¹ g Q`, or None when it is not an operator in seventy-seconds of the target basis. `g`'s translation is used
    /// as given (not reduced), so that a lattice translation `{I | 72 e_i}` can be conjugated too.
    pub fn conj(&self, g: &Op) -> Option<Op> {
        let dt = det(&self.m);
        if dt == 0 {
            return None;
        }
        let a = adj(&self.m);
        let w = g.r.map(|r| r.map(|x| x as i64));
        let wn = mul(&mul(&a, &w), &self.m);
        let mut r = [[0i32; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                if wn[i][j] % dt != 0 {
                    return None;
                }
                r[i][j] = (wn[i][j] / dt) as i32;
            }
        }
        let t = [0, 1, 2].map(|i| g.t[i] as i64);
        let u3 = self.u.map(|x| 3 * x);
        let wu = app(&w, &u3);
        let v = [0, 1, 2].map(|i| wu[i] + t[i] - u3[i]);
        let n = app(&a, &v).map(|x| x * self.d);
        let mut tt = [0i32; 3];
        for i in 0..3 {
            if n[i] % dt != 0 {
                return None;
            }
            tt[i] = (n[i] / dt) as i32;
        }
        Some(Op::new(r, tt))
    }

    /// `Q⁻¹ = (P⁻¹, −P⁻¹ p)`: `P⁻¹ = d A / D`, kept with a positive denominator; None when `−P⁻¹ p` is not in 24ths.
    pub fn inverse(&self) -> Option<Tr> {
        let dt = det(&self.m);
        if dt == 0 {
            return None;
        }
        let s = dt.signum();
        let a = adj(&self.m);
        let m = a.map(|r| r.map(|x| x * self.d * s));
        let pu = app(&a, &self.u).map(|x| -x * self.d);
        if pu.iter().any(|x| x % dt != 0) {
            return None;
        }
        Some(Tr { m, d: dt.abs(), u: pu.map(|x| x / dt) })
    }

    /// First `self`, then `next` (written in the frame `self` leads to): `(P₁P₂, p₁ + P₁p₂)`, the matrix and its
    /// denominator divided by their common factor; None when the origin is not in 24ths.
    pub fn then(&self, next: &Tr) -> Option<Tr> {
        let mut m = mul(&self.m, &next.m);
        let mut d = self.d * next.d;
        let mu = app(&self.m, &next.u);
        if mu.iter().any(|x| x % self.d != 0) {
            return None;
        }
        let u = [0, 1, 2].map(|i| self.u[i] + mu[i] / self.d);
        let g = m.iter().flatten().fold(d, |g, &x| gcd(g, x));
        if g > 1 {
            m = m.map(|r| r.map(|x| x / g));
            d /= g;
        }
        Some(Tr { m, d, u })
    }
}

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

/// The three lattice translations of a basis, unreduced: `{I | e_i}` with `e_i` = 72 seventy-seconds.
pub fn unit_translations() -> [Op; 3] {
    let i = crate::IDENTITY;
    let n = crate::DEN;
    [Op { r: i, t: [n, 0, 0] }, Op { r: i, t: [0, n, 0] }, Op { r: i, t: [0, 0, n] }]
}

/// `Q` carries the group `from` (its generators) into the group `to` (all its operators modulo its lattice): every
/// generator and every lattice translation of `from`, conjugated, is an operator of `to`.
pub fn carries(q: &Tr, from_gens: &[Op], to: &std::collections::HashSet<Op>) -> bool {
    from_gens.iter().chain(unit_translations().iter()).all(|g| q.conj(g).is_some_and(|x| to.contains(&x)))
}

/// A pre-filter on the origin (V02, shared with the normaliser search since V03): for the first generator that is not
/// a pure translation, the translation numerator is linear in u, n = K u + c with K = 3 d A (W − I) and c = d A w; a
/// shift passes only when n / D is exact and lands, modulo the lattice, on a translation that the target pairs with
/// the conjugated rotation (a short list since D16: the table of seventy-seconds would have 373 248 entries). A necessary condition of `carries` (same arithmetic): it never rejects a shift `carries`
/// would accept. Call it only for a matrix whose rotation parts already conjugate exactly into the target.
pub struct OriginFilter {
    pre: Option<(M, [i64; 3], Vec<[i64; 3]>)>,
    dt: i64,
}

impl OriginFilter {
    pub fn new(m: &M, d: i64, gens: &[Op], target: &std::collections::HashSet<Op>) -> OriginFilter {
        let dt = det(m);
        let a = adj(m);
        let pre = gens.iter().find(|g| g.r != crate::IDENTITY).map(|g| {
            let w = g.r.map(|r| r.map(|x| x as i64));
            let wn = mul(&mul(&a, &w), m);
            let rot: [[i32; 3]; 3] = wn.map(|r| r.map(|x| (x / dt) as i32));
            let mut wmi = w;
            for (i, row) in wmi.iter_mut().enumerate() {
                row[i] -= 1;
            }
            let k = mul(&a, &wmi).map(|r| r.map(|x| 3 * x * d));
            let c = app(&a, &g.t.map(|x| x as i64)).map(|x| x * d);
            let allowed: Vec<[i64; 3]> = target.iter().filter(|o| o.r == rot).map(|o| o.t.map(|x| x as i64)).collect();
            (k, c, allowed)
        });
        OriginFilter { pre, dt }
    }

    #[inline]
    pub fn passes(&self, u: [i64; 3]) -> bool {
        let Some((k, c, allowed)) = &self.pre else { return true };
        let n = [0, 1, 2].map(|i| k[i][0] * u[0] + k[i][1] * u[1] + k[i][2] * u[2] + c[i]);
        if n.iter().any(|x| x % self.dt != 0) {
            return false;
        }
        let t = n.map(|x| (x / self.dt).rem_euclid(crate::DEN as i64));
        allowed.contains(&t)
    }
}

/// The candidate matrices: every integer matrix with entries in {−1, 0, 1} and determinant ±1, nearest the identity
/// first (fewest entries that differ from it); for a rhombohedral type, also each of them times the obverse matrix
/// R → H and times its inverse.
pub fn candidates(rhombohedral: bool) -> Vec<(M, i64)> {
    let mut us: Vec<M> = Vec::new();
    for code in 0..3i64.pow(9) {
        let mut c = code;
        let mut m = [[0i64; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                m[i][j] = c % 3 - 1;
                c /= 3;
            }
        }
        if det(&m).abs() == 1 {
            us.push(m);
        }
    }
    let id = IDENTITY.m;
    us.sort_by_key(|m| (0..3).flat_map(|i| (0..3).map(move |j| (i, j))).filter(|&(i, j)| m[i][j] != id[i][j]).count());
    let mut out: Vec<(M, i64)> = us.iter().map(|m| (*m, 1)).collect();
    if rhombohedral {
        let obv: M = [[1, 0, 1], [-1, 1, 1], [0, -1, 1]];
        let obv_inv3: M = [[2, -1, -1], [1, 1, -2], [1, 1, 1]];
        for m in &us {
            out.push((mul(m, &obv), 1));
            out.push((mul(m, &obv_inv3), 3));
        }
    }
    out
}

/// A transformation carrying the group with generators `gens_a` (operators `set_a`) onto the group `set_b`
/// (generators `gens_b`): both ways, so the two groups are the same up to the change of basis. Origin shifts searched
/// in 24ths of a lattice vector.
pub fn find(gens_a: &[Op], set_a: &std::collections::HashSet<Op>, gens_b: &[Op], set_b: &std::collections::HashSet<Op>, rhombohedral: bool) -> Option<Tr> {
    // The candidate list is the same for every pair: built once (and sorted once) for the whole run.
    static PLAIN: std::sync::OnceLock<Vec<(M, i64)>> = std::sync::OnceLock::new();
    static RHOMBO: std::sync::OnceLock<Vec<(M, i64)>> = std::sync::OnceLock::new();
    let list = if rhombohedral { RHOMBO.get_or_init(|| candidates(true)) } else { PLAIN.get_or_init(|| candidates(false)) };
    let rots_b: std::collections::HashSet<[[i32; 3]; 3]> = set_b.iter().map(|o| o.r).collect();
    for &(m, d) in list {
        let probe = Tr { m, d, u: [0, 0, 0] };
        // rotation parts and lattice translations do not depend on the origin: test them first
        let dt = det(&m);
        let rot_ok = gens_a.iter().all(|g| {
            let wn = mul(&mul(&adj(&m), &g.r.map(|r| r.map(|x| x as i64))), &m);
            wn.iter().flatten().all(|x| x % dt == 0) && rots_b.contains(&wn.map(|r| r.map(|x| (x / dt) as i32)))
        });
        if !rot_ok || !unit_translations().iter().all(|t| probe.conj(t).is_some_and(|x| set_b.contains(&x))) {
            continue;
        }
        let pre = OriginFilter::new(&m, d, gens_a, set_b);
        for u0 in 0..24 {
            for u1 in 0..24 {
                for u2 in 0..24 {
                    if !pre.passes([u0, u1, u2]) {
                        continue;
                    }
                    let q = Tr { m, d, u: [u0, u1, u2] };
                    if carries(&q, gens_a, set_b) {
                        if let Some(qi) = q.inverse() {
                            if carries(&qi, gens_b, set_a) {
                                return Some(q);
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_inverse_undoes_the_transformation() {
        // a unimodular change of basis keeps the lattice, so operators modulo it come back exactly
        let q = Tr { m: [[0, 1, 0], [1, 0, 0], [0, 0, -1]], d: 1, u: [6, 0, 12] };
        let qi = q.inverse().unwrap();
        let g = Op::new([[0, -1, 0], [1, -1, 0], [0, 0, 1]], [0, 0, 24]);
        let x = q.conj(&g).unwrap();
        assert_eq!(qi.conj(&x), Some(g));
        // adj(M) M = det(M) I
        let r = [[1, 0, 1], [-1, 1, 1], [0, -1, 1]];
        assert_eq!(mul(&adj(&r), &r), [[3, 0, 0], [0, 3, 0], [0, 0, 3]]);
    }
}
