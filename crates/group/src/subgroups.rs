//! Maximal subgroups (roadmap R4). This file: the maximal t-subgroups (translationengleiche).
//!
//! A t-subgroup H of a space group G keeps all of G's translations, so it is the full preimage of a subgroup of the
//! point group G/T, and conjugation by G acts on these as conjugation in the point group. Hence the maximal
//! t-subgroups of G, up to conjugacy in G, are the preimages of the maximal subgroups of the point group, up to
//! conjugacy in the point group. The point group has at most 48 elements: its subgroups are sets of rotations kept as
//! 64-bit masks, found as joins of cyclic subgroups. Every answer is written as an R1 subgroup certificate, checked by
//! the proved checker (T06).

use crate::{generators, Op};
use std::collections::{BTreeSet, HashMap};

type R = [[i32; 3]; 3];

fn rmul(a: &R, b: &R) -> R {
    let mut c = [[0; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            c[i][j] = (0..3).map(|k| a[i][k] * b[k][j]).sum();
        }
    }
    c
}

/// The point group as a list of rotations with its multiplication table and inverses.
struct PointGroup {
    rots: Vec<R>,
    table: Vec<Vec<usize>>,
    inv: Vec<usize>,
}

impl PointGroup {
    fn of(ops: &[Op]) -> PointGroup {
        let mut rots: Vec<R> = ops.iter().map(|o| o.r).collect::<BTreeSet<_>>().into_iter().collect();
        // identity first
        let id = crate::IDENTITY;
        rots.sort_by_key(|r| *r != id);
        let index: HashMap<R, usize> = rots.iter().enumerate().map(|(i, r)| (*r, i)).collect();
        let table: Vec<Vec<usize>> = rots.iter().map(|a| rots.iter().map(|b| index[&rmul(a, b)]).collect()).collect();
        let inv = (0..rots.len()).map(|i| (0..rots.len()).find(|&j| table[i][j] == 0).unwrap()).collect();
        PointGroup { rots, table, inv }
    }
    fn full(&self) -> u64 {
        if self.rots.len() == 64 { u64::MAX } else { (1u64 << self.rots.len()) - 1 }
    }
    fn closure(&self, mut m: u64) -> u64 {
        m |= 1;
        loop {
            let mut next = m;
            for i in 0..self.rots.len() {
                if m >> i & 1 == 1 {
                    for j in 0..self.rots.len() {
                        if m >> j & 1 == 1 {
                            next |= 1 << self.table[i][j];
                        }
                    }
                }
            }
            if next == m {
                return m;
            }
            m = next;
        }
    }
    fn subgroups(&self) -> BTreeSet<u64> {
        let cyclic: Vec<u64> = (0..self.rots.len()).map(|i| self.closure(1 << i)).collect::<BTreeSet<_>>().into_iter().collect();
        let mut all: BTreeSet<u64> = cyclic.iter().copied().collect();
        let mut frontier: Vec<u64> = all.iter().copied().collect();
        while let Some(a) = frontier.pop() {
            for c in &cyclic {
                let b = self.closure(a | c);
                if all.insert(b) {
                    frontier.push(b);
                }
            }
        }
        all
    }
    fn conj(&self, m: u64, g: usize) -> u64 {
        let mut out = 0;
        for h in 0..self.rots.len() {
            if m >> h & 1 == 1 {
                out |= 1 << self.table[self.table[g][h]][self.inv[g]];
            }
        }
        out
    }
}

/// A class of maximal t-subgroups: its index, the order of its point group, a representative's operators and a small
/// generating set of it.
pub struct TClass {
    pub index: usize,
    pub point_order: usize,
    pub class_size: usize,
    pub ops: Vec<Op>,
    pub gens: Vec<Op>,
}

/// The maximal t-subgroups of the group whose operators (modulo its lattice, centrings included) are `ops`, one per
/// conjugacy class in G.
pub fn maximal_t(ops: &[Op]) -> Vec<TClass> {
    let pg = PointGroup::of(ops);
    let full = pg.full();
    let subs = pg.subgroups();
    let proper: Vec<u64> = subs.iter().copied().filter(|&m| m != full).collect();
    let maximal: Vec<u64> = proper.iter().copied().filter(|&m| !proper.iter().any(|&o| o != m && o & m == m)).collect();
    let mut seen: BTreeSet<u64> = BTreeSet::new();
    let mut out = Vec::new();
    for m in maximal {
        let class: BTreeSet<u64> = (0..pg.rots.len()).map(|g| pg.conj(m, g)).collect();
        let canon = *class.iter().next().unwrap();
        if !seen.insert(canon) {
            continue;
        }
        let rep = canon;
        let keep: BTreeSet<R> = (0..pg.rots.len()).filter(|i| rep >> i & 1 == 1).map(|i| pg.rots[i]).collect();
        let h_ops: Vec<Op> = ops.iter().copied().filter(|o| keep.contains(&o.r)).collect();
        out.push(TClass {
            index: pg.rots.len() / keep.len(),
            point_order: keep.len(),
            class_size: class.len(),
            gens: generators(&h_ops),
            ops: h_ops,
        });
    }
    out.sort_by_key(|c| (c.index, std::cmp::Reverse(c.point_order), c.gens.clone()));
    out
}

// ------------------------------------------------------------------ maximal k-subgroups (index bounded)

/// A class of maximal k-subgroups (klassengleiche: the whole point group, fewer translations). `q` carries G into the
/// basis of the subgroup's lattice L′ (P = basis of L′ / 72, an origin shift when needed); `g_gens` are G's generators and lattice
/// translations conjugated by `q` (in that order), `h_gens` generate the subgroup in the same basis, where it is a
/// subgroup of index `index` of the finite group G / L′.
pub struct KClass {
    pub index: usize,
    pub q: crate::transform::Tr,
    pub g_gens: Vec<Op>,
    pub h_gens: Vec<Op>,
    pub class_size: usize,
}

type M64 = [[i64; 3]; 3];

/// `inner` (columns, in the coordinates of a common lattice) spans a sublattice of the lattice spanned by `outer`.
fn contains(outer: &M64, inner: &M64) -> bool {
    let a = antza_exact::adj(outer);
    let d = antza_exact::det(outer);
    antza_exact::mul(&a, inner).iter().flatten().all(|x| x % d == 0)
}

/// The Hermite basis of 72 L, L the translation lattice of a group given by its operators modulo Z³ (`ops`, centrings
/// included): the lattice spanned by 72 eᵢ and the pure translations, in seventy-seconds. P = this / 72 is the
/// primitive basis of L that `maximal_k` enumerates in, and that `antza sublattices-primitive` writes (DOM-1, D43).
pub fn primitive_basis(ops: &[Op]) -> M64 {
    let id = crate::IDENTITY;
    let den = crate::DEN as i64;
    let mut vecs: Vec<[i64; 3]> = vec![[den, 0, 0], [0, den, 0], [0, 0, den]];
    vecs.extend(ops.iter().filter(|o| o.r == id && o.t != [0, 0, 0]).map(|o| o.t.map(|x| x as i64)));
    antza_exact::lattice_hnf(&vecs)
}

/// The maximal k-subgroups of index at most `max_index`, one per conjugacy class in G. `ops` are G's operators modulo
/// Z³ (centrings included) and `gens` its generators. A maximal k-subgroup's lattice L′ is a sublattice of G's lattice L
/// that every rotation keeps and with no kept lattice strictly between it and L; for such an L′ the quotient L / L′ is
/// elementary abelian; written in L′'s basis, G needs at most eighths, ninths or eighteenths of the new periods
/// (screw axes), which seventy-seconds hold (D16).
pub fn maximal_k(ops: &[Op], gens: &[Op], max_index: i64) -> (Vec<KClass>, Vec<(i64, M64)>) {
    let mut unrepresentable: Vec<(i64, M64)> = Vec::new();
    use crate::transform::{unit_translations, Tr};
    let id = crate::IDENTITY;
    let den = crate::DEN as i64;
    let bl = primitive_basis(ops);
    let rots: Vec<M64> = ops.iter().map(|o| o.r.map(|r| r.map(|x| x as i64))).collect::<BTreeSet<_>>().into_iter().collect();
    let kept = |h: &M64| rots.iter().all(|r| antza_exact::kept_by(h, r).is_some());
    let mut out = Vec::new();
    for n in 2..=max_index {
        for s in antza_exact::sublattices(n) {
            let h = antza_exact::mul(&bl, &s);
            if !kept(&h) {
                continue;
            }
            // maximal: no kept lattice strictly between L′ and L
            let between = (2..n).filter(|d| n % d == 0).any(|d| {
                antza_exact::sublattices(d).iter().any(|s2| contains(s2, &s) && kept(&antza_exact::mul(&bl, s2)))
            });
            if between {
                continue;
            }
            // G in the basis of L′: the origin left in place when every conjugate is in seventy-seconds, else the first
            // origin shift (in 24ths) that makes them so (a location part in eighths, e.g. for the d-glide groups)
            let fits = |q: &Tr| gens.iter().chain(unit_translations().iter()).all(|g| q.conj(g).is_some());
            let q = (0..24 * 24 * 24).map(|c| Tr { m: h, d: den, u: [c / 576, c / 24 % 24, c % 24] }).find(|q| fits(q));
            let Some(q) = q else {
                unrepresentable.push((n, h));
                continue;
            };
            let g_gens: Vec<Op> = gens.iter().chain(unit_translations().iter()).map(|g| q.conj(g).unwrap()).collect();
            let (gl, _) = crate::closure(&g_gens, 100_000).expect("G / L′ is finite");
            let trans: Vec<Op> = gl.iter().copied().filter(|o| o.r == id).collect();
            assert_eq!(trans.len() as i64, n, "the translations of G / L′ are L / L′");
            let rot_gens: Vec<Op> = g_gens[..gens.len()].iter().copied().filter(|o| o.r != id).collect();
            let order_h = gl.len() / n as usize;
            let inverse = |x: &Op| *gl.iter().find(|y| x.mul(y) == Op::one()).unwrap();
            let mut classes: BTreeSet<Vec<Op>> = BTreeSet::new();
            let k = rot_gens.len();
            let total = trans.len().pow(k as u32);
            for code in 0..total {
                let mut c = code;
                let chosen: Vec<Op> = rot_gens.iter().map(|g| {
                    let t = trans[c % trans.len()];
                    c /= trans.len();
                    t.mul(g)
                }).collect();
                let Ok((hl, _)) = crate::closure(&chosen, order_h) else { continue };
                if hl.len() != order_h {
                    continue;
                }
                // the class under conjugation in G: its smallest member, as a sorted list
                let canon = gl.iter().map(|x| {
                    let xi = inverse(x);
                    let mut v: Vec<Op> = hl.iter().map(|h| x.mul(h).mul(&xi)).collect();
                    v.sort();
                    v
                }).min().unwrap();
                if classes.insert(canon.clone()) {
                    let size = gl.iter().map(|x| {
                        let xi = inverse(x);
                        let mut v: Vec<Op> = hl.iter().map(|h| x.mul(h).mul(&xi)).collect();
                        v.sort();
                        v
                    }).collect::<BTreeSet<_>>().len();
                    out.push(KClass { index: n as usize, q, g_gens: g_gens.clone(), h_gens: generators(&canon), class_size: size });
                }
            }
        }
    }
    (out, unrepresentable)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn p21c_has_three_maximal_t_subgroups_of_index_2() {
        let ops = vec![
            Op::one(),
            Op::new([[-1, 0, 0], [0, 1, 0], [0, 0, -1]], [0, 36, 36]),
            Op::new([[-1, 0, 0], [0, -1, 0], [0, 0, -1]], [0, 0, 0]),
            Op::new([[1, 0, 0], [0, -1, 0], [0, 0, 1]], [0, 36, 36]),
        ];
        let t = maximal_t(&ops);
        assert_eq!(t.iter().map(|c| c.index).collect::<Vec<_>>(), vec![2, 2, 2]);
    }

    #[test]
    fn p1_has_seven_maximal_k_subgroups_of_index_2_and_thirteen_of_index_3() {
        // P1: every sublattice of prime index is kept and maximal; the classes are the sublattices themselves
        let (k, skipped) = maximal_k(&[Op::one()], &[], 4);
        assert!(skipped.is_empty());
        assert_eq!(k.iter().filter(|c| c.index == 2).count(), 7);
        assert_eq!(k.iter().filter(|c| c.index == 3).count(), 13);
        assert_eq!(k.iter().filter(|c| c.index == 4).count(), 0);
    }
}
