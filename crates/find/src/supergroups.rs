//! The minimal supergroups of each type, from our own tables inverted (roadmap R6, N29; PSEUDO's first step).
//!
//! G is a minimal supergroup of H when H is a maximal subgroup of G. For every type G (its reference setting) and every
//! class of its maximal subgroups (t: `maximal_t`; k of index at most `max_k`: `maximal_k`), the subgroup is identified
//! and carried onto its type's reference setting (`identify_onto`, checked both ways); G, written in that frame, is a
//! supergroup of H's reference setting: an *embedding*, kept as the certificate that the pair (H, G) exists.
//!
//! What this table claims is the pairs of types, each with one certified embedding; not every embedding. The others
//! differ by elements of H's affine normaliser that are not isometries (P1 has seven superlattices of index 2, this
//! inversion meets three), and which of them a structure can reach depends on its cell: that is PSEUDO's metric test,
//! done per structure. `canonical` (the form of an embedding up to H's Euclidean normaliser) is kept for that step.
//!
//! Embeddings are written in a primitive basis of H's translations (`primitive`, stated with each one): in H's
//! conventional basis a centred H (C2, say) would give some of G's rotations (a threefold axis) half-integer entries,
//! while in a primitive basis every lattice symmetry is an integer matrix.

use crate::identify::{identify_onto, primitive, to_database};
use antza_group::normaliser::Normaliser;
use antza_group::subgroups::{maximal_k, maximal_t};
use antza_group::transform::Tr;
use antza_group::{closure, generators, Op, DEN};
use std::collections::BTreeMap;

/// A type in its reference setting, with its normaliser.
pub struct Reference {
    pub number: u16,
    pub ops: Vec<Op>,
    pub norm: Normaliser,
}

/// G written in a primitive basis of H's translations (all its operators modulo that lattice, sorted); `basis` is that
/// basis in H's reference setting, and `h_gens` generate H in it.
pub struct Embedding {
    pub ops: Vec<Op>,
    pub gens: Vec<Op>,
    pub basis: Tr,
    pub h_gens: Vec<Op>,
}

/// The supergroups of type `g` of the type `h`, of the given kind and index, one entry per embedding up to H's normaliser.
pub struct Supergroups {
    pub h: u16,
    pub g: u16,
    pub kind: char,
    pub index: usize,
    pub embeddings: Vec<Embedding>,
}

/// The operators shifted by `s` (144ths of the basis vectors): `t + (W − I) s`, or None when that is not in seventy-seconds.
fn shifted(ops: &[Op], s: [i64; 3]) -> Option<Vec<Op>> {
    let den = DEN as i64;
    let mut out = Vec::with_capacity(ops.len());
    for o in ops {
        let mut t = [0i32; 3];
        for i in 0..3 {
            let v: i64 = (0..3).map(|j| (o.r[i][j] as i64 - if i == j { 1 } else { 0 }) * s[j]).sum();
            if v % 2 != 0 {
                return None;
            }
            t[i] = (o.t[i] as i64 + v / 2).rem_euclid(den) as i32;
        }
        out.push(Op::new(o.r, t));
    }
    out.sort();
    Some(out)
}

/// The smallest form of the embedding (written in the primitive basis `pp` of H) under the normaliser's elements and the
/// shifts along its free directions (on a grid of 144ths of the conventional vectors, which holds every shift between
/// two embeddings written in seventy-seconds; a 24ths grid when all three directions are free, P1's case, to keep the
/// search small). Both are carried into the primitive basis first.
pub fn canonical(ops: &[Op], norm: &Normaliser, pp: &Tr) -> Vec<Op> {
    let ppi = pp.inverse().expect("a basis has an inverse");
    let free: Vec<usize> = (0..3).filter(|&i| norm.free[i]).collect();
    let step: i64 = if free.len() == 3 { 6 } else { 1 };
    let n = 144 / step;
    // P⁻¹ is an integer matrix (H's conventional lattice lies in its primitive one), over its denominator
    let shifts: Vec<[i64; 3]> = (0..n.pow(free.len() as u32)).filter_map(|mut c| {
        let mut s = [0i64; 3];
        for &i in &free {
            s[i] = (c % n) * step;
            c /= n;
        }
        let v = [0, 1, 2].map(|i| (0..3).map(|j| ppi.m[i][j] * s[j]).sum::<i64>());
        if v.iter().any(|x| x % ppi.d != 0) { None } else { Some(v.map(|x| x / ppi.d)) }
    }).collect();
    let mut best: Option<Vec<Op>> = None;
    let mut els: Vec<Tr> = norm.elements.clone();
    els.push(antza_group::transform::IDENTITY);
    for e in &els {
        let Some(ep) = ppi.then(e).and_then(|x| x.then(pp)) else { continue };
        let Some(img) = ops.iter().map(|o| ep.conj(o)).collect::<Option<Vec<Op>>>() else { continue };
        for s in &shifts {
            if let Some(v) = shifted(&img, *s) {
                if best.as_ref().is_none_or(|b| v < *b) {
                    best = Some(v);
                }
            }
        }
    }
    best.unwrap_or_else(|| {
        let mut v = ops.to_vec();
        v.sort();
        v
    })
}

/// The pairs (H, G, kind, index) with one certified embedding each; and the classes that could not be carried.
pub fn minimal_supergroups(refs: &[Reference], max_k: i64) -> (Vec<Supergroups>, Vec<String>) {
    let by_number: BTreeMap<u16, &Reference> = refs.iter().map(|r| (r.number, r)).collect();
    // (h, g, kind, index) → canonical embeddings
    let mut found: BTreeMap<(u16, u16, char, usize), BTreeMap<Vec<Op>, (Vec<Op>, Tr, Vec<Op>)>> = BTreeMap::new();
    let mut failures = Vec::new();
    let mut add = |g: &Reference, kind: char, index: usize, h_ops: &[Op], g_ops: &[Op], failures: &mut Vec<String>| {
        let nh = match to_database(h_ops) {
            Ok((n, _, _)) => n,
            Err(e) => return failures.push(format!("{} {kind}{index}: {e}", g.number)),
        };
        let href = by_number[&nh];
        let q = match identify_onto(h_ops, &href.ops) {
            Ok((_, q)) => q,
            Err(e) => return failures.push(format!("{} {kind}{index} → {nh}: {e}", g.number)),
        };
        let pp = primitive(&href.ops);
        let Some(qp) = q.then(&pp) else {
            return failures.push(format!("{} {kind}{index} → {nh}: no primitive frame in 24ths", g.number));
        };
        let Some(conj) = g_ops.iter().map(|o| qp.conj(o)).collect::<Option<Vec<Op>>>() else {
            return failures.push(format!("{} {kind}{index} → {nh}: G is not exact in H's primitive frame", g.number));
        };
        let Some(mut hp) = href.ops.iter().map(|o| pp.conj(o)).collect::<Option<Vec<Op>>>() else {
            return failures.push(format!("{} {kind}{index} → {nh}: H is not exact in its primitive frame", g.number));
        };
        hp.sort();
        hp.dedup();
        // modulo H's primitive lattice: closed again, with H inside
        let mut gens = conj;
        gens.extend(hp.iter().copied());
        let Ok((mut img, _)) = closure(&gens, 100_000) else {
            return failures.push(format!("{} {kind}{index} → {nh}: G does not close in H's frame", g.number));
        };
        img.sort();
        let e = found.entry((nh, g.number, kind, index)).or_default();
        if e.is_empty() {
            e.insert(img.clone(), (img, pp, generators(&hp)));
        }
    };
    for g in refs {
        for c in maximal_t(&g.ops) {
            add(g, 't', c.index, &c.ops, &g.ops, &mut failures);
        }
        let (classes, _) = maximal_k(&g.ops, &generators(&g.ops), max_k);
        for c in classes {
            let (Ok((gl, _)), Ok((hl, _))) = (closure(&c.g_gens, 100_000), closure(&c.h_gens, 100_000)) else {
                failures.push(format!("{} k{}: no closure", g.number, c.index));
                continue;
            };
            add(g, 'k', c.index, &hl, &gl, &mut failures);
        }
    }
    let out = found.into_iter().map(|((h, g, kind, index), embs)| Supergroups {
        h, g, kind, index,
        embeddings: embs.into_values().map(|(ops, basis, h_gens)| Embedding { gens: generators(&ops), ops, basis, h_gens }).collect(),
    }).collect();
    (out, failures)
}
