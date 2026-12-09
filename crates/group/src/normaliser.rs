//! Euclidean normalisers for the generic metric of a family (roadmap R3).
//!
//! For a group G in its reference setting, the elements `{R|p}` of its normaliser are searched with R among the
//! rotations of the family's holohedry (the point group of the family's highest group in the same basis: −1, 2/m,
//! mmm, 4/mmm, 6/mmm, m-3m) and p on the grid of 24ths: an element is kept when it carries G onto itself both ways
//! (`transform::carries`, generators and lattice translations). This is the normaliser for a generic metric of the
//! family; special metrics (a cell that happens to be more symmetric) enlarge it and are not considered here.
//!
//! **Free directions.** A translation by 1/24 along a basis vector normalises G exactly when every rotation of G
//! fixes that vector: such a direction is a continuous part of the normaliser (the origin is free along a polar axis)
//! and is reported, not enumerated. The index [N : G] is counted modulo the lattice and the free directions.

use crate::transform::{carries, OriginFilter, Tr};
use crate::Op;
use std::collections::HashSet;

pub struct Normaliser {
    /// The elements found, `{R | u/24}`, modulo the lattice.
    pub elements: Vec<Tr>,
    /// The free directions (basis vectors along which the origin is free).
    pub free: [bool; 3],
    /// |N / (lattice + free)| / |G / (lattice + free)|.
    pub index: usize,
}

/// A class modulo the lattice and the free directions, the translation in seventy-seconds.
fn key(r: [[i32; 3]; 3], t72: [i64; 3], free: &[bool; 3]) -> ([[i32; 3]; 3], [i64; 3]) {
    let mut u = t72.map(|x| x.rem_euclid(crate::DEN as i64));
    for i in 0..3 {
        if free[i] {
            u[i] = 0;
        }
    }
    (r, u)
}

pub fn normaliser(gens: &[Op], set: &HashSet<Op>, holohedry: &[[[i32; 3]; 3]]) -> Normaliser {
    try_normaliser(gens, set, holohedry).expect("G's classes divide N's")
}

/// The same, or None when G's classes do not divide N's: G's own translations are off the grid of 24ths the search
/// uses (a structure whose origin is not a special one, as an averaged structure can be).
pub fn try_normaliser(gens: &[Op], set: &HashSet<Op>, holohedry: &[[[i32; 3]; 3]]) -> Option<Normaliser> {
    let id = crate::IDENTITY;
    let mut free = [false; 3];
    for (i, f) in free.iter_mut().enumerate() {
        let mut u = [0i64; 3];
        u[i] = 1;
        let q = Tr { m: [[1, 0, 0], [0, 1, 0], [0, 0, 1]], d: 1, u };
        *f = carries(&q, gens, set) && q.inverse().is_some_and(|qi| carries(&qi, gens, set));
    }
    let mut elements = Vec::new();
    let mut keys = HashSet::new();
    for r in holohedry {
        let m = r.map(|row| row.map(|x| x as i64));
        // rotation part first: R⁻¹ W R must be a rotation of G for every generator (det R = ±1, so no division)
        let probe = Tr { m, d: 1, u: [0, 0, 0] };
        let rots: HashSet<[[i32; 3]; 3]> = set.iter().map(|o| o.r).collect();
        if !gens.iter().all(|g| probe.conj(&Op { r: g.r, t: [0, 0, 0] }).is_some_and(|x| rots.contains(&x.r))) {
            continue;
        }
        let pre = OriginFilter::new(&m, 1, gens, set);
        let ranges = |i: usize| if free[i] { 0..1 } else { 0..24 };
        for u0 in ranges(0) {
            for u1 in ranges(1) {
                for u2 in ranges(2) {
                    if !pre.passes([u0, u1, u2]) {
                        continue;
                    }
                    let q = Tr { m, d: 1, u: [u0, u1, u2] };
                    if carries(&q, gens, set) && q.inverse().is_some_and(|qi| carries(&qi, gens, set)) {
                        if keys.insert(key(*r, q.u.map(|x| 3 * x), &free)) {
                            elements.push(q);
                        }
                    }
                }
            }
        }
    }
    let g_keys: HashSet<_> = set.iter().map(|o| key(o.r, o.t.map(|x| x as i64), &free)).collect();
    let _ = id;
    if keys.len() % g_keys.len() != 0 {
        return None;
    }
    Some(Normaliser { index: keys.len() / g_keys.len(), elements, free })
}

/// The family's highest type, whose reference setting gives the holohedry's rotations in the same basis.
pub fn holohedry_type(number: u16) -> u16 {
    match number {
        1..=2 => 2,
        3..=15 => 10,
        16..=74 => 47,
        75..=142 => 123,
        143..=194 => 191,
        _ => 221,
    }
}
