//! A group's type and the exact transformation onto a given setting of that type (roadmap R6's first need: the
//! maximal subgroups are known by their operators, the supergroups are looked up by type).
//!
//! moyo proposes, our arithmetic verifies (as for D4). Each group is written in a primitive basis of its own
//! translations, given a metric its rotations keep, and identified by moyo (`SpaceGroup::from_lattice`), which returns
//! the exact unimodular change of basis and the origin shift onto its database setting. Done for both groups (the one
//! to identify and the target setting), the two land in the same database setting, so the first transformation
//! followed by the inverse of the second carries one group onto the other. That composite is then checked exactly,
//! both ways, by `carries` (the arithmetic the Lean checker `checkTr` repeats): nothing moyo says is trusted unchecked.

use antza_group::transform::{carries, Tr};
use antza_group::{generators, Op, DEN, IDENTITY};
use std::collections::HashSet;

/// The basis of the group's translation lattice (columns, in seventy-seconds) as a transformation.
pub fn primitive(ops: &[Op]) -> Tr {
    let den = DEN as i64;
    let mut vecs: Vec<[i64; 3]> = vec![[den, 0, 0], [0, den, 0], [0, 0, den]];
    vecs.extend(ops.iter().filter(|o| o.r == IDENTITY && o.t != [0, 0, 0]).map(|o| o.t.map(|x| x as i64)));
    Tr { m: antza_exact::lattice_hnf(&vecs), d: den, u: [0, 0, 0] }
}

/// moyo's identification of the group with operators `ops`: number, Hall number, and its change of basis and origin
/// shift (from the group's primitive basis `pp` to the database setting).
fn moyo_identify(ops: &[Op]) -> Result<(u16, u16, [[i32; 3]; 3], [f64; 3], Tr), String> {
    use moyo::base::{Lattice, Operation};
    use moyo::data::Setting;
    use moyo::identify::SpaceGroup;
    use nalgebra::{Matrix3, Vector3};
    let pp = primitive(ops);
    let mut prim: Vec<Op> = ops.iter().map(|o| pp.conj(o).ok_or_else(|| "an operator is not exact in the primitive basis".to_string())).collect::<Result<_, _>>()?;
    prim.sort();
    prim.dedup();
    // a metric every rotation keeps: Σ Rᵀ R, then its Cholesky factor as the basis (rows)
    let mut g = [[0.0f64; 3]; 3];
    for o in &prim {
        for i in 0..3 {
            for j in 0..3 {
                g[i][j] += (0..3).map(|k| (o.r[k][i] * o.r[k][j]) as f64).sum::<f64>();
            }
        }
    }
    let mut c = [[0.0f64; 3]; 3];
    for i in 0..3 {
        for j in 0..=i {
            let s = g[i][j] - (0..j).map(|k| c[i][k] * c[j][k]).sum::<f64>();
            c[i][j] = if i == j { s.sqrt() } else { s / c[j][j] };
        }
    }
    let lat = Lattice::new(Matrix3::new(c[0][0], c[0][1], c[0][2], c[1][0], c[1][1], c[1][2], c[2][0], c[2][1], c[2][2]));
    let mops: Vec<Operation> = prim.iter().map(|o| {
        let r = o.r;
        Operation::new(Matrix3::new(r[0][0], r[0][1], r[0][2], r[1][0], r[1][1], r[1][2], r[2][0], r[2][1], r[2][2]),
                       Vector3::new(o.t[0] as f64 / DEN as f64, o.t[1] as f64 / DEN as f64, o.t[2] as f64 / DEN as f64))
    }).collect();
    let sg = SpaceGroup::from_lattice(&lat, &mops, Setting::Spglib, 1e-6).map_err(|e| format!("moyo: {e:?}"))?;
    Ok((sg.number as u16, sg.hall_number as u16, sg.transformation.linear_as_array(), sg.transformation.origin_shift_as_array(), pp))
}

/// The type (number, Hall number) of the group with operators `ops`, modulo Z³ with centrings included.
pub fn type_of(ops: &[Op]) -> Result<(u16, u16), String> {
    moyo_identify(ops).map(|(n, h, _, _, _)| (n, h))
}

/// moyo's type (number, Hall number) of the group with operators `ops` (modulo Z³, centrings included), and the
/// exact transformation from the group's frame to moyo's primitive database setting of that Hall number.
pub fn to_database(ops: &[Op]) -> Result<(u16, u16, Tr), String> {
    let (number, hall, lin, shift, pp) = moyo_identify(ops)?;
    let mut u = [0i64; 3];
    for i in 0..3 {
        let x = shift[i] * 24.0;
        if (x - x.round()).abs() > 1e-6 {
            return Err(format!("moyo's origin shift {shift:?} is not in 24ths"));
        }
        u[i] = x.round() as i64;
    }
    let qm = Tr { m: lin.map(|r| r.map(|x| x as i64)), d: 1, u };
    let q = pp.then(&qm).ok_or("the origin is not in 24ths of the group's basis")?;
    Ok((number, hall, q))
}

/// The type of the group `ops` and an exact transformation carrying it onto the group `target` (a setting of the
/// same type, given by all its operators): checked both ways by `carries`, or an error saying what failed.
pub fn identify_onto(ops: &[Op], target: &[Op]) -> Result<(u16, Tr), String> {
    let (n1, h1, q1) = to_database(ops)?;
    let (n2, h2, q2) = to_database(target)?;
    if n1 != n2 || h1 != h2 {
        return Err(format!("type {n1} (Hall {h1}), not the target's {n2} (Hall {h2})"));
    }
    let q = q1.then(&q2.inverse().ok_or("the target's transformation has no inverse in 24ths")?).ok_or("the composite's origin is not in 24ths")?;
    let set_a: HashSet<Op> = ops.iter().copied().collect();
    let set_b: HashSet<Op> = target.iter().copied().collect();
    let qi = q.inverse().ok_or("the composite has no inverse in 24ths")?;
    if carries(&q, &generators(ops), &set_b) && carries(&qi, &generators(target), &set_a) {
        Ok((n1, q))
    } else {
        Err(format!("type {n1}: moyo's transformation does not carry the groups onto each other"))
    }
}
