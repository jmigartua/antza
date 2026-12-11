//! R7 (N52, D21): irrep labels. The characters of each irrep that a mode decomposition finds are computed here, from
//! the decomposition's own modes; the label is then read from a naming key, kept apart below.
//!
//! **The characters.** diff-ref-struct's decomposition (read only, D3) gives, for each irrep, the modes H keeps as
//! fields over its supercell (n times the parent's conventional cell). The supercell's atoms and the action of G/nZ³
//! on them are rebuilt here in the same order as there (the parent's operators, each times the translations of
//! [0, n)³, applied to each atom of the asymmetric unit in turn); each field is checked to be one of those. The span W
//! of the field's images under G/nZ³ is a G-invariant space of m copies of the irrep (m = dim W / its dimension); the
//! character is the trace of D(g) on W over m, and the check ⟨χ_W, χ_W⟩ = m²ν (ν 1, 2 or 4 for a real, complex or
//! quaternionic irrep, diff-ref-struct's Frobenius–Schur reading) refuses a span that is not one irrep.
//!
//! **The naming key (D21).** The number in a label such as X3+ is a convention (Cracknell, Davies, Miller and Love,
//! 1979, as ISOTROPY prints it; ISODISTORT and AMPLIMODES use the same names) that cannot be derived from rules: Josu
//! chose, on 26 November 2026, a small key written per little co-group as it is needed, cited, kept apart from the
//! computation. Each entry is the label's characters on one operation per conjugacy class, in the parent's reference
//! setting (ITA's standard origin, as ISOTROPY's "International (new ed.)" setting): an irrep takes the label whose
//! characters it has, or none. The entries are ISOTROPY 9.6.1's characters for those irreps
//! (`ecosystem/data/oracle/isotropy/2026-11-26/fm-3m_{GM,X}_characters.txt`), checked independently against spgrep's
//! irreps (`ecosystem/data/oracle/spgrep/2026-11-26/`).

use drs::mode_decomposition as md;
use std::collections::HashMap;

/// One operation per conjugacy class of m-3m, in the cubic conventional basis, with zero translation: E, 3C2 (−x,−y,z),
/// 8C3 (z,x,y), 6C2' (y,x,−z), 6C4 (−y,x,z), I, 3σh (x,y,−z), 8S6 (−z,−x,−y), 6σd (−y,−x,z), 6S4 (y,−x,−z).
const OH: [[[i32; 3]; 3]; 10] = [
    [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    [[-1, 0, 0], [0, -1, 0], [0, 0, 1]],
    [[0, 0, 1], [1, 0, 0], [0, 1, 0]],
    [[0, 1, 0], [1, 0, 0], [0, 0, -1]],
    [[0, -1, 0], [1, 0, 0], [0, 0, 1]],
    [[-1, 0, 0], [0, -1, 0], [0, 0, -1]],
    [[1, 0, 0], [0, 1, 0], [0, 0, -1]],
    [[0, 0, -1], [-1, 0, 0], [0, -1, 0]],
    [[0, -1, 0], [-1, 0, 0], [0, 0, 1]],
    [[0, 1, 0], [-1, 0, 0], [0, 0, -1]],
];

/// The naming key: (type, one arm of the star in the conventional reciprocal basis, the class representatives, and
/// each label with its characters on them).
pub struct Key {
    pub number: u16,
    pub arm: [f64; 3],
    pub reps: &'static [[[i32; 3]; 3]],
    pub labels: &'static [(&'static str, [i32; 10])],
}

pub const KEYS: [Key; 2] = [
    // Fm-3m at Γ (ISOTROPY, fm-3m_GM_characters.txt)
    Key {
        number: 225,
        arm: [0.0, 0.0, 0.0],
        reps: &OH,
        labels: &[
            ("GM1+", [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
            ("GM2+", [1, 1, 1, -1, -1, 1, 1, 1, -1, -1]),
            ("GM3+", [2, 2, -1, 0, 0, 2, 2, -1, 0, 0]),
            ("GM4+", [3, -1, 0, -1, 1, 3, -1, 0, -1, 1]),
            ("GM5+", [3, -1, 0, 1, -1, 3, -1, 0, 1, -1]),
            ("GM1-", [1, 1, 1, 1, 1, -1, -1, -1, -1, -1]),
            ("GM2-", [1, 1, 1, -1, -1, -1, -1, -1, 1, 1]),
            ("GM3-", [2, 2, -1, 0, 0, -2, -2, 1, 0, 0]),
            ("GM4-", [3, -1, 0, -1, 1, -3, 1, 0, 1, -1]),
            ("GM5-", [3, -1, 0, 1, -1, -3, 1, 0, -1, 1]),
        ],
    },
    // Fm-3m at X = (0,1,0) (ISOTROPY, fm-3m_X_characters.txt): the characters of the full irrep (three arms)
    Key {
        number: 225,
        arm: [0.0, 1.0, 0.0],
        reps: &OH,
        labels: &[
            ("X1+", [3, 3, 0, 1, 1, 3, 3, 0, 1, 1]),
            ("X2+", [3, 3, 0, -1, -1, 3, 3, 0, -1, -1]),
            ("X3+", [3, -1, 0, -1, 1, 3, -1, 0, -1, 1]),
            ("X4+", [3, -1, 0, 1, -1, 3, -1, 0, 1, -1]),
            ("X5+", [6, -2, 0, 0, 0, 6, -2, 0, 0, 0]),
            ("X1-", [3, 3, 0, 1, 1, -3, -3, 0, -1, -1]),
            ("X2-", [3, 3, 0, -1, -1, -3, -3, 0, 1, 1]),
            ("X3-", [3, -1, 0, -1, 1, -3, 1, 0, 1, -1]),
            ("X4-", [3, -1, 0, 1, -1, -3, 1, 0, -1, 1]),
            ("X5-", [6, -2, 0, 0, 0, -6, 2, 0, 0, 0]),
        ],
    },
];

/// An irrep's characters and label.
pub struct Labelled {
    /// The characters on the key's class representatives (empty when no key covers the parent's type).
    pub characters: Vec<f64>,
    /// The copies of the irrep in the span of one mode's images (m).
    pub copies: usize,
    pub label: Option<String>,
    /// Why there is no label, when there is none.
    pub why: Option<String>,
}

/// diff-ref-struct's translations, in 1/24 of the parent's edges.
const U: i64 = 24;

fn near(a: [f64; 3], b: [f64; 3], n: f64, tol: f64) -> bool {
    (0..3).all(|k| {
        let d = (a[k] - b[k]).rem_euclid(n);
        d.min(n - d) < tol
    })
}

fn wrap(x: f64, n: f64) -> f64 {
    let y = x.rem_euclid(n);
    if (n - y).abs() < 1e-7 { 0.0 } else { y }
}

/// The Cartesian frame of a metric (upper triangular, AᵀA = G), as diff-ref-struct takes it.
fn frame(g: &[[f64; 3]; 3]) -> [[f64; 3]; 3] {
    let a00 = g[0][0].sqrt();
    let a01 = g[0][1] / a00;
    let a02 = g[0][2] / a00;
    let a11 = (g[1][1] - a01 * a01).sqrt();
    let a12 = (g[1][2] - a01 * a02) / a11;
    let a22 = (g[2][2] - a02 * a02 - a12 * a12).sqrt();
    [[a00, a01, a02], [0.0, a11, a12], [0.0, 0.0, a22]]
}

fn inv3(a: &[[f64; 3]; 3]) -> [[f64; 3]; 3] {
    let d = a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
        + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]);
    let c = |i: usize, j: usize| {
        let (r0, r1) = ((i + 1) % 3, (i + 2) % 3);
        let (c0, c1) = ((j + 1) % 3, (j + 2) % 3);
        a[r0][c0] * a[r1][c1] - a[r0][c1] * a[r1][c0]
    };
    std::array::from_fn(|i| std::array::from_fn(|j| c(j, i) / d))
}

fn mul3(a: &[[f64; 3]; 3], b: &[[f64; 3]; 3]) -> [[f64; 3]; 3] {
    std::array::from_fn(|i| std::array::from_fn(|j| (0..3).map(|k| a[i][k] * b[k][j]).sum()))
}

/// Whether two k-vectors differ by a vector of the parent's reciprocal lattice (integral, and integral on each centring).
fn same_k(a: [f64; 3], b: [f64; 3], centring: &[[f64; 3]]) -> bool {
    let d: [f64; 3] = std::array::from_fn(|i| a[i] - b[i]);
    d.iter().all(|v| (v - v.round()).abs() < 1e-6)
        && centring.iter().all(|t| {
            let s: f64 = (0..3).map(|k| d[k] * t[k]).sum();
            (s - s.round()).abs() < 1e-6
        })
}

/// G/nZ³ acting on displacement fields over the supercell nZ³, as diff-ref-struct's decomposition builds it (the same
/// elements and atoms in the same order, so that its modes' fields can be acted on): each element a rotation and a
/// translation in 1/24 of the parent's edges, modulo n; a field is one Cartesian vector per supercell atom.
pub struct Action {
    pub els: Vec<([[i32; 3]; 3], [i64; 3])>,
    pub index: HashMap<([[i32; 3]; 3], [i64; 3]), usize>,
    perm: Vec<Vec<usize>>,
    rc: Vec<[[f64; 3]; 3]>,
    pub na: usize,
    /// The supercell's atoms: position (fractions of the parent's cell, in [0, n)³) and parent orbit.
    pub atoms: Vec<([f64; 3], usize)>,
    /// The Cartesian frame of the parent's metric (A x is a fractional vector's Cartesian one), as diff-ref-struct's.
    pub frame: [[f64; 3]; 3],
}

impl Action {
    pub fn new(parent: &md::Structure, n: usize) -> Result<Action, String> {
        let nf = n as f64;
        let nu = U * n as i64;
        let scale = U / drs::symop::DEN as i64;
        // G/nZ³ and the supercell's atoms, in diff-ref-struct's order
        let mut els: Vec<([[i32; 3]; 3], [i64; 3])> = Vec::new();
        for op in &parent.group.ops {
            for v in 0..n * n * n {
                let v = [v / (n * n), (v / n) % n, v % n].map(|x| x as i64);
                els.push((op.r, std::array::from_fn(|k| (op.t[k] as i64 * scale + U * v[k]).rem_euclid(nu))));
            }
        }
        let mut atoms: Vec<([f64; 3], usize)> = Vec::new();
        for (o, at) in parent.atoms.iter().enumerate() {
            for (r, t) in &els {
                let y: [f64; 3] = std::array::from_fn(|i| wrap((0..3).map(|j| r[i][j] as f64 * at.position[j]).sum::<f64>() + t[i] as f64 / U as f64, nf));
                if !atoms.iter().any(|(x, _)| near(*x, y, nf, 1e-5)) {
                    atoms.push((y, o));
                }
            }
        }
        let na = atoms.len();
        // the atoms indexed by their position on a grid of 10⁻³ of an edge (the 27 neighbouring cells searched, so that
        // a position near a cell's edge is not missed); the match itself is `near` to 10⁻⁴, as before. The key is taken
        // modulo the grid: a position at 0.999999 rounds to the cell past the last (N92, F5: kept unwrapped there, it
        // was never found, and seven trigonal and hexagonal parents failed)
        let m = (1000.0 * nf) as i64;
        let cell = |y: [f64; 3]| -> [i64; 3] { y.map(|v| ((v.rem_euclid(nf) * 1000.0).round() as i64).rem_euclid(m)) };
        let mut grid: HashMap<[i64; 3], Vec<usize>> = HashMap::new();
        for (i, (x, _)) in atoms.iter().enumerate() {
            grid.entry(cell(*x)).or_default().push(i);
        }
        let find = |y: [f64; 3], o: usize| -> Option<usize> {
            let c = cell(y);
            for d in 0..27 {
                let k = [c[0] + d / 9 - 1, c[1] + (d / 3) % 3 - 1, c[2] + d % 3 - 1].map(|v| v.rem_euclid(m));
                if let Some(v) = grid.get(&k) {
                    if let Some(&i) = v.iter().find(|&&i| atoms[i].1 == o && near(atoms[i].0, y, nf, 1e-4)) {
                        return Some(i);
                    }
                }
            }
            None
        };
        let mut perm: Vec<Vec<usize>> = Vec::with_capacity(els.len());
        for (r, t) in &els {
            let mut pm = Vec::with_capacity(na);
            for (x, o) in &atoms {
                let y: [f64; 3] = std::array::from_fn(|i| (0..3).map(|j| r[i][j] as f64 * x[j]).sum::<f64>() + t[i] as f64 / U as f64);
                pm.push(find(y, *o).ok_or("an operator maps an atom to no atom")?);
            }
            perm.push(pm);
        }
        let a = frame(&parent.cell.metric());
        let ainv = inv3(&a);
        let rc: Vec<[[f64; 3]; 3]> = els.iter().map(|(r, _)| mul3(&a, &mul3(&r.map(|x| x.map(|v| v as f64)), &ainv))).collect();
        let index = els.iter().enumerate().map(|(i, e)| (*e, i)).collect();
        Ok(Action { els, index, perm, rc, na, atoms, frame: a })
    }

    /// D(g) f.
    pub fn act(&self, gi: usize, f: &[[f64; 3]]) -> Vec<[f64; 3]> {
        let mut out = vec![[0.0; 3]; self.na];
        for (i, v) in f.iter().enumerate() {
            out[self.perm[gi][i]] = std::array::from_fn(|r| (0..3).map(|s| self.rc[gi][r][s] * v[s]).sum());
        }
        out
    }
}

/// The characters and labels of every irrep of a decomposition, in its order.
pub fn label_all(parent: &md::Structure, d: &md::Decomposition) -> Result<Vec<Labelled>, String> {
    let ac = Action::new(parent, d.supercell)?;
    let (els, index, na) = (&ac.els, &ac.index, ac.na);
    let act = |gi: usize, f: &[[f64; 3]]| ac.act(gi, f);
    let dot = |x: &[[f64; 3]], y: &[[f64; 3]]| x.iter().zip(y).map(|(p, q)| p[0] * q[0] + p[1] * q[1] + p[2] * q[2]).sum::<f64>();
    // the parent's type and whether it is in its reference setting (the key's characters are taken there)
    let setting = parent.group.setting.as_ref();
    let number = setting.map(|s| s.number).unwrap_or(0);
    let reference = setting.is_some_and(|s| drs::sgtable::SETTINGS.iter().find(|x| x.number == s.number).map(|x| x.hall_number) == Some(s.hall_number));
    let centring: Vec<[f64; 3]> = parent.group.centring.iter().map(|t| t.map(|v| v as f64 / drs::symop::DEN as f64)).collect();
    let mut out = Vec::new();
    for ir in &d.irreps {
        let f = ir.orbits.first().and_then(|p| p.fields.first()).ok_or("an irrep without modes")?;
        if f.len() != na {
            return Err(format!("{}: a mode over {} atoms, the supercell rebuilt here has {na}", ir.name, f.len()));
        }
        // W: the span of the mode's images, orthonormal
        let mut w: Vec<Vec<[f64; 3]>> = Vec::new();
        for gi in 0..els.len() {
            let mut v = act(gi, f);
            for _ in 0..2 {
                for b in &w {
                    let c = dot(&v, b);
                    for (x, y) in v.iter_mut().zip(b) {
                        for k in 0..3 {
                            x[k] -= c * y[k];
                        }
                    }
                }
            }
            let nv = dot(&v, &v).sqrt();
            if nv > 1e-6 * dot(f, f).sqrt() {
                w.push(v.iter().map(|x| x.map(|c| c / nv)).collect());
            }
        }
        if w.len() % ir.dimension != 0 {
            return Err(format!("{}: the mode's images span {} dimensions, not a multiple of the irrep's {}", ir.name, w.len(), ir.dimension));
        }
        let m = w.len() / ir.dimension;
        let chi_w = |gi: usize| w.iter().map(|b| dot(&act(gi, b), b)).sum::<f64>();
        let norm: f64 = (0..els.len()).map(|gi| chi_w(gi).powi(2)).sum::<f64>() / els.len() as f64;
        let nu_fs = match ir.reality {
            md::Reality::Real => 1.0,
            md::Reality::Complex => 2.0,
            md::Reality::Quaternionic => 4.0,
        };
        let want = (m * m) as f64 * nu_fs;
        if (norm - want).abs() > 1e-6 * want {
            return Err(format!("{}: ⟨χ, χ⟩ = {norm:.6} on the span of a mode's images, {want} expected: not one irrep (the supercell's order may differ from diff-ref-struct's)", ir.name));
        }
        let key = KEYS.iter().find(|k| k.number == number && ir.star.iter().any(|s| same_k(*s, k.arm, &centring)));
        let Some(key) = key else {
            out.push(Labelled { characters: Vec::new(), copies: m, label: None, why: Some(format!("no naming key for type {number} at this k")) });
            continue;
        };
        let mut chars = Vec::new();
        for r in key.reps {
            let gi = *index.get(&(*r, [0, 0, 0])).ok_or("a class representative of the key is not an operator of the parent with zero translation")?;
            chars.push(chi_w(gi) / m as f64);
        }
        let (label, why) = if !reference {
            (None, Some("the parent is not in its type's reference setting, where the key's characters are taken".to_string()))
        } else {
            let hits: Vec<&str> = key.labels.iter().filter(|(_, c)| c.iter().zip(&chars).all(|(a, b)| (*a as f64 - b).abs() < 1e-6)).map(|(l, _)| *l).collect();
            match hits[..] {
                [l] => (Some(l.to_string()), None),
                [] => (None, Some("its characters match no label of the key".to_string())),
                _ => (None, Some(format!("its characters match {} labels", hits.len()))),
            }
        };
        out.push(Labelled { characters: chars, copies: m, label, why });
    }
    Ok(out)
}

/// The octahedral tilts of a double perovskite, axis by axis (L076), from the decomposition: in Fm-3m (rock-salt
/// ordering, B at the origin) the out-of-phase tilts are GM4+ and the in-phase tilts X3+ (Pm-3m's R4+ and M3+). Each
/// irrep's part of the distortion is Σ amplitude × mode over its modes (the projection of the distortion on it). The
/// out-of-phase tilt about axis i is the part of GM4+ that the fourfold rotation about i through the origin leaves
/// fixed (the average over its four powers: on GM4+, an axial vector, it keeps only the rotation about i); the in-phase
/// tilt about i is the part of X3+ on the arm k = e_i (the translation projector (1/|T|)Σ_τ cos(2πk·τ)D(τ); the arm
/// e_i of Fm-3m is Pm-3m's M point perpendicular to i). Checked: the three parts of each irrep add up, in squares, to
/// its whole amplitude. Returns, per axis, (out-of-phase, in-phase) in Å, and the orbits each irrep acts on.
pub fn tilts(parent: &md::Structure, d: &md::Decomposition, labels: &[Labelled]) -> Result<([(f64, f64); 3], Vec<String>), String> {
    let ac = Action::new(parent, d.supercell)?;
    let na = ac.na;
    let ip = |x: &[[f64; 3]], y: &[[f64; 3]]| x.iter().zip(y).map(|(p, q)| p[0] * q[0] + p[1] * q[1] + p[2] * q[2]).sum::<f64>() / d.primitive_cells;
    let part = |name: &str| -> (Vec<[f64; 3]>, f64, Vec<usize>) {
        let mut f = vec![[0.0; 3]; na];
        let mut amp = 0.0;
        let mut orbits = Vec::new();
        for (ir, lb) in d.irreps.iter().zip(labels) {
            if lb.label.as_deref() != Some(name) {
                continue;
            }
            amp += ir.amplitude * ir.amplitude;
            for ob in &ir.orbits {
                orbits.push(ob.orbit);
                for (m, b) in ob.modes.iter().zip(&ob.fields) {
                    for (x, y) in f.iter_mut().zip(b) {
                        for k in 0..3 {
                            x[k] += m.amplitude * y[k];
                        }
                    }
                }
            }
        }
        (f, amp.sqrt(), orbits)
    };
    let (gm, gm_amp, gm_orbits) = part("GM4+");
    let (xx, x_amp, x_orbits) = part("X3+");
    const C4: [[[i32; 3]; 3]; 3] = [[[1, 0, 0], [0, 0, -1], [0, 1, 0]], [[0, 0, 1], [0, 1, 0], [-1, 0, 0]], [[0, -1, 0], [1, 0, 0], [0, 0, 1]]];
    let mul = |a: &[[i32; 3]; 3], b: &[[i32; 3]; 3]| -> [[i32; 3]; 3] { std::array::from_fn(|i| std::array::from_fn(|j| (0..3).map(|k| a[i][k] * b[k][j]).sum())) };
    let translations: Vec<usize> = ac.els.iter().enumerate().filter(|(_, e)| e.0 == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]).map(|(i, _)| i).collect();
    let mut out = [(0.0, 0.0); 3];
    for axis in 0..3 {
        // the four powers of C4 about the axis, with zero translation
        let mut avg = vec![[0.0; 3]; na];
        let mut r = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
        for _ in 0..4 {
            let gi = *ac.index.get(&(r, [0, 0, 0])).ok_or("the parent has no fourfold rotation about a cubic axis through the origin")?;
            for (x, y) in avg.iter_mut().zip(ac.act(gi, &gm)) {
                for k in 0..3 {
                    x[k] += y[k] / 4.0;
                }
            }
            r = mul(&C4[axis], &r);
        }
        let mut arm = vec![[0.0; 3]; na];
        for &ti in &translations {
            let t = ac.els[ti].1;
            let c = (2.0 * std::f64::consts::PI * t[axis] as f64 / 24.0).cos() / translations.len() as f64;
            for (x, y) in arm.iter_mut().zip(ac.act(ti, &xx)) {
                for k in 0..3 {
                    x[k] += c * y[k];
                }
            }
        }
        out[axis] = (ip(&avg, &avg).sqrt(), ip(&arm, &arm).sqrt());
    }
    let s_out: f64 = out.iter().map(|x| x.0 * x.0).sum::<f64>().sqrt();
    let s_in: f64 = out.iter().map(|x| x.1 * x.1).sum::<f64>().sqrt();
    if (s_out - gm_amp).abs() > 1e-8 * gm_amp.max(1e-3) || (s_in - x_amp).abs() > 1e-8 * x_amp.max(1e-3) {
        return Err(format!("the axis parts do not add up: GM4+ {s_out:.8} of {gm_amp:.8}, X3+ {s_in:.8} of {x_amp:.8}"));
    }
    let names = |o: &[usize]| { let mut v: Vec<String> = o.iter().map(|&i| parent.atoms[i].label.clone()).collect(); v.sort(); v.dedup(); if v.is_empty() { "none".to_string() } else { v.join("+") } };
    Ok((out, vec![format!("GM4+ on {}", names(&gm_orbits)), format!("X3+ on {}", names(&x_orbits))]))
}

/// A Glazer symbol from the tilts per axis (L076): equal letters for equal (out-of-phase, in-phase) pairs to 10⁻⁶ of
/// the largest; superscript 0 (no tilt), + (in-phase only), − (out-of-phase only) or ± (both about that axis).
pub fn glazer(t: &[(f64, f64); 3]) -> String {
    let scale = t.iter().map(|x| x.0.max(x.1)).fold(0.0, f64::max).max(1e-12);
    let zero = |v: f64| v < 1e-7 * scale;
    let mut letters: Vec<(f64, f64)> = Vec::new();
    let mut s = String::new();
    for &(o, i) in t {
        let k = match letters.iter().position(|&(a, b)| (a - o).abs() < 1e-6 * scale && (b - i).abs() < 1e-6 * scale) {
            Some(k) => k,
            None => { letters.push((o, i)); letters.len() - 1 }
        };
        s.push((b'a' + k as u8) as char);
        s.push_str(match (zero(o), zero(i)) { (true, true) => "0", (true, false) => "+", (false, true) => "-", (false, false) => "±" });
    }
    s
}

/// The modes animated (U5): for each labelled irrep, the supercell's atoms moved along that irrep's part of the
/// distortion (Σ amplitude × mode over its modes, diff-ref-struct's fields, Cartesian Å in the parent's frame),
/// x_f = A x + g sin(2πf/N) u, f = 0 … N−1, magnified by g so that the largest atomic displacement is drawn 0.5 Å.
/// Returns the supercell's cell (rows, Å), the atoms (fractions of it, orbit), and per irrep its label, gain and frames.
pub fn animation(parent: &md::Structure, d: &md::Decomposition, labels: &[Labelled], frames: usize) -> Result<AnimationData, String> {
    let ac = Action::new(parent, d.supercell)?;
    let nf = d.supercell as f64;
    let a = ac.frame;
    let lat: [[f64; 3]; 3] = std::array::from_fn(|i| std::array::from_fn(|c| a[c][i] * nf));
    let frac: Vec<([f64; 3], usize)> = ac.atoms.iter().map(|(x, o)| (x.map(|v| v / nf), *o)).collect();
    let cart = |x: &[f64; 3]| -> [f64; 3] { std::array::from_fn(|i| (0..3).map(|j| a[i][j] * x[j]).sum()) };
    let mut per = Vec::new();
    for (ir, lb) in d.irreps.iter().zip(labels) {
        let mut u = vec![[0.0; 3]; ac.na];
        for ob in &ir.orbits {
            for (m, b) in ob.modes.iter().zip(&ob.fields) {
                for (x, y) in u.iter_mut().zip(b) {
                    for k in 0..3 {
                        x[k] += m.amplitude * y[k];
                    }
                }
            }
        }
        let largest = u.iter().map(|v| (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt()).fold(0.0, f64::max);
        let gain = if largest > 1e-9 { 0.5 / largest } else { 0.0 };
        let fr: Vec<Vec<[f64; 3]>> = (0..frames).map(|f| {
            let s = (2.0 * std::f64::consts::PI * f as f64 / frames as f64).sin() * gain;
            ac.atoms.iter().zip(&u).map(|((x, _), v)| { let c = cart(x); [c[0] + s * v[0], c[1] + s * v[1], c[2] + s * v[2]] }).collect()
        }).collect();
        per.push((lb.label.clone().unwrap_or_else(|| ir.name.clone()), gain, largest, fr));
    }
    Ok(AnimationData { lat, atoms: frac, irreps: per })
}

/// What `animation` returns.
pub struct AnimationData {
    pub lat: [[f64; 3]; 3],
    pub atoms: Vec<([f64; 3], usize)>,
    /// (label, gain, the largest atomic displacement in Å, frames of Cartesian positions)
    pub irreps: Vec<(String, f64, f64, Vec<Vec<[f64; 3]>>)>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_atom_printed_just_below_an_edge_is_found() {
        // N92, F5: a parent printed to six decimals puts an image at 0.999999 of an edge; P-3m1 with an atom at
        // (1/3, 2/3, z) written as 0.333333, 0.666667 makes x − y = −0.333334, and its images near 1
        let cif = "data_t\n_space_group_name_Hall '-P 3 2\"'\n_cell_length_a 4\n_cell_length_b 4\n_cell_length_c 5\n_cell_angle_alpha 90\n_cell_angle_beta 90\n_cell_angle_gamma 120\nloop_\n_atom_site_label\n_atom_site_type_symbol\n_atom_site_fract_x\n_atom_site_fract_y\n_atom_site_fract_z\nA1 A 0.333333 0.666667 0.250000\nB1 B 0.000000 0.000000 0.999999\n";
        let parent = md::from_cif(cif).unwrap();
        let a = Action::new(&parent, 1).expect("every image found");
        assert_eq!(a.na, 3);
    }
}
