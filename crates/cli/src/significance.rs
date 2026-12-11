//! N73: G1 by the GUM (design: ecosystem/data/analyses/2026-11-28_gum_g1.md). Is a structure's displacement to its
//! nearest consistent supergroup significant against its own uncertainties?
//!
//! The parameters are each asymmetric atom's free coordinates (its site's free directions in reduced row-echelon form,
//! the pivot coordinate being the parameter, as a CIF prints it), each with u² = s.u.² + δ²/3 (Type A from the file,
//! Type B the printed rounding, δ half of the last printed digit), and the six cell parameters with their s.u.'s;
//! correlations unknown, taken as zero. Every primitive-cell atom the engine searches is an image of an asymmetric atom
//! under a declared operator, so its sensitivity to a parameter is exact (the operator's rotation in the primitive
//! basis); the displacement field's sensitivity is taken from the engine's own averaging (`displacements_at`, at the
//! origin the search chose, the pairing held) by a step of 10⁻⁶, the model being linear for a fixed pairing (a step of
//! twice the size checks it). Then U = B Bᵀ, T² = |B⁺u|², ν = rank B, the χ²_ν test at α = 0.01, and Δmax by the law of
//! propagation and by Monte Carlo (JCGM 101) on the linear model.

use antza_find::displace::{displacements_at, Displacements, Origin};

const ALPHA: f64 = 0.01;
const STEP: f64 = 1e-6;
const SEED: u64 = 20261128;

/// One free parameter: the asymmetric atom, its free direction (cell coordinates), the pivot coordinate, its value,
/// s.u. and printed half-digit, and its standard uncertainty.
struct Param {
    atom: usize,
    label: String,
    dir: [f64; 3],
    pivot: usize,
    value: f64,
    su: Option<f64>,
    half: f64,
    u: f64,
}

/// ln Γ(z) for z > 0: Stirling's series (Abramowitz & Stegun 6.1.40, five terms) after raising z above 15 by the recurrence.
fn ln_gamma(z: f64) -> f64 {
    let mut z = z;
    let mut acc = 0.0;
    while z < 15.0 {
        acc -= z.ln();
        z += 1.0;
    }
    let z2 = z * z;
    acc + (z - 0.5) * z.ln() - z + 0.5 * (2.0 * std::f64::consts::PI).ln() + 1.0 / (12.0 * z) - 1.0 / (360.0 * z * z2)
        + 1.0 / (1260.0 * z * z2 * z2) - 1.0 / (1680.0 * z * z2 * z2 * z2) + 1.0 / (1188.0 * z * z2 * z2 * z2 * z2)
}

/// The regularised upper incomplete gamma Q(a, x): by its series below a + 1 (A&S 6.5.29), by its continued fraction
/// above (A&S 6.5.31, evaluated by the modified Lentz method).
fn gamma_q(a: f64, x: f64) -> f64 {
    if x <= 0.0 {
        return 1.0;
    }
    let lead = (-x + a * x.ln() - ln_gamma(a)).exp();
    if x < a + 1.0 {
        let (mut term, mut sum, mut n) = (1.0 / a, 1.0 / a, 1.0);
        while term.abs() > sum.abs() * 1e-16 {
            term *= x / (a + n);
            sum += term;
            n += 1.0;
            if n > 10_000.0 {
                break;
            }
        }
        (1.0 - lead * sum).clamp(0.0, 1.0)
    } else {
        let tiny = 1e-300;
        let mut b = x + 1.0 - a;
        let mut c = 1.0 / tiny;
        let mut d = 1.0 / b;
        let mut h = d;
        for i in 1..10_000 {
            let an = -(i as f64) * (i as f64 - a);
            b += 2.0;
            d = an * d + b;
            if d.abs() < tiny {
                d = tiny;
            }
            c = b + an / c;
            if c.abs() < tiny {
                c = tiny;
            }
            d = 1.0 / d;
            let del = d * c;
            h *= del;
            if (del - 1.0).abs() < 1e-16 {
                break;
            }
        }
        (lead * h).clamp(0.0, 1.0)
    }
}

/// The χ² survival function P(X > x) for ν degrees of freedom.
pub fn chi2_sf(nu: usize, x: f64) -> f64 {
    gamma_q(nu as f64 / 2.0, x / 2.0)
}

/// The χ² quantile at upper-tail probability p (bisection on the survival function).
pub fn chi2_crit(nu: usize, p: f64) -> f64 {
    let (mut lo, mut hi) = (0.0, 10.0 + 10.0 * nu as f64);
    while chi2_sf(nu, hi) > p {
        hi *= 2.0;
    }
    for _ in 0..200 {
        let mid = 0.5 * (lo + hi);
        if chi2_sf(nu, mid) > p { lo = mid } else { hi = mid }
    }
    0.5 * (lo + hi)
}

/// Seeded standard normal draws: SplitMix64 (Steele, Lea and Flood 2014) for uniforms, Box–Muller for normals.
pub struct Normal {
    state: u64,
    spare: Option<f64>,
}

impl Normal {
    pub fn new(seed: u64) -> Self {
        Normal { state: seed, spare: None }
    }
    fn uniform(&mut self) -> f64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        ((z >> 11) as f64 + 0.5) / (1u64 << 53) as f64
    }
    pub fn draw(&mut self) -> f64 {
        if let Some(s) = self.spare.take() {
            return s;
        }
        let (u1, u2) = (self.uniform(), self.uniform());
        let r = (-2.0 * u1.ln()).sqrt();
        let t = 2.0 * std::f64::consts::PI * u2;
        self.spare = Some(r * t.sin());
        r * t.cos()
    }
}

/// D27, S3: the lower Cholesky factor of a correlation matrix with 1 on the diagonal and `rho` between the parameters of
/// the same atom (`atoms[i]` the atom of parameter i), the commonest correlation of a least-squares refinement.
pub fn block_cholesky(atoms: &[usize], rho: f64) -> Result<Vec<Vec<f64>>, String> {
    let p = atoms.len();
    let c = |i: usize, j: usize| if i == j { 1.0 } else if atoms[i] == atoms[j] { rho } else { 0.0 };
    let mut l = vec![vec![0.0; p]; p];
    for i in 0..p {
        for j in 0..=i {
            let s: f64 = (0..j).map(|k| l[i][k] * l[j][k]).sum();
            if i == j {
                let d = c(i, i) - s;
                if d <= 0.0 {
                    return Err(format!("the correlation matrix is not positive definite (rho {rho})"));
                }
                l[i][i] = d.sqrt();
            } else {
                l[i][j] = (c(i, j) - s) / l[j][j];
            }
        }
    }
    Ok(l)
}

/// D27, S1–S3: one draw of every positional input's shift. Gaussian with the combined uncertainty `u` (today's
/// calibration), correlated through `l` when given; with `uniform`, the s.u. part Gaussian (correlated through `l`) and
/// the rounding part uniform on ±`half`. An input with u = 0 (not refined) does not move.
pub fn draw_inputs(rng: &mut Normal, su: &[f64], half: &[f64], u: &[f64], l: Option<&[Vec<f64>]>, uniform: bool) -> Vec<f64> {
    let p = u.len();
    let n: Vec<f64> = (0..p).map(|_| rng.draw()).collect();
    let n: Vec<f64> = match l {
        Some(l) => (0..p).map(|i| (0..=i).map(|k| l[i][k] * n[k]).sum()).collect(),
        None => n,
    };
    (0..p).map(|i| {
        if u[i] == 0.0 {
            0.0
        } else if uniform {
            su[i] * n[i] + (2.0 * rng.uniform() - 1.0) * half[i]
        } else {
            u[i] * n[i]
        }
    }).collect()
}

/// D27, S2: the paper's decision over the testable parts' p-values: 2 significant (a part below α/k, k the number of
/// testable parts), 0 consistent (every part at or above α), 1 unresolved.
pub fn combined(ps: &[f64], alpha: f64) -> u8 {
    let k = ps.len().max(1) as f64;
    if ps.iter().any(|&p| p < alpha / k) {
        2
    } else if ps.iter().all(|&p| p >= alpha) {
        0
    } else {
        1
    }
}

/// The free directions of a site whose projector is `p` (the mean of its operators' rotations), in reduced row-echelon
/// form: each with its pivot coordinate (component 1) and zeros at the other directions' pivots.
pub fn free_directions(p: &[[f64; 3]; 3]) -> Vec<([f64; 3], usize)> {
    // the image of P is spanned by its columns: row-reduce the matrix whose rows are those columns
    let mut m: Vec<[f64; 3]> = (0..3).map(|j| [p[0][j], p[1][j], p[2][j]]).collect();
    let mut out = Vec::new();
    let mut row = 0;
    for col in 0..3 {
        let Some(piv) = (row..3).max_by(|&a, &b| m[a][col].abs().total_cmp(&m[b][col].abs())) else { break };
        if m[piv][col].abs() < 1e-9 {
            continue;
        }
        m.swap(row, piv);
        let f = m[row][col];
        m[row] = m[row].map(|v| v / f);
        for r in 0..3 {
            if r != row {
                let g = m[r][col];
                m[r] = [0, 1, 2].map(|k| m[r][k] - g * m[row][k]);
            }
        }
        out.push((m[row], col));
        row += 1;
        if row == 3 {
            break;
        }
    }
    out.into_iter().map(|(v, c)| (v.map(|x| if x.abs() < 1e-12 { 0.0 } else { x }), c)).collect()
}

/// `free_directions` in any dimension: the image of a projector `p` (n × n, rows) in reduced row-echelon form, each
/// direction with its pivot component (N87: the six components of a displacement tensor under a site's symmetry).
pub fn free_directions_n(p: &[Vec<f64>]) -> Vec<(Vec<f64>, usize)> {
    let n = p.len();
    let mut m: Vec<Vec<f64>> = (0..n).map(|j| (0..n).map(|i| p[i][j]).collect()).collect();
    let mut out = Vec::new();
    let mut row = 0;
    for col in 0..n {
        if row == n {
            break;
        }
        let Some(piv) = (row..n).max_by(|&a, &b| m[a][col].abs().total_cmp(&m[b][col].abs())) else { break };
        if m[piv][col].abs() < 1e-9 {
            continue;
        }
        m.swap(row, piv);
        let f = m[row][col];
        m[row] = m[row].iter().map(|v| v / f).collect();
        for r in 0..n {
            if r != row {
                let g = m[r][col];
                let base = m[row].clone();
                m[r] = m[r].iter().zip(&base).map(|(a, b)| a - g * b).collect();
            }
        }
        out.push((m[row].iter().map(|x| if x.abs() < 1e-12 { 0.0 } else { *x }).collect(), col));
        row += 1;
    }
    out
}

/// A symmetric tensor's six components (11, 22, 33, 12, 13, 23) and back; R S Rᵀ.
fn to6(m: &[[f64; 3]; 3]) -> [f64; 6] {
    [m[0][0], m[1][1], m[2][2], m[0][1], m[0][2], m[1][2]]
}
fn from6(v: &[f64]) -> [[f64; 3]; 3] {
    [[v[0], v[3], v[4]], [v[3], v[1], v[5]], [v[4], v[5], v[2]]]
}
fn rsr(r: &[[f64; 3]; 3], s: &[[f64; 3]; 3]) -> [[f64; 3]; 3] {
    [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| (0..3).map(|l| r[i][k] * s[k][l] * r[j][l]).sum::<f64>()).sum::<f64>()))
}

/// Eigenvalues and eigenvectors (columns) of a real symmetric matrix by cyclic Jacobi rotations.
fn jacobi(a: &[Vec<f64>]) -> (Vec<f64>, Vec<Vec<f64>>) {
    let n = a.len();
    let mut a: Vec<Vec<f64>> = a.to_vec();
    let mut v: Vec<Vec<f64>> = (0..n).map(|i| (0..n).map(|j| if i == j { 1.0 } else { 0.0 }).collect()).collect();
    for _ in 0..100 {
        let off: f64 = (0..n).flat_map(|i| (0..n).filter(move |&j| j != i).map(move |j| (i, j))).map(|(i, j)| a[i][j] * a[i][j]).sum();
        let scale: f64 = (0..n).map(|i| a[i][i] * a[i][i]).sum::<f64>().max(1e-300);
        if off <= 1e-30 * scale {
            break;
        }
        for p in 0..n {
            for q in p + 1..n {
                if a[p][q].abs() < 1e-300 {
                    continue;
                }
                let theta = (a[q][q] - a[p][p]) / (2.0 * a[p][q]);
                let t = theta.signum() / (theta.abs() + (theta * theta + 1.0).sqrt());
                let t = if theta == 0.0 { 1.0 } else { t };
                let c = 1.0 / (t * t + 1.0).sqrt();
                let s = t * c;
                for k in 0..n {
                    let (akp, akq) = (a[k][p], a[k][q]);
                    a[k][p] = c * akp - s * akq;
                    a[k][q] = s * akp + c * akq;
                }
                for k in 0..n {
                    let (apk, aqk) = (a[p][k], a[q][k]);
                    a[p][k] = c * apk - s * aqk;
                    a[q][k] = s * apk + c * aqk;
                }
                for k in 0..n {
                    let (vkp, vkq) = (v[k][p], v[k][q]);
                    v[k][p] = c * vkp - s * vkq;
                    v[k][q] = s * vkp + c * vkq;
                }
            }
        }
    }
    ((0..n).map(|i| a[i][i]).collect(), v)
}

/// T² = |B⁺u|², ν = rank B, and the norm of u's part outside B's range (B: rows the displacement components, columns
/// the parameters scaled by their uncertainties).
pub fn t2(b: &[Vec<f64>], u: &[f64]) -> (f64, usize, f64) {
    let p = b.first().map(|r| r.len()).unwrap_or(0);
    if p == 0 {
        return (if u.iter().any(|x| x.abs() > 1e-6) { f64::INFINITY } else { 0.0 }, 0, u.iter().map(|x| x * x).sum::<f64>().sqrt());
    }
    let g: Vec<Vec<f64>> = (0..p).map(|i| (0..p).map(|j| b.iter().map(|r| r[i] * r[j]).sum()).collect()).collect();
    let btu: Vec<f64> = (0..p).map(|i| b.iter().zip(u).map(|(r, x)| r[i] * x).sum()).collect();
    let (lam, v) = jacobi(&g);
    let lmax = lam.iter().copied().fold(0.0, f64::max);
    let tol = lmax * 1e-12 * p as f64;
    let (mut t, mut nu) = (0.0, 0);
    let mut coef = vec![0.0; p]; // B⁺u in the parameter space
    for k in 0..p {
        if lam[k] > tol {
            nu += 1;
            let proj: f64 = (0..p).map(|i| v[i][k] * btu[i]).sum();
            t += (proj / lam[k]).powi(2);
            for i in 0..p {
                coef[i] += v[i][k] * proj / lam[k];
            }
        }
    }
    let resid: f64 = b.iter().zip(u).map(|(r, x)| { let y: f64 = r.iter().zip(&coef).map(|(a, c)| a * c).sum(); (x - y) * (x - y) }).sum::<f64>().sqrt();
    (t, nu, resid)
}

/// One part of the verdict (N87): a χ² test on the model's deviation from its G-symmetrised self, B's columns the
/// deviation's sensitivity to each input times that input's uncertainty.
struct Part {
    name: &'static str,
    t: f64,
    nu: usize,
    p: f64,
    p_doubled: f64,
    exact: bool,
    applies: bool,
    extra: String,
}

fn part(name: &'static str, cols: &[Vec<f64>], dev: &[f64], extra: String) -> Part {
    if dev.is_empty() {
        return Part { name, t: 0.0, nu: 0, p: 1.0, p_doubled: 1.0, exact: false, applies: false, extra };
    }
    // rounding noise is no degree of freedom: where H already imposes G's constraint the deviation is identically zero
    // and its sensitivities are noise near 10⁻¹³ (found by the calibration: a metric with ν = 3 never rejecting); a column
    // or a deviation below 10⁻¹⁰ is zero (a real one is 10⁻⁶ or more: s.u.'s of 10⁻⁴ times sensitivities of 10⁻² or more)
    let cols: Vec<Vec<f64>> = cols.iter().filter(|c| c.iter().any(|v| v.abs() > 1e-10)).cloned().collect();
    let dev: Vec<f64> = if dev.iter().all(|v| v.abs() <= 1e-10) { vec![0.0; dev.len()] } else { dev.to_vec() };
    let dev = &dev[..];
    let b: Vec<Vec<f64>> = (0..dev.len()).map(|r| cols.iter().map(|c| c[r]).collect()).collect();
    let (t, nu, resid) = t2(&b, dev);
    let exact = resid > 1e-9;
    let (p, p_doubled) = if exact { (0.0, 0.0) } else if nu == 0 { (1.0, 1.0) } else { (chi2_sf(nu, t), chi2_sf(nu, t / 4.0)) };
    Part { name, t, nu, p, p_doubled, exact, applies: true, extra }
}

fn cart(lat: &[[f64; 3]; 3], x: &[f64; 3]) -> [f64; 3] {
    [0, 1, 2].map(|c| (0..3).map(|i| x[i] * lat[i][c]).sum())
}

fn norm(v: &[f64]) -> f64 {
    v.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// `antza significance STRAIN FILE [K] [--calibrate M SEED]` (the origin as the other commands take it).
pub fn run(args: &[String], origin: Origin) -> Result<String, String> {
    if origin == Origin::Minimax {
        return Err("significance: the minimax origin is not smooth in the coordinates; use mean-search, mean or fixed".into());
    }
    let strain: f64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0.02);
    let path = args.get(2).cloned().ok_or("usage: antza significance STRAIN FILE [K] [--calibrate M SEED]")?;
    let k_max: i64 = args.get(3).filter(|x| !x.starts_with("--")).and_then(|x| x.parse().ok()).unwrap_or(4);
    let calibrate = args.iter().position(|a| a == "--calibrate").map(|i| {
        (args.get(i + 1).and_then(|x| x.parse::<usize>().ok()).unwrap_or(200), args.get(i + 2).and_then(|x| x.parse::<u64>().ok()).unwrap_or(SEED))
    });
    // D27 (design: ecosystem/data/analyses/2026-12-09_a_l1_supplement_design.md): S1 the candidate chosen again on every
    // draw, S2 the combined rule with all parts drawn together (and its power), S3 correlated draws, uniform rounding and
    // a test that assumes the correlation
    let flag_mn = |name: &str| args.iter().position(|a| a == name).map(|i| {
        (args.get(i + 1).and_then(|x| x.parse::<usize>().ok()).unwrap_or(1000), args.get(i + 2).and_then(|x| x.parse::<u64>().ok()).unwrap_or(SEED))
    });
    let flag_f = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).and_then(|x| x.parse::<f64>().ok());
    let calibrate_scan = flag_mn("--calibrate-scan");
    let calibrate_rule = flag_mn("--calibrate-rule");
    let draw_rho = flag_f("--rho").unwrap_or(0.0);
    let assume_rho = flag_f("--assume-rho").unwrap_or(0.0);
    let uniform_rounding = args.iter().any(|a| a == "--rounding-uniform");
    let power = args.iter().any(|a| a == "--power");

    // the engine's reading, search and nearest consistent candidate (as `fcalc` chooses it)
    let (f_h, pos, sp, s, _moved, _names) = crate::search_structure(&path, strain, k_max)?;
    let note = crate::READING_NOTE.lock().unwrap().take();
    let (pp, psp) = antza_find::pseudo::to_primitive(&s.basis, &pos, &sp);
    let mut best: Option<(usize, Vec<antza_group::Op>, Displacements)> = None;
    for (i, c) in s.candidates.iter().enumerate() {
        if let (ops, Ok(d)) = crate::nearest_embedding(&s, &pp, &psp, c, origin) {
            if d.check < 1e-6 && best.as_ref().is_none_or(|(_, _, b)| d.max < b.max) {
                best = Some((i, ops, d));
            }
        }
    }
    let (ci, g_ops, d0) = best.ok_or("no consistent supergroup")?;
    let cand = &s.candidates[ci];
    // the result must be reproduced at its own origin before anything is propagated through it
    let d_again = displacements_at(&s.plat, &pp, &psp, &s.h_ops, &g_ops, origin, d0.origin)?;
    let repro = d_again.averaged.iter().zip(&d0.averaged).map(|(a, b)| (0..3).map(|c| { let v = a[c] - b[c]; (v - v.round()).abs() }).fold(0.0, f64::max)).fold(0.0, f64::max);
    if repro > 1e-9 {
        return Err(format!("significance: the displacements were not reproduced at their origin ({repro:.1e})"));
    }

    // the file as read (rules 1 and 2), its printing, its cell
    let text = crate::read_text_latin1(&path)?;
    let mut st = drs::cif::structure(&text)?;
    crate::snap_special(&text, &mut st);
    crate::project_sites(&text, &mut st);
    let pr = crate::printed(&text, &st);
    let lat = antza_find::lattice(st.cell.a, st.cell.b, st.cell.c, st.cell.alpha, st.cell.beta, st.cell.gamma);
    let bm = &s.basis;
    let bi = bm.inverse().ok_or("the basis has no inverse")?;
    let to_y = |x: &[f64; 3]| [0, 1, 2].map(|i| (0..3).map(|j| bi.m[i][j] as f64 * x[j]).sum::<f64>() / bi.d as f64);
    let to_x = |y: &[f64; 3]| [0, 1, 2].map(|i| (0..3).map(|j| bm.m[i][j] as f64 * y[j]).sum::<f64>() / bm.d as f64);
    let ops: Vec<([[f64; 3]; 3], [f64; 3])> = st.group.ops.iter()
        .map(|o| ([0, 1, 2].map(|i| [0, 1, 2].map(|j| o.r[i][j] as f64)), [0, 1, 2].map(|i| o.t[i] as f64 / 12.0))).collect();
    let image = |g: usize, x: &[f64; 3]| [0, 1, 2].map(|i| (0..3).map(|j| ops[g].0[i][j] * x[j]).sum::<f64>() + ops[g].1[i]);
    let red = |v: [f64; 3]| v.map(|x| x - x.round());

    // which asymmetric atom and operator each primitive atom is the image of, after the global shift the search applied
    let first = to_y(&st.atoms[0].x);
    let mut source: Option<(Vec<(usize, usize)>, [f64; 3])> = None;
    'shift: for c in &pp {
        let sh = red([0, 1, 2].map(|k| c[k] - first[k]));
        let mut src = Vec::with_capacity(pp.len());
        for y in &pp {
            let hit = (0..st.atoms.len()).find_map(|a| (0..ops.len()).find(|&g| {
                let z = to_y(&image(g, &st.atoms[a].x));
                (0..3).all(|k| { let v = z[k] + sh[k] - y[k]; (v - v.round()).abs() < 1e-6 })
            }).map(|g| (a, g)));
            match hit {
                Some(h) => src.push(h),
                None => continue 'shift,
            }
        }
        source = Some((src, sh));
        break;
    }
    let (src, shift) = source.ok_or("significance: the primitive atoms are not images of the file's atoms (the reading and the search disagree)")?;
    let allsrc: Vec<Vec<usize>> = pp.iter().map(|y| {
        (0..st.atoms.len()).filter(|&a| (0..ops.len()).any(|g| {
            let z = to_y(&image(g, &st.atoms[a].x));
            (0..3).all(|k| { let v = z[k] + shift[k] - y[k]; (v - v.round()).abs() < 1e-6 })
        })).collect()
    }).collect();

    // the parameters: each source atom's free directions, the pivot's uncertainty
    let mut params: Vec<Param> = Vec::new();
    let mut not_testable: Vec<String> = Vec::new();
    let mut used: Vec<usize> = src.iter().map(|&(a, _)| a).collect();
    used.sort();
    used.dedup();
    for &a in &used {
        let x = st.atoms[a].x;
        let site: Vec<usize> = (0..ops.len()).filter(|&g| { let y = image(g, &x); (0..3).all(|k| { let v = y[k] - x[k]; (v - v.round()).abs() < 1e-4 }) }).collect();
        let n = site.len() as f64;
        let p = [0, 1, 2].map(|i| [0, 1, 2].map(|j| site.iter().map(|&g| ops[g].0[i][j]).sum::<f64>() / n));
        for (dir, pivot) in free_directions(&p) {
            // Type B: with an s.u. the printed rounding always counts; without one only where the printing bounds the value
            let (eligible, su, raw_half) = pr[a][pivot];
            let half = if su.is_some() { raw_half } else { eligible };
            let u = (su.unwrap_or(0.0).powi(2) + half * half / 3.0).sqrt();
            params.push(Param { atom: a, label: st.atoms[a].label.clone(), dir, pivot, value: x[pivot], su, half, u });
        }
    }
    // A free coordinate printed without an s.u. in a file that gives s.u.'s elsewhere was not refined (placed by geometry,
    // as riding hydrogens, or fixed by the authors): its uncertainty is unknown, not its rounding (found on COD 2108194,
    // whose hydrogens printed to six decimals made 0.008 Å look overwhelming). The rounding is a Type B input of a refined
    // value, or the floor of a file that gives no s.u. at all (then only «consistent» can be claimed).
    let rounding_only = params.iter().all(|q| q.su.is_none());
    if !rounding_only {
        for q in params.iter_mut() {
            if q.su.is_none() {
                q.u = 0.0;
            }
        }
    }

    // the displacement field (Cartesian, every primitive atom) and its sensitivity to each parameter
    let field = |d: &Displacements, at: &[[f64; 3]]| -> Vec<f64> {
        d.averaged.iter().zip(at).flat_map(|(a, x)| cart(&lat, &to_x(&red([0, 1, 2].map(|c| a[c] - x[c]))))).collect()
    };
    let u0 = field(&d0, &pp);
    let moved = |q: &Param, eps: f64| -> Vec<[f64; 3]> {
        pp.iter().zip(&src).map(|(y, &(a, g))| {
            if a != q.atom {
                return *y;
            }
            let dx = [0, 1, 2].map(|i| (0..3).map(|j| ops[g].0[i][j] * q.dir[j]).sum::<f64>() * eps);
            let dy = to_y(&dx);
            [0, 1, 2].map(|c| y[c] + dy[c])
        }).collect()
    };
    let mut cols: Vec<Vec<f64>> = Vec::new();
    let mut raw_norms: Vec<f64> = Vec::new();
    let mut raw_cols: Vec<Vec<f64>> = Vec::new();
    // the linearity check on the whole field's scale: a parameter the displacement does not depend on has a column of
    // rounding noise only, whose relative change means nothing
    let (mut dev_max, mut col_max) = (0.0f64, 0.0f64);
    for q in &params {
        let p1 = moved(q, STEP);
        let p2 = moved(q, 2.0 * STEP);
        let d1 = displacements_at(&s.plat, &p1, &psp, &s.h_ops, &g_ops, origin, d0.origin)?;
        let d2 = displacements_at(&s.plat, &p2, &psp, &s.h_ops, &g_ops, origin, d0.origin)?;
        let (f1, f2) = (field(&d1, &p1), field(&d2, &p2));
        let c1: Vec<f64> = f1.iter().zip(&u0).map(|(a, b)| (a - b) / STEP).collect();
        let c2: Vec<f64> = f2.iter().zip(&u0).map(|(a, b)| (a - b) / (2.0 * STEP)).collect();
        dev_max = dev_max.max(c1.iter().zip(&c2).map(|(a, b)| (a - b).abs()).fold(0.0, f64::max));
        col_max = col_max.max(c1.iter().map(|a| a.abs()).fold(0.0, f64::max));
        raw_norms.push(norm(&c1));
        raw_cols.push(c1.clone());
        cols.push(c1.iter().map(|v| v * q.u).collect());
    }
    let linearity = if col_max > 0.0 { dev_max / col_max } else { 0.0 };
    // S3: a test that assumes the inputs of one atom correlated by `assume_rho`: U = B D C D Bᵀ, so B D's columns are
    // carried by C's Cholesky factor
    if assume_rho != 0.0 && !params.is_empty() {
        let l = block_cholesky(&params.iter().map(|q| q.atom).collect::<Vec<_>>(), assume_rho)?;
        let np0 = params.len();
        let old = cols.clone();
        for k in 0..np0 {
            cols[k] = (0..old[k].len()).map(|r| (k..np0).map(|j| old[j][r] * l[j][k]).sum()).collect();
        }
    }
    // not testable: a free coordinate without any uncertainty that the displacement depends on (one it does not depend
    // on, such as a coordinate G leaves free as well, changes nothing)
    // In a polar group the refinement fixes the origin by fixing coordinates along the polar directions (one per
    // direction): a convention, not a missing uncertainty, the other s.u.'s being relative to it. Such a coordinate is
    // exact (named on the card); any more of them, or one off the polar directions, makes the entry not testable.
    let raw_max = raw_norms.iter().copied().fold(0.0, f64::max);
    let ph = [0, 1, 2].map(|i| [0, 1, 2].map(|j| ops.iter().map(|o| o.0[i][j]).sum::<f64>() / ops.len() as f64));
    let polar_dim = (ph[0][0] + ph[1][1] + ph[2][2]).round().max(0.0) as usize;
    let mut origin_fixed: Vec<String> = Vec::new();
    let mut left_out: Vec<usize> = Vec::new(); // asymmetric atoms with an unrefined free coordinate: out of the test
    let mut unrefined: Vec<usize> = Vec::new(); // their parameters
    for (k, (q, r)) in params.iter().zip(&raw_norms).enumerate() {
        if q.u == 0.0 && *r > 1e-6 * raw_max.max(1e-300) {
            let name = format!("{} {}", q.label, ["x", "y", "z"][q.pivot]);
            let polar = (0..3).all(|i| ((0..3).map(|j| ph[i][j] * q.dir[j]).sum::<f64>() - q.dir[i]).abs() < 1e-9);
            // an origin convention fixes a simple value (0, 1/4, 1/2 …); a riding hydrogen's coordinate is none
            let simple = ((q.value * 24.0) - (q.value * 24.0).round()).abs() < 1e-6;
            // and no refinement fixes the origin on a hydrogen
            let el: String = st.atoms[q.atom].species.chars().take_while(|c| c.is_ascii_alphabetic()).collect();
            let hydrogen = matches!(el.as_str(), "H" | "D");
            if polar && simple && !hydrogen && origin_fixed.len() < polar_dim {
                origin_fixed.push(name);
            } else if rounding_only {
                not_testable.push(name);
            } else {
                unrefined.push(k);
                if !left_out.contains(&q.atom) {
                    left_out.push(q.atom);
                }
            }
        }
    }
    // the rows the test keeps: the primitive atoms whose source atom is refined; an unrefined coordinate that moves a kept
    // row (through the averaging) leaves the test without a basis
    let kept: Vec<usize> = (0..pp.len()).filter(|&j| !left_out.contains(&src[j].0)).collect();
    if kept.is_empty() && !params.is_empty() {
        not_testable.push("no refined atom".into());
    }
    let left_out_names: Vec<String> = { let mut v: Vec<String> = left_out.iter().map(|&a| st.atoms[a].label.clone()).collect(); v.sort(); v };
    if linearity > 1e-4 {
        return Err(format!("significance: the displacements are not linear in the coordinates here ({linearity:.1e}): the pairing is not stable"));
    }
    // the cell: the fractional displacements do not depend on the metric at this order; their Cartesian form does
    let cell_raw = {
        let blocks = drs::cif::parse(&text);
        let b = blocks.iter().find(|b| b.get("_cell_length_a").is_some());
        ["_cell_length_a", "_cell_length_b", "_cell_length_c", "_cell_angle_alpha", "_cell_angle_beta", "_cell_angle_gamma"]
            .map(|t| b.and_then(|b| b.get(t)).map(|s| s.to_string()))
    };
    let cell = [st.cell.a, st.cell.b, st.cell.c, st.cell.alpha, st.cell.beta, st.cell.gamma];
    let du_frac: Vec<[f64; 3]> = d0.averaged.iter().zip(&pp).map(|(a, x)| to_x(&red([0, 1, 2].map(|c| a[c] - x[c])))).collect();
    let mut cell_cols = 0;
    for k in 0..6 {
        let Some(su) = cell_raw[k].as_deref().and_then(crate::su_of) else { continue };
        let mut c2 = cell;
        let h = 1e-6 * cell[k].abs().max(1.0);
        c2[k] += h;
        let lat2 = antza_find::lattice(c2[0], c2[1], c2[2], c2[3], c2[4], c2[5]);
        let col: Vec<f64> = du_frac.iter().flat_map(|d| { let (a, b) = (cart(&lat2, d), cart(&lat, d)); [0, 1, 2].map(|c| (a[c] - b[c]) / h * su) }).collect();
        cols.push(col);
        cell_cols += 1;
    }
    let nrow = u0.len();
    let b: Vec<Vec<f64>> = (0..nrow).map(|r| cols.iter().map(|c| c[r]).collect()).collect();
    // the test of «no displacement» takes the coordinates' parameters only: the cell's columns are proportional to the
    // observed displacement (the cell rescales its Cartesian form) and vanish when the true displacement does; they
    // belong to Δmax's uncertainty, not to the null hypothesis (found by the calibration on COD 2200255, N73)
    let np_test = params.len();
    let rows_kept: Vec<usize> = kept.iter().flat_map(|&j| [3 * j, 3 * j + 1, 3 * j + 2]).collect();
    // a uniform shift along the polar directions is the origin's choice, not a displacement: projected out of the kept
    // rows (the engine removes it over all atoms; over the kept ones it is removed here), so that an atom left out moves
    // nothing the test sees through that shift
    let gauge: Vec<Vec<f64>> = {
        let mut basis: Vec<[f64; 3]> = Vec::new(); // Cartesian polar directions, orthonormal
        for k in 0..3 {
            let col = [ph[0][k], ph[1][k], ph[2][k]];
            let mut v = cart(&lat, &col);
            for e in &basis {
                let d: f64 = (0..3).map(|c| v[c] * e[c]).sum();
                v = [0, 1, 2].map(|c| v[c] - d * e[c]);
            }
            let n = norm(&v);
            if n > 1e-9 {
                basis.push(v.map(|x| x / n));
            }
        }
        let m = kept.len() as f64;
        basis.iter().map(|e| rows_kept.iter().map(|&r| e[r % 3] / m.sqrt()).collect()).collect()
    };
    let project = |v: Vec<f64>| -> Vec<f64> {
        let mut v = v;
        for g in &gauge {
            let d: f64 = v.iter().zip(g).map(|(a, b)| a * b).sum();
            for (x, y) in v.iter_mut().zip(g) {
                *x -= d * y;
            }
        }
        v
    };
    let b_test: Vec<Vec<f64>> = {
        let cols_t: Vec<Vec<f64>> = (0..np_test).map(|k| project(rows_kept.iter().map(|&r| b[r][k]).collect())).collect();
        (0..rows_kept.len()).map(|i| cols_t.iter().map(|c| c[i]).collect()).collect()
    };
    let restrict = |v: &[f64]| -> Vec<f64> { project(rows_kept.iter().map(|&r| v[r]).collect()) };
    // an unrefined coordinate that still moves a kept row once the origin's shift is removed (through the averaging, an
    // atom of the same species) leaves the test without a basis
    for &k in &unrefined {
        if restrict(&raw_cols[k]).iter().any(|x| x.abs() > 1e-6 * raw_max) {
            not_testable.push(format!("{} {} (not refined, moves refined atoms)", params[k].label, ["x", "y", "z"][params[k].pivot]));
        }
    }
    let (t, nu, resid) = t2(&b_test, &restrict(&u0));
    let crit = if nu > 0 { chi2_crit(nu, ALPHA) } else { 0.0 };
    let pval = if nu > 0 { chi2_sf(nu, t) } else if t > 0.0 { 0.0 } else { 1.0 };
    let n_at = pp.len();
    let mags: Vec<f64> = (0..n_at).map(|j| norm(&u0[3 * j..3 * j + 3])).collect();
    let jmax = (0..n_at).max_by(|&a, &b| mags[a].total_cmp(&mags[b])).unwrap_or(0);
    let dmax = mags[jmax];
    // the largest displacement among the atoms the test keeps, and its uncertainty (that of the others is unknown)
    let jt = kept.iter().copied().max_by(|&a, &b| mags[a].total_cmp(&mags[b])).unwrap_or(jmax);
    let tmax = mags[jt];
    // a displacement no parameter carries (beyond 10⁻⁶ Å) is exact: no uncertainty can make it consistent
    let exact = resid > 1e-6;
    let class_pos = if !not_testable.is_empty() {
        "not testable"
    } else if exact {
        "significant (an exact part)"
    } else if nu == 0 || t <= crit {
        "consistent with G"
    } else if rounding_only {
        "not testable"
    } else {
        "significant"
    };
    let doubled_pos = if class_pos == "not testable" || exact { class_pos } else if nu == 0 || t / 4.0 <= crit { "consistent with G" } else if rounding_only { "not testable" } else { "significant" };
    let detection = if t > 0.0 && nu > 0 { tmax * (crit / t).sqrt() } else { f64::INFINITY };

    // N87: the metric. The primitive cell's metric tensor against its average over G's rotations; the cell's six
    // parameters the inputs (printed s.u. and rounding; a parameter printed without an s.u. is fixed by H, exact)
    let lmat = [0, 1, 2].map(|i| [0, 1, 2].map(|j| bm.m[i][j] as f64 / bm.d as f64));
    let metric_dev = |c: &[f64; 6]| -> Vec<f64> {
        let l2 = antza_find::lattice(c[0], c[1], c[2], c[3], c[4], c[5]);
        let pl = [0, 1, 2].map(|j| [0, 1, 2].map(|q| (0..3).map(|i| lmat[i][j] * l2[i][q]).sum::<f64>()));
        let gm_raw = [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|q| pl[i][q] * pl[j][q]).sum::<f64>()));
        // H's own constraints first (a = b in a tetragonal H): a step on one cell parameter alone would break them, and
        // the test would measure a deviation H forbids (found by the calibration on COD 2225167 and 2108194)
        let mut gm = [[0.0f64; 3]; 3];
        for h in &s.h_ops {
            for i in 0..3 {
                for j in 0..3 {
                    gm[i][j] += (0..3).map(|k| (0..3).map(|l| h.r[k][i] as f64 * gm_raw[k][l] * h.r[l][j] as f64).sum::<f64>()).sum::<f64>() / s.h_ops.len() as f64;
                }
            }
        }
        let mut avg = [[0.0f64; 3]; 3];
        for g in &g_ops {
            for i in 0..3 {
                for j in 0..3 {
                    avg[i][j] += (0..3).map(|k| (0..3).map(|l| g.r[k][i] as f64 * gm[k][l] * g.r[l][j] as f64).sum::<f64>()).sum::<f64>() / g_ops.len() as f64;
                }
            }
        }
        [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)].iter().map(|&(i, j)| gm[i][j] - avg[i][j]).collect()
    };
    let cell_u: Vec<f64> = (0..6).map(|k| {
        cell_raw[k].as_deref().and_then(|r| crate::su_of(r).map(|su| {
            let dec = r.split('(').next().unwrap_or("").split('.').nth(1).map(|f| f.chars().take_while(|c| c.is_ascii_digit()).count()).unwrap_or(0);
            let half = 0.5 * 10f64.powi(-(dec as i32));
            (su * su + half * half / 3.0).sqrt()
        })).unwrap_or(0.0)
    }).collect();
    // a cell that gives no s.u. on any length has an unknown metric, not an exact one (the lesson of the hydrogens)
    let cell_known = (0..3).any(|k| cell_u[k] > 0.0);
    let m0 = if cell_known { metric_dev(&cell) } else { Vec::new() };
    let metric_cols: Vec<Vec<f64>> = (0..6).filter(|&k| cell_known && cell_u[k] > 0.0).map(|k| {
        let mut c2 = cell;
        let h = 1e-6 * cell[k].abs().max(1.0);
        c2[k] += h;
        metric_dev(&c2).iter().zip(&m0).map(|(a, b)| (a - b) / h * cell_u[k]).collect()
    }).collect();
    let mdev_max = m0.iter().map(|v| v.abs()).fold(0.0, f64::max);
    let metric = part("metric", &metric_cols, &m0, format!("\"largest_deviation_A2\":{mdev_max:.2e},\"cell_su\":{cell_known}"));

    // N87: the occupancies. G's orbits of the averaged structure (same species, an operator maps one onto the other);
    // in each, every file row of one element against the orbit's mean (an unrefined row exact; two exact rows that
    // differ, an exact difference)
    let n_pp = pp.len();
    // the averaged structure G keeps: with the origin's polar shift added back (the engine stores it removed, and G need
    // not keep that; found when the occupancy and ADP parts saw no partner in every polar structure)
    let avg_g: Vec<[f64; 3]> = d0.averaged.iter().map(|x| [0, 1, 2].map(|c| x[c] + d0.shift[c])).collect();
    let mut parent: Vec<usize> = (0..n_pp).collect();
    fn find(p: &mut Vec<usize>, i: usize) -> usize { let mut i = i; while p[i] != i { p[i] = p[p[i]]; i = p[i]; } i }
    for g in &g_ops {
        for j in 0..n_pp {
            let x = avg_g[j];
            let y: [f64; 3] = [0, 1, 2].map(|i| (0..3).map(|k| g.r[i][k] as f64 * x[k]).sum::<f64>() + g.t[i] as f64 / 72.0);
            if let Some(k) = (0..n_pp).find(|&k| psp[k] == psp[j] && (0..3).all(|c| { let v = y[c] - avg_g[k][c]; (v - v.round()).abs() < 1e-6 })) {
                let (a, b2) = (find(&mut parent, j), find(&mut parent, k));
                if a != b2 {
                    parent[a] = b2;
                }
            }
        }
    }
    let occ = crate::occupancies(&text, &st);
    let element = |a: usize| -> String { st.atoms[a].species.chars().take_while(|c| c.is_ascii_alphabetic()).collect() };
    let mut groups: Vec<Vec<usize>> = Vec::new(); // file rows that G makes one site
    {
        let mut by: std::collections::BTreeMap<(usize, String), Vec<usize>> = std::collections::BTreeMap::new();
        for j in 0..n_pp {
            let r = find(&mut parent, j);
            for &a in &allsrc[j] {
                let e = by.entry((r, element(a))).or_default();
                if !e.contains(&a) {
                    e.push(a);
                }
            }
        }
        groups.extend(by.into_values().filter(|v| v.len() >= 2));
    }
    let occ_u = |a: usize| -> f64 { let (_, su, half) = occ[a]; su.map(|s| (s * s + half * half / 3.0).sqrt()).unwrap_or(0.0) };
    // an occupancy printed without an s.u. is the authors' fixed choice only when it is a simple value (1, ½, ⅓, ¼ …,
    // a multiple of 1/24 within its printing); otherwise (0.94 and 0.06, 0.4111 and 0.4144) it is derived and its
    // uncertainty unknown: such a row leaves the test, and a group left with one row is dropped
    let occ_known = |a: usize| -> bool {
        let (v, su, half) = occ[a];
        let off = ((v * 24.0).round() / 24.0 - v).abs();
        // printed exactly as k/24 (1, 0.5, 0.25, 0.375 …) or, with four decimals or more, within its half digit (0.3333);
        // a two-decimal 0.92 lies within 0.005 of 22/24 by chance (rule 1 refuses two decimals for the same reason)
        su.is_some() || off < 1e-9 || (half <= 0.5e-4 + 1e-15 && off <= half + 1e-12)
    };
    let dropped_unknown = groups.iter().flatten().filter(|&&a| !occ_known(a)).count();
    groups = groups.into_iter().map(|g| g.into_iter().filter(|&a| occ_known(a)).collect::<Vec<_>>()).filter(|g| g.len() >= 2).collect();
    let occ_dev = |o: &dyn Fn(usize) -> f64| -> Vec<f64> {
        let mut out = Vec::new();
        for gr in &groups {
            let exact: Vec<usize> = gr.iter().copied().filter(|&a| occ_u(a) == 0.0).collect();
            let mean = if !exact.is_empty() {
                exact.iter().map(|&a| o(a)).sum::<f64>() / exact.len() as f64
            } else {
                let w: f64 = gr.iter().map(|&a| 1.0 / occ_u(a).powi(2)).sum();
                gr.iter().map(|&a| o(a) / occ_u(a).powi(2)).sum::<f64>() / w
            };
            out.extend(gr.iter().map(|&a| o(a) - mean));
        }
        out
    };
    let o0 = occ_dev(&|a| occ[a].0);
    let occ_params: Vec<usize> = { let mut v: Vec<usize> = groups.iter().flatten().copied().filter(|&a| occ_u(a) > 0.0).collect(); v.sort(); v.dedup(); v };
    let occ_cols: Vec<Vec<f64>> = occ_params.iter().map(|&k| {
        let d1 = occ_dev(&|a| occ[a].0 + if a == k { 1e-6 } else { 0.0 });
        d1.iter().zip(&o0).map(|(x, y)| (x - y) / 1e-6 * occ_u(k)).collect()
    }).collect();
    let worst = groups.iter().max_by(|a, b| {
        let spread = |g: &Vec<usize>| g.iter().map(|&x| occ[x].0).fold(f64::MIN, f64::max) - g.iter().map(|&x| occ[x].0).fold(f64::MAX, f64::min);
        spread(a).total_cmp(&spread(b))
    });
    let occ_extra = format!("\"groups\":{},\"rows_unknown\":{dropped_unknown},\"widest\":[{}]", groups.len(),
        worst.map(|g| g.iter().map(|&a| format!("{{\"atom\":\"{}\",\"occupancy\":{},\"su\":{}}}", antza_cert::esc(&st.atoms[a].label), occ[a].0,
            occ[a].1.map(|v| format!("{v:.1e}")).unwrap_or("null".into()))).collect::<Vec<_>>().join(",")).unwrap_or_default());
    let occupancy = part("occupancy", &occ_cols, &o0, occ_extra);

    // N87: the displacement parameters. Each tensor as the covariance of the displacement in the cell's fractional basis,
    // Σ = Uᵢⱼ a*ᵢ a*ⱼ (an isotropic U as U g*, the reciprocal metric); under a rotation Σ → R Σ Rᵀ. The parameters are
    // each atom's free components under H's site symmetry (reduced row-echelon form, as for positions: U₁₁ = U₂₂ counts
    // once); the deviation is each kept atom's tensor against the G-average of the tensor field (the Reynolds average,
    // as for the positions). Atoms left out of the positions test are left out here.
    let adp = crate::adps(&text, &st);
    // the reciprocal metric g* (cell basis), for isotropic atoms
    // the G-symmetrised metric, in the cell's basis: a strained cell is only pseudo-G, and carrying a tensor by G's
    // rotations in it moves even an isotropic one by the strain (found on COD 4327609, an isotropic Te); the metric part
    // tests the strain, this part asks whether the tensors would be G-symmetric in a G-symmetric cell
    let gmat = {
        let pl = [0, 1, 2].map(|j| [0, 1, 2].map(|q| (0..3).map(|i| lmat[i][j] * lat[i][q]).sum::<f64>()));
        let gp = [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|q| pl[i][q] * pl[j][q]).sum::<f64>()));
        let mut avg = [[0.0f64; 3]; 3];
        for g in &g_ops {
            for i in 0..3 {
                for j in 0..3 {
                    avg[i][j] += (0..3).map(|k| (0..3).map(|l| g.r[k][i] as f64 * gp[k][l] * g.r[l][j] as f64).sum::<f64>()).sum::<f64>() / g_ops.len() as f64;
                }
            }
        }
        // back to the cell's basis: g_cell = L⁻ᵀ g_prim L⁻¹
        let li = [0, 1, 2].map(|i| [0, 1, 2].map(|j| bi.m[i][j] as f64 / bi.d as f64));
        [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| (0..3).map(|l| li[k][i] * avg[k][l] * li[l][j]).sum::<f64>()).sum::<f64>()))
    };
    let gstar = {
        let m = gmat;
        let det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
        let c = |i: usize, j: usize| { let (a, b) = ((i + 1) % 3, (i + 2) % 3); let (c2, d) = ((j + 1) % 3, (j + 2) % 3); m[a][c2] * m[b][d] - m[a][d] * m[b][c2] };
        [0, 1, 2].map(|i| [0, 1, 2].map(|j| c(j, i) / det))
    };
    let astar = [gstar[0][0].sqrt(), gstar[1][1].sqrt(), gstar[2][2].sqrt()];
    // Σ (cell basis) of a file atom from its U values
    let sigma_of = |a: usize, u: &[f64; 6]| -> [[f64; 3]; 3] {
        if adp[a].as_ref().is_some_and(|x| x.iso) {
            gstar.map(|r| r.map(|v| v * u[0]))
        } else {
            let m = from6(u);
            [0, 1, 2].map(|i| [0, 1, 2].map(|j| m[i][j] * astar[i] * astar[j]))
        }
    };
    let linv = [0, 1, 2].map(|i| [0, 1, 2].map(|j| bi.m[i][j] as f64 / bi.d as f64));
    let cellrot = |r: &[[i32; 3]; 3]| -> [[f64; 3]; 3] {
        [0, 1, 2].map(|i| [0, 1, 2].map(|j| (0..3).map(|k| (0..3).map(|l| lmat[i][k] * r[k][l] as f64 * linv[l][j]).sum::<f64>()).sum::<f64>()))
    };
    // where each G operator carries each primitive atom (in the averaged structure)
    let carry: Vec<Vec<Option<usize>>> = g_ops.iter().map(|g| (0..n_pp).map(|j| {
        let x = avg_g[j];
        let y: [f64; 3] = [0, 1, 2].map(|i| (0..3).map(|k| g.r[i][k] as f64 * x[k]).sum::<f64>() + g.t[i] as f64 / 72.0);
        (0..n_pp).find(|&k| psp[k] == psp[j] && (0..3).all(|c| { let v = y[c] - avg_g[k][c]; (v - v.round()).abs() < 1e-6 }))
    }).collect()).collect();
    let g_cell: Vec<[[f64; 3]; 3]> = g_ops.iter().map(|g| cellrot(&g.r)).collect();
    if carry.iter().any(|row| row.iter().any(|k| k.is_none())) {
        return Err("significance: an operator of G finds no partner in the averaged structure (the orbits cannot be built)".into());
    }
    // the parameters: each kept file atom's free components under H's site symmetry, the pivot's uncertainty
    let mut adp_params: Vec<(usize, Vec<f64>, f64)> = Vec::new();
    let mut adp_unknown: Vec<usize> = Vec::new();
    // each tensor rebuilt from its free components along the site's directions: H's relations (U₁₁ = U₂₂ = 2U₁₂ on a
    // 3-fold axis) exact, as the refinement held them, whatever the printing (0.0142 and 0.00711 break it by 10⁻⁵: the
    // relation rule of the positions, rule 2, for tensors; found on COD 2200255)
    let mut recon: std::collections::HashMap<usize, [f64; 6]> = std::collections::HashMap::new();
    let mut adp_atoms: Vec<usize> = (0..n_pp).filter(|&j| adp[src[j].0].is_some() && !left_out.contains(&src[j].0)).map(|j| src[j].0).collect();
    adp_atoms.sort();
    adp_atoms.dedup();
    for &a in &adp_atoms {
        let x = adp[a].as_ref().unwrap();
        let site: Vec<usize> = (0..ops.len()).filter(|&g| { let y = image(g, &st.atoms[a].x); (0..3).all(|k| { let v = y[k] - st.atoms[a].x[k]; (v - v.round()).abs() < 1e-4 }) }).collect();
        let dirs: Vec<(Vec<f64>, usize)> = if x.iso {
            vec![(vec![1.0, 0.0, 0.0, 0.0, 0.0, 0.0], 0)]
        } else {
            // the projector on the components the site allows, in U's own basis: U → N⁻¹ R N U Nᵀ Rᵀ N⁻¹, averaged
            let mut pmat = vec![vec![0.0; 6]; 6];
            for e in 0..6 {
                let mut basis = [0.0; 6];
                basis[e] = 1.0;
                let mut acc = [[0.0f64; 3]; 3];
                for &g in &site {
                    let r = ops[g].0;
                    let m = [0, 1, 2].map(|i| [0, 1, 2].map(|j| r[i][j] * astar[j] / astar[i]));
                    let t = rsr(&m, &from6(&basis));
                    for i in 0..3 {
                        for j in 0..3 {
                            acc[i][j] += t[i][j] / site.len() as f64;
                        }
                    }
                }
                let col = to6(&acc);
                for r in 0..6 {
                    pmat[r][e] = col[r];
                }
            }
            free_directions_n(&pmat)
        };
        // a free component without an s.u. (a file that gives them elsewhere) is derived or fixed: unknown, the atom
        // leaves this part
        if !rounding_only && dirs.iter().any(|(_, pivot)| x.su[*pivot].is_none()) {
            adp_unknown.push(a);
            continue;
        }
        if !x.iso {
            let mut v = [0.0; 6];
            for (d, pivot) in &dirs {
                for k in 0..6 {
                    v[k] += d[k] * x.u[*pivot];
                }
            }
            recon.insert(a, v);
        }
        for (d, pivot) in dirs {
            let (su, half) = (x.su[pivot], x.half[pivot]);
            let u = if rounding_only { half / 3f64.sqrt() } else { su.map(|v| (v * v + half * half / 3.0).sqrt()).unwrap_or(0.0) };
            if u > 0.0 {
                adp_params.push((a, d, u));
            }
        }
    }
    let u_of = |a: usize| -> [f64; 6] { recon.get(&a).copied().or_else(|| adp[a].as_ref().map(|x| x.u)).unwrap_or([0.0; 6]) };
    let with_adp: Vec<bool> = (0..n_pp).map(|j| adp[src[j].0].is_some() && !left_out.contains(&src[j].0) && !adp_unknown.contains(&src[j].0)).collect();
    let adp_dev = |uval: &dyn Fn(usize) -> [f64; 6]| -> Vec<f64> {
        let sig: Vec<[[f64; 3]; 3]> = (0..n_pp).map(|j| { let (a, g) = src[j]; rsr(&ops[g].0, &sigma_of(a, &uval(a))) }).collect();
        let mut acc = vec![[[0.0f64; 3]; 3]; n_pp];
        let mut cnt = vec![0usize; n_pp];
        for (gi, row) in carry.iter().enumerate() {
            for j in 0..n_pp {
                if let (Some(k), true) = (row[j], with_adp[j]) {
                    let t = rsr(&g_cell[gi], &sig[j]);
                    for a in 0..3 {
                        for b2 in 0..3 {
                            acc[k][a][b2] += t[a][b2];
                        }
                    }
                    cnt[k] += 1;
                }
            }
        }
        (0..n_pp).filter(|&k| with_adp[k] && cnt[k] > 0).flat_map(|k| {
            let mean = acc[k].map(|r| r.map(|v| v / cnt[k] as f64));
            let d = [0, 1, 2].map(|a| [0, 1, 2].map(|b2| sig[k][a][b2] - mean[a][b2]));
            to6(&d)
        }).collect()
    };
    let a0 = adp_dev(&u_of);
    if std::env::var("ANTZA_SIG_DEBUG").is_ok_and(|v| v == "adp") {
        let kept_k: Vec<usize> = (0..n_pp).filter(|&k| with_adp[k]).collect();
        for (i, &k) in kept_k.iter().enumerate() {
            let a = src[k].0;
            let d = &a0[6 * i..6 * i + 6];
            let has = adp_params.iter().filter(|(b2, _, _)| *b2 == a).count();
            eprintln!("adp k={k} atom={} iso={} params={has} dev={:?}", st.atoms[a].label, adp[a].as_ref().map(|x| x.iso).unwrap_or(false), d.iter().map(|v| format!("{v:.2e}")).collect::<Vec<_>>());
        }
        eprintln!("unknown: {:?}", adp_unknown.iter().map(|&a| st.atoms[a].label.clone()).collect::<Vec<_>>());
    }
    let adp_cols: Vec<Vec<f64>> = adp_params.iter().map(|(a, d, u)| {
        let step = 1e-7;
        let d1 = adp_dev(&|b| { let mut v = u_of(b); if b == *a { for k in 0..6 { v[k] += step * d[k]; } } v });
        d1.iter().zip(&a0).map(|(x, y)| (x - y) / step * u).collect()
    }).collect();
    let adp_part = part("adp", &adp_cols, &a0, format!("\"atoms\":{}", adp_atoms.len()));

    // the verdict over the parts: consistent only if every part is consistent at α (the missed-symmetry claim, strict);
    // significant if a part rejects at α/k (Bonferroni, the distortion claim); otherwise ambiguous
    let pos_part = Part { name: "positions", t, nu, p: if exact { 0.0 } else { pval }, p_doubled: if exact { 0.0 } else if nu > 0 { chi2_sf(nu, t / 4.0) } else { 1.0 },
                          exact, applies: class_pos != "not testable", extra: String::new() };
    let parts = [&pos_part, &metric, &occupancy, &adp_part];
    let k_parts = parts.iter().filter(|q| q.applies && (q.nu > 0 || q.exact)).count().max(1) as f64;
    let verdict = |doubled: bool| -> String {
        if class_pos == "not testable" {
            return "not testable".into();
        }
        let pv = |q: &Part| if doubled { q.p_doubled } else { q.p };
        let exact_parts: Vec<&str> = parts.iter().filter(|q| q.applies && q.exact).map(|q| q.name).collect();
        if !exact_parts.is_empty() {
            return format!("significant (an exact part: {})", exact_parts.join(", "));
        }
        if class_pos == "not testable" || (rounding_only && pv(&pos_part) < ALPHA) {
            return "not testable".into();
        }
        let sig: Vec<&str> = parts.iter().filter(|q| q.applies && pv(q) < ALPHA / k_parts).map(|q| q.name).collect();
        if !sig.is_empty() {
            return if sig == ["positions"] { "significant".into() } else { format!("significant ({})", sig.join(", ")) };
        }
        if parts.iter().all(|q| !q.applies || pv(q) >= ALPHA) { "consistent with G".into() } else { "ambiguous".into() }
    };
    let class = verdict(false);
    let doubled = verdict(true);
    let class = class.as_str();
    let doubled = doubled.as_str();
    let parts_json: Vec<String> = parts.iter().map(|q| format!(
        "\"{}\":{{\"applies\":{},\"T2\":{},\"nu\":{},\"p_value\":{:.3e},\"exact\":{}{}}}",
        q.name, q.applies, if q.t.is_finite() { format!("{:.6}", q.t) } else { "null".into() }, q.nu, q.p, q.exact,
        if q.extra.is_empty() { String::new() } else { format!(",{}", q.extra) })).collect();

    // Δmax: the law of propagation at the largest atom, and Monte Carlo on the linear model (JCGM 101)
    let ncol = cols.len();
    let grad: Vec<f64> = (0..ncol).map(|k| if tmax > 0.0 { (0..3).map(|c| u0[3 * jt + c] * b[3 * jt + c][k]).sum::<f64>() / tmax } else { 0.0 }).collect();
    let u_lpu = norm(&grad);
    let budget = |range: std::ops::Range<usize>| norm(&range.map(|k| grad[k]).collect::<Vec<_>>());
    let np = params.len();
    let type_a: f64 = norm(&(0..np).map(|k| { let q = &params[k]; let share = if q.u > 0.0 { q.su.unwrap_or(0.0) / q.u } else { 0.0 }; grad[k] * share }).collect::<Vec<_>>());
    let type_b: f64 = norm(&(0..np).map(|k| { let q = &params[k]; let share = if q.u > 0.0 { (q.half / 3f64.sqrt()) / q.u } else { 0.0 }; grad[k] * share }).collect::<Vec<_>>());
    let u_cell = budget(np..ncol);
    let m_draws: usize = (5e9 / ((nrow * ncol).max(1) as f64)).clamp(1e4, 1e5) as usize;
    let mut rng = Normal::new(SEED);
    let mut sample: Vec<f64> = Vec::with_capacity(m_draws);
    let mut z = vec![0.0; ncol];
    for _ in 0..m_draws {
        for v in z.iter_mut() {
            *v = rng.draw();
        }
        let mut best = 0.0f64;
        for &j in &kept {
            let mut s2 = 0.0;
            for c in 0..3 {
                let r = 3 * j + c;
                let v = u0[r] + b[r].iter().zip(&z).map(|(x, y)| x * y).sum::<f64>();
                s2 += v * v;
            }
            best = best.max(s2);
        }
        sample.push(best.sqrt());
    }
    let mean = sample.iter().sum::<f64>() / m_draws as f64;
    let sd = (sample.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / (m_draws as f64 - 1.0)).sqrt();
    sample.sort_by(|a, b| a.total_cmp(b));
    let q = |p: f64| sample[((p * m_draws as f64) as usize).min(m_draws - 1)];

    // the largest atoms, for reading: |u| and its standard uncertainty
    let mut order: Vec<usize> = (0..n_at).collect();
    order.sort_by(|&a, &b| mags[b].total_cmp(&mags[a]));
    let atoms_json: Vec<String> = order.iter().take(5).map(|&j| {
        let m = mags[j];
        let g: Vec<f64> = (0..ncol).map(|k| if m > 0.0 { (0..3).map(|c| u0[3 * j + c] * b[3 * j + c][k]).sum::<f64>() / m } else { 0.0 }).collect();
        let (a, _) = src[j];
        format!("{{\"atom\":\"{}\",\"displacement\":{:.5},\"u\":{:.5}}}", antza_cert::esc(&st.atoms[a].label), m, norm(&g))
    }).collect();
    let params_json: Vec<String> = params.iter().map(|q| format!(
        "{{\"atom\":\"{}\",\"pivot\":\"{}\",\"direction\":[{},{},{}],\"value\":{:.6},\"su\":{},\"half_digit\":{:.1e},\"u\":{:.2e}}}",
        antza_cert::esc(&q.label), ["x", "y", "z"][q.pivot], q.dir[0], q.dir[1], q.dir[2], q.value,
        q.su.map(|v| format!("{v:.1e}")).unwrap_or("null".into()), q.half, q.u)).collect();

    // calibration: the structure symmetrised to G, its parameters drawn from their own uncertainties, the whole search
    // (origin and pairing free) rerun on each draw, T² from this B: the fraction above the critical values
    let calib_json = match calibrate {
        None => "null".to_string(),
        Some((m, seed)) => {
            let mut rng = Normal::new(seed);
            let crit05 = if nu > 0 { chi2_crit(nu, 0.05) } else { 0.0 };
            let (mut over01, mut over05, mut done, mut failed) = (0usize, 0usize, 0usize, 0usize);
            // beside the full search, the same draw at the result's own origin and embedding (the linear model's frame),
            // and how often the search chose another origin or embedding: the selection's share in any departure from α
            let (mut fix01, mut fix05, mut moved_choice) = (0usize, 0usize, 0usize);
            let mut null_t2: Vec<f64> = Vec::with_capacity(m);
            for _ in 0..m {
                let mut draw = d0.averaged.clone();
                for q in &params {
                    let zq = rng.draw() * q.u;
                    for (j, &(a, g)) in src.iter().enumerate() {
                        if a == q.atom {
                            let dx = [0, 1, 2].map(|i| (0..3).map(|k| ops[g].0[i][k] * q.dir[k]).sum::<f64>() * zq);
                            let dy = to_y(&dx);
                            for c in 0..3 {
                                draw[j][c] += dy[c];
                            }
                        }
                    }
                }
                if let Ok(df) = displacements_at(&s.plat, &draw, &psp, &s.h_ops, &g_ops, origin, d0.origin) {
                    let (tf, _, _) = t2(&b_test, &restrict(&field(&df, &draw)));
                    fix01 += usize::from(tf > crit);
                    fix05 += usize::from(tf > crit05);
                }
                match crate::nearest_embedding(&s, &draw, &psp, cand, origin) {
                    (ops2, Ok(dd)) if dd.check < 1e-6 => {
                        let ud = field(&dd, &draw);
                        let (tt, _, _) = t2(&b_test, &restrict(&ud));
                        done += 1;
                        over01 += usize::from(tt > crit);
                        over05 += usize::from(tt > crit05);
                        moved_choice += usize::from(ops2 != g_ops || (0..3).any(|c| (dd.origin[c] - d0.origin[c]).abs() > 1e-9));
                        null_t2.push(tt);
                    }
                    _ => failed += 1,
                }
            }
            // the metric and occupancy parts: their inputs drawn from their own uncertainties around the file's values,
            // the deviation recomputed by the same code, T² from the parts' B; above the 5 % value 5 % of the time
            let (mut met05, mut occ05, mut adp05) = (0usize, 0usize, 0usize);
            let crit_a = if adp_part.nu > 0 { chi2_crit(adp_part.nu, 0.05) } else { f64::INFINITY };
            let ba_rows: Vec<Vec<f64>> = (0..a0.len()).map(|r| adp_cols.iter().map(|c| c[r]).collect()).collect();
            let (crit_m, crit_o) = (if metric.nu > 0 { chi2_crit(metric.nu, 0.05) } else { f64::INFINITY }, if occupancy.nu > 0 { chi2_crit(occupancy.nu, 0.05) } else { f64::INFINITY });
            let bm_rows: Vec<Vec<f64>> = (0..m0.len()).map(|r| metric_cols.iter().map(|c| c[r]).collect()).collect();
            let bo_rows: Vec<Vec<f64>> = (0..o0.len()).map(|r| occ_cols.iter().map(|c| c[r]).collect()).collect();
            for _ in 0..m {
                let mut c2 = cell;
                for k in 0..6 {
                    c2[k] += rng.draw() * cell_u[k];
                }
                let dm: Vec<f64> = metric_dev(&c2).iter().zip(&m0).map(|(a, b)| a - b).collect();
                met05 += usize::from(!bm_rows.is_empty() && t2(&bm_rows, &dm).0 > crit_m);
                let draws: std::collections::HashMap<usize, f64> = occ_params.iter().map(|&a| (a, rng.draw() * occ_u(a))).collect();
                let d1 = occ_dev(&|a| occ[a].0 + draws.get(&a).copied().unwrap_or(0.0));
                let dd: Vec<f64> = d1.iter().zip(&o0).map(|(a, b)| a - b).collect();
                occ05 += usize::from(!bo_rows.is_empty() && t2(&bo_rows, &dd).0 > crit_o);
                let shifts: Vec<(usize, Vec<f64>)> = adp_params.iter().map(|(a, d, u)| { let z = rng.draw() * u; (*a, d.iter().map(|v| v * z).collect()) }).collect();
                let da = adp_dev(&|b| { let mut v = u_of(b); for (a, d) in &shifts { if *a == b { for k in 0..6 { v[k] += d[k]; } } } v });
                let dd2: Vec<f64> = da.iter().zip(&a0).map(|(a, b)| a - b).collect();
                adp05 += usize::from(!ba_rows.is_empty() && t2(&ba_rows, &dd2).0 > crit_a);
            }
            null_t2.sort_by(|a, b| a.total_cmp(b));
            let qn = |p: f64| null_t2.get(((p * null_t2.len() as f64) as usize).min(null_t2.len().saturating_sub(1))).copied().unwrap_or(f64::NAN);
            format!("{{\"draws\":{m},\"seed\":{seed},\"searched\":{done},\"failed\":{failed},\"above_crit_0.01\":{over01},\"above_crit_0.05\":{over05},\"fixed_above_crit_0.01\":{fix01},\"fixed_above_crit_0.05\":{fix05},\"other_choice\":{moved_choice},\"null_quantile_0.99\":{:.4},\"null_quantile_0.95\":{:.4},\"metric_above_crit_0.05\":{met05},\"metric_nu\":{},\"occupancy_above_crit_0.05\":{occ05},\"occupancy_nu\":{},\"adp_above_crit_0.05\":{adp05},\"adp_nu\":{}}}", qn(0.99), qn(0.95), metric.nu, occupancy.nu, adp_part.nu)
        }
    };

    // D27: the positional draw S1 and S2 share, with S3's options (correlated within an atom, uniform rounding)
    let p_u: Vec<f64> = params.iter().map(|q| q.u).collect();
    let p_su: Vec<f64> = params.iter().map(|q| if q.u > 0.0 { q.su.unwrap_or(0.0) } else { 0.0 }).collect();
    let p_half: Vec<f64> = params.iter().map(|q| if q.u > 0.0 { q.half } else { 0.0 }).collect();
    let draw_l = if draw_rho != 0.0 { Some(block_cholesky(&params.iter().map(|q| q.atom).collect::<Vec<_>>(), draw_rho)?) } else { None };
    let apply = |base: &[[f64; 3]], z: &[f64]| -> Vec<[f64; 3]> {
        let mut out = base.to_vec();
        for (q, &zq) in params.iter().zip(z) {
            if zq == 0.0 {
                continue;
            }
            for (j, &(a, g)) in src.iter().enumerate() {
                if a == q.atom {
                    let dx = [0, 1, 2].map(|i| (0..3).map(|k| ops[g].0[i][k] * q.dir[k]).sum::<f64>() * zq);
                    let dy = to_y(&dx);
                    for c in 0..3 {
                        out[j][c] += dy[c];
                    }
                }
            }
        }
        out
    };
    let draws_json = format!("\"rho\":{draw_rho},\"rounding_uniform\":{uniform_rounding}");

    // S1: on every draw the candidate is chosen again among all the minimal supergroups, by the rule that chose it
    // (the consistent embedding of smallest largest displacement), and the test is run against whatever is chosen, with
    // that candidate's own B taken by the same steps at the draw. The candidate list depends only on the cell and H, which
    // the draws keep; on the first 50 draws the whole search is rerun (the group found at 10⁻³, the minimal supergroups
    // searched) to check that it gives the same list.
    let scan_json = match calibrate_scan {
        None => "null".to_string(),
        Some((m, seed)) => {
            let mut rng = Normal::new(seed);
            let crit05 = if nu > 0 { chi2_crit(nu, 0.05) } else { 0.0 };
            let key = |cs: &[antza_find::pseudo::Candidate]| { let mut v: Vec<(u16, char, usize)> = cs.iter().map(|c| (c.number, c.kind, c.index)).collect(); v.sort(); v };
            let key0 = key(&s.candidates);
            let (mut same, mut other, mut none) = (0usize, 0usize, 0usize);
            let (mut o01, mut o05, mut s01, mut s05) = (0usize, 0usize, 0usize, 0usize);
            let mut chosen: std::collections::BTreeMap<u16, usize> = Default::default();
            let mut found: std::collections::BTreeMap<u16, usize> = Default::default();
            let (mut rescans, mut same_list, mut rescan_err) = (0usize, 0usize, 0usize);
            for i in 0..m {
                let z = draw_inputs(&mut rng, &p_su, &p_half, &p_u, draw_l.as_deref(), uniform_rounding);
                let draw = apply(&d0.averaged, &z);
                if i < 50 {
                    rescans += 1;
                    match antza_find::find(&s.plat, &draw, &psp, 1e-3) {
                        Ok(f2) => {
                            *found.entry(f2.number).or_default() += 1;
                            if f2.number == f_h.number {
                                match antza_find::pseudo::supergroups_of(&s.plat, &f2.ops, k_max, strain) {
                                    Ok(s2) if key(&s2.candidates) == key0 => same_list += 1,
                                    Ok(_) => {}
                                    Err(_) => rescan_err += 1,
                                }
                            }
                        }
                        Err(_) => rescan_err += 1,
                    }
                }
                let mut best: Option<(usize, Vec<antza_group::Op>, Displacements)> = None;
                for (k, c) in s.candidates.iter().enumerate() {
                    if let (ops2, Ok(dd)) = crate::nearest_embedding(&s, &draw, &psp, c, origin) {
                        if dd.check < 1e-6 && best.as_ref().is_none_or(|(_, _, b)| dd.max < b.max) {
                            best = Some((k, ops2, dd));
                        }
                    }
                }
                let Some((k, ops2, dd)) = best else {
                    none += 1;
                    continue;
                };
                *chosen.entry(s.candidates[k].number).or_default() += 1;
                let f0 = field(&dd, &draw);
                let (tt, c1, c5) = if k == ci {
                    same += 1;
                    (t2(&b_test, &restrict(&f0)).0, crit, crit05)
                } else {
                    other += 1;
                    let mut colsa: Vec<Vec<f64>> = Vec::new();
                    for (qi, q) in params.iter().enumerate() {
                        if q.u == 0.0 {
                            continue;
                        }
                        let mut zz = vec![0.0; params.len()];
                        zz[qi] = STEP;
                        let p1 = apply(&draw, &zz);
                        if let Ok(d1) = displacements_at(&s.plat, &p1, &psp, &s.h_ops, &ops2, origin, dd.origin) {
                            colsa.push(field(&d1, &p1).iter().zip(&f0).map(|(a, b)| (a - b) / STEP * q.u).collect());
                        }
                    }
                    let ct: Vec<Vec<f64>> = colsa.iter().map(|c| project(rows_kept.iter().map(|&r| c[r]).collect())).collect();
                    let ba: Vec<Vec<f64>> = (0..rows_kept.len()).map(|i| ct.iter().map(|c| c[i]).collect()).collect();
                    let (tt, nua, _) = t2(&ba, &restrict(&f0));
                    if nua > 0 { (tt, chi2_crit(nua, ALPHA), chi2_crit(nua, 0.05)) } else { (tt, 0.0, 0.0) }
                };
                o01 += usize::from(tt > c1);
                o05 += usize::from(tt > c5);
                if k == ci {
                    s01 += usize::from(tt > c1);
                    s05 += usize::from(tt > c5);
                }
            }
            let map = |b: &std::collections::BTreeMap<u16, usize>| b.iter().map(|(k, v)| format!("\"{k}\":{v}")).collect::<Vec<_>>().join(",");
            format!("{{\"draws\":{m},\"seed\":{seed},{draws_json},\"candidates\":{},\"same\":{same},\"other\":{other},\"none\":{none},\"chosen\":{{{}}},\
\"above_crit_0.01\":{o01},\"above_crit_0.05\":{o05},\"same_above_crit_0.01\":{s01},\"same_above_crit_0.05\":{s05},\
\"rescans\":{rescans},\"rescan_found\":{{{}}},\"rescan_same_list\":{same_list},\"rescan_errors\":{rescan_err}}}",
                s.candidates.len(), map(&chosen), map(&found))
        }
    };

    // S2: all four parts drawn together on each draw and the paper's rule applied (significant below α/k, consistent
    // only at or above α in every part, unresolved between); with --power, the structure's own displacement pattern
    // added at 1, 2 and 4 times its detection limit (the other parts at their null)
    let rule_json = match calibrate_rule {
        None => "null".to_string(),
        Some((m, seed)) => {
            let rows = |cols: &[Vec<f64>], n: usize| -> Vec<Vec<f64>> { (0..n).map(|r| cols.iter().map(|c| c[r]).collect()).collect() };
            let (bm_rows, bo_rows, ba_rows) = (rows(&metric_cols, m0.len()), rows(&occ_cols, o0.len()), rows(&adp_cols, a0.len()));
            let pos_on = class_pos != "not testable" && nu > 0;
            let (met_on, occ_on, adp_on) = (metric.applies && metric.nu > 0, occupancy.applies && occupancy.nu > 0, adp_part.applies && adp_part.nu > 0);
            let pattern: Vec<[f64; 3]> = pp.iter().zip(&d0.averaged).map(|(x, a)| red([0, 1, 2].map(|c| x[c] - a[c]))).collect();
            let scales: Vec<f64> = if power && detection.is_finite() && tmax > 0.0 { vec![0.0, 1.0, 2.0, 4.0] } else { vec![0.0] };
            let mut out: Vec<String> = Vec::new();
            for &sc in &scales {
                let mut rng = Normal::new(seed);
                let f = if sc > 0.0 { sc * detection / tmax } else { 0.0 };
                let base: Vec<[f64; 3]> = d0.averaged.iter().zip(&pattern).map(|(a, p)| [0, 1, 2].map(|c| a[c] + f * p[c])).collect();
                let mut verdicts = [0usize; 3];
                let (mut rej_pos, mut rej_met, mut rej_occ, mut rej_adp, mut failed) = (0usize, 0usize, 0usize, 0usize, 0usize);
                for _ in 0..m {
                    let z = draw_inputs(&mut rng, &p_su, &p_half, &p_u, draw_l.as_deref(), uniform_rounding);
                    let draw = apply(&base, &z);
                    let mut c2 = cell;
                    for k in 0..6 {
                        c2[k] += rng.draw() * cell_u[k];
                    }
                    let od: std::collections::HashMap<usize, f64> = occ_params.iter().map(|&a| (a, rng.draw() * occ_u(a))).collect();
                    let shifts: Vec<(usize, Vec<f64>)> = adp_params.iter().map(|(a, d, u)| { let z = rng.draw() * u; (*a, d.iter().map(|v| v * z).collect()) }).collect();
                    let mut ps: Vec<f64> = Vec::new();
                    if pos_on {
                        match crate::nearest_embedding(&s, &draw, &psp, cand, origin) {
                            (_, Ok(dd)) if dd.check < 1e-6 => {
                                let (tt, n2, _) = t2(&b_test, &restrict(&field(&dd, &draw)));
                                let p = if n2 > 0 { chi2_sf(n2, tt) } else { 1.0 };
                                rej_pos += usize::from(p < ALPHA);
                                ps.push(p);
                            }
                            _ => {
                                failed += 1;
                                continue;
                            }
                        }
                    }
                    let mut part_p = |on: bool, b: &[Vec<f64>], dev: Vec<f64>, rej: &mut usize| {
                        if on {
                            let (tt, n2, _) = t2(b, &dev);
                            let p = if n2 > 0 { chi2_sf(n2, tt) } else { 1.0 };
                            *rej += usize::from(p < ALPHA);
                            ps.push(p);
                        }
                    };
                    part_p(met_on, &bm_rows, if met_on { metric_dev(&c2).iter().zip(&m0).map(|(a, b)| a - b).collect() } else { vec![] }, &mut rej_met);
                    part_p(occ_on, &bo_rows, if occ_on { occ_dev(&|a| occ[a].0 + od.get(&a).copied().unwrap_or(0.0)).iter().zip(&o0).map(|(a, b)| a - b).collect() } else { vec![] }, &mut rej_occ);
                    part_p(adp_on, &ba_rows, if adp_on {
                        adp_dev(&|b| { let mut v = u_of(b); for (a, d) in &shifts { if *a == b { for k in 0..6 { v[k] += d[k]; } } } v }).iter().zip(&a0).map(|(a, b)| a - b).collect()
                    } else { vec![] }, &mut rej_adp);
                    verdicts[combined(&ps, ALPHA) as usize] += 1;
                }
                out.push(format!("{{\"scale\":{sc},\"consistent\":{},\"unresolved\":{},\"significant\":{},\"failed\":{failed},\
\"positions_reject\":{rej_pos},\"metric_reject\":{rej_met},\"occupancy_reject\":{rej_occ},\"adp_reject\":{rej_adp}}}", verdicts[0], verdicts[1], verdicts[2]));
            }
            format!("{{\"draws\":{m},\"seed\":{seed},{draws_json},\"alpha\":{ALPHA},\"parts\":{{\"positions\":{pos_on},\"metric\":{met_on},\"occupancy\":{occ_on},\"adp\":{adp_on}}},\
\"k\":{},\"detection_limit\":{},\"runs\":[{}]}}",
                [pos_on, met_on, occ_on, adp_on].iter().filter(|&&b| b).count(), if detection.is_finite() { format!("{detection:.6}") } else { "null".into() }, out.join(","))
        }
    };

    let num = |x: f64| if x.is_finite() { format!("{x:.6}") } else { "null".into() };
    Ok(format!(
        "{{\"format\":\"antza-significance/1\",\"engine\":\"antza {}\",\"file\":\"{}\",\"group\":{},\"candidate\":{{\"number\":{},\"kind\":\"{}\",\"index\":{},\"strain\":{:.5}}},\"origin\":\"{}\",\
\"max_displacement\":{{\"value\":{:.5},\"tested\":{tmax:.5},\"u_lpu\":{:.5},\"u_mcm\":{:.5},\"mean_mcm\":{:.5},\"coverage_95\":[{:.5},{:.5}],\"draws\":{m_draws},\"budget\":{{\"type_a\":{:.5},\"type_b\":{:.5},\"cell\":{:.6}}}}},\
\"test\":{{\"T2\":{},\"nu\":{nu},\"alpha\":{ALPHA},\"critical\":{},\"p_value\":{:.3e},\"class\":\"{class}\",\"class_su_doubled\":\"{doubled}\",\"class_positions\":\"{class_pos}\",\"class_positions_su_doubled\":\"{doubled_pos}\",\"parts\":{{{}}},\"detection_limit\":{},\"exact_part\":{:.2e},\"correlations\":\"unknown, taken as zero\",\"rounding_only\":{rounding_only}}},\
\"not_testable_because\":[{}],\"origin_fixed\":[{}],\"left_out\":[{}],\"linearity\":{:.1e},\"parameters\":[{}],\"cell_parameters\":{cell_cols},\"largest_atoms\":[{}],\"calibration\":{calib_json},\"calibration_scan\":{scan_json},\"calibration_rule\":{rule_json},\"assumed_rho\":{assume_rho},\"reading\":{}}}",
        antza_cert::ENGINE_VERSION, antza_cert::esc(&path), s.h_ops.len(), cand.number, cand.kind, cand.index, cand.strain, origin.name(),
        dmax, u_lpu, sd, mean, q(0.025), q(0.975), type_a, type_b, u_cell,
        num(t), num(crit), pval, parts_json.join(","), num(detection), resid,
        not_testable.iter().map(|x| format!("\"{}\"", antza_cert::esc(x))).collect::<Vec<_>>().join(","),
        origin_fixed.iter().map(|x| format!("\"{}\"", antza_cert::esc(x))).collect::<Vec<_>>().join(","),
        left_out_names.iter().map(|x| format!("\"{}\"", antza_cert::esc(x))).collect::<Vec<_>>().join(","),
        linearity, params_json.join(","), atoms_json.join(","),
        note.map(|n| format!("\"{}\"", antza_cert::esc(&n))).unwrap_or("null".into())))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chi2_against_tabulated_quantiles() {
        // the 0.95 and 0.99 quantiles of χ²_ν for ν = 1, 3, 10 (any table of the χ² distribution)
        for (nu, p, x) in [(1, 0.05, 3.841459), (1, 0.01, 6.634897), (3, 0.05, 7.814728), (3, 0.01, 11.344867), (10, 0.05, 18.307038), (10, 0.01, 23.209251)] {
            assert!((chi2_crit(nu, p) - x).abs() < 1e-5, "ν {nu} p {p}: {} against {x}", chi2_crit(nu, p));
            assert!((chi2_sf(nu, x) - p).abs() < 1e-7);
        }
        // the series and the continued fraction meet: Q(a, a + 1) from both sides
        assert!((gamma_q(2.5, 3.5 - 1e-9) - gamma_q(2.5, 3.5 + 1e-9)).abs() < 1e-8);
    }

    #[test]
    fn ln_gamma_against_known_values() {
        assert!((ln_gamma(1.0)).abs() < 1e-13);
        assert!((ln_gamma(0.5) - std::f64::consts::PI.sqrt().ln()).abs() < 1e-13);
        assert!((ln_gamma(10.0) - 362880f64.ln()).abs() < 1e-12);
    }

    #[test]
    fn normal_draws_are_reproducible_and_standard() {
        let (mut a, mut b) = (Normal::new(7), Normal::new(7));
        let xs: Vec<f64> = (0..200_000).map(|_| a.draw()).collect();
        assert_eq!(xs[123], { for _ in 0..123 { b.draw(); } b.draw() });
        let m = xs.iter().sum::<f64>() / xs.len() as f64;
        let v = xs.iter().map(|x| (x - m) * (x - m)).sum::<f64>() / xs.len() as f64;
        assert!(m.abs() < 0.01 && (v - 1.0).abs() < 0.01, "mean {m} variance {v}");
    }

    #[test]
    fn free_directions_of_typical_sites() {
        // x, 2x, z (a mirror of the hexagonal setting): directions (1, 2, 0) and (0, 0, 1)
        let p = [[0.2, 0.4, 0.0], [0.4, 0.8, 0.0], [0.0, 0.0, 1.0]];
        let d = free_directions(&p);
        assert_eq!(d.len(), 2);
        assert_eq!(d[0], ([1.0, 2.0, 0.0], 0));
        assert_eq!(d[1], ([0.0, 0.0, 1.0], 2));
        // x, x, x (a 3-fold axis)
        let t = 1.0 / 3.0;
        assert_eq!(free_directions(&[[t, t, t], [t, t, t], [t, t, t]]).len(), 1);
        // 0, 0, z
        assert_eq!(free_directions(&[[0.0; 3], [0.0; 3], [0.0, 0.0, 1.0]]), vec![([0.0, 0.0, 1.0], 2)]);
        // a general position
        assert_eq!(free_directions(&[[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]).len(), 3);
    }

    #[test]
    fn free_directions_of_a_tensor_on_a_three_fold_axis() {
        // U on a 3-fold axis along c (hexagonal axes): U₁₁ = U₂₂ = 2U₁₂, U₁₃ = U₂₃ = 0: two free components, U₁₁ and U₃₃
        let p = vec![
            vec![0.5, 0.5, 0.0, 0.5, 0.0, 0.0], vec![0.5, 0.5, 0.0, 0.5, 0.0, 0.0], vec![0.0, 0.0, 1.0, 0.0, 0.0, 0.0],
            vec![0.25, 0.25, 0.0, 0.25, 0.0, 0.0], vec![0.0; 6], vec![0.0; 6],
        ];
        let d = free_directions_n(&p);
        assert_eq!(d.len(), 2);
        assert_eq!(d[0], (vec![1.0, 1.0, 0.0, 0.5, 0.0, 0.0], 0));
        assert_eq!(d[1], (vec![0.0, 0.0, 1.0, 0.0, 0.0, 0.0], 2));
    }

    #[test]
    fn correlated_draws_have_target_covariance() {
        // D27, S3: two atoms, three and two parameters, ρ = 0.6 within an atom; 20 000 draws; the sample correlation
        // within an atom near 0.6 and across atoms near 0 (standard error about 0.007), the variances u²
        let atoms = [0, 0, 0, 1, 1];
        let u = [0.01, 0.02, 0.01, 0.005, 0.005];
        let l = block_cholesky(&atoms, 0.6).unwrap();
        let mut rng = Normal::new(11);
        let n = 20_000;
        let xs: Vec<Vec<f64>> = (0..n).map(|_| draw_inputs(&mut rng, &[0.0; 5], &[0.0; 5], &u, Some(&l), false)).collect();
        let cov = |i: usize, j: usize| xs.iter().map(|x| x[i] * x[j]).sum::<f64>() / n as f64;
        for i in 0..5 {
            assert!((cov(i, i) / (u[i] * u[i]) - 1.0).abs() < 0.04, "variance {i}");
        }
        let corr = |i: usize, j: usize| cov(i, j) / (cov(i, i) * cov(j, j)).sqrt();
        assert!((corr(0, 1) - 0.6).abs() < 0.03 && (corr(3, 4) - 0.6).abs() < 0.03, "{} {}", corr(0, 1), corr(3, 4));
        assert!(corr(0, 3).abs() < 0.03 && corr(2, 4).abs() < 0.03);
        assert!(block_cholesky(&[0, 0], 1.5).is_err());
    }

    #[test]
    fn uniform_rounding_variance() {
        // D27, S3: s.u. 0.003 Gaussian plus rounding uniform on ±0.005: variance 0.003² + 0.005²/3, as the test assumes,
        // and never beyond 0.005 when the s.u. is zero
        let mut rng = Normal::new(13);
        let n = 40_000;
        let u = (0.003f64.powi(2) + 0.005f64.powi(2) / 3.0).sqrt();
        let xs: Vec<f64> = (0..n).map(|_| draw_inputs(&mut rng, &[0.003], &[0.005], &[u], None, true)[0]).collect();
        let v = xs.iter().map(|x| x * x).sum::<f64>() / n as f64;
        assert!((v / (u * u) - 1.0).abs() < 0.03, "variance ratio {}", v / (u * u));
        let r = (0.005f64.powi(2) / 3.0).sqrt();
        assert!((0..n).all(|_| draw_inputs(&mut rng, &[0.0], &[0.005], &[r], None, true)[0].abs() <= 0.005));
        assert_eq!(draw_inputs(&mut rng, &[0.0], &[0.005], &[0.0], None, true)[0], 0.0);
    }

    #[test]
    fn calibrate_rule_matches_parts() {
        // D27, S2: with one testable part the rule is that part's test at α; with k parts, significant below α/k,
        // consistent only if every part is at or above α, unresolved in between
        let mut rng = Normal::new(17);
        for _ in 0..10_000 {
            let p = rng.uniform();
            assert_eq!(combined(&[p], 0.01) == 2, p < 0.01);
            assert_eq!(combined(&[p], 0.01) == 0, p >= 0.01);
        }
        assert_eq!(combined(&[0.004, 0.5], 0.01), 2);
        assert_eq!(combined(&[0.006, 0.5], 0.01), 1);
        assert_eq!(combined(&[0.02, 0.5], 0.01), 0);
    }

    #[test]
    fn t2_of_a_known_case() {
        // two independent parameters of uncertainty 0.1 and 0.2 moving two components: T² = (0.3/0.1)² + (0.4/0.2)²
        let b = vec![vec![0.1, 0.0], vec![0.0, 0.2], vec![0.0, 0.0]];
        let (t, nu, r) = t2(&b, &[0.3, 0.4, 0.0]);
        assert!((t - 13.0).abs() < 1e-9 && nu == 2 && r < 1e-12);
        // a component no parameter moves is an exact part
        let (_, _, r) = t2(&b, &[0.3, 0.4, 0.5]);
        assert!((r - 0.5).abs() < 1e-12);
    }
}
