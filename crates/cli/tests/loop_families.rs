//! N92 (L113, L114): the loop beyond cubic parents. Until N92 it had been tested on two cases, both taken to Fm-3m;
//! track P's 127 candidates (COD, CC0) found six failures of the engine's own code. Each entry here is the one that
//! showed a failure, and each test checks what does not come from the decomposition itself: the parent's metric against
//! the distorted cell carried by P (H and G here share their holohedry, so the two are equal), the largest displacement
//! against the chain's (Antza's own displacement method, another code path), the uniform translation and the residual.

use std::path::PathBuf;
use std::process::Command;

fn fixture(id: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../../data/examples/cod/cod-{id}.cif"))
}

fn run(id: &str, target: &str) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["loop", fixture(id).to_str().unwrap(), target]).output().expect("antza runs");
    assert!(out.status.success(), "{id}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The number after the first `"key":` of a card.
fn num(card: &str, key: &str) -> f64 {
    let rest = card.split(&format!("\"{key}\":")).nth(1).unwrap_or_else(|| panic!("no {key}"));
    rest.split([',', '}', ']']).next().unwrap().trim().parse().unwrap_or_else(|_| panic!("{key} not a number"))
}

/// The string after the first `"key":"`, to its first unescaped quote (a Hall symbol such as -R 3 2"c is escaped).
fn text(card: &str, key: &str) -> String {
    let Some(rest) = card.split(&format!("\"{key}\":\"")).nth(1) else { return String::new() };
    let mut out = String::new();
    let mut esc = false;
    for ch in rest.chars() {
        match (esc, ch) {
            (false, '\\') => esc = true,
            (false, '"') => break,
            (true, c) => { out.push(if c == '"' { '"' } else { c }); if c == 'n' { out.pop(); out.push_str("\\n"); } esc = false; }
            (false, c) => out.push(c),
        }
    }
    out
}

fn frac(s: &str) -> f64 {
    match s.split_once('/') {
        Some((a, b)) => a.parse::<f64>().unwrap() / b.parse::<f64>().unwrap(),
        None => s.parse().unwrap(),
    }
}

/// (a, b, c, α, β, γ) read from CIF text (s.u.'s dropped); the card's parent CIF has its line breaks escaped.
fn cell(cif: &str) -> [f64; 6] {
    let lines: Vec<&str> = cif.split("\\n").flat_map(|l| l.lines()).collect();
    ["_cell_length_a", "_cell_length_b", "_cell_length_c", "_cell_angle_alpha", "_cell_angle_beta", "_cell_angle_gamma"].map(|k| {
        let l = lines.iter().find(|l| l.split_whitespace().next() == Some(k)).unwrap_or_else(|| panic!("no {k}"));
        l.split_whitespace().nth(1).unwrap().split('(').next().unwrap().parse().unwrap()
    })
}

fn metric(c: [f64; 6]) -> [[f64; 3]; 3] {
    let [a, b, cc, al, be, ga] = c;
    let (ca, cb, cg) = (al.to_radians().cos(), be.to_radians().cos(), ga.to_radians().cos());
    [[a * a, a * b * cg, a * cc * cb], [a * b * cg, b * b, b * cc * ca], [a * cc * cb, b * cc * ca, cc * cc]]
}

fn inv(m: [[f64; 3]; 3]) -> [[f64; 3]; 3] {
    let d = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    let c = |i: usize, j: usize| m[(i + 1) % 3][(j + 1) % 3] * m[(i + 2) % 3][(j + 2) % 3] - m[(i + 1) % 3][(j + 2) % 3] * m[(i + 2) % 3][(j + 1) % 3];
    std::array::from_fn(|i| std::array::from_fn(|j| c(j, i) / d))
}

/// The parent's metric on the card against P⁻ᵀ G P⁻¹ (x_parent = P x + p), as a fraction of the largest element.
fn metric_gap(card: &str, id: &str) -> f64 {
    let cols: Vec<Vec<f64>> = card.split("\"P_columns\":[").nth(1).unwrap().split(']').next().unwrap()
        .split("\",\"").map(|c| c.trim_matches('"').split(',').map(frac).collect()).collect();
    let p: [[f64; 3]; 3] = std::array::from_fn(|i| std::array::from_fn(|j| cols[j][i]));
    let pi = inv(p);
    let gd = metric(cell(&std::fs::read_to_string(fixture(id)).unwrap()));
    let g_from: [[f64; 3]; 3] = std::array::from_fn(|i| std::array::from_fn(|j| (0..3).map(|k| (0..3).map(|l| pi[k][i] * gd[k][l] * pi[l][j]).sum::<f64>()).sum()));
    let gp = metric(cell(&text(card, "cif")));
    let top = gp.iter().flatten().fold(0.0f64, |m, v| m.max(v.abs()));
    (0..3).flat_map(|i| (0..3).map(move |j| (i, j))).map(|(i, j)| (gp[i][j] - g_from[i][j]).abs()).fold(0.0, f64::max) / top
}

/// The decomposition's largest displacement against the chain's, and a residual at the coordinates' rounding.
fn agrees_with_the_chain(card: &str, id: &str) {
    let (largest, bound) = (num(card, "largest"), num(card, "bound_from_start"));
    assert!((largest - bound).abs() < 1e-3, "{id}: largest {largest} against the chain's {bound}");
    assert!(num(card, "residual") < 1e-3, "{id}: residual {}", num(card, "residual"));
}

#[test]
fn a_hexagonal_parent_of_a_polar_structure() {
    // LiNbO₃ (COD 2311704), R3c → R-3c: the parent's cell was transposed (F1: a = 5.75, b = 4.46 Å, γ = 63.4°), its
    // Hall symbol unescaped (F4), the origin along c rounded (F3) and the polar shift unrecorded: 2.44 Å for 0.495
    let card = run("2311704", "167");
    let c = cell(&text(&card, "cif"));
    assert!((c[0] - 5.146).abs() < 1e-4 && (c[1] - 5.146).abs() < 1e-4 && (c[5] - 120.0).abs() < 1e-4, "{c:?}");
    assert!(metric_gap(&card, "2311704") < 1e-6, "metric {}", metric_gap(&card, "2311704"));
    agrees_with_the_chain(&card, "2311704");
    let tr = card.split("\"translation\":[").nth(1).unwrap().split(']').next().unwrap();
    assert!(tr.split(',').all(|v| v.trim().parse::<f64>().unwrap().abs() < 1e-6), "a uniform translation was taken off: {tr}");
}

#[test]
fn special_values_restored_in_the_distorted_structure() {
    // α-quartz (COD 1011097), P3₁21 → P6₄22: Si printed at z = 0.3333; read raw, 12 atoms against the parent's 9 (F2)
    let card = run("1011097", "181");
    assert!(text(&card, "distorted_reading").contains("special values"), "{card}");
    agrees_with_the_chain(&card, "1011097");
}

#[test]
fn shared_sites_read_as_one_site() {
    // COD 1533651, Imma → I4₁/amd: Si and Ga share two sites; kept apart, two reference Si met one distorted Si (F2)
    let card = run("1533651", "141");
    assert!(text(&card, "distorted_reading").contains("shared sites"), "{card}");
    agrees_with_the_chain(&card, "1533651");
}

#[test]
fn a_trigonal_parent_whose_images_fall_just_below_an_edge() {
    // COD 2106197, P3₁21 → P3₁12: «an operator maps an atom to no atom» in irreps.rs (F5, the lookup grid's key)
    let card = run("2106197", "152");
    agrees_with_the_chain(&card, "2106197");
}

#[test]
fn a_candidate_whose_average_is_more_symmetric() {
    // δ′-TiN₀.₆₁ (COD 1101048): P4₂/nnm averages to I4/mmm; the chain names the node by what it finds
    let card = run("1101048", "134");
    assert_eq!(num(&card, "number"), 139.0);
    assert_eq!(num(&card, "asked"), 134.0);
    assert!(text(&card, "note").contains("higher by accident"), "{card}");
    agrees_with_the_chain(&card, "1101048");
}

#[test]
fn a_monoclinic_parent() {
    // COD 1530931, P2₁/c → C2/m: its parent's cell came out transposed before N92 (F1)
    let card = run("1530931", "12");
    assert!(metric_gap(&card, "1530931") < 1e-6, "metric {}", metric_gap(&card, "1530931"));
    agrees_with_the_chain(&card, "1530931");
}

#[test]
fn an_orthorhombic_parent_with_a_long_axis() {
    // COD 2002203, Pn2₁a → Pna2₁ (29 in the loop's target): two short axes came out swapped beside the 26.5 Å one (F1)
    let card = run("2002203", "29");
    assert!(metric_gap(&card, "2002203") < 1e-6, "metric {}", metric_gap(&card, "2002203"));
    agrees_with_the_chain(&card, "2002203");
}

#[test]
fn a_supergroup_of_the_structure_s_own_type() {
    // La₀.₅₉₇Li₀.₂₁TiO₃ (COD 1000436), P4/mmm → P4/mmm with a smaller cell: the loop took the starting structure as its
    // target and reported zero amplitude without a word (N92)
    let card = run("1000436", "123");
    assert!(card.contains("\"path\":[\"P 4/m m m (0)\",\"P 4/m m m ("), "the target is not a node above the start: {card}");
    assert!(num(&card, "global") > 0.01, "global {}", num(&card, "global"));
    agrees_with_the_chain(&card, "1000436");
}

#[test]
fn a_split_shared_site_read_as_one_atom() {
    // K₀.₅Na₀.₅NbO₃ (COD 1563441), P4mm → P4/mmm: K1 and Na1, half occupied, 0.107 Å apart, are one site of the parent
    // (the chain's averaging merges them); kept apart, 6 atoms against 5. Read as one atom at their occupancy-weighted
    // mean (Josu's word, 29 November 2026), the polar mode at Γ carries the whole step
    let card = run("1563441", "123");
    assert!(text(&card, "distorted_reading").contains("split shared site") && text(&card, "distorted_reading").contains("K1 and Na1"), "{card}");
    let (largest, bound) = (num(&card, "largest"), num(&card, "bound_from_start"));
    assert!(largest <= bound + 1e-3, "largest {largest} beyond the chain's {bound}");
    assert!(num(&card, "residual") < 1e-3);
    assert!(card.contains("\"name\":\"GM-[1]\""), "{card}");
}

#[test]
fn a_reading_whose_p_is_a_lattice_relation() {
    // COD 2002322, C2 → C2/m (S1, L125): of moyo's four readings the first carrying the atoms was A⁻¹ for A, its P no
    // lattice relation («0.0126 is not a multiple of 1/24»; the strain-only entries: «-x,y,-z is no rotation»)
    let card = run("2002322", "12");
    assert!(metric_gap(&card, "2002322") < 1e-6, "metric {}", metric_gap(&card, "2002322"));
    agrees_with_the_chain(&card, "2002322");
}

#[test]
fn split_sites_the_chain_kept_apart_are_kept_apart() {
    // COD 4123884, P1 → C2 (S1, L125): W and Mn share nine sites, split 0.4–0.6 Å; the chain keeps them apart, and the
    // distorted structure read them as one atom (L115's rule), 222 atoms in the supercell against the parent's 240
    let card = run("4123884", "5");
    assert!(!text(&card, "distorted_reading").contains("split shared site"), "{card}");
    agrees_with_the_chain(&card, "4123884");
}

#[test]
fn a_merged_site_named_as_the_distorted_structure_names_it() {
    // COD 1006074, P4/mmm → P4/mmm (S1, L125): La and Ba share and split their sites; the parent's merged site was named
    // Ba (the lower site number), the distorted structure's La (listed first): «no ba in the distorted structure»
    let card = run("1006074", "123");
    let (largest, bound) = (num(&card, "largest"), num(&card, "bound_from_start"));
    assert!(largest <= bound + 1e-3 && num(&card, "residual") < 1e-3, "largest {largest}, bound {bound}");
}

#[test]
fn a_reading_whose_operators_are_the_parent_s() {
    // COD 2100517, Sr₂ScNbO₆ P2₁/n, its family's top P4/mbm (S1, L125): a reading with integral rotations but another
    // origin, «-x+1/2,y+1/2,-z+1/2 is not an operator of the parent»; and the first step, P2₁/n → Pnma
    let card = run("2100517", "123");
    assert!(num(&card, "largest") <= num(&card, "bound_from_start") + 1e-3 && num(&card, "residual") < 1e-3, "{card}");
    agrees_with_the_chain(&run("2100517", "62"), "2100517");
}

#[test]
fn the_parent_s_atoms_on_their_sites() {
    // COD 2104386, (K,Na)NbO₃ Pm, its family's top P4/mbm (S1, L125): moyo's standard positions are not symmetrised, O2
    // at z = 0.50005 on 4h, its orbit doubled, 112 reference atoms against 80
    let card = run("2104386", "127");
    assert!(!text(&card, "cif").contains("0.500050"), "O2 off 4h: {card}");
    assert!(num(&card, "largest") <= num(&card, "bound_from_start") + 1e-3 && num(&card, "residual") < 1e-3, "{card}");
    agrees_with_the_chain(&run("2104386", "26"), "2104386");
}

#[test]
fn a_special_position_printed_off_its_site_is_said() {
    // COD 1560571, SmPO₄ P3₁21 → P6₄22 (S1, L125): Sm printed at z = 0.33340 on (x, 0, 1/3), beyond its printing; the
    // reading leaves it (no tolerance), and the refusal says why instead of only counting atoms
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["loop", fixture("1560571").to_str().unwrap(), "181"]).output().unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("Sm1") && err.contains("P1") && err.contains("off their sites"), "{err}");
}

#[test]
fn a_dummy_atom_is_no_atom() {
    // COD 1007258, Pn → P2/c (S1, L125): H1 at (−1, −1, −1), occupancy 27, calc flag «dum», stands for the 27 hydrogens;
    // read as an atom, 54 atoms in the supercell against the parent's 52. Left out, and said in the chain's reading
    let chain = Command::new(env!("CARGO_BIN_EXE_antza")).args(["chain", "0.06", "1.0", fixture("1007258").to_str().unwrap(), "4"]).output().unwrap();
    assert!(String::from_utf8_lossy(&chain.stdout).contains("1 dummy atom(s) (calc flag dum) left out"));
    agrees_with_the_chain(&run("1007258", "13"), "1007258");
}

#[test]
fn an_isomorphic_supergroup_of_a_centred_structure() {
    // COD 1547869, C2 → C2 with half the cell (S1, L129): the chain counted the candidate's operators in its primitive cell
    // and H's in the centred one, 4 against 4, and dropped the step as no rise: «the chain reaches no node of type 5»
    agrees_with_the_chain(&run("1547869", "5"), "1547869");
}

#[test]
fn split_rows_merged_as_the_chain_merged_them() {
    // COD 2102203, Pna2₁ → Pnna (S1, L129): merged by distance, K/Sr and Ti/Cr rows the chain kept apart vanished (64
    // atoms against 84); merged when both land on one parent atom carrying a merge code, only Ti2 and Cr2 are
    let card = run("2102203", "52");
    let r = text(&card, "distorted_reading");
    assert!(r.contains("Ti2 and Cr2") && !r.contains("Sr1"), "{r}");
    // a merged split site moves the atom to its rows' mean: the largest displacement is at most the chain's
    assert!(num(&card, "largest") <= num(&card, "bound_from_start") + 1e-3 && num(&card, "residual") < 1e-3, "{card}");
}

#[test]
fn a_shared_site_without_printed_occupancies() {
    // COD 2000290, Pnma → Imma (S1, L129): Co2 and Al, one site the chain merged, the file printing no occupancies
    // (both read as full): the occupancy test is left out when there are no occupancies to test
    let card = run("2000290", "74");
    assert!(text(&card, "distorted_reading").contains("Co2 and Al"), "{card}");
    agrees_with_the_chain(&card, "2000290");
}
