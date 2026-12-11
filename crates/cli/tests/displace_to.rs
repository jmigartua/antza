//! `antza displace-to` (N42, PSEUDO's option 3) on the structures PSEUDO was compared with (L046, L048): the numbers it
//! gave at its own origin, reproduced at that origin (`--origin fixed`), and the case the subcommand refuses.
mod common;

use std::path::PathBuf;
use std::process::Command;

fn oracle(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../ecosystem/data/oracle/bcs/2026-11-25").join(rel)
}

fn run(args: &[&str]) -> (bool, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(args).output().expect("antza runs");
    (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

#[test]
fn beta_nbo2_reaches_rutile_in_one_step_as_pseudo_gives() {
    if !common::bcs() {
        return;
    }
    // Capillas et al. 2011, example 3: I4₁ → P4₂/mnm with (2b, 2a, 2c; ½, 1, 0); PSEUDO 0.2263 Å at its origin
    let f = oracle("paper/P3_nbo2_i41.cif");
    let (ok, out, err) = run(&["displace-to", "0.02", f.to_str().unwrap(), "136", "2b,2a,2c;1/2,1,0", "--origin", "fixed"]);
    assert!(ok, "{err}");
    for want in ["\"index\":16", "\"k_index\":4", "\"t_index\":4", "\"consistent\":true", "\"max_displacement\":0.2263"] {
        assert!(out.contains(want), "{want} not in {out}");
    }
    // Antza's exact origin does better than PSEUDO's grid
    let (ok, out, _) = run(&["displace-to", "0.02", f.to_str().unwrap(), "136", "2b,2a,2c;1/2,1,0", "--origin", "minimax"]);
    assert!(ok && out.contains("\"max_displacement\":0.1914"), "{out}");
}

#[test]
fn gef2_tetragonal_answer_at_pseudo_s_tolerance() {
    if !common::bcs() {
        return;
    }
    // the tutorial's exercise 2: P2₁2₁2₁ → P4₃2₁2 (a, b, c; ¾, 0, ⅛), PSEUDO 0.2684 Å; a and b differ by 10 %, so the
    // strain allowed is PSEUDO's (its lattice test accepts it), 0.25
    let f = oracle("tutorial/E2_gef2_p212121.cif");
    let (ok, out, err) = run(&["displace-to", "0.25", f.to_str().unwrap(), "96", "a,b,c;3/4,0,1/8", "--origin", "fixed"]);
    assert!(ok, "{err}");
    assert!(out.contains("\"max_displacement\":0.2684") && out.contains("\"strain_within\":true"), "{out}");
}

#[test]
fn a_supergroup_whose_rotations_move_h_s_lattice_is_measured_in_a_supercell() {
    if !common::bcs() {
        return;
    }
    // the tutorial's option-3 example: Pb₂MgWO₆, Pnma → Fm-3m (a−b, c, −½a−½b; ½, ¼, ¼), index 24; the cubic rotations
    // do not keep Pnma's lattice, so the work is done in the sublattice they keep (4 cells, N43); printed 0.2627 Å
    let f = oracle("tutorial/T1_pb2mgwo6_pnma.cif");
    let (ok, out, err) = run(&["displace-to", "0.03", f.to_str().unwrap(), "225", "a-b,c,-1/2a-1/2b;1/2,1/4,1/4", "--origin", "fixed"]);
    assert!(ok, "{err}");
    for want in ["\"index\":24", "\"k_index\":4", "\"t_index\":6", "\"supercell\":4", "\"consistent\":true", "\"max_displacement\":0.2627"] {
        assert!(out.contains(want), "{want} not in {out}");
    }
    // β-NbO₂'s P4₂/mnm keeps I4₁'s lattice: no supercell
    let f = oracle("paper/P3_nbo2_i41.cif");
    let (ok, out, _) = run(&["displace-to", "0.02", f.to_str().unwrap(), "136", "2b,2a,2c;1/2,1,0", "--origin", "fixed"]);
    assert!(ok && out.contains("\"supercell\":1"), "{out}");
}
