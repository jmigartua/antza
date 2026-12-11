//! `antza chain` past the levels where an averaged structure's origin fell off the grid of seventy-seconds. Two of the
//! four chains of the survey that stopped there (L047), copied from diff-ref-struct's test CIFs (COD 9017457,
//! bassanite, B 1 1 2; COD 9017410, vaterite, Ama2; the COD's terms in each file's header). N37 moved such a level's
//! origin to a special position of its group; since N46 the next level is handed the structure G keeps (the polar
//! origin shift put back), so no level falls off the grid and no move is needed: `origin_moved` is empty.

use std::path::PathBuf;
use std::process::Command;

fn fixture(name: &str) -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data").join(name).to_string_lossy().into_owned()
}

fn chain(name: &str) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["chain", "0.02", "1.0", &fixture(name), "4"]).output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The `origin_moved` entries' checks (Å), each the rounded operators' `verify` of the moved structure.
fn checks(out: &str) -> Vec<f64> {
    let block = out.split("\"origin_moved\":[").nth(1).and_then(|r| r.split("],\"nodes\"").next()).unwrap_or("");
    block.split("\"check\":").skip(1).map(|r| r.split(',').next().unwrap().parse().unwrap()).collect()
}

#[test]
fn bassanite_chain_goes_on_past_its_off_grid_levels() {
    // before N37 the three first-step levels (P3₁21, C222₁, C222) stopped and the chain had four nodes; N37 moved
    // their origins; since N46 they are on the grid as handed on. 16 nodes since L129 (14 before): the isomorphic C2
    // supergroup with half the cell (k2, 0.3352 Å) and its step, dropped until then as no rise (operators counted in two
    // cells)
    let out = chain("cod-9017457.cif");
    assert!(out.contains("\"stopped\":[]") && out.contains("\"origin_moved\":[]"), "{out}");
    assert!(checks(&out).is_empty());
    for want in ["\"count\":16", "\"kind\":\"k\",\"index\":2,\"max_displacement\":0.3352", "\"hm\":\"P 3_2 2 1\"", "\"hm\":\"P 6_2 2 2\"", "\"max_displacement\":0.0256", "\"depth\":3"] {
        assert!(out.contains(want), "{want} not in {out}");
    }
}

#[test]
fn vaterite_ccc_m_level_is_searched_and_its_numbers_stand() {
    // the Cccm level (id 2) stopped before N37; now searched with no move (nothing within 1 Å above it), every node as
    // before; the k2 step to Cmmm reads 0.9829 Å as its sibling does (0.9830 while handed off the grid, N46)
    let out = chain("cod-9017410.cif");
    assert!(out.contains("\"stopped\":[]") && out.contains("\"origin_moved\":[]"), "{out}");
    for want in ["\"count\":6", "\"max_displacement\":0.4956", "\"max_displacement\":0.8798", "\"max_displacement\":0.9829"] {
        assert!(out.contains(want), "{want} not in {out}");
    }
    assert!(!out.contains("\"max_displacement\":0.9830"), "{out}");
}
