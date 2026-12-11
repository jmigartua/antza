//! R8 (N53): the loop on Sr₂ScSbO₆ from its P2₁/n structure alone (`antza loop`), against ISODISTORT's modes for
//! diff-ref-struct's case A, irrep by irrep and by name (N52), within diff-ref-struct's own tolerance (5·10⁻⁶ √n +
//! 2·10⁻⁶ Å). Two comparisons, because ISODISTORT was given a parent that is not the structure's average (a = 8.087481 Å,
//! O at x = 0.2541 from Sb; the average is 8.0374 Å, O 0.244 from Sb): (a) the loop's own (P, p) with ISODISTORT's
//! parent, given to the loop (`--parent`, D22), gives ISODISTORT's seven amplitudes; (b) with the loop's own parent, the six symmetry-breaking amplitudes are
//! ISODISTORT's scaled by the ratio of the cells (the same fractional displacements in another metric), and GM1+ is 0,
//! the parent being the average of the structure.
mod common;

use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Command;

fn iso_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../20261001/20261009_diff-ref-str/manuals/bcs/isodistort")
}

fn run(args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(args).output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// label → amplitude, from a card's irrep rows (`"label":"X3+"` … `"amplitude":0.396185`).
fn amplitudes(card: &str) -> HashMap<String, f64> {
    card.lines().filter(|l| l.starts_with("{\"name\"")).map(|row| {
        let field = |k: &str| row.split(&format!("\"{k}\":")).nth(1).unwrap().split([',', '}']).next().unwrap().trim_matches('"').to_string();
        (field("label"), field("amplitude").parse().unwrap())
    }).collect()
}

#[test]
fn the_loop_finds_the_parent_and_isodistort_s_amplitudes() {
    if !common::drs() {
        return;
    }
    let d = iso_dir();
    let dist = d.join("input_caseA_distorted_P21n.cif");
    let card = run(&["loop", dist.to_str().unwrap()]);
    assert!(card.contains("\"number\":225"), "{card}");
    let a_loop: f64 = card.split("\"a\":").nth(1).unwrap().split(',').next().unwrap().parse().unwrap();
    assert!((a_loop - 8.037446).abs() < 1e-5, "{a_loop}");
    let cols: Vec<String> = card.split("\"P_columns\":[").nth(1).unwrap().split(']').next().unwrap().split("\",\"").map(|c| c.trim_matches('"').to_string()).collect();
    let basis: Vec<String> = cols.iter().map(|c| {
        let mut t = String::new();
        for (v, ax) in c.split(',').zip(["a", "b", "c"]) {
            if v == "0" { continue; }
            let (sgn, mag) = if let Some(m) = v.strip_prefix('-') { ("-", m) } else { ("+", v) };
            t.push_str(&format!("{sgn}{}{ax}", if mag == "1" { "" } else { mag }));
        }
        t.trim_start_matches('+').to_string()
    }).collect();
    let ours = amplitudes(&card);
    assert_eq!(ours.len(), 7, "{card}");
    // ISODISTORT's modes, by irrep name
    let iso = drs::isodistort::isodistort_cif(&std::fs::read_to_string(d.join("caseA_Sr2ScSbO6_P21n_modes.cif")).unwrap()).unwrap();
    let mut theirs: HashMap<String, (f64, usize)> = HashMap::new();
    for (_, idx) in iso.irreps() {
        let modes: Vec<&drs::isodistort::IsoMode> = idx.iter().map(|&i| &iso.modes[i]).collect();
        theirs.insert(modes[0].irrep.clone(), (modes.iter().map(|m| m.value * m.value).sum::<f64>().sqrt(), modes.len()));
    }
    assert_eq!(theirs.len(), 7, "{:?}", theirs.keys());
    // (a) the loop's (P, p) with ISODISTORT's parent, given to the loop (D22), and the same through `antza modes`
    let given = run(&["loop", dist.to_str().unwrap(), "--parent", d.join("input_caseA_parent_Fm-3m.cif").to_str().unwrap()]);
    let block = given.split("\"given_parent\":").nth(1).unwrap().split("\"irreps\":[").nth(1).unwrap().split(']').next().unwrap();
    let with_iso: HashMap<String, f64> = block.split("},{").map(|row| {
        let field = |k: &str| row.split(&format!("\"{k}\":")).nth(1).unwrap().split([',', '}']).next().unwrap().trim_matches('"').to_string();
        (field("label"), field("amplitude").parse().unwrap())
    }).collect();
    let via_modes = amplitudes(&run(&["modes", d.join("input_caseA_parent_Fm-3m.cif").to_str().unwrap(), dist.to_str().unwrap(), &basis.join(","), "0", "0", "0"]));
    assert_eq!(with_iso.len(), 7, "{given}");
    for (k, v) in &with_iso {
        assert!((via_modes[k] - v).abs() < 1e-9, "{k}: the loop's given parent {v}, antza modes {}", via_modes[k]);
    }
    // (b) the loop's own parent, scaled by the cells
    let ratio = 8.087481 / a_loop;
    for (label, (amp, n)) in &theirs {
        let tol = 5e-6 * (*n as f64).sqrt() + 2e-6;
        let a = with_iso.get(label).unwrap_or_else(|| panic!("{label} missing in (a)"));
        assert!((a - amp).abs() <= tol, "(a) {label}: {a} against ISODISTORT's {amp}");
        let b = ours.get(label).unwrap_or_else(|| panic!("{label} missing in the loop"));
        if label == "GM1+" {
            assert!(b.abs() < 1e-9, "the average parent has no GM1+, {b}");
        } else {
            assert!((b * ratio - amp).abs() <= tol, "(b) {label}: {b} × {ratio} against ISODISTORT's {amp}");
        }
    }
}
