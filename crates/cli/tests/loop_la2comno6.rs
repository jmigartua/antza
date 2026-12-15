//! R8 (N55): the loop on a second family, La₂CoMnO₆, from the two structures diff-ref-struct refined by modes on the
//! course's data (its publish examples `d` and `e`, written here as data/examples/la2comno6/*.cif): 300 K in P2₁/n and
//! 500 K in R-3, each taken alone to Fm-3m (the R-3 one at a strain tolerance of 0.03, its rhombohedral cell strained
//! beyond 0.02, PSEUDO's tutorial's own setting for Pb₂MgWO₆). The symmetry-breaking irreps' amplitudes agree with
//! diff-ref-struct's refined ones within twice their standard uncertainties (GM1+ is the parent's choice: 0 for the
//! structure's average), and the tilts are a⁺b⁻b⁻ (as a⁻a⁻b⁺) and a⁻a⁻a⁻.
mod common;

use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Command;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn run(args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(args).current_dir(root()).output().expect("antza runs");
    assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The refined amplitude of each irrep (the norm of its modes' amplitudes) and its propagated uncertainty, from
/// diff-ref-struct's results file (its first table of `phase1.A<n>_<irrep>.mode_amplitude value su`).
fn refined(file: &str) -> HashMap<String, (f64, f64)> {
    let path = common::drs_path("publish/examples/Results").join(file);
    let text = std::fs::read_to_string(&path).unwrap();
    let head = &text[..text.find("data_La2MnCoO6").unwrap()];
    let mut seen = std::collections::BTreeSet::new();
    let mut by: HashMap<String, Vec<(f64, f64)>> = HashMap::new();
    for line in head.lines() {
        let Some(rest) = line.strip_prefix("'phase1.A") else { continue };
        let (name, tail) = rest.split_once(".mode_amplitude'").unwrap();
        let (n, irrep) = name.split_once('_').unwrap();
        let v: Vec<f64> = tail.split_whitespace().filter_map(|x| x.parse().ok()).collect();
        if v.len() == 2 && seen.insert(n.to_string()) {
            by.entry(irrep.to_string()).or_default().push((v[0], v[1]));
        }
    }
    by.into_iter().map(|(k, vs)| {
        let a = vs.iter().map(|(v, _)| v * v).sum::<f64>().sqrt();
        let s = vs.iter().map(|(v, s)| (v * s) * (v * s)).sum::<f64>().sqrt() / a;
        (k, (a, s))
    }).collect()
}

fn loop_amplitudes(card: &str) -> HashMap<String, f64> {
    card.lines().filter(|l| l.starts_with("{\"name\"")).map(|row| {
        let field = |k: &str| row.split(&format!("\"{k}\":")).nth(1).unwrap().split([',', '}']).next().unwrap().trim_matches('"').to_string();
        (field("label"), field("amplitude").parse().unwrap())
    }).collect()
}

#[test]
fn la2comno6_300k_through_the_loop() {
    if !common::drs() {
        return;
    }
    check("data/examples/la2comno6/la2comno6_300K_P21n.cif", &[], "d 2026-10-11 12.00.00 results.cif", 7, "a-a-b+");
}

/// The R-3 phase runs in a supercell of three, about six minutes inside diff-ref-struct's decomposition: kept out of
/// the default suite, run by `make loop` (`cargo test --release -- --ignored`).
#[test]
#[ignore]
fn la2comno6_500k_through_the_loop() {
    if !common::drs() {
        return;
    }
    check("data/examples/la2comno6/la2comno6_500K_R-3.cif", &["225", "0.03"], "e 2026-10-11 12.00.00 results.cif", 3, "a-a-a-");
}

fn check(cif: &str, args: &[&str], results: &str, labels: usize, glazer: &str) {
    {
        let mut a = vec!["loop", cif];
        a.extend(args.iter());
        let card = run(&a);
        assert!(card.contains("\"number\":225"), "{cif}: {card}");
        let ours = loop_amplitudes(&card);
        assert_eq!(ours.len(), labels, "{cif}: {card}");
        let theirs = refined(results);
        for (irrep, (amp, su)) in &theirs {
            let o = ours.get(irrep).unwrap_or_else(|| panic!("{cif}: {irrep} not found by the loop"));
            if irrep == "GM1+" {
                assert!(o.abs() < 1e-4, "{cif}: the average parent has no GM1+, {o}");
            } else {
                assert!((o - amp).abs() <= 2.0 * su, "{cif}: {irrep} {o} against the refined {amp} ± {su}");
            }
        }
        // the tilts, with the loop's own parent and transformation
        let parent_cif = card.split("\"cif\":\"").nth(1).unwrap().split("\"},").next().unwrap().replace("\\n", "\n");
        let pf = std::env::temp_dir().join(format!("antza_loop_parent_{}.cif", glazer.len() + labels));
        std::fs::write(&pf, parent_cif).unwrap();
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
        let tilts = run(&["tilts", pf.to_str().unwrap(), cif, &basis.join(","), "0", "0", "0"]);
        assert!(tilts.contains(&format!("\"glazer\":\"{glazer}\"")), "{cif}: {tilts}");
    }
}
