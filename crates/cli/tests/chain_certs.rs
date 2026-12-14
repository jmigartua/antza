//! N70 (12 December 2026): `antza chain … --certs` adds each step's subgroup certificate (the parent level's group H inside
//! the candidate supergroup G, of the step's index; antza-cert/2, as `supergroups-of` writes them), one per node after
//! the first, each id naming its node; without the flag the card is unchanged. That `antzalean certs` accepts them is
//! checked by `make chain-certs-check` (Lean is not called from Rust tests).
use std::path::PathBuf;
use std::process::Command;

fn course_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data/examples/course/sr2scsbo6")
}

fn run(args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(args).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn every_step_carries_its_certificate_only_when_asked() {
    let d = course_dir().join("input_caseA_distorted_P21n.cif");
    if !d.exists() {
        eprintln!("fixture not on disk: {}", d.display());
        return;
    }
    let f = d.to_str().unwrap();
    let plain = run(&["chain", "0.06", "1.0", f, "4"]);
    assert!(!plain.contains("\"certificates\""), "{plain}");
    let card = run(&["chain", "0.06", "1.0", f, "4", "--certs"]);
    let count: usize = card.split("\"count\":").nth(1).unwrap().split(',').next().unwrap().parse().unwrap();
    let certs: Vec<&str> = card.lines().filter(|l| l.starts_with("{\"format\":\"antza-cert/")).collect();
    assert_eq!(certs.len(), count - 1, "one certificate per step");
    for (i, c) in certs.iter().enumerate() {
        assert!(c.contains("\"kind\":\"subgroup\""), "{c}");
        assert!(c.contains(&format!("\"id\":\"node {}: ", i + 1)), "the id names its node: {c}");
        assert!(c.contains("\"type\":\"t\"") || c.contains("\"type\":\"k\""), "{c}");
    }
    // the rest of the card is the plain one, byte for byte
    let cut = card.split(",\"certificates\":[").next().unwrap().to_string() + "}\n";
    assert_eq!(cut, plain);
}
