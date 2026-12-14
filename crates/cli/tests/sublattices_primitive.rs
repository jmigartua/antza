//! DOM-1 (D43, 14 Dec 2026): `antza sublattices-primitive 4`, the kept sublattices in a primitive basis of each
//! setting's translation lattice L. 9 590 certificates (530 of index one, L itself); the two referees'
//! counterexamples listed: C2/m (Hall 63) {v ∈ L : v_z even} = P·diag(1,1,2) at index 2, and I4/mmm (Hall 424) the I
//! lattice (a, b, 3c) = P·diag(1,1,3), the only one of index 3. The conventional command keeps its 12 431 (D37).
use std::process::Command;

fn run(args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(args).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

/// The H of every certificate of a setting and index, as written.
fn listed(out: &str, hall: u32, index: u32) -> Vec<String> {
    let key = format!("{{\"hall_number\":{hall},\"index\":{index},\"H\":");
    out.lines()
        .filter_map(|l| l.strip_prefix(&key))
        .map(|rest| rest[..rest.find(']').unwrap() + 1].to_string())
        .collect()
}

#[test]
fn primitive_sublattices_list_the_counterexamples() {
    let out = run(&["sublattices-primitive", "4"]);
    assert!(out.starts_with("{\"format\":\"antza-sublattices/2\""));
    assert!(out.contains("\"count\":9590,"), "count");
    assert_eq!(out.matches("\"basis72\":").count(), 530);
    assert_eq!(out.lines().filter(|l| l.contains("\"index\":1,")).count(), 530);
    // C2/m: P = [1 ½ 0; 0 ½ 0; 0 0 1], c = 2
    assert!(out.contains("{\"hall_number\":63,\"basis72\":[72,36,0,0,36,0,0,0,72],\"centring\":2}"));
    assert!(listed(&out, 63, 2).contains(&"[1,0,0,0,1,0,0,0,2]".to_string()), "{:?}", listed(&out, 63, 2));
    assert_eq!(listed(&out, 63, 1), vec!["[1,0,0,0,1,0,0,0,1]"]);
    // I4/mmm: P = [1 0 ½; 0 1 ½; 0 0 ½], c = 2
    assert!(out.contains("{\"hall_number\":424,\"basis72\":[72,0,36,0,72,36,0,0,36],\"centring\":2}"));
    assert_eq!(listed(&out, 424, 3), vec!["[1,0,0,0,1,0,0,0,3]"]);
    // the conventional family is unchanged
    assert!(run(&["sublattices", "4"]).contains("\"count\":12431,"));
}
