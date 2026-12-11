//! The cards the app draws (U2–U4), from the command: `scene` (the structure for the 3D view), `displacement-field`
//! (one candidate of `supergroups-of`, by the same search, so the same numbers; its averaged structure exported as a
//! CIF that `find` reads back as the candidate's group) and `subgroup-graph` (the card's pairs, laid out).
mod common;

use std::path::PathBuf;
use std::process::Command;

fn oracle(rel: &str) -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../ecosystem/data/oracle/bcs/2026-11-25").join(rel).to_string_lossy().into_owned()
}

fn run(args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(args).output().expect("antza runs");
    assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The raw value of `key` after the first occurrence of `after` in `text`.
fn value<'a>(text: &'a str, after: &str, key: &str) -> &'a str {
    let rest = &text[text.find(after).unwrap_or_else(|| panic!("{after} not in {text}"))..];
    let pat = format!("\"{key}\":");
    let rest = &rest[rest.find(&pat).unwrap() + pat.len()..];
    rest[..rest.find([',', '}']).unwrap()].trim_matches('"')
}

#[test]
fn the_scene_is_the_cell_find_reads() {
    if !common::bcs() {
        return;
    }
    let out = run(&["scene", &oracle("batio3_p4mm_tutorial.cif")]);
    for want in ["\"format\":\"antza-scene/1\"", "\"species\":[\"Ba\",\"Ti\",\"O\"]", "\"count\":5", "\"c\":\"4.0200 Å\"", "\"frac\":[\"0.50000\",\"0.50000\",\"0.42000\"]"] {
        assert!(out.contains(want), "{want} not in {out}");
    }
    let edges = out.split("\"edges\":[").nth(1).unwrap().split("],\"axes\"").next().unwrap();
    assert_eq!(edges.matches('[').count(), 12, "twelve edges");
}

#[test]
fn a_candidate_s_field_carries_the_list_s_numbers_and_its_export_reads_back() {
    if !common::bcs() {
        return;
    }
    let f = oracle("batio3_p4mm_tutorial.cif");
    for origin in ["mean-search", "minimax"] {
        let list = run(&["--origin", origin, "supergroups-of", "0.02", &f, "4"]);
        // P4/mmm, the sixth candidate (position 5) of the tutorial's BaTiO₃: 0.41 Å (mean) or PSEUDO's 0.3216 Å (minimax)
        let field = run(&["--origin", origin, "displacement-field", "0.02", &f, "4", "5"]);
        let max = value(&field, "\"consistent\":true", "max_displacement");
        assert_eq!(max, if origin == "minimax" { "0.3216" } else { "0.4100" });
        assert!(list.contains(&format!("\"hm\":\"P 4/m m m\",\"kind\":\"t\",\"index\":2,\"strain\":4.3968e-16,\"consistent\":true,\"max_displacement\":{max}")), "{list}");
        assert!(field.contains("\"averaged\":{\"group\":{\"number\":123,"), "{field}");
        // the exported CIF, read by `find`, is P4/mmm
        let cif = field.split("\"cif\":\"").nth(1).and_then(|r| r.rsplit_once("\"}}")).map(|(c, _)| c).unwrap().replace("\\n", "\n");
        let path = std::env::temp_dir().join(format!("antza-averaged-{origin}-{}.cif", std::process::id()));
        std::fs::write(&path, cif).unwrap();
        let found = run(&["find", "0.001", path.to_str().unwrap()]);
        let _ = std::fs::remove_file(&path);
        assert!(found.contains("\"number\":123,"), "{found}");
    }
    // a candidate that does not exist is refused in words
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["displacement-field", "0.02", &f, "4", "99"]).output().unwrap();
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("no candidate 99"));
}

#[test]
fn the_subgroup_graph_is_the_card_laid_out() {
    let card = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data/supergroups.json");
    let text = std::fs::read_to_string(&card).unwrap();
    let pairs = text.lines().filter(|l| l.contains("\"g\":221,")).count();
    let out = run(&["subgroup-graph", card.to_str().unwrap(), "down", "221", "1", "4"]);
    assert!(out.contains(&format!("\"count_edges\":{pairs}")), "{pairs} pairs: {out}");
    assert!(out.contains("\"levels\":\"index\"") && out.contains("\"viewbox\":\"0 0 "));
    let chain = run(&["subgroup-graph", card.to_str().unwrap(), "chain", "123", "221", "12", "3"]);
    assert!(chain.contains("\"text\":\"P 4/m m m < P m -3 m\""), "{chain}");
}
