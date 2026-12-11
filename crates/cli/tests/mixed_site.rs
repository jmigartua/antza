//! N63 (L092): a site shared by two species, split in the distorted phase, that the averaging puts on one point. In
//! (K,Na)NbO₃ at 653 K (COD 1563471, CC0; P4mm, 16 K below the cubic phase the COD also holds) K and Na sit 0.03 Å apart
//! with half occupancy each; averaged to P4/mmm they coincide, moyo cannot search the structure, and the chain used to drop
//! the consistent candidate without a word. Now the coincident atoms are merged into one mixed site, the card says so in
//! `sites_merged`, and the chain reaches the cubic phase.

use std::path::PathBuf;
use std::process::Command;

#[test]
fn a_shared_site_is_merged_and_the_chain_reaches_the_cubic_phase() {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data/examples/cod/cod-1563471.cif");
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(["chain", "0.02", "1.0", file.to_str().unwrap(), "4"]).output().expect("antza runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let card = String::from_utf8_lossy(&out.stdout);
    for hm in ["P 4 m m", "P 4/m m m", "P m -3 m"] {
        assert!(card.contains(&format!("\"hm\":\"{hm}\"")), "no {hm} in {card}");
    }
    assert!(card.contains("\"sites_merged\":[{") && card.contains("\"atoms_merged\":1"), "the merge is not recorded: {card}");
    assert!(card.contains("\"stopped\":[]"), "a candidate was stopped: {card}");
}
