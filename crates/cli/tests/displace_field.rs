//! R11 (N95, E′): `antza displace-to … --field` prints each atom's position and its displacement to the averaged
//! structure; the largest arrow is the reported largest displacement, and without the flag nothing changes.
use std::path::PathBuf;
use std::process::Command;

/// The course's Sr₂ScSbO₆ (data/examples/course/README.md).
fn course_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../data/examples/course/sr2scsbo6")
}

fn run(args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(args).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn the_field_reproduces_the_largest_displacement() {
    let d = course_dir().join("input_caseA_distorted_P21n.cif");
    if !d.exists() {
        eprintln!("fixture not on disk: {}", d.display());
        return;
    }
    let tr = "1/2a-1/2b,-1/2a-1/2b,-c;0,0,0";
    let plain = run(&["displace-to", "0.06", d.to_str().unwrap(), "225", tr]);
    assert!(!plain.contains("\"field\""), "{plain}");
    let card = run(&["displace-to", "0.06", d.to_str().unwrap(), "225", tr, "--field"]);
    assert!(card.contains("\"consistent\":true"), "{card}");
    let max: f64 = card.split("\"max_displacement\":").nth(1).unwrap().split(',').next().unwrap().parse().unwrap();
    let arrows: Vec<&str> = card.lines().filter(|l| l.starts_with("{\"n\"")).collect();
    assert_eq!(arrows.len(), 40);
    let largest = arrows.iter().map(|row| {
        let u = row.split("\"u\":[").nth(1).unwrap().split(']').next().unwrap();
        u.split(',').map(|x| x.trim_matches('"').parse::<f64>().unwrap().powi(2)).sum::<f64>().sqrt()
    }).fold(0.0, f64::max);
    assert!((largest - max).abs() < 1e-4, "{largest} against {max}");
    // G's rotations in the working basis: 48 for Fm-3m (the point group m-3m)
    let rots = card.split("\"g_rotations\":[").nth(1).unwrap().split("],\"arrows\"").next().unwrap();
    assert_eq!(rots.matches('[').count(), 48, "{rots}");
    // the same card with and without the flag, once the field block is cut out
    let (i, j) = (card.find(",\"field\":").unwrap(), card.find(",\"certificates\"").unwrap());
    assert_eq!(format!("{}{}", &card[..i], &card[j..]), plain);
}
