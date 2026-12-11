//! N119 (L191): `antza pseudo`, PSEUDO's layout. On a BaTiO₃-like structure written as PSEUDO's text (P4mm, the atoms
//! moved along c by amounts of this test's own): P4/mmm is found as an index-2 t-supergroup, and every case's printed
//! (P, p), given back as PSEUDO's option 3 (`--to`), gives the same Δmax and umax; the text layout carries PSEUDO's
//! headings. (Against PSEUDO's own pages: ecosystem/tools/pseudo_oracle.py, which reads the saved pages.)
use std::process::Command;

fn run(args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_antza")).args(args).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

fn field<'a>(card: &'a str, key: &str) -> Vec<&'a str> {
    card.match_indices(&format!("\"{key}\":")).map(|(i, _)| {
        let rest = &card[i + key.len() + 3..];
        if let Some(q) = rest.strip_prefix('"') {
            &q[..q.find('"').unwrap()]
        } else {
            &rest[..rest.find([',', '}']).unwrap()]
        }
    }).collect()
}

#[test]
fn cases_and_their_transformations_agree() {
    let dir = std::env::temp_dir();
    let f = dir.join(format!("antza-pseudo-test-{}.bcs", std::process::id()));
    std::fs::write(&f, "99\n4.0 4.0 4.05 90 90 90\n4\nBa 1 1a 0 0 0\nTi 2 1b 0.5 0.5 0.45\nO 3 1b 0.5 0.5 0.02\nO 4 2c 0.5 0 0.53\n").unwrap();
    let path = f.to_str().unwrap();
    let card = run(&["pseudo", path, "2", "--json"]);
    let numbers = field(&card, "number");
    let trs = field(&card, "transformation");
    let deltas = field(&card, "delta_max");
    let umaxes = field(&card, "umax");
    assert!(numbers.iter().zip(field(&card, "index")).any(|(n, i)| *n == "123" && i == "2"), "{card}");
    for (k, n) in numbers.iter().enumerate() {
        let back = run(&["pseudo", path, "2", "--json", "--to", n, &trs[k].replace(' ', "")]);
        assert_eq!((field(&back, "delta_max")[0], field(&back, "umax")[0]), (deltas[k], umaxes[k]), "case {n} {}", trs[k]);
    }
    let text = run(&["pseudo", path, "2"]);
    for h in ["Summary search results", "Case #\tSupergroup G\tIndex i\tIndex ik\t(P,p)\tΔmax\tumax", "Idealized structures", "Atom\tIdealized Coordinates\tux\tuy\tuz\t|u|"] {
        assert!(text.contains(h), "missing «{h}»");
    }
    let _ = std::fs::remove_file(&f);
}
