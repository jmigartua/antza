//! The engine's glossary: every term the app, the manual, the CLI's help and the MCP tools explain, written once
//! here (app.yml, docs: «the glossary lives in the engine»). Each entry: term, definition, source.

pub struct Entry {
    pub term: &'static str,
    pub definition: &'static str,
    pub source: &'static str,
}

pub const GLOSSARY: &[Entry] = &[
    Entry { term: "operator", definition: "A symmetry operation {R|t}: an integer matrix R acting on fractional coordinates and a translation t, kept in seventy-seconds of a lattice vector (since D16) and reduced modulo 1.", source: "lean/Antza/Op.lean; crates/group" },
    Entry { term: "index", definition: "The number of cosets of a subgroup H in a group G, |G| / |H| for groups listed modulo the same lattice.", source: "International Tables, Vol. A, Part 8 (believed)" },
    Entry { term: "t-subgroup", definition: "A translationengleiche subgroup: it keeps all the translations of the group and loses part of its point group.", source: "International Tables, Vol. A1 (believed)" },
    Entry { term: "k-subgroup", definition: "A klassengleiche subgroup: it keeps the point group and loses part of the translations.", source: "International Tables, Vol. A1 (believed)" },
    Entry { term: "coset", definition: "A set gH = {g h : h in H} of a group G for a subgroup H; the cosets of H partition G into index-many classes of equal size.", source: "standard group theory" },
    Entry { term: "sublattice", definition: "A lattice inside another; given by a basis in Hermite normal form, its determinant is its index.", source: "crates/exact; lean/Antza/Lattice.lean" },
    Entry { term: "Hermite normal form", definition: "The unique basis of a lattice that is upper triangular with a positive diagonal and each row reduced right of the diagonal.", source: "crates/exact" },
    Entry { term: "certificate", definition: "A witness that comes with an exact answer, such as the generators and witness words of a subgroup claim, checked by a small independent checker.", source: "design: certificates" },
    Entry { term: "checker", definition: "The Lean program that accepts or refuses certificates; what an acceptance means is proved (T06, T15).", source: "lean/Antza/Group.lean, Lattice.lean" },
    Entry { term: "oracle", definition: "An external program whose results are compared with the engine's (spglib, GAP's Cryst, the Bilbao programs, ISODISTORT); a reference for results, never a source of data.", source: "principle 4" },
    Entry { term: "tolerance", definition: "The largest distance, angle or strain under which two things count as equal; always declared with its unit, never widened to make a test pass.", source: "principle 5" },
    Entry { term: "pseudosymmetry", definition: "A structure in a group H is pseudosymmetric with respect to a supergroup G when small displacements, under a tolerance, bring it to G's symmetry.", source: "Capillas et al. 2011 (S10)" },
];

pub fn glossary_json() -> String {
    let rows: Vec<String> = GLOSSARY
        .iter()
        .map(|e| format!("{{\"term\":\"{}\",\"definition\":\"{}\",\"source\":\"{}\"}}", crate::esc(e.term), crate::esc(e.definition), crate::esc(e.source)))
        .collect();
    format!("{{\"entries\":[{}]}}", rows.join(","))
}
