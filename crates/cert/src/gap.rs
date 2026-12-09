//! The GAP oracle adapter for one type (app milestone U2; the harness of `ecosystem/tools/oracle_gap.py`, R4, for a
//! single group): the script GAP's Cryst runs on *our* generators, the reading of its answer, and the comparison with
//! the engine's classes. GAP is GPL and run as an external program; only its printed lines are read (an oracle for
//! results, never a source of data).

/// The GAP script for type `number` from its generators (each `[R00..R22, t0, t1, t2]`, translations in seventy-seconds,
/// D16) and the three lattice translations: the indices of the classes of maximal t-subgroups (`kind` 't', primes 2 and 3,
/// lattice kept) or of maximal k-subgroups of index at most 4 (`kind` 'k', point group kept), printed on a line
/// `TYPE n [ … ]`.
pub fn script(number: u16, gens: &[[i64; 12]], kind: char) -> String {
    let mat = |op: &[i64; 12]| {
        let rows: Vec<String> = (0..3).map(|i| format!("[{},{},{},{}/72]", op[3 * i], op[3 * i + 1], op[3 * i + 2], op[9 + i])).collect();
        format!("[{},[0,0,0,1]]", rows.join(","))
    };
    let units = ["[[1,0,0,1],[0,1,0,0],[0,0,1,0],[0,0,0,1]]", "[[1,0,0,0],[0,1,0,1],[0,0,1,0],[0,0,0,1]]", "[[1,0,0,0],[0,1,0,0],[0,0,1,1],[0,0,0,1]]"];
    let all: Vec<String> = gens.iter().map(mat).chain(units.iter().map(|u| u.to_string())).collect();
    let mut s = String::from("LoadPackage(\"cryst\");\nPrint(\"GAP \", GAPInfo.Version, \" Cryst \", GAPInfo.PackagesLoaded.cryst[2], \"\\n\");\n");
    s += &format!("G := AffineCrystGroupOnLeft([{}]);;\n", all.join(","));
    if kind == 'k' {
        s += "L := MaximalSubgroupClassReps(G, rec(primes := [2,3], classequal := true));;\n";
        s += &format!("Print(\"TYPE {number} \", SortedList(Filtered(List(L, H -> AbsoluteValue(DeterminantMat(TranslationBasis(H)) / DeterminantMat(TranslationBasis(G)))), i -> i <= 4)), \"\\n\");\n");
    } else {
        s += "L := MaximalSubgroupClassReps(G, rec(primes := [2,3], latticeequal := true));;\n";
        s += &format!("Print(\"TYPE {number} \", SortedList(List(L, H -> Size(PointGroup(G)) / Size(PointGroup(H)))), \"\\n\");\n");
    }
    s + "QUIT;\n"
}

/// GAP's answer for type `number` (its list may be wrapped over several lines), and its version line.
pub fn parse(out: &str, number: u16) -> (Option<Vec<usize>>, String) {
    let version = out.lines().find(|l| l.starts_with("GAP ")).unwrap_or("GAP (version not printed)").trim().to_string();
    let tag = format!("TYPE {number} [");
    let list = out.find(&tag).and_then(|at| {
        let rest = &out[at + tag.len()..];
        let end = rest.find(']')?;
        let mut v: Vec<usize> = rest[..end].split(',').map(|x| x.split_whitespace().collect::<String>()).filter(|x| !x.is_empty()).map(|x| x.parse().ok()).collect::<Option<Vec<_>>>()?;
        v.sort_unstable();
        Some(v)
    });
    (list, version)
}

/// The engine's indices and the oracle's compared as multisets: whether they agree, and each written as text.
pub fn compare(ours: &[usize], theirs: &[usize]) -> (bool, String, String) {
    let (mut a, mut b) = (ours.to_vec(), theirs.to_vec());
    a.sort_unstable();
    b.sort_unstable();
    let text = |v: &[usize]| if v.is_empty() { "none".to_string() } else { v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ") };
    (a == b, text(&a), text(&b))
}

/// The comparison as a card for the app: the kind, both lists, the verdict in words, the oracle and its date.
pub fn compare_json(number: u16, kind: char, ours: &[usize], theirs: &[usize], oracle: &str, date: &str) -> String {
    let (agree, a, b) = compare(ours, theirs);
    format!(
        "{{\"number\":{number},\"kind\":\"{kind}\",\"ours\":\"{a}\",\"oracle_says\":\"{b}\",\"agree\":{agree},\"verdict\":\"{}\",\"oracle\":\"{}\",\"date\":\"{}\"}}",
        if agree { "agrees" } else { "DIFFERS" },
        crate::esc(oracle),
        crate::esc(date)
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_script_carries_our_generators_and_the_lattice() {
        let s = script(2, &[[-1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 36]], 't');
        assert!(s.contains("[[-1,0,0,0/72],[0,-1,0,0/72],[0,0,-1,36/72],[0,0,0,1]]"));
        assert!(s.contains("latticeequal") && s.contains("TYPE 2 ") && s.ends_with("QUIT;\n"));
        assert!(script(2, &[], 'k').contains("classequal"));
    }

    #[test]
    fn a_wrapped_answer_is_read_and_compared_as_a_multiset() {
        let out = "GAP 4.16.1 Cryst 4.1.32\nTYPE 221 [ 2, 2, 2,\n  3, 4 ]\n";
        let (v, version) = parse(out, 221);
        assert_eq!(v, Some(vec![2, 2, 2, 3, 4]));
        assert_eq!(version, "GAP 4.16.1 Cryst 4.1.32");
        assert_eq!(parse(out, 1).0, None);
        assert_eq!(compare(&[4, 2, 3, 2, 2], &[2, 2, 2, 3, 4]), (true, "2, 2, 2, 3, 4".into(), "2, 2, 2, 3, 4".into()));
        assert!(!compare(&[2], &[2, 2]).0);
        assert_eq!(compare(&[], &[]).1, "none");
        assert!(compare_json(1, 't', &[], &[], "GAP", "2026-11-26").contains("\"agree\":true"));
    }
}
