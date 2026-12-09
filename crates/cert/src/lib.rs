//! Certificates, format `antza-cert/1` (M08, roadmap R1). JSON written by hand, no dependency.
//!
//! A subgroup certificate claims that H is a subgroup of G of index n, both given by generators in one basis and
//! modulo the same lattice. It carries no list of elements: the checker (Lean, `antzalean certs`) closes the
//! generators itself, verifies every witness word, closure, the identity, H inside G and |G| = n · |H| (T05, T06).

use antza_group::Op;

pub mod gap;
pub mod glossary;
pub mod graph;

/// The engine's version (the workspace's), stamped on every card and shown in About.
pub const ENGINE_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Version 2 since D16: translations in seventy-seconds (`den`: 72).
pub const FORMAT: &str = "antza-cert/2";

/// One side of a claim: a named group and its generators.
pub struct Side<'a> {
    pub hall_number: u16,
    pub number: u16,
    pub hm: &'a str,
    pub hall: &'a str,
    pub gens: &'a [Op],
}

/// The kind of a maximal subgroup: t (same translations), k (same point group).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    T,
    K,
}

pub fn esc(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

pub fn ops_json(ops: &[Op]) -> String {
    let rows: Vec<String> = ops
        .iter()
        .map(|o| format!("[{}]", o.ints().iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")))
        .collect();
    format!("[{}]", rows.join(","))
}

fn side_json(s: &Side) -> String {
    format!(
        "{{\"hall_number\":{},\"number\":{},\"hm\":\"{}\",\"hall\":\"{}\",\"gens\":{}}}",
        s.hall_number,
        s.number,
        esc(s.hm),
        esc(s.hall),
        ops_json(s.gens)
    )
}

/// The subgroup certificate of H in G, index n, with its provenance.
pub fn subgroup(g: &Side, h: &Side, index: usize, kind: Kind, provenance: &str) -> String {
    format!(
        "{{\"format\":\"{FORMAT}\",\"kind\":\"subgroup\",\"id\":\"{}>{}\",\"index\":{index},\"type\":\"{}\",\"G\":{},\"H\":{},\"provenance\":\"{}\"}}",
        g.hall_number,
        h.hall_number,
        if kind == Kind::T { "t" } else { "k" },
        side_json(g),
        side_json(h),
        esc(provenance)
    )
}
