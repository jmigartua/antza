//! The subgroup graph and its layout (app milestone U2): the graphs the app draws, built and placed here so that the
//! window only copies coordinates into SVG (the window computes nothing, drs:L139).
//!
//! The source is the engine's card of type-level pairs, the `supergroups` list of `antza supergroups` (data/
//! supergroups.json): every maximal subgroup H of every type G (t, and k of index at most 4), one line per pair
//! (H, G, kind, index), each with a certified embedding. From it:
//! - `subgroup_graph`: the maximal subgroups of a type downwards (or its minimal supergroups upwards) to a depth, a node
//!   per (type, index from the root), so that one type reached at two indices is two nodes;
//! - `chain_between`: every chain H < … < G of card pairs whose indices multiply to at most a bound;
//! - `chain_graph`: the tree of an `antza chain` card (each node a level, its parent the level below);
//! - `layout`: levels by index (or by step), each level a row, the order in a row by the mean place of the nodes it hangs
//!   from (one pass), ties by type number; every coordinate the window needs (boxes, texts, edges, labels) is given.

use std::collections::{BTreeSet, HashMap};

/// One pair of the card: H is a maximal subgroup of G of the given kind (`t` or `k`) and index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pair {
    pub h: u16,
    pub h_hm: String,
    pub g: u16,
    pub g_hm: String,
    pub kind: char,
    pub index: usize,
}

/// The raw value of `key` in a flat JSON object written on one line (a string without its quotes, or a number).
fn field<'a>(obj: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("\"{key}\":");
    let at = obj.find(&pat)? + pat.len();
    let rest = &obj[at..];
    if let Some(r) = rest.strip_prefix('"') {
        let end = r.find('"')?;
        Some(&r[..end])
    } else {
        let end = rest.find([',', '}']).unwrap_or(rest.len());
        Some(rest[..end].trim())
    }
}

/// The pairs of an `antza supergroups` card (one object per line, `{"h":…,"h_hm":…,"g":…,"g_hm":…,"kind":…,"index":…}`).
pub fn parse_pairs(text: &str) -> Vec<Pair> {
    text.lines()
        .map(str::trim)
        .filter(|l| l.starts_with("{\"h\":"))
        .filter_map(|l| {
            Some(Pair {
                h: field(l, "h")?.parse().ok()?,
                h_hm: field(l, "h_hm")?.to_string(),
                g: field(l, "g")?.parse().ok()?,
                g_hm: field(l, "g_hm")?.to_string(),
                kind: field(l, "kind")?.chars().next()?,
                index: field(l, "index")?.parse().ok()?,
            })
        })
        .collect()
}

/// Which way a graph grows from its root: `Down`, the root on top and its subgroups below; `Up`, the root at the bottom
/// and its supergroups above. Either way a supergroup is drawn above its subgroup.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Down,
    Up,
}

impl Direction {
    pub fn name(self) -> &'static str {
        match self {
            Direction::Down => "down",
            Direction::Up => "up",
        }
    }
}

/// A node: a type (number and symbol), its index from the root (`total`, the product of the indices on the way) and its
/// step from the root (`depth`); `note` is written under its symbol (a chain level's displacement).
#[derive(Clone, Debug)]
pub struct Node {
    pub number: u16,
    pub hm: String,
    pub total: usize,
    pub depth: usize,
    pub note: String,
}

/// An edge between the node of the supergroup (`g`) and that of the subgroup (`h`), with its kind, index and label.
#[derive(Clone, Debug)]
pub struct Edge {
    pub g: usize,
    pub h: usize,
    pub kind: char,
    pub index: usize,
    pub label: String,
}

#[derive(Clone, Debug)]
pub struct Graph {
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
    pub direction: Direction,
    /// Rows by the index from the root (true) or by the step (false, a chain card's levels).
    pub by_index: bool,
    /// For `chain_between`: each chain as its node ids from H upwards.
    pub chains: Vec<Vec<usize>>,
}

fn hm_of(pairs: &[Pair], n: u16) -> String {
    pairs.iter().find(|p| p.g == n).map(|p| p.g_hm.clone()).or_else(|| pairs.iter().find(|p| p.h == n).map(|p| p.h_hm.clone())).unwrap_or_else(|| n.to_string())
}

/// The maximal subgroups of `root` (Down) or its minimal supergroups (Up), followed `depth` steps, keeping the nodes
/// whose index from the root is at most `max_index`; one node per (type, index from the root).
pub fn subgroup_graph(pairs: &[Pair], root: u16, dir: Direction, depth: usize, max_index: usize) -> Graph {
    let mut nodes = vec![Node { number: root, hm: hm_of(pairs, root), total: 1, depth: 0, note: String::new() }];
    let mut key: HashMap<(u16, usize), usize> = HashMap::from([((root, 1), 0)]);
    let mut edges: Vec<Edge> = Vec::new();
    let mut seen: BTreeSet<(usize, usize, char, usize)> = BTreeSet::new();
    let mut frontier = vec![0usize];
    for d in 1..=depth {
        let mut next = Vec::new();
        for &i in &frontier {
            let (n, tot) = (nodes[i].number, nodes[i].total);
            for p in pairs.iter().filter(|p| if dir == Direction::Down { p.g == n } else { p.h == n }) {
                let t = tot * p.index;
                if t > max_index {
                    continue;
                }
                let (other, hm) = if dir == Direction::Down { (p.h, &p.h_hm) } else { (p.g, &p.g_hm) };
                let j = *key.entry((other, t)).or_insert_with(|| {
                    nodes.push(Node { number: other, hm: hm.clone(), total: t, depth: d, note: String::new() });
                    next.push(nodes.len() - 1);
                    nodes.len() - 1
                });
                let (g, h) = if dir == Direction::Down { (i, j) } else { (j, i) };
                if seen.insert((g, h, p.kind, p.index)) {
                    edges.push(Edge { g, h, kind: p.kind, index: p.index, label: format!("{}{}", p.kind, p.index) });
                }
            }
        }
        frontier = next;
    }
    Graph { nodes, edges, direction: dir, by_index: true, chains: Vec::new() }
}

/// Every chain H = T₀ < T₁ < … < Tₙ = G of card pairs (Tᵢ maximal in Tᵢ₊₁), n ≤ `max_depth`, whose indices multiply to at
/// most `max_index`; their union drawn upwards from H, a node per (type, index from H).
pub fn chain_between(pairs: &[Pair], h: u16, g: u16, max_index: usize, max_depth: usize) -> Graph {
    // depth-first over the pairs upwards; a path is the pairs it used
    let mut found: Vec<Vec<&Pair>> = Vec::new();
    let mut stack: Vec<(u16, usize, Vec<&Pair>)> = vec![(h, 1, Vec::new())];
    while let Some((n, tot, path)) = stack.pop() {
        if n == g && !path.is_empty() {
            found.push(path.clone());
        }
        if path.len() >= max_depth {
            continue;
        }
        for p in pairs.iter().filter(|p| p.h == n).rev() {
            let t = tot * p.index;
            if t <= max_index {
                let mut q = path.clone();
                q.push(p);
                stack.push((p.g, t, q));
            }
        }
    }
    found.sort_by_key(|path| (path.len(), path.iter().map(|p| (p.g, p.index)).collect::<Vec<_>>()));
    let mut nodes = vec![Node { number: h, hm: hm_of(pairs, h), total: 1, depth: 0, note: String::new() }];
    let mut key: HashMap<(u16, usize), usize> = HashMap::from([((h, 1), 0)]);
    let mut edges: Vec<Edge> = Vec::new();
    let mut seen: BTreeSet<(usize, usize, char, usize)> = BTreeSet::new();
    let mut chains = Vec::new();
    for path in &found {
        let (mut cur, mut tot) = (0usize, 1usize);
        let mut ids = vec![0usize];
        for (step, p) in path.iter().enumerate() {
            tot *= p.index;
            let j = *key.entry((p.g, tot)).or_insert_with(|| {
                nodes.push(Node { number: p.g, hm: p.g_hm.clone(), total: tot, depth: step + 1, note: String::new() });
                nodes.len() - 1
            });
            if seen.insert((j, cur, p.kind, p.index)) {
                edges.push(Edge { g: j, h: cur, kind: p.kind, index: p.index, label: format!("{}{}", p.kind, p.index) });
            }
            ids.push(j);
            cur = j;
        }
        chains.push(ids);
    }
    if found.is_empty() {
        nodes.push(Node { number: g, hm: hm_of(pairs, g), total: 0, depth: 0, note: "no chain within the bound".into() });
    }
    Graph { nodes, edges, direction: Direction::Up, by_index: true, chains }
}

/// The tree of an `antza chain` card (format `antza-chain/1`, one node per line): each level a node, its parent the
/// level it was reached from, rows by step, the structure's own group at the bottom.
pub fn chain_graph(card: &str) -> Result<Graph, String> {
    let mut nodes = Vec::new();
    let mut edges = Vec::new();
    for l in card.lines().map(str::trim).filter(|l| l.starts_with("{\"id\":")) {
        let id: usize = field(l, "id").and_then(|v| v.parse().ok()).ok_or("a chain node without an id")?;
        if id != nodes.len() {
            return Err(format!("chain node {id} out of order"));
        }
        let number: u16 = field(l, "number").and_then(|v| v.parse().ok()).ok_or("a chain node without a number")?;
        let hm = antza_group::hm_display(field(l, "hm").unwrap_or(""));
        let depth: usize = field(l, "depth").and_then(|v| v.parse().ok()).unwrap_or(0);
        let max = field(l, "max_displacement").unwrap_or("0").to_string();
        let parent = field(l, "parent").and_then(|v| v.parse::<usize>().ok());
        let note = if parent.is_some() { format!("{max} Å") } else { "the structure".to_string() };
        nodes.push(Node { number, hm, total: 1, depth, note });
        if let Some(p) = parent {
            if p >= id {
                return Err(format!("chain node {id} hangs from a later node {p}"));
            }
            let kind = field(l, "kind").and_then(|v| v.chars().next()).unwrap_or('?');
            let index: usize = field(l, "index").and_then(|v| v.parse().ok()).unwrap_or(0);
            edges.push(Edge { g: id, h: p, kind, index, label: format!("{kind}{index}") });
        }
    }
    if nodes.is_empty() {
        return Err("no node in the chain card".into());
    }
    Ok(Graph { nodes, edges, direction: Direction::Up, by_index: false, chains: Vec::new() })
}

/// Placement constants (SVG user units): a node's box, the distances between neighbours and rows, the margins.
pub const NODE_W: f64 = 112.0;
pub const NODE_H: f64 = 30.0;
pub const DX: f64 = 128.0;
pub const DY: f64 = 86.0;
const GUTTER: f64 = 78.0;
const MARGIN: f64 = 24.0;

/// Where everything goes: each node's centre, each row's height and label, the canvas.
#[derive(Clone, Debug)]
pub struct Layout {
    pub x: Vec<f64>,
    pub y: Vec<f64>,
    pub rows: Vec<(f64, String)>,
    pub width: f64,
    pub height: f64,
}

/// Levels by index from the root (or by step), one row each; within a row the nodes in the order of the mean place of
/// their neighbours in the rows already placed (the barycentre, one pass from the root's row outwards), ties by type
/// number then index; the rows centred on the widest. Down: the root's row on top; Up: at the bottom.
pub fn layout(g: &Graph) -> Layout {
    let level = |n: &Node| if g.by_index { n.total } else { n.depth };
    let mut keys: Vec<usize> = g.nodes.iter().map(level).collect();
    keys.sort_unstable();
    keys.dedup();
    let row: Vec<usize> = g.nodes.iter().map(|n| keys.binary_search(&level(n)).unwrap()).collect();
    let widest = (0..keys.len()).map(|r| row.iter().filter(|&&x| x == r).count()).max().unwrap_or(1).max(1);
    let width = GUTTER + widest as f64 * DX + MARGIN;
    let centre = GUTTER + widest as f64 * DX / 2.0;
    let height = 2.0 * MARGIN + (keys.len().max(1) - 1) as f64 * DY + NODE_H;
    let mut x = vec![centre; g.nodes.len()];
    let mut y = vec![0.0; g.nodes.len()];
    for r in 0..keys.len() {
        let mut members: Vec<usize> = (0..g.nodes.len()).filter(|&i| row[i] == r).collect();
        let bary = |i: usize| {
            let near: Vec<f64> = g.edges.iter().filter_map(|e| {
                let other = if e.g == i { e.h } else if e.h == i { e.g } else { return None };
                (row[other] < r).then_some(x[other])
            }).collect();
            if near.is_empty() { centre } else { near.iter().sum::<f64>() / near.len() as f64 }
        };
        let places: Vec<f64> = members.iter().map(|&i| bary(i)).collect();
        let mut order: Vec<usize> = (0..members.len()).collect();
        order.sort_by(|&a, &b| places[a].total_cmp(&places[b]).then(g.nodes[members[a]].number.cmp(&g.nodes[members[b]].number)).then(g.nodes[members[a]].total.cmp(&g.nodes[members[b]].total)));
        members = order.iter().map(|&k| members[k]).collect();
        let m = members.len() as f64;
        let ry = match g.direction {
            Direction::Down => MARGIN + NODE_H / 2.0 + r as f64 * DY,
            Direction::Up => MARGIN + NODE_H / 2.0 + (keys.len() - 1 - r) as f64 * DY,
        };
        for (k, &i) in members.iter().enumerate() {
            x[i] = centre + (k as f64 - (m - 1.0) / 2.0) * DX;
            y[i] = ry;
        }
    }
    let rows = keys.iter().enumerate().map(|(r, &k)| {
        let ry = match g.direction {
            Direction::Down => MARGIN + NODE_H / 2.0 + r as f64 * DY,
            Direction::Up => MARGIN + NODE_H / 2.0 + (keys.len() - 1 - r) as f64 * DY,
        };
        let label = if !g.by_index { format!("step {k}") } else if k == 0 { String::new() } else { format!("index {k}") };
        (ry, label)
    }).collect();
    Layout { x, y, rows, width, height }
}

/// The graph and its layout as the card the app draws (`antza-subgroup-graph/1`): every coordinate written, so that the
/// window copies them into SVG attributes. `meta` is a run of extra `"key":value` fields (what was asked).
pub fn graph_json(g: &Graph, l: &Layout, meta: &str) -> String {
    let f = |v: f64| format!("{v:.1}");
    let nodes: Vec<String> = g.nodes.iter().enumerate().map(|(i, n)| format!(
        "{{\"id\":{i},\"number\":{},\"hm\":\"{}\",\"total\":{},\"depth\":{},\"note\":\"{}\",\"x\":{},\"y\":{},\"rx\":{},\"ry\":{},\"ny\":{}}}",
        n.number, crate::esc(&n.hm), n.total, n.depth, crate::esc(&n.note), f(l.x[i]), f(l.y[i]), f(l.x[i] - NODE_W / 2.0), f(l.y[i] - NODE_H / 2.0), f(l.y[i] + NODE_H / 2.0 + 13.0))).collect();
    let edges: Vec<String> = g.edges.iter().map(|e| {
        let (x1, y1, x2, y2) = (l.x[e.g], l.y[e.g] + NODE_H / 2.0, l.x[e.h], l.y[e.h] - NODE_H / 2.0);
        format!("{{\"g\":{},\"h\":{},\"g_number\":{},\"h_number\":{},\"kind\":\"{}\",\"index\":{},\"label\":\"{}\",\"x1\":{},\"y1\":{},\"x2\":{},\"y2\":{},\"lx\":{},\"ly\":{}}}",
            e.g, e.h, g.nodes[e.g].number, g.nodes[e.h].number, e.kind, e.index, crate::esc(&e.label), f(x1), f(y1), f(x2), f(y2), f((x1 + x2) / 2.0), f((y1 + y2) / 2.0))
    }).collect();
    let rows: Vec<String> = l.rows.iter().map(|(y, label)| format!("{{\"y\":{},\"x\":8.0,\"label\":\"{}\"}}", f(*y), crate::esc(label))).collect();
    let chains: Vec<String> = g.chains.iter().map(|c| {
        let words: Vec<String> = c.iter().map(|&i| g.nodes[i].hm.clone()).collect();
        format!("{{\"nodes\":[{}],\"text\":\"{}\"}}", c.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(","), crate::esc(&words.join(" < ")))
    }).collect();
    format!(
        "{{\"format\":\"antza-subgroup-graph/1\",\"engine\":\"antza {}\",{meta}\"direction\":\"{}\",\"levels\":\"{}\",\"count_nodes\":{},\"count_edges\":{},\"width\":{},\"height\":{},\"viewbox\":\"0 0 {} {}\",\"node_w\":{},\"node_h\":{},\"rows\":[{}],\"nodes\":[\n{}\n],\"edges\":[\n{}\n],\"chains\":[{}]}}",
        crate::ENGINE_VERSION, g.direction.name(), if g.by_index { "index" } else { "step" }, g.nodes.len(), g.edges.len(), f(l.width), f(l.height), f(l.width), f(l.height), f(NODE_W), f(NODE_H),
        rows.join(","), nodes.join(",\n"), edges.join(",\n"), chains.join(",")
    )
}

/// One question about the card, answered as a laid-out graph card (the CLI's `antza subgroup-graph` and the app's
/// bridge both call this, so that what the app draws is what the command prints): `mode` is `down` (the maximal
/// subgroups of type `a`, `depth` steps), `up` (its minimal supergroups) or `chain` (every chain from `a` up to `b`, at
/// most `depth` steps); `max_index` bounds the index from the root.
pub fn answer(card: &str, card_name: &str, mode: &str, a: u16, b: u16, depth: usize, max_index: usize) -> Result<String, String> {
    let pairs = parse_pairs(card);
    if pairs.is_empty() {
        return Err(format!("{card_name}: no pair of types in the card (expected `antza supergroups`' list)"));
    }
    if !(1..=230).contains(&a) || (mode == "chain" && !(1..=230).contains(&b)) {
        return Err("a space-group type is a number from 1 to 230".into());
    }
    let g = match mode {
        "down" => subgroup_graph(&pairs, a, Direction::Down, depth, max_index),
        "up" => subgroup_graph(&pairs, a, Direction::Up, depth, max_index),
        "chain" => chain_between(&pairs, a, b, max_index, depth),
        _ => return Err(format!("the question is down, up or chain, not «{mode}»")),
    };
    let what = match mode {
        "down" => format!("maximal subgroups of {} ({a}), {depth} step(s), index at most {max_index}", g.nodes[0].hm),
        "up" => format!("minimal supergroups of {} ({a}), {depth} step(s), index at most {max_index}", g.nodes[0].hm),
        _ => format!("chains from {} ({a}) up to type {b}, at most {depth} step(s), index at most {max_index}", g.nodes[0].hm),
    };
    let meta = format!(
        "\"card\":\"{}\",\"pairs\":{},\"question\":\"{mode}\",\"root\":{a},\"target\":{},\"depth\":{depth},\"max_index\":{max_index},\"what\":\"{}\",",
        crate::esc(card_name), pairs.len(), if mode == "chain" { b.to_string() } else { "null".into() }, crate::esc(&what)
    );
    Ok(graph_json(&g, &layout(&g), &meta))
}

/// An `antza chain` card laid out as a graph card (`antza-subgroup-graph/1`, levels by step).
pub fn chain_layout(card: &str) -> Result<String, String> {
    let g = chain_graph(card)?;
    Ok(graph_json(&g, &layout(&g), "\"question\":\"chain card\","))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_question_is_answered_as_a_card() {
        let text = std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../data/supergroups.json")).unwrap();
        let j = answer(&text, "data/supergroups.json", "down", 221, 0, 1, 4).unwrap();
        assert!(j.starts_with("{\"format\":\"antza-subgroup-graph/1\"") && j.contains("\"what\":\"maximal subgroups of P m -3 m (221)"));
        assert!(answer(&text, "x", "sideways", 221, 0, 1, 4).is_err());
        assert!(answer(&text, "x", "down", 231, 0, 1, 4).is_err());
        assert!(answer("", "x", "down", 1, 0, 1, 4).is_err());
    }

    fn card() -> Vec<Pair> {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../data/supergroups.json");
        parse_pairs(&std::fs::read_to_string(path).expect("data/supergroups.json (make data)"))
    }

    fn edge_set(g: &Graph) -> BTreeSet<(u16, u16, char, usize)> {
        g.edges.iter().map(|e| (g.nodes[e.h].number, g.nodes[e.g].number, e.kind, e.index)).collect()
    }

    #[test]
    fn the_card_is_read_whole() {
        let pairs = card();
        assert_eq!(pairs.len(), 1604);
        assert_eq!(pairs[0], Pair { h: 1, h_hm: "P1".into(), g: 1, g_hm: "P1".into(), kind: 'k', index: 2 });
    }

    #[test]
    fn the_graph_of_chosen_types_equals_the_card() {
        let pairs = card();
        for root in [1u16, 2, 14, 62, 99, 139, 166, 194, 221, 225, 229, 230] {
            let g = subgroup_graph(&pairs, root, Direction::Down, 1, 4);
            let want: BTreeSet<_> = pairs.iter().filter(|p| p.g == root).map(|p| (p.h, p.g, p.kind, p.index)).collect();
            assert_eq!(edge_set(&g), want, "maximal subgroups of {root}");
            assert_eq!(g.edges.len(), want.len());
            let g = subgroup_graph(&pairs, root, Direction::Up, 1, 4);
            let want: BTreeSet<_> = pairs.iter().filter(|p| p.h == root).map(|p| (p.h, p.g, p.kind, p.index)).collect();
            assert_eq!(edge_set(&g), want, "minimal supergroups of {root}");
        }
    }

    #[test]
    fn deeper_graphs_use_only_card_pairs_within_the_bound() {
        let pairs = card();
        let all: BTreeSet<_> = pairs.iter().map(|p| (p.h, p.g, p.kind, p.index)).collect();
        let g = subgroup_graph(&pairs, 221, Direction::Down, 3, 16);
        assert!(g.nodes.len() > 10);
        assert!(edge_set(&g).is_subset(&all));
        for e in &g.edges {
            assert_eq!(g.nodes[e.h].total, g.nodes[e.g].total * e.index, "the index from the root multiplies");
            assert!(g.nodes[e.h].total <= 16);
        }
    }

    #[test]
    fn the_layout_puts_levels_by_index_and_overlaps_nothing() {
        let pairs = card();
        for (root, dir) in [(221u16, Direction::Down), (225, Direction::Down), (1, Direction::Up), (14, Direction::Up)] {
            let g = subgroup_graph(&pairs, root, dir, 2, 8);
            let l = layout(&g);
            for i in 0..g.nodes.len() {
                assert!(l.x[i] - NODE_W / 2.0 >= 0.0 && l.x[i] + NODE_W / 2.0 <= l.width && l.y[i] - NODE_H / 2.0 >= 0.0 && l.y[i] + NODE_H / 2.0 <= l.height, "node {i} inside the canvas");
                for j in 0..i {
                    let same_level = g.nodes[i].total == g.nodes[j].total;
                    assert_eq!(same_level, l.y[i] == l.y[j], "a row is a level");
                    if same_level {
                        assert!((l.x[i] - l.x[j]).abs() >= DX - 1e-9, "boxes {i} and {j} apart");
                    }
                    // a larger index is farther from the root: below it going down, above it going up
                    if g.nodes[i].total > g.nodes[j].total {
                        assert!(if dir == Direction::Down { l.y[i] > l.y[j] } else { l.y[i] < l.y[j] });
                    }
                }
            }
            // a supergroup is drawn above its subgroup
            for e in &g.edges {
                assert!(l.y[e.g] < l.y[e.h] || g.nodes[e.g].total == g.nodes[e.h].total);
            }
            let json = graph_json(&g, &l, "");
            assert!(json.contains(&format!("\"count_edges\":{}", g.edges.len())));
        }
    }

    #[test]
    fn a_chain_between_two_types_is_made_of_card_pairs() {
        let pairs = card();
        let all: BTreeSet<_> = pairs.iter().map(|p| (p.h, p.g, p.kind, p.index)).collect();
        // P4/mmm up to Pm-3m: the direct t3, and others through k-steps within the bound
        let g = chain_between(&pairs, 123, 221, 12, 3);
        assert!(!g.chains.is_empty());
        assert!(g.chains.iter().any(|c| c.len() == 2), "the direct step P4/mmm < Pm-3m");
        assert!(edge_set(&g).is_subset(&all));
        for c in &g.chains {
            assert_eq!(g.nodes[c[0]].number, 123);
            assert_eq!(g.nodes[*c.last().unwrap()].number, 221);
            assert!(g.nodes[*c.last().unwrap()].total <= 12);
        }
        // no chain from a group to a type of lower order within a small bound
        let none = chain_between(&pairs, 221, 1, 48, 3);
        assert!(none.chains.is_empty() && none.edges.is_empty());
    }

    #[test]
    fn the_chain_card_is_laid_out_from_the_bottom() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../data/examples/sr2scsbo6_p21n_chain.json");
        let g = chain_graph(&std::fs::read_to_string(path).unwrap()).unwrap();
        assert_eq!((g.nodes.len(), g.edges.len()), (9, 8));
        assert_eq!(g.nodes[0].hm, "P2₁/c");
        assert_eq!(g.nodes[6].note, "0.0097 Å");
        let l = layout(&g);
        assert!((1..9).all(|i| l.y[0] > l.y[i]), "the structure's own group at the bottom");
        for e in &g.edges {
            assert!(l.y[e.g] < l.y[e.h], "each level above the one it was reached from");
        }
        assert!(chain_graph("{}").is_err());
    }
}
