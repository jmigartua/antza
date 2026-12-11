// Where `antza transforms` spends its time: each setting's search timed, the slowest listed with how many candidate
// matrices passed the origin-free tests (rotations and lattice translations) before one carried the group.
use drs::sgtable::SETTINGS;
use drs::spacegroup::SpaceGroup;
use antza_group::{generators, Op};
use std::collections::HashSet;
use std::time::Instant;

fn main() {
    let gs: Vec<_> = SETTINGS.iter().map(|s| {
        let sg = SpaceGroup::from_setting(s);
        let ops: Vec<Op> = sg.ops.iter().map(|o| Op::new(o.r, o.t.map(|x| x * antza_group::FROM_TWELFTHS))).collect();
        (s.hall_number, s.number, s.hall, generators(&ops), ops.iter().copied().collect::<HashSet<Op>>())
    }).collect();
    let mut times = Vec::new();
    let t_all = Instant::now();
    for g in &gs {
        let r = gs.iter().find(|x| x.1 == g.1).unwrap();
        let t0 = Instant::now();
        let q = antza_group::transform::find(&g.3, &g.4, &r.3, &r.4, [146u16, 148, 155, 160, 161, 166, 167].contains(&g.1));
        times.push((t0.elapsed().as_secs_f64(), g.0, g.1, g.2, q.map(|q| (q.m, q.d, q.u))));
    }
    let total = t_all.elapsed().as_secs_f64();
    times.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    println!("total {total:.2} s");
    for t in times.iter().take(12) { println!("{:.3} s  setting {} (No. {}) {}  {:?}", t.0, t.1, t.2, t.3, t.4); }
    let over: f64 = times.iter().filter(|t| t.0 > 0.05).map(|t| t.0).sum();
    println!("settings over 50 ms: {} taking {:.2} s", times.iter().filter(|t| t.0 > 0.05).count(), over);
}
