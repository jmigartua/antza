import Antza.TSupergroups
import Antza.Transform

/-!
# The t-supergroups of a polar structure (`tOkP_complete`)

For a polar H (a direction every rotation of H fixes) the engine counts once the t-supergroups that differ by an
origin shift along that direction: shifting the origin by `τ` conjugates `{R|t}` to `{R | t + (R − I) τ}` and leaves H
itself unchanged, so both are embeddings of the same group G over the same H. Its list is complete only up to those
shifts. Here the shift is Lean's own: `τ = w / q` seventy-seconds, rational (`shiftOp`), allowed when it fixes every
operator of H modulo the lattice (`fixesPg`) and moves every operator of G to an operator in seventy-seconds; `tOkP`
checks that every t-supergroup Lean finds is, shifted by an allowed `τ`, one of the engine's.
-/

namespace Antza

/-- `(R − I) w`. -/
def rmI (R : M3) (w : V3) : V3 := V3.sub (R.app w) w

def dvdV (q : Int) (v : V3) : Bool := v.x % q == 0 && v.y % q == 0 && v.z % q == 0

def divV (q : Int) (v : V3) : V3 := ⟨v.x / q, v.y / q, v.z / q⟩

/-- The operator seen from an origin shifted by `τ = w / q` seventy-seconds: `{R | t + (R − I) τ}`. -/
def shiftOp (w : V3) (q : Int) (o : Op) : Op := ⟨o.r, (V3.add o.t (divV q (rmI o.r w))).red⟩

def shiftG (w : V3) (q : Int) (G : List Op) : List Op := G.map (shiftOp w q)

/-- The shift fixes every operator whose rotation is in `pg`: `(R − I) τ` a lattice vector for each. -/
def fixesPg (pg : List M3) (w : V3) (q : Int) : Bool :=
  pg.all fun R => let v := rmI R w; v.x % (72 * q) == 0 && v.y % (72 * q) == 0 && v.z % (72 * q) == 0

/-- For a rotation `R`, shifts in hundred-forty-fourths (`τ = s / 2`): each reachable change of the translation
(reduced) with one allowed shift giving it. Ordinary code: only a source of witnesses, each checked by `tOkP`. -/
def shiftTable (pg : List M3) (R : M3) : Std.HashMap V3 V3 :=
  (List.range 144).foldl (fun m (x : Nat) => (List.range 144).foldl (fun m (y : Nat) => (List.range 144).foldl (fun m (z : Nat) =>
    let s : V3 := ⟨(x : Int), (y : Int), (z : Int)⟩
    let v := rmI R s
    if dvdV 2 v && fixesPg pg s 2 then
      let d := (divV 2 v).red
      if m.contains d then m else m.insert d s
    else m) m) m) {}

/-- The exact shift taking `{R|t}` to `{R|t'}` when their intrinsic parts agree (order `m`, `S = Σ_{j<m} Rʲ`): with
`d = t' − t` corrected by the lattice vector `S d / m` so that `S v = 0`, `τ = (Σ_{j<m} j Rʲ v) / m`, since
`(R − I) Σ j Rʲ = m I − S`. Ordinary code: a witness, checked by `tOkP`. -/
def intrinsicShift (R : M3) (t t' : V3) : Option (V3 × Int) := do
  let m ← rorder R
  let d := V3.sub t' t
  let sd := tsum R d m
  let q : Int := 72 * m
  if dvdV q sd then
    let v := V3.sub d (V3.smul 72 (divV q sd))
    let w := ((List.range m).map (fun (j : Nat) => V3.smul (j : Int) ((rpow R j).app v))).foldl V3.add ⟨0, 0, 0⟩
    some (w, m)
  else none

/-- `e`, shifted by an allowed `τ`, is one of the engine's: candidate witnesses from one operator of `e` outside H's
point group (the intrinsic shift, then the table), each checked on every operator. -/
def matchShift (pg : List M3) (tbls : List (M3 × Std.HashMap V3 V3)) (rawT : List (List Op)) (e : List Op) : Bool :=
  match e.find? (fun g => !pg.contains g.r) with
  | some g => rawT.any fun L => match L.find? (·.r == g.r) with
    | some l =>
      let fromTable := match tbls.find? (·.1 == g.r) with
        | some (_, tbl) => (tbl.get? (V3.sub l.t g.t).red).map (fun s => (s, (2 : Int)))
        | none => none
      [intrinsicShift g.r g.t l.t, fromTable].any fun
        | some (w, q) => q > 0 && fixesPg pg w q && e.all (fun x => dvdV q (rmI x.r w)) && sameO L (shiftG w q e)
        | none => false
    | none => false
  | none => false

/-- The certificate for the t-supergroups of a polar structure: as `tOk` (H holding the identity and with one operator
per rotation among its checks), with each t-supergroup found matched to an engine's candidate up to an allowed shift,
and each engine's candidate among those found. -/
def tOkP (H : List Op) (holo : List M3) (rawT : List (List Op)) : Bool :=
  let pg := rotsOf H
  H.contains Op.one && decide (H.map (·.r)).Nodup && holo.all (fun x => pg.contains x || capOk (x :: pg)) &&
  match allSome (forK H pg) ((kList pg holo).filter (kGood pg holo)) with
  | some lists =>
    let found := lists.flatten
    -- the intrinsic shift first; tables only for the rotations of the groups it leaves unmatched
    let need := found.filter (fun e => !matchShift pg [] rawT e)
    let rots := (need.filterMap (fun e => (e.find? (fun g => !pg.contains g.r)).map (·.r))).eraseDups
    let tbls := rots.map (fun R => (R, shiftTable pg R))
    need.all (matchShift pg tbls rawT) && rawT.all (fun L => found.any (sameO L ·))
  | none => false

/-! ## What the shift is, and `tOkP_complete` -/

theorem dvdV_spec {q : Int} {v : V3} (h : dvdV q v = true) : v = V3.smul q (divV q v) := by
  obtain ⟨x, y, z⟩ := v
  simp only [dvdV, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hx, hy⟩, hz⟩ := h
  simp only [V3.smul, divV, V3.mk.injEq]
  exact ⟨(Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx)).symm, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hy)).symm,
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)).symm⟩

/-- An allowed shift fixes every operator of H: `(R − I) τ` is a lattice vector, which the reduction removes. -/
theorem shiftOp_fix {pg : List M3} {w : V3} {q : Int} (hq : q ≠ 0) (hf : fixesPg pg w q = true) {o : Op}
    (ho : o.r ∈ pg) (hred : o.reduced = true) : shiftOp w q o = o := by
  have h := List.all_eq_true.mp hf o.r ho
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hx, hy⟩, hz⟩ := h
  obtain ⟨r, ⟨t1, t2, t3⟩⟩ := o
  simp only [Op.reduced, Bool.and_eq_true, decide_eq_true_eq] at hred
  simp only at hx hy hz
  simp only [shiftOp, divV]
  generalize rmI r w = v at hx hy hz ⊢
  obtain ⟨v1, v2, v3⟩ := v
  simp only at hx hy hz ⊢
  obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hx
  obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hy
  obtain ⟨k3, hk3⟩ := Int.dvd_of_emod_eq_zero hz
  subst hk1 hk2 hk3
  have e : ∀ k : Int, 72 * q * k / q = 72 * k := fun k => by
    rw [show 72 * q * k = q * (72 * k) by grind]; exact Int.mul_ediv_cancel_left _ hq
  simp only [e, V3.add, V3.red, Op.mk.injEq, V3.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The shift respects products: on operators it moves to seventy-seconds, it is the conjugation by the translation
`τ`, so the shifted group of a group is a group, with the same rotations. -/
theorem shiftOp_mul {w : V3} {q : Int} (hq : q ≠ 0) {a b : Op} (ha : dvdV q (rmI a.r w) = true)
    (hb : dvdV q (rmI b.r w) = true) : shiftOp w q (a.mul b) = (shiftOp w q a).mul (shiftOp w q b) := by
  have ea := dvdV_spec ha
  have eb := dvdV_spec hb
  have hab : rmI (a.r.mul b.r) w = V3.smul q (V3.add (a.r.app (divV q (rmI b.r w))) (divV q (rmI a.r w))) := by
    have : rmI (a.r.mul b.r) w = V3.add (a.r.app (rmI b.r w)) (rmI a.r w) := by
      unfold rmI
      rw [M3.app_mul]
      generalize b.r.app w = u
      rw [M3.app_sub]
      obtain ⟨u1, u2, u3⟩ := u; obtain ⟨w1, w2, w3⟩ := w
      generalize a.r.app ⟨u1, u2, u3⟩ = au
      generalize a.r.app ⟨w1, w2, w3⟩ = aw
      obtain ⟨p1, p2, p3⟩ := au; obtain ⟨r1, r2, r3⟩ := aw
      simp only [V3.add, V3.sub, V3.mk.injEq]; omega
    rw [this]
    conv => lhs; rw [eb, ea]
    rw [M3.app_smul]
    generalize a.r.app (divV q (rmI b.r w)) = c
    generalize divV q (rmI a.r w) = d
    obtain ⟨c1, c2, c3⟩ := c; obtain ⟨d1, d2, d3⟩ := d
    simp only [V3.add, V3.smul, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
  have hdiv : divV q (rmI (a.r.mul b.r) w) = V3.add (a.r.app (divV q (rmI b.r w))) (divV q (rmI a.r w)) := by
    rw [hab]
    generalize V3.add (a.r.app (divV q (rmI b.r w))) (divV q (rmI a.r w)) = c
    obtain ⟨c1, c2, c3⟩ := c
    simp only [divV, V3.smul, V3.mk.injEq]
    exact ⟨Int.mul_ediv_cancel_left _ hq, Int.mul_ediv_cancel_left _ hq, Int.mul_ediv_cancel_left _ hq⟩
  simp only [shiftOp, Op.mul, Op.mk.injEq, true_and]
  rw [hdiv]
  generalize divV q (rmI b.r w) = u
  generalize divV q (rmI a.r w) = u'
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨ax, ay, az⟩⟩ := a
  obtain ⟨br, ⟨bx, by_, bz⟩⟩ := b
  obtain ⟨u1, u2, u3⟩ := u; obtain ⟨v1, v2, v3⟩ := u'
  simp only [M3.app, V3.add, V3.red, V3.mk.injEq, Op.emod_lin, Int.add_emod_emod, Int.emod_add_emod]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> grind

theorem mem_shiftG {w : V3} {q : Int} {G : List Op} {x : Op} : x ∈ shiftG w q G ↔ ∃ y ∈ G, shiftOp w q y = x := by
  simp [shiftG]

theorem matchShift_sound {pg : List M3} {tbls : List (M3 × Std.HashMap V3 V3)} {rawT : List (List Op)} {e : List Op}
    (h : matchShift pg tbls rawT e = true) :
    ∃ L ∈ rawT, ∃ w q, 0 < q ∧ fixesPg pg w q = true ∧ (∀ x ∈ e, dvdV q (rmI x.r w) = true) ∧
      ∀ x, x ∈ L ↔ x ∈ shiftG w q e := by
  unfold matchShift at h
  split at h
  · simp only [List.any_eq_true] at h
    obtain ⟨L, hL, hm⟩ := h
    split at hm
    · simp only [List.any_eq_true] at hm
      obtain ⟨c, _, hc⟩ := hm
      rcases c with _ | ⟨w, q⟩
      · simp at hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨⟨⟨hq, hf⟩, hd⟩, hs⟩ := hc
        exact ⟨L, hL, w, q, hq, hf, hd, sameO_iff.mp hs⟩
    · simp at hm
  · simp at h

/-- `tOkP_complete`: the t-supergroups of a polar structure are complete up to an origin shift. When `tOkP` accepts, every
t-supergroup G of H whose rotations are among those given (the hypotheses of `tOk_complete`) is, shifted by some `τ = w / q`, one
of the engine's candidates; the shift fixes every operator of H (`shiftOp_fix`) and moves every operator of G to an
operator in seventy-seconds, where it respects products (`shiftOp_mul`): G and the candidate are the same group over the
same H, seen from two origins. As there, G's one operator per rotation is not assumed but follows from acceptance and
G keeping H's translations (`rot_nodup_of_keeps`). -/
theorem tOkP_complete {H : List Op} {holo : List M3} {rawT : List (List Op)} (h : tOkP H holo rawT = true)
    {G : List Op} (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (h1 : Op.one ∈ G) (hnd : G.Nodup)
    (hkeep : ∀ a ∈ G, ∀ b ∈ G, a.r = b.r → ∃ t ∈ H, t.r = M3.one ∧ a = t.mul b) (hG48 : G.length ≤ 48)
    (hred : ∀ x ∈ G, x.reduced = true) (hH : ∀ x ∈ H, x ∈ G)
    (hholo : ∀ x ∈ G, x.r ∈ holo) (hnew : ∃ x ∈ G, x.r ∉ rotsOf H)
    (hmax : ∀ K' : List M3, M3.one ∈ K' → (∀ a ∈ K', ∀ b ∈ K', a.mul b ∈ K') → (∀ k ∈ rotsOf H, k ∈ K') →
      (∀ k ∈ K', ∃ x ∈ G, x.r = k) → (∀ k ∈ K', k ∈ rotsOf H) ∨ (∀ x ∈ G, x.r ∈ K')) :
    ∃ L ∈ rawT, ∃ w q, 0 < q ∧ fixesPg (rotsOf H) w q = true ∧ (∀ x ∈ G, dvdV q (rmI x.r w) = true) ∧
      ∀ x, x ∈ L ↔ x ∈ shiftG w q G := by
  simp only [tOkP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hone, hHrot⟩, hclos⟩, hmain⟩ := h
  have hrot := rot_nodup_of_keeps (by simpa using hone) (by simpa using hHrot) hnd hred hkeep
  split at hmain
  · rename_i lists hlists
    simp only [Bool.and_eq_true, List.all_eq_true] at hmain
    obtain ⟨hneed, _⟩ := hmain
    obtain ⟨e, hein, heqG⟩ := tFound_complete hclos hlists hc h1 hnd hrot hG48 hred hH hholo hnew hmax
    -- matched without a table, or among those that needed one
    have hm : ∃ tb : List (M3 × Std.HashMap V3 V3), matchShift (rotsOf H) tb rawT e = true := by
      by_cases h0 : matchShift (rotsOf H) [] rawT e = true
      · exact ⟨[], h0⟩
      · exact ⟨_, hneed e (List.mem_filter.mpr ⟨hein, by simpa using h0⟩)⟩
    obtain ⟨tb, hm⟩ := hm
    obtain ⟨L, hL, w, q, hq, hf, hd, hs⟩ := matchShift_sound hm
    refine ⟨L, hL, w, q, hq, hf, fun x hx => hd x ((heqG x).mpr hx), fun x => (hs x).trans ?_⟩
    simp only [mem_shiftG]
    exact ⟨fun ⟨y, hy, hyx⟩ => ⟨y, (heqG y).mp hy, hyx⟩, fun ⟨y, hy, hyx⟩ => ⟨y, (heqG y).mpr hy, hyx⟩⟩
  · simp at hmain

end Antza
