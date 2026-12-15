import Antza.Polar
import Antza.Primitive
import Antza.Generate

/-!
# A structure given in a centred cell (N130, D49, hole H2)

`tOk`, `tOkP` and `kOk` speak of lists modulo the ℤ³ of a primitive basis of H's lattice, where H has one operator per
rotation; since L265 `tOk` and `tOkP` refuse an H that repeats a rotation. Here an H given in any cell (a centred one
included: its centrings are operators `{1|c}` with `c ≠ 0` modulo ℤ³) is checked instead of refused:

* `centsOf H`: H's pure translations. H's lattice L is spanned by ℤ³ and them; `latticeOk M (centsOf H)` certifies
  `M = 72 P` with `P` a basis of L (`latticeOk_sound`, DOM-1).
* `primTr M = (M / 72, 0)`: the change of basis to P, origin unchanged. Every operator whose rotation keeps L has a
  conjugate in seventy-seconds of P (`conjOp_prim_some`): ℤ³ ⊆ L makes the translation part exact.
* `conjL M L`: a list written in P, modulo P's ℤ³ (that is, modulo L), each operator once. Conjugation is a
  homomorphism there (`conjOp_prim_mul`: the lattice vectors the reduction drops are carried into L), and two
  operators have the same conjugate exactly when they differ by a pure translation of H (`conjOp_prim_inj`,
  `span_mem`), so a list closed under the product and holding H is the whole preimage of its conjugate
  (`conjL_preimage`): nothing is lost by the change of basis, either way.
* `rot_keeps`: a group G that holds H and keeps H's translations (`hkeep`) has its rotations keeping L, so it has a
  conjugate.
* `tOkC`, `tOkPC`, `kOkC`: the base checks (`primBase`: the basis certified, H a group, every candidate a list of
  reduced operators closed under the product, holding H, with a conjugate) and then `tOk`, `tOkP`, `kOk`, unchanged,
  on H, the rotations given and the candidates written in P.
* `tOkC_complete` (and `tOkPC_complete`): the transfer. Every t-supergroup G of H in the user's cell whose rotations
  are among those given (the hypotheses of `tOk_complete`, written in that cell, with at most 48 rotations) is, as a
  set, one of the candidates in the user's cell. For a polar H the match is up to an origin shift, stated in P.
* `kOkC_complete`, `kOkC_sound`: the k-supergroups are enumerated in P, where the grid of 1/n holds every superlattice
  of index n of L (in the user's cell it need not: an F-centred lattice has superlattices of index 2 with quarter
  translations); each candidate in the user's cell is exactly the preimage of H·T written in P.
-/

namespace Antza

/-- The change of basis to `P = M / 72`, the origin unchanged. -/
def primTr (M : M3) : Tr := ⟨M, 72, ⟨0, 0, 0⟩⟩

/-- H's pure translations: the translations of its operators with the identity rotation (0 and the centrings). -/
def centsOf (H : List Op) : List V3 := (H.filter (fun o => o.r == M3.one)).map (·.t)

/-- Each operator once (through a hash set). -/
def dedupO (l : List Op) : List Op := (Std.HashSet.ofList l).toList

theorem mem_dedupO {l : List Op} {x : Op} : x ∈ dedupO l ↔ x ∈ l := by
  simp only [dedupO, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]

theorem dedupO_nodup (l : List Op) : (dedupO l).Nodup := by
  unfold dedupO
  exact (Std.HashSet.distinct_toList).imp fun h hab => by simp [hab] at h

/-- A list written in the basis `P = M / 72`: every operator conjugated (those without a conjugate dropped), modulo
P's ℤ³, each once. -/
def conjL (M : M3) (L : List Op) : List Op := dedupO (L.filterMap (conjOp (primTr M)))

theorem mem_conjL {M : M3} {L : List Op} {x' : Op} :
    x' ∈ conjL M L ↔ ∃ x ∈ L, conjOp (primTr M) x = some x' := by
  simp only [conjL, mem_dedupO, List.mem_filterMap]

/-! ## The change of basis to a basis of H's lattice -/

theorem tnum_prim (M W : M3) (w : V3) : tnum M 72 ⟨0, 0, 0⟩ W w = V3.smul 72 (M.adj.app w) := by
  unfold tnum
  obtain ⟨x, y, z⟩ := w
  simp only [V3.smul, M3.app, V3.add, V3.sub, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- 72 ℤ³ lies in 72 L. -/
theorem span72 (cents : List V3) (v : V3) : Span (latticeGens cents) (V3.smul 72 v) := by
  have e1 : Span (latticeGens cents) ⟨72, 0, 0⟩ := Span.gen (by simp [latticeGens])
  have e2 : Span (latticeGens cents) ⟨0, 72, 0⟩ := Span.gen (by simp [latticeGens])
  have e3 : Span (latticeGens cents) ⟨0, 0, 72⟩ := Span.gen (by simp [latticeGens])
  have hv : V3.smul 72 v = V3.add (V3.add (V3.smul v.x ⟨72, 0, 0⟩) (V3.smul v.y ⟨0, 72, 0⟩)) (V3.smul v.z ⟨0, 0, 72⟩) := by
    obtain ⟨x, y, z⟩ := v
    simp only [V3.smul, V3.add, V3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  rw [hv]
  exact Span.add (Span.add (e1.smul _) (e2.smul _)) (e3.smul _)

theorem z3_in {M : M3} {cents : List V3} (hL : latticeOk M cents = true) (v : V3) :
    ∃ w, V3.smul 72 v = M.app w :=
  (latticeOk_sound hL _).mp (span72 cents v)

theorem adj_app_app (M : M3) (w : V3) : M.adj.app (M.app w) = V3.smul M.det w := by
  rw [← M3.app_mul, M3.adj_mul, M3.smul_app, M3.one_app]

theorem app_adj_app (M : M3) (w : V3) : M.app (M.adj.app w) = V3.smul M.det w := by
  rw [← M3.app_mul, M3.mul_adj, M3.smul_app, M3.one_app]

/-- An operator whose rotation keeps L has a conjugate in P: ℤ³ ⊆ L makes the translation exact. -/
theorem conjOp_prim_some {M : M3} {cents : List V3} (hL : latticeOk M cents = true) {g : Op} {X : M3}
    (hX : M3.divExact ((M.adj.mul g.r).mul M) M.det = some X) : ∃ x, conjOp (primTr M) g = some x := by
  have hD := latticeOk_det hL
  obtain ⟨w, hw⟩ := z3_in hL g.t
  refine ⟨_, conjOp_of (q := primTr M) (X := X) (y := w) hD (divExact_some hX).2 ?_⟩
  show V3.smul M.det w = tnum M 72 ⟨0, 0, 0⟩ g.r g.t
  rw [tnum_prim, ← M3.app_smul, hw, adj_app_app]

theorem conjOp_prim_r {M : M3} {g x : Op} (h : conjOp (primTr M) g = some x) :
    M3.divExact ((M.adj.mul g.r).mul M) M.det = some x.r := by
  obtain ⟨hD, hX, _⟩ := conjOp_spec h
  exact divExact_of hD hX

theorem conjOp_prim_reduced {M : M3} {g x : Op} (h : conjOp (primTr M) g = some x) : x.reduced = true := by
  obtain ⟨_, _, y, _, ht⟩ := conjOp_spec h
  obtain ⟨xr, xt⟩ := x
  simp only at ht
  subst ht
  simp [Op.reduced, V3.red, Int.emod_nonneg, Int.emod_lt_of_pos]

/-- Conjugation by `M` cancels: `adj M · R · M = adj M · S · M` with det M ≠ 0 gives `R = S`. -/
theorem conj_cancel {m R S : M3} (hD : m.det ≠ 0) (h : (m.adj.mul R).mul m = (m.adj.mul S).mul m) : R = S := by
  have e : ∀ R : M3, (m.mul ((m.adj.mul R).mul m)).mul m.adj = M3.smul m.det (M3.smul m.det R) := by
    intro R
    calc (m.mul ((m.adj.mul R).mul m)).mul m.adj = ((m.mul m.adj).mul R).mul (m.mul m.adj) := by
          simp only [M3.mul_assoc]
      _ = M3.smul m.det (M3.smul m.det R) := by
          rw [M3.mul_adj, M3.smul_mul, M3.one_mul, M3.mul_smul, M3.mul_one]
  have := e R
  rw [h, e S] at this
  exact M3.smul_cancel hD (M3.smul_cancel hD this).symm

theorem conjOp_prim_rot {M : M3} {a b a' b' : Op} (ha : conjOp (primTr M) a = some a')
    (hb : conjOp (primTr M) b = some b') (hr : a'.r = b'.r) : a.r = b.r := by
  obtain ⟨hD, hXa, _⟩ := conjOp_spec ha
  obtain ⟨_, hXb, _⟩ := conjOp_spec hb
  have hXa' : (M.adj.mul a.r).mul M = M3.smul M.det a'.r := hXa
  have hXb' : (M.adj.mul b.r).mul M = M3.smul M.det b'.r := hXb
  exact conj_cancel (m := M) hD (by rw [hXa', hXb', hr])

theorem conjOp_prim_one_r {M : M3} {g x : Op} (h : conjOp (primTr M) g = some x) (hg : g.r = M3.one) :
    x.r = M3.one := by
  obtain ⟨hD, hX, _⟩ := conjOp_spec h
  rw [hg, conj_one_mat] at hX
  exact (M3.smul_cancel hD hX).symm

theorem comb_smul72 (k a b c : V3) :
    comb k (V3.smul 72 a) (V3.smul 72 b) (V3.smul 72 c) = V3.smul 72 (comb k a b c) := by
  obtain ⟨k1, k2, k3⟩ := k; obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b; obtain ⟨c1, c2, c3⟩ := c
  simp only [comb, V3.smul, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The conjugate of a lattice vector `72 eᵢ` of the user's cell, scaled by det M: `72 · wᵢ` with `72 eᵢ = M wᵢ`. -/
theorem unit_prim {M : M3} {cents : List V3} (hL : latticeOk M cents = true) (e : V3) :
    ∃ z, V3.smul M.det z = V3.smul 72 (M.adj.app (V3.smul 72 e)) ∧ ∃ w, z = V3.smul 72 w := by
  obtain ⟨w, hw⟩ := z3_in hL e
  refine ⟨V3.smul 72 w, ?_, w, rfl⟩
  rw [hw, adj_app_app]
  obtain ⟨x, y, z⟩ := w
  simp only [V3.smul, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `conjOp_prim_mul`: in the basis of L, conjugation is a homomorphism of the lists modulo P's ℤ³: the lattice
vectors of the user's cell that the reduction drops are carried into L, which the reduction in P drops. -/
theorem conjOp_prim_mul {M : M3} {cents : List V3} (hL : latticeOk M cents = true) {a b a' b' : Op}
    (ha : conjOp (primTr M) a = some a') (hb : conjOp (primTr M) b = some b') :
    conjOp (primTr M) (a.mul b) = some (a'.mul b') := by
  obtain ⟨z₁, hz₁, w₁, rfl⟩ := unit_prim hL ⟨1, 0, 0⟩
  obtain ⟨z₂, hz₂, w₂, rfl⟩ := unit_prim hL ⟨0, 1, 0⟩
  obtain ⟨z₃, hz₃, w₃, rfl⟩ := unit_prim hL ⟨0, 0, 1⟩
  have e1 : V3.smul 72 (⟨1, 0, 0⟩ : V3) = ⟨72, 0, 0⟩ := by simp [V3.smul]
  have e2 : V3.smul 72 (⟨0, 1, 0⟩ : V3) = ⟨0, 72, 0⟩ := by simp [V3.smul]
  have e3 : V3.smul 72 (⟨0, 0, 1⟩ : V3) = ⟨0, 0, 72⟩ := by simp [V3.smul]
  rw [e1] at hz₁; rw [e2] at hz₂; rw [e3] at hz₃
  obtain ⟨y₁, y₂, k, hxt, hyt, he⟩ := conjOp_mul (q := primTr M) ha hb hz₁ hz₂ hz₃
  rw [he, comb_smul72]
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩, a't⟩ := a'
  obtain ⟨b'r, b't⟩ := b'
  simp only at hxt hyt
  subst hxt hyt
  generalize comb k w₁ w₂ w₃ = C
  obtain ⟨c1, c2, c3⟩ := C
  obtain ⟨u1, u2, u3⟩ := y₁; obtain ⟨v1, v2, v3⟩ := y₂
  simp only [Op.mul, Option.some.injEq, Op.mk.injEq, true_and]
  simp only [M3.app, V3.add, V3.sub, V3.smul, V3.red, V3.mk.injEq, Op.emod_lin, Int.add_emod_emod]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## What is lost modulo L: exactly H's pure translations -/

/-- Every vector of 72 L, reduced modulo 1, is a pure translation of H (H a group). -/
theorem span_mem {H : List Op} (hH : IsGroupList H) {v : V3} (hv : Span (latticeGens (centsOf H)) v) :
    (⟨M3.one, v.red⟩ : Op) ∈ H := by
  have one' : (⟨M3.one, (⟨0, 0, 0⟩ : V3).red⟩ : Op) = Op.one := by simp [V3.red, Op.one]
  induction hv with
  | zero => rw [one']; exact hH.one_mem
  | gen hg =>
    rename_i g
    simp only [latticeGens, List.mem_cons] at hg
    rcases hg with rfl | rfl | rfl | hc
    · have : (⟨M3.one, (⟨72, 0, 0⟩ : V3).red⟩ : Op) = Op.one := by simp [V3.red, Op.one]
      rw [this]; exact hH.one_mem
    · have : (⟨M3.one, (⟨0, 72, 0⟩ : V3).red⟩ : Op) = Op.one := by simp [V3.red, Op.one]
      rw [this]; exact hH.one_mem
    · have : (⟨M3.one, (⟨0, 0, 72⟩ : V3).red⟩ : Op) = Op.one := by simp [V3.red, Op.one]
      rw [this]; exact hH.one_mem
    · simp only [centsOf, List.mem_map, List.mem_filter, beq_iff_eq] at hc
      obtain ⟨o, ⟨ho, hor⟩, rfl⟩ := hc
      have hr := hH.reduced o ho
      obtain ⟨or_, ⟨ox, oy, oz⟩⟩ := o
      simp only at hor
      subst hor
      simp only [Op.reduced, Bool.and_eq_true, decide_eq_true_eq] at hr
      have : (⟨M3.one, (⟨ox, oy, oz⟩ : V3).red⟩ : Op) = ⟨M3.one, ⟨ox, oy, oz⟩⟩ := by
        simp only [V3.red, Op.mk.injEq, V3.mk.injEq, true_and]; refine ⟨?_, ?_, ?_⟩ <;> omega
      rw [this]; exact ho
  | add _ _ ihu ihv =>
    rename_i u v _ _
    have e : (⟨M3.one, u.red⟩ : Op).mul ⟨M3.one, v.red⟩ = ⟨M3.one, (V3.add u v).red⟩ := by
      obtain ⟨u1, u2, u3⟩ := u; obtain ⟨v1, v2, v3⟩ := v
      simp only [Op.mul, M3.one_mul, M3.one_app, V3.add, V3.red, Op.mk.injEq, V3.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [← e]; exact hH.mul_mem _ ihu _ ihv
  | sub _ _ ihu ihv =>
    rename_i u v _ _
    have hn := tpow hH ihv (-1)
    have e : (⟨M3.one, u.red⟩ : Op).mul ⟨M3.one, (V3.smul (-1) v).red⟩ = ⟨M3.one, (V3.sub u v).red⟩ := by
      obtain ⟨u1, u2, u3⟩ := u; obtain ⟨v1, v2, v3⟩ := v
      simp only [Op.mul, M3.one_mul, M3.one_app, V3.add, V3.sub, V3.smul, V3.red, Op.mk.injEq, V3.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [← e]; exact hH.mul_mem _ ihu _ hn

/-- `conjOp_prim_inj`: two operators with the same conjugate in P differ by a pure translation of H. -/
theorem conjOp_prim_inj {M : M3} {H : List Op} (hL : latticeOk M (centsOf H) = true) (hH : IsGroupList H)
    {x y z : Op} (hx : conjOp (primTr M) x = some z) (hy : conjOp (primTr M) y = some z) (hxr : x.reduced = true) :
    ∃ t ∈ H, t.r = M3.one ∧ x = t.mul y := by
  have hr := conjOp_prim_rot hx hy rfl
  obtain ⟨hD, _, y₁, hy₁, hz₁⟩ := conjOp_spec hx
  obtain ⟨_, _, y₂, hy₂, hz₂⟩ := conjOp_spec hy
  simp only [show (primTr M).m = M from rfl, show (primTr M).d = 72 from rfl, show (primTr M).u = ⟨0, 0, 0⟩ from rfl,
    tnum_prim] at hy₁ hy₂ hD
  -- y₁ ≡ y₂ modulo 72: y₁ − y₂ = 72 k
  have hred : y₁.red = y₂.red := hz₁.symm.trans hz₂
  let k : V3 := ⟨(y₁.x - y₂.x) / 72, (y₁.y - y₂.y) / 72, (y₁.z - y₂.z) / 72⟩
  have hk : V3.sub y₁ y₂ = V3.smul 72 k := by
    obtain ⟨a1, a2, a3⟩ := y₁; obtain ⟨b1, b2, b3⟩ := y₂
    simp only [V3.red, V3.mk.injEq] at hred
    simp only [V3.sub, V3.smul, k, V3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  -- D k = adj M (x.t − y.t), so x.t − y.t = M k
  let d := V3.sub x.t y.t
  have h1 : V3.smul 72 (V3.smul M.det k) = V3.smul 72 (M.adj.app d) := by
    have : V3.smul M.det (V3.sub y₁ y₂) = V3.smul 72 (M.adj.app d) := by
      have e : V3.smul M.det (V3.sub y₁ y₂) = V3.sub (V3.smul M.det y₁) (V3.smul M.det y₂) := by
        obtain ⟨a1, a2, a3⟩ := y₁; obtain ⟨b1, b2, b3⟩ := y₂
        simp only [V3.smul, V3.sub, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
      rw [e, hy₁, hy₂, M3.app_sub]
      generalize M.adj.app x.t = p; generalize M.adj.app y.t = s
      obtain ⟨p1, p2, p3⟩ := p; obtain ⟨s1, s2, s3⟩ := s
      simp only [V3.smul, V3.sub, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
    rw [← this, hk]
    obtain ⟨k1, k2, k3⟩ := k
    simp only [V3.smul, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
  have h2 : V3.smul M.det k = M.adj.app d := V3.smul_cancel (by decide) h1
  have h3 : V3.smul M.det (M.app k) = V3.smul M.det d := by
    rw [← M3.app_smul, h2, app_adj_app]
  have hdM : d = M.app k := (V3.smul_cancel hD h3).symm
  have hspan : Span (latticeGens (centsOf H)) d := (latticeOk_sound hL d).mpr ⟨k, hdM⟩
  refine ⟨_, span_mem hH hspan, rfl, ?_⟩
  obtain ⟨xr, ⟨x1, x2, x3⟩⟩ := x
  obtain ⟨yr, ⟨v1, v2, v3⟩⟩ := y
  simp only at hr
  subst hr
  simp only [Op.reduced, Bool.and_eq_true, decide_eq_true_eq] at hxr
  simp only [d, Op.mul, M3.one_mul, M3.one_app, V3.add, V3.sub, V3.red, Op.mk.injEq, V3.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## A t-supergroup's rotations keep H's lattice -/

theorem span_map {gens : List V3} {R : M3} (hg : ∀ g ∈ gens, Span gens (R.app g)) :
    ∀ {v : V3}, Span gens v → Span gens (R.app v) := by
  intro v hv
  induction hv with
  | zero =>
    have : R.app ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by simp [M3.app]
    rw [this]; exact Span.zero
  | gen h => exact hg _ h
  | add _ _ ihu ihv => rw [M3.app_add]; exact Span.add ihu ihv
  | sub _ _ ihu ihv => rw [M3.app_sub]; exact Span.sub ihu ihv

theorem mul_of_cols {R M : M3} {w₁ w₂ w₃ : V3} (h₁ : R.app M.col1 = M.app w₁) (h₂ : R.app M.col2 = M.app w₂)
    (h₃ : R.app M.col3 = M.app w₃) :
    R.mul M = M.mul ⟨w₁.x, w₂.x, w₃.x, w₁.y, w₂.y, w₃.y, w₁.z, w₂.z, w₃.z⟩ := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := R
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := M
  obtain ⟨a1, a2, a3⟩ := w₁; obtain ⟨b1, b2, b3⟩ := w₂; obtain ⟨c1, c2, c3⟩ := w₃
  simp only [M3.app, M3.col1, M3.col2, M3.col3, V3.mk.injEq] at h₁ h₂ h₃
  simp only [M3.mul, M3.mk.injEq]
  obtain ⟨h11, h12, h13⟩ := h₁; obtain ⟨h21, h22, h23⟩ := h₂; obtain ⟨h31, h32, h33⟩ := h₃
  exact ⟨h11, h21, h31, h12, h22, h32, h13, h23, h33⟩

theorem col_app (M : M3) : M.col1 = M.app ⟨1, 0, 0⟩ ∧ M.col2 = M.app ⟨0, 1, 0⟩ ∧ M.col3 = M.app ⟨0, 0, 1⟩ := by
  simp only [M3.col1, M3.col2, M3.col3, M3.app, V3.mk.injEq]; omega

/-- `rot_keeps`: a list G closed under the product, holding H and keeping H's translations has every rotation
keeping H's lattice L: conjugating a pure translation of H by an operator of G gives one of G with the identity
rotation, hence (`hkeep`) one of H. So every operator of G has a conjugate in P. -/
theorem rot_keeps {M : M3} {H G : List Op} (hL : latticeOk M (centsOf H) = true)
    (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (hH : ∀ x ∈ H, x ∈ G)
    (hkeep : ∀ a ∈ G, ∀ b ∈ G, a.r = b.r → ∃ t ∈ H, t.r = M3.one ∧ a = t.mul b) {x : Op} (hx : x ∈ G) :
    keptBy M x.r = true := by
  have hD := latticeOk_det hL
  have hgen : ∀ g ∈ latticeGens (centsOf H), Span (latticeGens (centsOf H)) (x.r.app g) := by
    intro g hg
    simp only [latticeGens, List.mem_cons] at hg
    rcases hg with rfl | rfl | rfl | hcen
    · have : x.r.app ⟨72, 0, 0⟩ = V3.smul 72 (x.r.app ⟨1, 0, 0⟩) := by
        rw [← M3.app_smul]; simp [V3.smul]
      rw [this]; exact span72 _ _
    · have : x.r.app ⟨0, 72, 0⟩ = V3.smul 72 (x.r.app ⟨0, 1, 0⟩) := by
        rw [← M3.app_smul]; simp [V3.smul]
      rw [this]; exact span72 _ _
    · have : x.r.app ⟨0, 0, 72⟩ = V3.smul 72 (x.r.app ⟨0, 0, 1⟩) := by
        rw [← M3.app_smul]; simp [V3.smul]
      rw [this]; exact span72 _ _
    · obtain ⟨o, ⟨ho, hor⟩, rfl⟩ : ∃ o, (o ∈ H ∧ o.r = M3.one) ∧ o.t = g := by
        simp only [centsOf, List.mem_map, List.mem_filter, beq_iff_eq] at hcen; exact hcen
      have hxo : (x.mul o).r = x.r := by simp only [Op.mul, hor, M3.mul_one]
      obtain ⟨t, ht, htr, he⟩ := hkeep _ (hc x hx o (hH o ho)) x hx hxo
      have htc : t.t ∈ centsOf H := by
        simp only [centsOf, List.mem_map, List.mem_filter, beq_iff_eq]; exact ⟨t, ⟨ht, htr⟩, rfl⟩
      -- x·o = t·x: the translations give R c ≡ t.t modulo 72
      have hts := congrArg Op.t he
      simp only [Op.mul, htr, M3.one_app] at hts
      generalize x.r.app o.t = a at hts ⊢
      generalize t.t = tt at hts htc
      generalize x.t = u at hts
      obtain ⟨a1, a2, a3⟩ := a; obtain ⟨t1, t2, t3⟩ := tt; obtain ⟨u1, u2, u3⟩ := u
      simp only [V3.add, V3.red, V3.mk.injEq] at hts
      have hv : (⟨a1, a2, a3⟩ : V3) = V3.add ⟨t1, t2, t3⟩ (V3.smul 72 ⟨(a1 - t1) / 72, (a2 - t2) / 72, (a3 - t3) / 72⟩) := by
        simp only [V3.add, V3.smul, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
      rw [hv]
      exact Span.add (Span.gen (by simp [latticeGens, htc])) (span72 _ _)
  have hcol : ∀ v, (∃ w, v = M.app w) → ∃ w', x.r.app v = M.app w' := by
    intro v hv
    exact (latticeOk_sound hL _).mp (span_map hgen ((latticeOk_sound hL v).mpr hv))
  obtain ⟨c1, c2, c3⟩ := col_app M
  obtain ⟨w₁, h₁⟩ := hcol _ ⟨_, c1⟩
  obtain ⟨w₂, h₂⟩ := hcol _ ⟨_, c2⟩
  obtain ⟨w₃, h₃⟩ := hcol _ ⟨_, c3⟩
  exact (keptBy_iff hD).mpr ⟨_, mul_of_cols h₁ h₂ h₃⟩

theorem conjOp_of_keeps {M : M3} {cents : List V3} (hL : latticeOk M cents = true) {g : Op}
    (hk : keptBy M g.r = true) : ∃ x, conjOp (primTr M) g = some x := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hk
  exact conjOp_prim_some hL hX

/-! ## Saturated lists: the preimage of their conjugate -/

/-- A list `L` closed under the product, holding H: every reduced operator with the conjugate of one of `L`'s is
in `L`. -/
theorem mem_of_conj {M : M3} {H L : List Op} (hL : latticeOk M (centsOf H) = true) (hH : IsGroupList H)
    (hc : ∀ a ∈ L, ∀ b ∈ L, a.mul b ∈ L) (hHL : ∀ x ∈ H, x ∈ L) {x y z : Op} (hy : y ∈ L)
    (hxz : conjOp (primTr M) x = some z) (hyz : conjOp (primTr M) y = some z) (hxr : x.reduced = true) : x ∈ L := by
  obtain ⟨t, ht, _, rfl⟩ := conjOp_prim_inj hL hH hxz hyz hxr
  exact hc t (hHL t ht) y hy

/-- `conjL_preimage`: a list of reduced operators closed under the product, holding H, each with a conjugate, is
exactly the set of reduced operators whose conjugate is in its conjugate list: nothing is lost by the change of
basis. -/
theorem conjL_preimage {M : M3} {H L : List Op} (hL : latticeOk M (centsOf H) = true) (hH : IsGroupList H)
    (hc : ∀ a ∈ L, ∀ b ∈ L, a.mul b ∈ L) (hHL : ∀ x ∈ H, x ∈ L)
    (hconj : ∀ x ∈ L, ∃ x', conjOp (primTr M) x = some x') :
    ∀ x : Op, x.reduced = true → (x ∈ L ↔ ∃ x' ∈ conjL M L, conjOp (primTr M) x = some x') := by
  intro x hxr
  constructor
  · intro hx
    obtain ⟨x', hx'⟩ := hconj x hx
    exact ⟨x', mem_conjL.mpr ⟨x, hx, hx'⟩, hx'⟩
  · rintro ⟨x', hx', hxc⟩
    obtain ⟨y, hy, hyc⟩ := mem_conjL.mp hx'
    exact mem_of_conj hL hH hc hHL hy hxc hyc hxr

/-- Two saturated lists with the same conjugate list are the same set. -/
theorem sat_eq {M : M3} {H L G : List Op} (hL : latticeOk M (centsOf H) = true) (hH : IsGroupList H)
    (hLc : ∀ a ∈ L, ∀ b ∈ L, a.mul b ∈ L) (hHL : ∀ x ∈ H, x ∈ L) (hLr : ∀ x ∈ L, x.reduced = true)
    (hLconj : ∀ x ∈ L, ∃ x', conjOp (primTr M) x = some x')
    (hGc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (hHG : ∀ x ∈ H, x ∈ G) (hGr : ∀ x ∈ G, x.reduced = true)
    (hGconj : ∀ x ∈ G, ∃ x', conjOp (primTr M) x = some x')
    (hset : ∀ x', x' ∈ conjL M L ↔ x' ∈ conjL M G) : ∀ x, x ∈ L ↔ x ∈ G := by
  intro x
  constructor
  · intro hx
    exact ((conjL_preimage hL hH hGc hHG hGconj x (hLr x hx)).mpr
      (let ⟨x', hx', hc⟩ := (conjL_preimage hL hH hLc hHL hLconj x (hLr x hx)).mp hx; ⟨x', (hset x').mp hx', hc⟩))
  · intro hx
    exact ((conjL_preimage hL hH hLc hHL hLconj x (hGr x hx)).mpr
      (let ⟨x', hx', hc⟩ := (conjL_preimage hL hH hGc hHG hGconj x (hGr x hx)).mp hx; ⟨x', (hset x').mpr hx', hc⟩))

/-! ## The checks in the primitive basis, and the transfer -/

/-- The part common to the three checks: `M` a basis of 72 L (`latticeOk`), H a group (`groupOk`), each operator of H
with a conjugate, and every candidate a list of reduced operators closed under the product, holding H, each operator
with a conjugate. -/
def primBase (M : M3) (H : List Op) (cands : List (List Op)) : Bool :=
  latticeOk M (centsOf H) && groupOk H && H.all (fun x => (conjOp (primTr M) x).isSome) &&
  cands.all (fun L => closed L && L.all Op.reduced && H.all (L.contains ·) &&
    L.all (fun x => (conjOp (primTr M) x).isSome))

theorem primBase_sound {M : M3} {H : List Op} {cands : List (List Op)} (h : primBase M H cands = true) :
    latticeOk M (centsOf H) = true ∧ IsGroupList H ∧ (∀ x ∈ H, ∃ x', conjOp (primTr M) x = some x') ∧
    ∀ L ∈ cands, (∀ a ∈ L, ∀ b ∈ L, a.mul b ∈ L) ∧ (∀ x ∈ L, x.reduced = true) ∧ (∀ x ∈ H, x ∈ L) ∧
      (∀ x ∈ L, ∃ x', conjOp (primTr M) x = some x') := by
  simp only [primBase, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hL, hg⟩, hH⟩, hc⟩ := h
  refine ⟨hL, groupOk_isGroupList hg, fun x hx => Option.isSome_iff_exists.mp (hH x hx), fun L hLc => ?_⟩
  obtain ⟨⟨⟨hcl, hr⟩, hHL⟩, hcj⟩ := hc L hLc
  exact ⟨closed_iff.mp hcl, hr, hHL, fun x hx => Option.isSome_iff_exists.mp (hcj x hx)⟩

/-- The rotation part of the conjugation by P (any matrix where it is not integral). -/
def primRotOf (M R : M3) : M3 := (M3.divExact ((M.adj.mul R).mul M) M.det).getD M3.one

theorem primRotOf_eq {M : M3} {g x : Op} (h : conjOp (primTr M) g = some x) : primRotOf M g.r = x.r := by
  simp [primRotOf, conjOp_prim_r h]

/-- The hypotheses of `tOk_complete`, carried from a group G given in the user's cell to its conjugate list in P
(given that H, written in P, holds the identity and has one operator per rotation, which `tOk` and `tOkP` check). -/
theorem prim_hyps {M : M3} {H G : List Op} {holo : List M3}
    (hL : latticeOk M (centsOf H) = true)
    (hHp1 : Op.one ∈ conjL M H) (hHprot : ((conjL M H).map (·.r)).Nodup)
    (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (h1 : Op.one ∈ G)
    (hkeep : ∀ a ∈ G, ∀ b ∈ G, a.r = b.r → ∃ t ∈ H, t.r = M3.one ∧ a = t.mul b) (hG48 : (rotsOf G).length ≤ 48)
    (hH : ∀ x ∈ H, x ∈ G) (hholo : ∀ x ∈ G, x.r ∈ holo) (hnew : ∃ x ∈ G, x.r ∉ rotsOf H)
    (hmax : ∀ K' : List M3, M3.one ∈ K' → (∀ a ∈ K', ∀ b ∈ K', a.mul b ∈ K') → (∀ k ∈ rotsOf H, k ∈ K') →
      (∀ k ∈ K', ∃ x ∈ G, x.r = k) → (∀ k ∈ K', k ∈ rotsOf H) ∨ (∀ x ∈ G, x.r ∈ K')) :
    (∀ a ∈ conjL M G, ∀ b ∈ conjL M G, a.mul b ∈ conjL M G) ∧ Op.one ∈ conjL M G ∧ (conjL M G).Nodup ∧
    (∀ a ∈ conjL M G, ∀ b ∈ conjL M G, a.r = b.r → ∃ t ∈ conjL M H, t.r = M3.one ∧ a = t.mul b) ∧
    (conjL M G).length ≤ 48 ∧ (∀ x ∈ conjL M G, x.reduced = true) ∧ (∀ x ∈ conjL M H, x ∈ conjL M G) ∧
    (∀ x ∈ conjL M G, x.r ∈ primRots M holo) ∧ (∃ x ∈ conjL M G, x.r ∉ rotsOf (conjL M H)) ∧
    (∀ K' : List M3, M3.one ∈ K' → (∀ a ∈ K', ∀ b ∈ K', a.mul b ∈ K') → (∀ k ∈ rotsOf (conjL M H), k ∈ K') →
      (∀ k ∈ K', ∃ x ∈ conjL M G, x.r = k) → (∀ k ∈ K', k ∈ rotsOf (conjL M H)) ∨ (∀ x ∈ conjL M G, x.r ∈ K')) := by
  have hD := latticeOk_det hL
  have hconj : ∀ x ∈ G, ∃ x', conjOp (primTr M) x = some x' :=
    fun x hx => conjOp_of_keeps hL (rot_keeps hL hc hH hkeep hx)
  have hcl : ∀ a ∈ conjL M G, ∀ b ∈ conjL M G, a.mul b ∈ conjL M G := by
    intro a' ha' b' hb'
    obtain ⟨a, ha, hac⟩ := mem_conjL.mp ha'
    obtain ⟨b, hb, hbc⟩ := mem_conjL.mp hb'
    exact mem_conjL.mpr ⟨a.mul b, hc a ha b hb, conjOp_prim_mul hL hac hbc⟩
  have hone : Op.one ∈ conjL M G := mem_conjL.mpr ⟨Op.one, h1, conj_one (q := primTr M) hD⟩
  have hnd : (conjL M G).Nodup := dedupO_nodup _
  have hred' : ∀ x ∈ conjL M G, x.reduced = true := fun x hx => by
    obtain ⟨y, _, hy⟩ := mem_conjL.mp hx; exact conjOp_prim_reduced hy
  have hkeep' : ∀ a ∈ conjL M G, ∀ b ∈ conjL M G, a.r = b.r → ∃ t ∈ conjL M H, t.r = M3.one ∧ a = t.mul b := by
    intro a' ha' b' hb' hr'
    obtain ⟨a, ha, hac⟩ := mem_conjL.mp ha'
    obtain ⟨b, hb, hbc⟩ := mem_conjL.mp hb'
    obtain ⟨t, ht, htr, rfl⟩ := hkeep a ha b hb (conjOp_prim_rot hac hbc hr')
    obtain ⟨t', ht'⟩ := hconj t (hH t ht)
    refine ⟨t', mem_conjL.mpr ⟨t, ht, ht'⟩, conjOp_prim_one_r ht' htr, ?_⟩
    have := conjOp_prim_mul hL ht' hbc
    rw [hac] at this
    exact Option.some.inj this
  have hrotp : ((conjL M G).map (·.r)).Nodup := rot_nodup_of_keeps hHp1 hHprot hnd hred' hkeep'
  have hlen : (conjL M G).length ≤ 48 := by
    have hsub : (conjL M G).map (·.r) ⊆ (rotsOf G).map (primRotOf M) := by
      intro k hk
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hk
      obtain ⟨x, hx, hxc⟩ := mem_conjL.mp hx'
      exact List.mem_map.mpr ⟨x.r, mem_rotsOf.mpr ⟨x, hx, rfl⟩, primRotOf_eq hxc⟩
    have := List.Nodup.length_le_of_subset hrotp hsub
    simp only [List.length_map] at this
    omega
  have hHG : ∀ x ∈ conjL M H, x ∈ conjL M G := fun x' hx' => by
    obtain ⟨x, hx, hxc⟩ := mem_conjL.mp hx'
    exact mem_conjL.mpr ⟨x, hH x hx, hxc⟩
  have hholo' : ∀ x ∈ conjL M G, x.r ∈ primRots M holo := fun x' hx' => by
    obtain ⟨x, hx, hxc⟩ := mem_conjL.mp hx'
    exact List.mem_filterMap.mpr ⟨x.r, hholo x hx, conjOp_prim_r hxc⟩
  have hnew' : ∃ x ∈ conjL M G, x.r ∉ rotsOf (conjL M H) := by
    obtain ⟨x, hx, hxn⟩ := hnew
    obtain ⟨x', hx'⟩ := hconj x hx
    refine ⟨x', mem_conjL.mpr ⟨x, hx, hx'⟩, fun hin => hxn ?_⟩
    obtain ⟨h', hh', hr⟩ := mem_rotsOf.mp hin
    obtain ⟨h, hh, hhc⟩ := mem_conjL.mp hh'
    exact mem_rotsOf.mpr ⟨h, hh, conjOp_prim_rot hhc hx' hr⟩
  have hφ1 : primRotOf M M3.one = M3.one := by
    simp [primRotOf, divExact_of hD (conj_one_mat M)]
  refine ⟨hcl, hone, hnd, hkeep', hlen, hred', hHG, hholo', hnew', ?_⟩
  intro K' hK1 hKc hKH hKG
  let K := (G.map (·.r)).filter (fun R => K'.contains (primRotOf M R))
  have hmemK : ∀ R, R ∈ K ↔ (∃ x ∈ G, x.r = R) ∧ primRotOf M R ∈ K' := by
    intro R
    simp only [K, List.mem_filter, List.mem_map, List.contains_iff_mem]
  have k1 : M3.one ∈ K := (hmemK _).mpr ⟨⟨Op.one, h1, rfl⟩, by rw [hφ1]; exact hK1⟩
  have kc : ∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K := by
    intro a ha b hb
    obtain ⟨⟨x, hx, rfl⟩, hxa⟩ := (hmemK _).mp ha
    obtain ⟨⟨y, hy, rfl⟩, hyb⟩ := (hmemK _).mp hb
    obtain ⟨x', hx'⟩ := hconj x hx
    obtain ⟨y', hy'⟩ := hconj y hy
    have hxy := conjOp_prim_mul hL hx' hy'
    refine (hmemK _).mpr ⟨⟨x.mul y, hc x hx y hy, rfl⟩, ?_⟩
    have e : primRotOf M (x.r.mul y.r) = (x'.mul y').r := primRotOf_eq (g := x.mul y) hxy
    rw [e]
    rw [primRotOf_eq hx'] at hxa
    rw [primRotOf_eq hy'] at hyb
    exact hKc _ hxa _ hyb
  have kH : ∀ k ∈ rotsOf H, k ∈ K := by
    intro k hk
    obtain ⟨h, hh, rfl⟩ := mem_rotsOf.mp hk
    obtain ⟨h', hh'⟩ := hconj h (hH h hh)
    refine (hmemK _).mpr ⟨⟨h, hH h hh, rfl⟩, ?_⟩
    rw [primRotOf_eq hh']
    exact hKH _ (mem_rotsOf.mpr ⟨h', mem_conjL.mpr ⟨h, hh, hh'⟩, rfl⟩)
  have kG : ∀ k ∈ K, ∃ x ∈ G, x.r = k := fun k hk => ((hmemK _).mp hk).1
  rcases hmax K k1 kc kH kG with hle | hge
  · left
    intro k hk
    obtain ⟨x', hx', rfl⟩ := hKG k hk
    obtain ⟨x, hx, hxc⟩ := mem_conjL.mp hx'
    have hxK : x.r ∈ K := (hmemK _).mpr ⟨⟨x, hx, rfl⟩, by rw [primRotOf_eq hxc]; exact hk⟩
    obtain ⟨h, hh, hhr⟩ := mem_rotsOf.mp (hle _ hxK)
    obtain ⟨h', hh'⟩ := hconj h (hH h hh)
    refine mem_rotsOf.mpr ⟨h', mem_conjL.mpr ⟨h, hh, hh'⟩, ?_⟩
    rw [← primRotOf_eq hh', ← primRotOf_eq hxc, hhr]
  · right
    intro x' hx'
    obtain ⟨x, hx, hxc⟩ := mem_conjL.mp hx'
    have := ((hmemK _).mp (hge x hx)).2
    rwa [primRotOf_eq hxc] at this

/-- The t-supergroups of an H given in any cell: the base checks, then `tOk` (unchanged) on H, the rotations given and
the candidates, all written in the certified basis P of H's lattice (rotations that do not keep that lattice dropped:
no t-supergroup has them, `rot_keeps`). -/
def tOkC (M : M3) (H : List Op) (holo : List M3) (rawT : List (List Op)) : Bool :=
  primBase M H rawT && tOk (conjL M H) (primRots M holo) (rawT.map (conjL M))

/-- The same for a polar H, through `tOkP`. -/
def tOkPC (M : M3) (H : List Op) (holo : List M3) (rawT : List (List Op)) : Bool :=
  primBase M H rawT && tOkP (conjL M H) (primRots M holo) (rawT.map (conjL M))

/-- `tOkC_complete` (N130): when `tOkC` accepts, `M / 72` is a basis of H's lattice (spanned by ℤ³ and H's pure
translations), and every t-supergroup G of H in the user's cell whose rotations are among those given (G closed under
the product, holding the identity, keeping H's translations, at most 48 rotations as every crystallographic point
group, reduced, holding H, its rotations among `holo`, with a rotation outside H's point group, H's point group maximal
among the groups of its rotations: `tOk_complete`'s hypotheses, in the user's cell) is, as a set, one of the
candidates in the user's cell. The proof carries G to P (`prim_hyps`), applies `tOk_complete` there, and carries the
candidate back (`sat_eq`). -/
theorem tOkC_complete {M : M3} {H : List Op} {holo : List M3} {rawT : List (List Op)} (h : tOkC M H holo rawT = true)
    {G : List Op} (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (h1 : Op.one ∈ G)
    (hkeep : ∀ a ∈ G, ∀ b ∈ G, a.r = b.r → ∃ t ∈ H, t.r = M3.one ∧ a = t.mul b) (hG48 : (rotsOf G).length ≤ 48)
    (hred : ∀ x ∈ G, x.reduced = true) (hH : ∀ x ∈ H, x ∈ G)
    (hholo : ∀ x ∈ G, x.r ∈ holo) (hnew : ∃ x ∈ G, x.r ∉ rotsOf H)
    (hmax : ∀ K' : List M3, M3.one ∈ K' → (∀ a ∈ K', ∀ b ∈ K', a.mul b ∈ K') → (∀ k ∈ rotsOf H, k ∈ K') →
      (∀ k ∈ K', ∃ x ∈ G, x.r = k) → (∀ k ∈ K', k ∈ rotsOf H) ∨ (∀ x ∈ G, x.r ∈ K')) :
    (∀ v : V3, Span (latticeGens (centsOf H)) v ↔ ∃ w : V3, v = M.app w) ∧ ∃ L ∈ rawT, ∀ x, x ∈ L ↔ x ∈ G := by
  simp only [tOkC, Bool.and_eq_true] at h
  obtain ⟨hb, ht⟩ := h
  obtain ⟨hL, hHg, _, hcands⟩ := primBase_sound hb
  have ht' := ht
  simp only [tOk, Bool.and_eq_true] at ht'
  obtain ⟨⟨⟨hone, hHrot⟩, _⟩, _⟩ := ht'
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    prim_hyps hL (by simpa using hone) (by simpa using hHrot) hc h1 hkeep hG48 hH hholo hnew hmax
  obtain ⟨Lp, hLp, hLpG⟩ := tOk_complete ht c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  obtain ⟨L, hL', rfl⟩ := List.mem_map.mp hLp
  obtain ⟨hLc, hLr, hHL, hLconj⟩ := hcands L hL'
  have hGconj : ∀ x ∈ G, ∃ x', conjOp (primTr M) x = some x' :=
    fun x hx => conjOp_of_keeps hL (rot_keeps hL hc hH hkeep hx)
  exact ⟨latticeOk_sound hL, L, hL', sat_eq hL hHg hLc hHL hLr hLconj hc hH hred hGconj hLpG⟩

/-- `tOkPC_complete` (N130): the polar case. When `tOkPC` accepts, `M / 72` is a basis of H's lattice, and every
t-supergroup G of H in the user's cell as in `tOkC_complete` (its operators need not be reduced here) has a candidate L in the user's cell such that, both
written in P, L is G seen from an origin shifted by `τ = w / q` seventy-seconds of P, a shift that fixes every
operator of H (`tOkP_complete` in P; the shift is stated in P). -/
theorem tOkPC_complete {M : M3} {H : List Op} {holo : List M3} {rawT : List (List Op)} (h : tOkPC M H holo rawT = true)
    {G : List Op} (hc : ∀ a ∈ G, ∀ b ∈ G, a.mul b ∈ G) (h1 : Op.one ∈ G)
    (hkeep : ∀ a ∈ G, ∀ b ∈ G, a.r = b.r → ∃ t ∈ H, t.r = M3.one ∧ a = t.mul b) (hG48 : (rotsOf G).length ≤ 48)
    (hH : ∀ x ∈ H, x ∈ G)
    (hholo : ∀ x ∈ G, x.r ∈ holo) (hnew : ∃ x ∈ G, x.r ∉ rotsOf H)
    (hmax : ∀ K' : List M3, M3.one ∈ K' → (∀ a ∈ K', ∀ b ∈ K', a.mul b ∈ K') → (∀ k ∈ rotsOf H, k ∈ K') →
      (∀ k ∈ K', ∃ x ∈ G, x.r = k) → (∀ k ∈ K', k ∈ rotsOf H) ∨ (∀ x ∈ G, x.r ∈ K')) :
    (∀ v : V3, Span (latticeGens (centsOf H)) v ↔ ∃ w : V3, v = M.app w) ∧
    ∃ L ∈ rawT, ∃ w q, 0 < q ∧ fixesPg (rotsOf (conjL M H)) w q = true ∧
      (∀ x ∈ conjL M G, dvdV q (rmI x.r w) = true) ∧ ∀ x, x ∈ conjL M L ↔ x ∈ shiftG w q (conjL M G) := by
  simp only [tOkPC, Bool.and_eq_true] at h
  obtain ⟨hb, ht⟩ := h
  obtain ⟨hL, hHg, _, _⟩ := primBase_sound hb
  have ht' := ht
  simp only [tOkP, Bool.and_eq_true] at ht'
  obtain ⟨⟨⟨hone, hHrot⟩, _⟩, _⟩ := ht'
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    prim_hyps hL (by simpa using hone) (by simpa using hHrot) hc h1 hkeep hG48 hH hholo hnew hmax
  obtain ⟨Lp, hLp, w, q, hq, hf, hd, hs⟩ := tOkP_complete ht c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  obtain ⟨L, hL', rfl⟩ := List.mem_map.mp hLp
  exact ⟨latticeOk_sound hL, L, hL', w, q, hq, hf, hd, hs⟩

/-- The k-supergroups of an H given in any cell: the base checks, then `kOk` (unchanged) on H and the candidates
written in P, where the grid of 1/n is that of P (L's own). -/
def kOkC (M : M3) (H : List Op) (n : Nat) (subs rawK : List (List Op)) (cw : Closer := closureRoutine) : Bool :=
  primBase M H rawK && kOk (conjL M H) n subs (rawK.map (conjL M)) cw

/-- `kOkC_complete` (N130): when `kOkC` accepts, `M / 72` is a basis of H's lattice; and every group T of n
translations of P's grid of 1/n that H's rotations keep, with none kept strictly between, is a listed subgroup, and
some candidate L in the user's cell is, written in P, the group generated by H and T, and is exactly the set of reduced
operators of the user's cell whose conjugate lies in that group. -/
theorem kOkC_complete {M : M3} {H : List Op} {n : Nat} {subs rawK : List (List Op)} {cw : Closer}
    (h : kOkC M H n subs rawK cw = true)
    {T : List Op} (hTU : ∀ x ∈ T, x ∈ gridT n) (h1 : Op.one ∈ T) (hc : ∀ a ∈ T, ∀ b ∈ T, a.mul b ∈ T)
    (hnd : T.Nodup) (hlen : T.length = n) (hinv : invariant (conjL M H) T = true)
    (hmin : ∀ T' : List Op, Op.one ∈ T' → (∀ a ∈ T', ∀ b ∈ T', a.mul b ∈ T') → T'.Nodup → (∀ x ∈ T', x ∈ T) →
      invariant (conjL M H) T' = true → T'.length ≤ 1 ∨ T'.length = T.length) :
    (∀ v : V3, Span (latticeGens (centsOf H)) v ↔ ∃ w : V3, v = M.app w) ∧
    ∃ s ∈ subs, (∀ x, x ∈ s ↔ x ∈ T) ∧ ∃ L ∈ rawK, (∀ x, x ∈ conjL M L ↔ Generated (conjL M H ++ T) x) ∧
      ∀ x : Op, x.reduced = true → (x ∈ L ↔ ∃ x', conjOp (primTr M) x = some x' ∧ Generated (conjL M H ++ T) x') := by
  simp only [kOkC, Bool.and_eq_true] at h
  obtain ⟨hb, hk⟩ := h
  obtain ⟨hL, hHg, _, hcands⟩ := primBase_sound hb
  obtain ⟨s, hs, hsT, Lp, hLp, hLpG⟩ := kOk_complete hk hTU h1 hc hnd hlen hinv hmin
  obtain ⟨L, hL', rfl⟩ := List.mem_map.mp hLp
  obtain ⟨hLc, _, hHL, hLconj⟩ := hcands L hL'
  refine ⟨latticeOk_sound hL, s, hs, hsT, L, hL', hLpG, fun x hxr => ?_⟩
  rw [conjL_preimage hL hHg hLc hHL hLconj x hxr]
  exact ⟨fun ⟨x', hx', hxc⟩ => ⟨x', hxc, (hLpG x').mp hx'⟩, fun ⟨x', hxc, hg⟩ => ⟨x', (hLpG x').mpr hg, hxc⟩⟩

/-- `kOkC_sound` (N130): when `kOkC` accepts, every candidate L in the user's cell is, written in P, the group
generated by H and a valid group of translations of P's grid (n of them, kept by H's rotations, none kept strictly
between), and L is exactly the set of reduced operators of the user's cell whose conjugate lies in that group. -/
theorem kOkC_sound {M : M3} {H : List Op} {n : Nat} {subs rawK : List (List Op)} {cw : Closer}
    (h : kOkC M H n subs rawK cw = true) :
    (∀ v : V3, Span (latticeGens (centsOf H)) v ↔ ∃ w : V3, v = M.app w) ∧
    ∀ L ∈ rawK, ∃ s ∈ subs, kValid (conjL M H) subs n s = true ∧
      (∀ x, x ∈ conjL M L ↔ Generated (conjL M H ++ s) x) ∧
      ∀ x : Op, x.reduced = true → (x ∈ L ↔ ∃ x', conjOp (primTr M) x = some x' ∧ Generated (conjL M H ++ s) x') := by
  simp only [kOkC, Bool.and_eq_true] at h
  obtain ⟨hb, hk⟩ := h
  obtain ⟨hL, hHg, _, hcands⟩ := primBase_sound hb
  refine ⟨latticeOk_sound hL, fun L hL' => ?_⟩
  obtain ⟨s, hs, hv, hLpG⟩ := kOk_sound hk _ (List.mem_map_of_mem hL')
  obtain ⟨hLc, _, hHL, hLconj⟩ := hcands L hL'
  refine ⟨s, hs, hv, hLpG, fun x hxr => ?_⟩
  rw [conjL_preimage hL hHg hLc hHL hLconj x hxr]
  exact ⟨fun ⟨x', hx', hxc⟩ => ⟨x', hxc, (hLpG x').mp hx'⟩, fun ⟨x', hxc, hg⟩ => ⟨x', (hLpG x').mpr hg, hxc⟩⟩

/-! ## A basis of H's lattice, found by ordinary code (only a witness: `latticeOk` checks it) -/

/-- Euclid on one coordinate `f` over a list of vectors: one vector whose `f` is the gcd of all, the others with `f`
zero (`none` if every `f` is zero or the fuel runs out). -/
def pivotOn (f : V3 → Int) : Nat → List V3 → Option V3 × List V3
  | 0, vs => (none, vs)
  | n + 1, vs =>
    match vs.filter (fun v => f v != 0) with
    | [] => (none, vs)
    | v0 :: rest =>
      let p := rest.foldl (fun b v => if (f v).natAbs < (f b).natAbs then v else b) v0
      let others := (vs.filter (fun v => v != p)).map (fun v => V3.sub v (V3.smul (f v / f p) p))
      if others.all (fun v => f v == 0) then (some p, others) else pivotOn f n (p :: others)

/-- An upper-triangular basis of 72 L (72 eᵢ and the centrings), as the columns of a matrix. -/
def latticeBasis (cents : List V3) : Option M3 :=
  match pivotOn (·.z) 128 (latticeGens cents) with
  | (some pz, r1) => match pivotOn (·.y) 128 r1 with
    | (some py, r2) => match pivotOn (·.x) 128 r2 with
      | (some px, _) =>
        let px := if px.x < 0 then V3.smul (-1) px else px
        let py := if py.y < 0 then V3.smul (-1) py else py
        let pz := if pz.z < 0 then V3.smul (-1) pz else pz
        some ⟨px.x, py.x, pz.x, px.y, py.y, pz.y, px.z, py.z, pz.z⟩
      | _ => none
    | _ => none
  | _ => none

end Antza
