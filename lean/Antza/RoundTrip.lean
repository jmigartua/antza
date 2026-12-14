import Antza.Complete
import Antza.Generate

/-!
# The round trip: conjugation by Q⁻¹ undoes conjugation by Q (`checkTr_affine`, `checkTr_self_affine`)

`checkTr_groups` proved the inclusions Q⁻¹SQ ⊆ S₀ and QS₀Q⁻¹ ⊆ S. Their equality rests on the round trip, exactly, on affine
operators: `conjRaw` is `conjOp` without the reduction modulo the lattice, and `invTr q` represents Q⁻¹ as
(d s A, s D, −d A u / D) with A = adj M, D = det M, s the sign of D. First the 3×3 identities it needs.
-/

namespace Antza

namespace M3

theorem adj_smul (c : Int) (a : M3) : (smul c a).adj = smul (c * c) a.adj := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  simp only [adj, smul, mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem det_smul (c : Int) (a : M3) : (smul c a).det = c * c * c * a.det := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  simp only [det, smul]; grind

theorem adj_adj (m : M3) : m.adj.adj = smul m.det m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := m
  simp only [adj, smul, det, mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem det_adj (m : M3) : m.adj.det = m.det * m.det := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := m
  simp only [adj, det]; grind

end M3

/-- `Q⁻¹ g Q` exactly: `conjOp` without the reduction of the translation modulo the lattice. -/
def conjRaw (q : Tr) (g : Op) : Option Op :=
  match M3.divExact ((q.m.adj.mul g.r).mul q.m) q.m.det with
  | some r =>
    let n := tnum q.m q.d q.u g.r g.t
    let k := q.m.det
    if k != 0 && n.x % k == 0 && n.y % k == 0 && n.z % k == 0 then some ⟨r, ⟨n.x / k, n.y / k, n.z / k⟩⟩ else none
  | none => none

theorem conjRaw_spec {q : Tr} {g x : Op} (h : conjRaw q g = some x) :
    q.m.det ≠ 0 ∧ (q.m.adj.mul g.r).mul q.m = M3.smul q.m.det x.r ∧ V3.smul q.m.det x.t = tnum q.m q.d q.u g.r g.t := by
  unfold conjRaw at h
  split at h
  · rename_i r hr
    simp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨hD, hx⟩, hy⟩, hz⟩ := hc
      refine ⟨hD, (divExact_some hr).2, ?_⟩
      generalize tnum q.m q.d q.u g.r g.t = n at hx hy hz ⊢
      obtain ⟨n1, n2, n3⟩ := n
      simp only [V3.smul, V3.mk.injEq] at hx hy hz ⊢
      exact ⟨Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx), Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hy),
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)⟩
    · simp at h
  · simp at h

theorem conjRaw_of {q : Tr} {g : Op} {X : M3} {y : V3} (hD : q.m.det ≠ 0)
    (hX : (q.m.adj.mul g.r).mul q.m = M3.smul q.m.det X)
    (hy : V3.smul q.m.det y = tnum q.m q.d q.u g.r g.t) : conjRaw q g = some ⟨X, y⟩ := by
  unfold conjRaw
  rw [divExact_of hD hX]
  simp only
  rw [← hy]
  obtain ⟨y1, y2, y3⟩ := y
  simp [V3.smul, hD, Int.mul_emod_right, Int.mul_ediv_cancel_left]

theorem M3.smul_smul (a b : Int) (m : M3) : M3.smul a (M3.smul b m) = M3.smul (a * b) m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := m
  simp only [M3.smul, M3.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem V3.smul_smul (a b : Int) (v : V3) : V3.smul a (V3.smul b v) = V3.smul (a * b) v := by
  obtain ⟨x, y, z⟩ := v
  simp only [V3.smul, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The matrix half of the round trip: from `M X A = D W` (Q⁻¹ took X to W), `A W M = D X` and `A W = X A`. -/
theorem round_mat {m X W : M3} (hD : m.det ≠ 0) (h : (m.mul X).mul m.adj = M3.smul m.det W) :
    (m.adj.mul W).mul m = M3.smul m.det X ∧ m.adj.mul W = X.mul m.adj := by
  have h1 : M3.smul m.det ((m.adj.mul W).mul m) = M3.smul m.det (M3.smul m.det X) := by
    calc M3.smul m.det ((m.adj.mul W).mul m)
        = (m.adj.mul (M3.smul m.det W)).mul m := by rw [M3.mul_smul, M3.smul_mul]
      _ = ((m.adj.mul m).mul X).mul (m.adj.mul m) := by rw [← h]; simp only [M3.mul_assoc]
      _ = M3.smul m.det (M3.smul m.det X) := by
        rw [M3.adj_mul, M3.smul_mul, M3.one_mul, M3.mul_smul, M3.mul_one]
  have e1 := M3.smul_cancel hD h1
  refine ⟨e1, ?_⟩
  have h2 : M3.smul m.det (m.adj.mul W) = M3.smul m.det (X.mul m.adj) := by
    calc M3.smul m.det (m.adj.mul W)
        = (m.adj.mul W).mul (m.mul m.adj) := by rw [M3.mul_adj, M3.mul_smul, M3.mul_one]
      _ = ((m.adj.mul W).mul m).mul m.adj := by simp only [M3.mul_assoc]
      _ = M3.smul m.det (X.mul m.adj) := by rw [e1, M3.smul_mul]
  exact M3.smul_cancel hD h2

/-- One coordinate of the round trip's translation: `d A W u = X (d A u) = −D X u'`, after substituting by hand
(`grind` proves the ring identities quickly once the hypotheses are in). -/
theorem round_comp {D d a1 a2 a3 ai b u1 u2 u3 ui p1 p2 p3 y : Int}
    (hu1 : D * u1 = -d * a1) (hu2 : D * u2 = -d * a2) (hu3 : D * u3 = -d * a3) (hui : D * ui = -d * ai)
    (hb : d * b = D * (p1 * (3 * u1) + p2 * (3 * u2) + p3 * (3 * u3) + y - 3 * ui)) :
    D * y = d * (p1 * (3 * a1) + p2 * (3 * a2) + p3 * (3 * a3) + b - 3 * ai) := by
  have f : ∀ {u a : Int}, D * u = -d * a → d * a = -(D * u) := by
    intro u a h; rw [h, Int.neg_mul, Int.neg_neg]
  have e : d * (p1 * (3 * a1) + p2 * (3 * a2) + p3 * (3 * a3) + b - 3 * ai) =
      3 * (p1 * (d * a1)) + 3 * (p2 * (d * a2)) + 3 * (p3 * (d * a3)) + d * b - 3 * (d * ai) := by grind
  rw [e, hb, f hu1, f hu2, f hu3, f hui]
  grind

/-- `checkTr_affine`, `checkTr_self_affine`, the exact round trip: when `invTr q = some qi` and `qi` takes the operator `x` (target basis) exactly to
`g` (source basis), then `q` takes `g` exactly back to `x`. No reduction modulo a lattice is involved. -/
theorem conjRaw_round {q qi : Tr} {x g : Op} (hq : invTr q = some qi) (hg : conjRaw qi x = some g) :
    conjRaw q g = some x := by
  unfold invTr at hq
  simp only at hq
  generalize hpu : V3.smul (-q.d) (q.m.adj.app q.u) = pu at hq
  generalize hs : (if q.m.det < 0 then (-1 : Int) else 1) = s at hq
  have hss : s * s = 1 := by rw [← hs]; split <;> rfl
  split at hq
  case isFalse => simp at hq
  rename_i hc
  simp only [Option.some.injEq] at hq
  subst hq
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨hD, hx⟩, hy⟩, hz⟩ := hc
  -- u': the inverse's origin, `D u' = −d A u`
  have hu' : V3.smul q.m.det ⟨pu.x / q.m.det, pu.y / q.m.det, pu.z / q.m.det⟩ = pu := by
    obtain ⟨p1, p2, p3⟩ := pu
    simp only [V3.smul, V3.mk.injEq] at hx hy hz ⊢
    exact ⟨Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx), Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hy),
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)⟩
  generalize (⟨pu.x / q.m.det, pu.y / q.m.det, pu.z / q.m.det⟩ : V3) = u' at hu' hg
  generalize hA : q.m.adj = A at hg hpu
  generalize hDd : q.m.det = D at hg hD hu'
  obtain ⟨hD', hX, ht⟩ := conjRaw_spec hg
  simp only at hD' hX ht
  have hdetA : A.det = D * D := by rw [← hA, ← hDd, M3.det_adj]
  have hadjA : A.adj = M3.smul D q.m := by rw [← hA, ← hDd, M3.adj_adj]
  rw [M3.det_smul, hdetA] at hD' hX ht
  unfold tnum at ht
  rw [M3.adj_smul, hadjA] at hX ht
  have hc0 : q.d * s ≠ 0 := by
    intro h0; apply hD'; rw [h0]; simp
  -- the matrix part: `M X A = D W`
  have hmat : (q.m.mul x.r).mul A = M3.smul D g.r := by
    simp only [M3.smul_mul, M3.mul_smul, M3.smul_smul] at hX
    have e : q.d * s * (q.d * s) * (q.d * s) * (D * D) = (q.d * s * (q.d * s * (q.d * s) * D)) * D := by grind
    rw [e, ← M3.smul_smul _ D g.r] at hX
    refine M3.smul_cancel ?_ hX
    intro h0; apply hD'; rw [e, h0]; simp
  rw [← hA, ← hDd] at hmat
  have hD0 : q.m.det ≠ 0 := by rw [hDd]; exact hD
  obtain ⟨hWX, hAW⟩ := round_mat hD0 hmat
  simp only [hA, hDd] at hWX hAW
  -- the translation part: `d w = M v`, then `d A w = D v`
  simp only [M3.smul_app, V3.smul_smul] at ht
  generalize hv : V3.sub (V3.add (x.r.app (V3.smul 3 u')) x.t) (V3.smul 3 u') = v at ht
  have hw : V3.smul q.d g.t = q.m.app v := by
    have e : q.d * s * (q.d * s) * (q.d * s) * (D * D) = s * D * (q.d * s * (q.d * s) * D) * q.d := by
      have : s * s * s = s := by rw [hss, Int.one_mul]
      grind
    rw [e, ← V3.smul_smul _ q.d g.t] at ht
    refine V3.smul_cancel ?_ ht
    intro h0; apply hD'; rw [e, h0]; simp
  have hb : V3.smul q.d (A.app g.t) = V3.smul D v := by
    rw [← M3.app_smul, hw, ← M3.app_mul, ← hA, M3.adj_mul, M3.smul_app, M3.one_app, hDd]
  have e1 : x = ⟨x.r, x.t⟩ := rfl
  rw [e1]
  refine conjRaw_of hD0 (by rw [hA, hDd]; exact hWX) ?_
  unfold tnum
  rw [hDd, hA, M3.app_sub, M3.app_add, ← M3.app_mul, hAW, M3.app_mul, M3.app_smul]
  rw [← hpu] at hu'
  clear hX ht hw hg hmat hWX hAW hadjA hdetA e1 hD' hc0 hpu hx hy hz
  revert hu' hb hv
  generalize A.app q.u = a
  generalize A.app g.t = b
  intro hu' hb hv
  subst v
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b; obtain ⟨u1, u2, u3⟩ := u'
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩, ⟨y1, y2, y3⟩⟩ := x
  simp only [M3.app, V3.add, V3.sub, V3.smul, V3.mk.injEq] at hu' hv ⊢
  obtain ⟨hu1, hu2, hu3⟩ := hu'; obtain ⟨hb1, hb2, hb3⟩ := hv
  exact ⟨round_comp hu1 hu2 hu3 hu1 hb1, round_comp hu1 hu2 hu3 hu2 hb2, round_comp hu1 hu2 hu3 hu3 hb3⟩

/-! ## The affine groups

A list of reduced operators stands for an infinite group: every operator whose translation reduces to a listed one.
`InS S g` says that the exact operator `g` (any representative) is in the group of `S`. `checkTr_affine`, `checkTr_self_affine` says that `Q` carries the
group of `S` exactly onto the group of `S₀`: every element has an exact conjugate in `S₀`, and every element of `S₀`
is the exact conjugate of one in `S`. -/

/-- The exact operator `g`, any lattice representative, belongs to the group listed by `S`. -/
def InS (S : List Op) (g : Op) : Prop := (⟨g.r, g.t.red⟩ : Op) ∈ S

theorem comb_neg (k z₁ z₂ z₃ : V3) :
    comb ⟨-k.x, -k.y, -k.z⟩ z₁ z₂ z₃ = V3.smul (-1) (comb k z₁ z₂ z₃) := by
  obtain ⟨k1, k2, k3⟩ := k
  simp only [comb, V3.smul, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Exact conjugation of every representative: if `Q` carries the generators and lattice translations of a group into
the group list `T`, and every element of `S` is a word in those generators, then every operator of `S`'s group, any
representative, has an exact conjugate in `T`'s group. -/
theorem carries_raw {q : Tr} {gens S T : List Op} (hT : IsGroupList T) (hc : carries q gens T = true)
    (hgen : ∀ s ∈ S, Generated gens s) : ∀ g, InS S g → ∃ x, conjRaw q g = some x ∧ InS T x := by
  have hall := carries_sound hc
  have unit : ∀ e ∈ unitTranslations, e ∈ gens ++ unitTranslations := fun e he => List.mem_append.mpr (Or.inr he)
  obtain ⟨ζ₁, hζ₁, hm₁⟩ := hall ⟨M3.one, ⟨72, 0, 0⟩⟩ (unit _ (by simp [unitTranslations]))
  obtain ⟨ζ₂, hζ₂, hm₂⟩ := hall ⟨M3.one, ⟨0, 72, 0⟩⟩ (unit _ (by simp [unitTranslations]))
  obtain ⟨ζ₃, hζ₃, hm₃⟩ := hall ⟨M3.one, ⟨0, 0, 72⟩⟩ (unit _ (by simp [unitTranslations]))
  obtain ⟨_, z₁, rfl, hz₁⟩ := unit_conj rfl hζ₁
  obtain ⟨_, z₂, rfl, hz₂⟩ := unit_conj rfl hζ₂
  obtain ⟨_, z₃, rfl, hz₃⟩ := unit_conj rfl hζ₃
  intro g hg
  obtain ⟨gr, ⟨v1, v2, v3⟩⟩ := g
  obtain ⟨x0, hx0, hx0T⟩ := carries_generated hT hc _ (hgen _ hg)
  obtain ⟨hD, hX, y0, hy0, hxt⟩ := conjOp_spec hx0
  simp only at hX hy0
  -- the representative: `g.t = g.t.red + 72 k`
  let k : V3 := ⟨v1 / 72, v2 / 72, v3 / 72⟩
  have hred : (V3.mk v1 v2 v3).red = V3.sub ⟨v1, v2, v3⟩ (V3.smul 72 k) := by
    simp only [V3.red, V3.sub, V3.smul, k, V3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> exact Int.emod_def _ _
  rw [hred, tnum_sub, lattice_part q.m q.d k z₁ z₂ z₃ hz₁ hz₂ hz₃] at hy0
  have hy : V3.smul q.m.det (V3.add y0 (comb k z₁ z₂ z₃)) = tnum q.m q.d q.u gr ⟨v1, v2, v3⟩ := by
    revert hy0
    generalize tnum q.m q.d q.u gr ⟨v1, v2, v3⟩ = n
    generalize comb k z₁ z₂ z₃ = c
    intro hy0
    obtain ⟨n1, n2, n3⟩ := n; obtain ⟨c1, c2, c3⟩ := c; obtain ⟨w1, w2, w3⟩ := y0
    simp only [V3.smul, V3.sub, V3.add, V3.mk.injEq] at hy0 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> grind
  refine ⟨_, conjRaw_of hD hX hy, ?_⟩
  -- in `T`: the conjugate of `g.t.red`, times the carried lattice translations
  have hx0' : (⟨x0.r, y0.red⟩ : Op) ∈ T := by
    obtain ⟨xr, xt⟩ := x0; simp only at hxt; subst hxt; exact hx0T
  have hone : (⟨M3.one, (⟨0, 0, 0⟩ : V3).red⟩ : Op) ∈ T := by
    have : (⟨M3.one, (⟨0, 0, 0⟩ : V3).red⟩ : Op) = Op.one := by simp [V3.red, Op.one]
    rw [this]; exact hT.one_mem
  have hm := mem_of_parts (k := ⟨-k.x, -k.y, -k.z⟩) hT hx0' hone hm₁ hm₂ hm₃
  unfold InS
  rw [M3.mul_one, comb_neg] at hm
  have e : V3.add y0 (comb k z₁ z₂ z₃) = V3.sub (V3.add (x0.r.app ⟨0, 0, 0⟩) y0) (V3.smul (-1) (comb k z₁ z₂ z₃)) := by
    generalize comb k z₁ z₂ z₃ = c
    obtain ⟨c1, c2, c3⟩ := c; obtain ⟨w1, w2, w3⟩ := y0
    simp only [M3.app, V3.add, V3.sub, V3.smul, V3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  simp only
  rw [e]; exact hm

/-- `checkTr_affine`, `checkTr_self_affine`: `Q⁻¹ S Q = S₀`. When the transformation certificate is accepted, both lists are groups and each list is
generated by its generators, conjugation by `Q` takes every operator of `S`'s affine group (any representative) exactly
to an operator of `S₀`'s, and every operator of `S₀`'s is the exact conjugate of one of `S`'s: the image is the whole
group, not only a part of it (`checkTr_groups`). The second half is the round trip: conjugate by `Q⁻¹` (`carries_raw` on the
inverse), then back by `Q` (`conjRaw_round`). -/
theorem checkTr_affine {q : Tr} {gS lS gS₀ lS₀ : List Op} (h : checkTr q gS lS gS₀ lS₀ = true)
    (hS : IsGroupList lS) (hS₀ : IsGroupList lS₀)
    (hgS : ∀ s ∈ lS, Generated gS s) (hgS₀ : ∀ s ∈ lS₀, Generated gS₀ s) :
    (∀ g, InS lS g → ∃ x, conjRaw q g = some x ∧ InS lS₀ x) ∧
    (∀ x, InS lS₀ x → ∃ g, InS lS g ∧ conjRaw q g = some x) := by
  simp only [checkTr, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨carries_raw hS₀ h1 hgS, ?_⟩
  split at h2
  · rename_i qi hqi
    intro x hx
    obtain ⟨g, hg, hgS'⟩ := carries_raw hS h2 hgS₀ x hx
    exact ⟨g, hgS', conjRaw_round hqi hg⟩
  · simp at h2

/-- Every element of a list of reduced operators is a word in the list itself. -/
theorem generated_self {S : List Op} (hS : IsGroupList S) : ∀ s ∈ S, Generated S s := by
  intro s hs
  have := Generated.step (gens := S) Generated.one hs
  rwa [Op.one_mul _ (hS.reduced s hs)] at this

/-- `checkTr_affine`, `checkTr_self_affine` as the checker runs it: the certificate with the whole lists as generators (`checkTr q lS lS lS₀ lS₀`)
needs no hypothesis on generation. -/
theorem checkTr_self_affine {q : Tr} {lS lS₀ : List Op} (h : checkTr q lS lS lS₀ lS₀ = true)
    (hS : IsGroupList lS) (hS₀ : IsGroupList lS₀) :
    (∀ g, InS lS g → ∃ x, conjRaw q g = some x ∧ InS lS₀ x) ∧
    (∀ x, InS lS₀ x → ∃ g, InS lS g ∧ conjRaw q g = some x) :=
  checkTr_affine h hS hS₀ (generated_self hS) (generated_self hS₀)

end Antza
