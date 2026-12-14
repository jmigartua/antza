import Antza.Transform
import Antza.Lagrange

/-!
# From generators to groups

A transformation certificate (`checkTr`) checks only the generators and the three lattice translations. `checkTr_groups` lifts it
to every element: if `Q` carries the generators and lattice translations of S into a group list `S₀`, it carries every
element of the generated group into `S₀`.

The obstacle is the reduction modulo the lattice. The product `a·b` keeps its translation in `0..71`, which subtracts a
lattice vector `72 k`; conjugated, that vector becomes `comb k z`, a combination of the conjugates `z₁, z₂, z₃` of the
lattice translations (`lattice_part`), which is not zero in the target when the target's lattice is finer. So the
conjugate of `a·b` is the product of the conjugates of `a` and `b` (`M3.conj_mul_exact`, `conj_affine_mul`) times a translation made of powers of the
carried lattice translations (`conjOp_mul`), and that translation lies in `S₀` because `S₀` is a group (`tpow`,
`mem_of_parts`). Induction over the words (`wordsOk_sound`) does the rest (`carries_generated`, `checkTr_groups`).

What is proved is the inclusion both ways, `Q⁻¹ S Q ⊆ S₀` and `Q S₀ Q⁻¹ ⊆ S`. Their equality, with the round trip
(conjugation by `Q⁻¹` undone by conjugation by `Q`), is `checkTr_self_affine` (`RoundTrip.lean`).
-/

namespace Antza

theorem conjOp_spec {q : Tr} {g x : Op} (h : conjOp q g = some x) :
    q.m.det ≠ 0 ∧ (q.m.adj.mul g.r).mul q.m = M3.smul q.m.det x.r ∧
    ∃ y, V3.smul q.m.det y = tnum q.m q.d q.u g.r g.t ∧ x.t = y.red := by
  cases hr : ((q.m.adj.mul g.r).mul q.m).divExact q.m.det with
  | none => simp only [conjOp, hr] at h; simp at h
  | some r =>
    simp only [conjOp, hr] at h
    split at h
    · rename_i hc
      simp only [bind, Option.bind, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨hD, hx⟩, hy⟩, hz⟩ := hc
      refine ⟨hD, ?_, ?_⟩
      · unfold M3.divExact at hr
        split at hr
        · rename_i hc2
          simp only [Option.some.injEq] at hr
          subst hr
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc2
          generalize (q.m.adj.mul g.r).mul q.m = w at hc2 ⊢
          obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := w
          simp only at hc2
          simp only [M3.smul, M3.mk.injEq]
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc2
          exact ⟨(Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)).symm, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)).symm,
            (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h3)).symm, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h4)).symm,
            (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h5)).symm, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h6)).symm,
            (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h7)).symm, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h8)).symm,
            (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h9)).symm⟩
        · simp at hr
      · refine ⟨_, ?_, rfl⟩
        unfold tnum
        generalize V3.smul q.d (q.m.adj.app (V3.sub (V3.add (g.r.app (V3.smul 3 q.u)) g.t) (V3.smul 3 q.u))) = n at hx hy hz ⊢
        obtain ⟨n1, n2, n3⟩ := n
        simp only [V3.smul, V3.mk.injEq] at hx hy hz ⊢
        exact ⟨Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx), Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hy),
          Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz)⟩
    · simp at h

theorem conjOp_of {q : Tr} {g : Op} {X : M3} {y : V3} (hD : q.m.det ≠ 0)
    (hX : (q.m.adj.mul g.r).mul q.m = M3.smul q.m.det X)
    (hy : V3.smul q.m.det y = tnum q.m q.d q.u g.r g.t) : conjOp q g = some ⟨X, y.red⟩ := by
  have hdiv : M3.divExact ((q.m.adj.mul g.r).mul q.m) q.m.det = some X := by
    rw [hX]
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := X
    simp [M3.divExact, M3.smul, hD, Int.mul_emod_right, Int.mul_ediv_cancel_left]
  simp only [conjOp, hdiv]
  unfold tnum at hy
  generalize V3.smul q.d (q.m.adj.app (V3.sub (V3.add (g.r.app (V3.smul 3 q.u)) g.t) (V3.smul 3 q.u))) = n at hy ⊢
  subst hy
  obtain ⟨y1, y2, y3⟩ := y
  simp [V3.smul, hD, Int.mul_emod_right, Int.mul_ediv_cancel_left, bind, Option.bind]

theorem tnum_sub (m : M3) (d : Int) (u : V3) (W : M3) (w v : V3) :
    tnum m d u W (V3.sub w v) = V3.sub (tnum m d u W w) (V3.smul d (m.adj.app v)) := by
  unfold tnum
  generalize m.adj = A
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := A
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := W
  obtain ⟨u1, u2, u3⟩ := u; obtain ⟨s1, s2, s3⟩ := w; obtain ⟨t1, t2, t3⟩ := v
  simp only [M3.app, V3.add, V3.sub, V3.smul, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `k.x z₁ + k.y z₂ + k.z z₃`: the lattice vector `k` of the source, carried to the target's translations. -/
def comb (k z₁ z₂ z₃ : V3) : V3 :=
  ⟨k.x * z₁.x + k.y * z₂.x + k.z * z₃.x, k.x * z₁.y + k.y * z₂.y + k.z * z₃.y, k.x * z₁.z + k.y * z₂.z + k.z * z₃.z⟩

/-- Reducing a product's translation subtracts a lattice vector `72 k`; its conjugate is `comb k z` (scaled). -/
theorem lattice_part (m : M3) (d : Int) (k z₁ z₂ z₃ : V3)
    (h₁ : V3.smul m.det z₁ = V3.smul d (m.adj.app ⟨72, 0, 0⟩))
    (h₂ : V3.smul m.det z₂ = V3.smul d (m.adj.app ⟨0, 72, 0⟩))
    (h₃ : V3.smul m.det z₃ = V3.smul d (m.adj.app ⟨0, 0, 72⟩)) :
    V3.smul d (m.adj.app (V3.smul 72 k)) = V3.smul m.det (comb k z₁ z₂ z₃) := by
  generalize m.adj = A at h₁ h₂ h₃ ⊢
  generalize m.det = D at h₁ h₂ h₃ ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := A
  obtain ⟨k1, k2, k3⟩ := k
  obtain ⟨b1, b2, b3⟩ := z₁; obtain ⟨c1, c2, c3⟩ := z₂; obtain ⟨e1, e2, e3⟩ := z₃
  simp only [M3.app, V3.smul, comb, V3.mk.injEq] at h₁ h₂ h₃ ⊢
  obtain ⟨h11, h12, h13⟩ := h₁; obtain ⟨h21, h22, h23⟩ := h₂; obtain ⟨h31, h32, h33⟩ := h₃
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- In a group list, the powers (of every sign) of a translation. -/
theorem tpow {S : List Op} (hS : IsGroupList S) {z : V3} (h : (⟨M3.one, z.red⟩ : Op) ∈ S) :
    ∀ c : Int, (⟨M3.one, (V3.smul c z).red⟩ : Op) ∈ S := by
  have nat : ∀ (z : V3), (⟨M3.one, z.red⟩ : Op) ∈ S → ∀ n : Nat, (⟨M3.one, (V3.smul n z).red⟩ : Op) ∈ S := by
    intro z hz n
    induction n with
    | zero =>
      have : (⟨M3.one, (V3.smul ((0 : Nat) : Int) z).red⟩ : Op) = Op.one := by
        simp [V3.smul, V3.red, Op.one]
      rw [this]; exact hS.one_mem
    | succ n ih =>
      have e : (⟨M3.one, z.red⟩ : Op).mul ⟨M3.one, (V3.smul n z).red⟩ = ⟨M3.one, (V3.smul ((n + 1 : Nat) : Int) z).red⟩ := by
        obtain ⟨x, y, w⟩ := z
        simp only [Op.mul, M3.one_mul, M3.one_app, V3.add, V3.red, V3.smul, Op.mk.injEq, V3.mk.injEq, true_and]
        simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      rw [← e]; exact hS.mul_mem _ hz _ ih
  have neg : (⟨M3.one, (V3.smul (-1) z).red⟩ : Op) ∈ S := by
    obtain ⟨b, hb, hzb, _⟩ := hS.inv_mem _ h
    have hbr := hS.reduced b hb
    obtain ⟨br, ⟨bx, by_, bz⟩⟩ := b
    simp only [Op.mul, Op.one, M3.one_mul, Op.mk.injEq] at hzb
    obtain ⟨hr, ht⟩ := hzb
    subst hr
    simp only [M3.one_app, V3.add, V3.red, V3.mk.injEq] at ht
    simp only [Op.reduced, Bool.and_eq_true, decide_eq_true_eq] at hbr
    have : (⟨M3.one, (V3.smul (-1) z).red⟩ : Op) = ⟨M3.one, ⟨bx, by_, bz⟩⟩ := by
      obtain ⟨x, y, w⟩ := z
      simp only [V3.smul, V3.red, Op.mk.injEq, V3.mk.injEq, true_and] at ht ⊢
      refine ⟨?_, ?_, ?_⟩ <;> omega
    rw [this]; exact hb
  intro c
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · exact nat z h n
  · have e : V3.smul (-(n : Int)) z = V3.smul n (V3.smul (-1) z) := by
      obtain ⟨x, y, w⟩ := z
      simp only [V3.smul, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
    rw [e]; exact nat _ neg n

/-- The conjugate of a product, reduction included: the product of the conjugates' exact parts, less the conjugate of
the lattice vector the reduction took away. -/
theorem conjOp_mul {q : Tr} {a b x y : Op} {z₁ z₂ z₃ : V3}
    (ha : conjOp q a = some x) (hb : conjOp q b = some y)
    (h₁ : V3.smul q.m.det z₁ = V3.smul q.d (q.m.adj.app ⟨72, 0, 0⟩))
    (h₂ : V3.smul q.m.det z₂ = V3.smul q.d (q.m.adj.app ⟨0, 72, 0⟩))
    (h₃ : V3.smul q.m.det z₃ = V3.smul q.d (q.m.adj.app ⟨0, 0, 72⟩)) :
    ∃ y₁ y₂ k, x.t = y₁.red ∧ y.t = y₂.red ∧
      conjOp q (a.mul b) = some ⟨x.r.mul y.r, (V3.sub (V3.add (x.r.app y₂) y₁) (comb k z₁ z₂ z₃)).red⟩ := by
  obtain ⟨hD, hXa, y₁, hy₁, hxt⟩ := conjOp_spec ha
  obtain ⟨_, hXb, y₂, hy₂, hyt⟩ := conjOp_spec hb
  have hab_r : (a.mul b).r = a.r.mul b.r := rfl
  have hab_t : (a.mul b).t = (V3.add (a.r.app b.t) a.t).red := rfl
  generalize hvd : V3.add (a.r.app b.t) a.t = v at hab_t
  have hv : v.red = V3.sub v (V3.smul 72 ⟨v.x / 72, v.y / 72, v.z / 72⟩) := by
    obtain ⟨v1, v2, v3⟩ := v
    simp only [V3.red, V3.sub, V3.smul, V3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> exact Int.emod_def _ _
  refine ⟨y₁, y₂, ⟨v.x / 72, v.y / 72, v.z / 72⟩, hxt, hyt, ?_⟩
  refine conjOp_of hD ?_ ?_
  · rw [hab_r]; exact M3.conj_mul_exact hD hXa hXb
  · rw [hab_t, hab_r, hv, tnum_sub, lattice_part q.m q.d _ z₁ z₂ z₃ h₁ h₂ h₃]
    generalize comb ⟨v.x / 72, v.y / 72, v.z / 72⟩ z₁ z₂ z₃ = C
    rw [← hvd, ← conj_affine_mul hD hXa hy₁ hy₂]
    generalize V3.add (x.r.app y₂) y₁ = P
    obtain ⟨p1, p2, p3⟩ := P; obtain ⟨c1, c2, c3⟩ := C
    simp only [V3.smul, V3.sub, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The same element, assembled inside the target group from the conjugates and the carried lattice translations. -/
theorem mem_of_parts {S : List Op} (hS : IsGroupList S) {X₁ X₂ : M3} {y₁ y₂ k z₁ z₂ z₃ : V3}
    (hx : (⟨X₁, y₁.red⟩ : Op) ∈ S) (hy : (⟨X₂, y₂.red⟩ : Op) ∈ S) (h₁ : (⟨M3.one, z₁.red⟩ : Op) ∈ S)
    (h₂ : (⟨M3.one, z₂.red⟩ : Op) ∈ S) (h₃ : (⟨M3.one, z₃.red⟩ : Op) ∈ S) :
    (⟨X₁.mul X₂, (V3.sub (V3.add (X₁.app y₂) y₁) (comb k z₁ z₂ z₃)).red⟩ : Op) ∈ S := by
  have t₁ := tpow hS h₁ (-k.x)
  have t₂ := tpow hS h₂ (-k.y)
  have t₃ := tpow hS h₃ (-k.z)
  have e : (⟨X₁.mul X₂, (V3.sub (V3.add (X₁.app y₂) y₁) (comb k z₁ z₂ z₃)).red⟩ : Op) =
      (⟨M3.one, (V3.smul (-k.x) z₁).red⟩ : Op).mul ((⟨M3.one, (V3.smul (-k.y) z₂).red⟩ : Op).mul
        ((⟨M3.one, (V3.smul (-k.z) z₃).red⟩ : Op).mul ((⟨X₁, y₁.red⟩ : Op).mul ⟨X₂, y₂.red⟩))) := by
    simp only [Op.mul, M3.one_mul, M3.one_app, Op.mk.injEq, true_and]
    obtain ⟨k1, k2, k3⟩ := k
    obtain ⟨b1, b2, b3⟩ := z₁; obtain ⟨c1, c2, c3⟩ := z₂; obtain ⟨e1, e2, e3⟩ := z₃
    obtain ⟨u1, u2, u3⟩ := y₁; obtain ⟨w1, w2, w3⟩ := y₂
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := X₁
    simp only [M3.app, V3.add, V3.sub, V3.smul, V3.red, comb, V3.mk.injEq, Op.emod_lin, Int.add_emod_emod,
      Int.emod_add_emod]
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [Int.neg_mul]; omega)
  rw [e]
  exact hS.mul_mem _ t₁ _ (hS.mul_mem _ t₂ _ (hS.mul_mem _ t₃ _ (hS.mul_mem _ hx _ hy)))

theorem M3.smul_cancel {k : Int} (hk : k ≠ 0) {a b : M3} (h : M3.smul k a = M3.smul k b) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  simp only [M3.smul, M3.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨Int.eq_of_mul_eq_mul_left hk h1, Int.eq_of_mul_eq_mul_left hk h2, Int.eq_of_mul_eq_mul_left hk h3,
    Int.eq_of_mul_eq_mul_left hk h4, Int.eq_of_mul_eq_mul_left hk h5, Int.eq_of_mul_eq_mul_left hk h6,
    Int.eq_of_mul_eq_mul_left hk h7, Int.eq_of_mul_eq_mul_left hk h8, Int.eq_of_mul_eq_mul_left hk h9⟩

theorem tnum_one (m : M3) (d : Int) (u w : V3) : tnum m d u M3.one w = V3.smul d (m.adj.app w) := by
  unfold tnum
  rw [M3.one_app]
  congr 2
  obtain ⟨u1, u2, u3⟩ := u; obtain ⟨w1, w2, w3⟩ := w
  simp only [V3.add, V3.sub, V3.smul, V3.mk.injEq]; omega

theorem conj_one_mat (m : M3) : (m.adj.mul M3.one).mul m = M3.smul m.det M3.one := by
  rw [M3.mul_one, M3.adj_mul]

/-- The conjugate of a pure translation is a pure translation. -/
theorem unit_conj {q : Tr} {e ζ : Op} (he : e.r = M3.one) (h : conjOp q e = some ζ) :
    q.m.det ≠ 0 ∧ ∃ z, ζ = ⟨M3.one, z.red⟩ ∧ V3.smul q.m.det z = V3.smul q.d (q.m.adj.app e.t) := by
  obtain ⟨hD, hX, z, hz, ht⟩ := conjOp_spec h
  rw [he, conj_one_mat] at hX
  rw [he, tnum_one] at hz
  refine ⟨hD, z, ?_, hz⟩
  obtain ⟨ζr, ζt⟩ := ζ
  simp only at ht hX
  rw [M3.smul_cancel hD hX, ht]

theorem conj_one {q : Tr} (hD : q.m.det ≠ 0) : conjOp q Op.one = some Op.one := by
  have := conjOp_of (g := Op.one) (X := M3.one) (y := ⟨0, 0, 0⟩) hD (conj_one_mat q.m) (by
    show V3.smul q.m.det ⟨0, 0, 0⟩ = tnum q.m q.d q.u M3.one ⟨0, 0, 0⟩
    rw [tnum_one]; simp [V3.smul, M3.app])
  rw [this]; rfl

/-- `checkTr_groups`: if a transformation carries the generators and the three lattice translations of a group into a group list
`S`, it carries every element of the generated group into `S`. Each generated element is a word (`wordsOk_sound`); the conjugate
of a product is the product of the conjugates up to the conjugate of the lattice vector that the reduction took away
(`M3.conj_mul_exact`, `conj_affine_mul`), which is in `S` because the lattice translations are carried and `S` is a group. -/
theorem carries_generated {q : Tr} {gens S : List Op} (hS : IsGroupList S) (hc : carries q gens S = true) :
    ∀ g, Generated gens g → ∃ x, conjOp q g = some x ∧ x ∈ S := by
  have hall := carries_sound hc
  have unit : ∀ e ∈ unitTranslations, e ∈ gens ++ unitTranslations := fun e he => List.mem_append.mpr (Or.inr he)
  obtain ⟨ζ₁, hζ₁, hm₁⟩ := hall ⟨M3.one, ⟨72, 0, 0⟩⟩ (unit _ (by simp [unitTranslations]))
  obtain ⟨ζ₂, hζ₂, hm₂⟩ := hall ⟨M3.one, ⟨0, 72, 0⟩⟩ (unit _ (by simp [unitTranslations]))
  obtain ⟨ζ₃, hζ₃, hm₃⟩ := hall ⟨M3.one, ⟨0, 0, 72⟩⟩ (unit _ (by simp [unitTranslations]))
  obtain ⟨hD, z₁, rfl, hz₁⟩ := unit_conj rfl hζ₁
  obtain ⟨_, z₂, rfl, hz₂⟩ := unit_conj rfl hζ₂
  obtain ⟨_, z₃, rfl, hz₃⟩ := unit_conj rfl hζ₃
  intro g hg
  induction hg with
  | one => exact ⟨Op.one, conj_one hD, hS.one_mem⟩
  | step _ hgm ih =>
    obtain ⟨x, hx, hxS⟩ := ih
    obtain ⟨y, hy, hyS⟩ := hall _ (List.mem_append.mpr (Or.inl hgm))
    obtain ⟨y₁, y₂, k, hxt, hyt, he⟩ := conjOp_mul hx hy hz₁ hz₂ hz₃
    refine ⟨_, he, mem_of_parts hS ?_ ?_ hm₁ hm₂ hm₃⟩
    · obtain ⟨xr, xt⟩ := x; simp only at hxt; subst hxt; exact hxS
    · obtain ⟨yr, yt⟩ := y; simp only at hyt; subst hyt; exact hyS

/-- `checkTr_groups` for the transformation certificate: when `checkTr` accepts and both lists are groups, `Q⁻¹ S Q` lies in `S₀`
and `Q S₀ Q⁻¹` lies in `S`, element by element of the generated groups, not only their generators. -/
theorem checkTr_groups {q : Tr} {gS lS gS₀ lS₀ : List Op} (h : checkTr q gS lS gS₀ lS₀ = true)
    (hS : IsGroupList lS) (hS₀ : IsGroupList lS₀) :
    (∀ g, Generated gS g → ∃ x, conjOp q g = some x ∧ x ∈ lS₀) ∧
    ∃ qi, invTr q = some qi ∧ ∀ g, Generated gS₀ g → ∃ x, conjOp qi g = some x ∧ x ∈ lS := by
  simp only [checkTr, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨carries_generated hS₀ h1, ?_⟩
  split at h2
  · rename_i qi hqi
    exact ⟨qi, hqi, carries_generated hS h2⟩
  · simp at h2

end Antza
