import Antza.Op
import Antza.Lattice

/-!
# Transformations between settings

A change of basis and origin `Q = (P, p)` is kept exactly as `P = M / d` and `p = u / 24`. An operator `{W|w}`
becomes `Q⁻¹ {W|w} Q = {P⁻¹ W P | P⁻¹ (W p + w − p)}`. In integers, with `A = adj M` and `D = det M`:
`P⁻¹ W P = A W M / D`, and the translation in seventy-seconds (p is 3u of them) is `d A (3 W u + w − 3 u) / D`.
`conjOp` returns `none` when a division is not exact (the image is not an operator in seventy-seconds of the target
basis). This is the arithmetic
of `crates/group/src/transform.rs`, written again here.

The transformation certificate (`checkTr`): every generator and every lattice translation of the first group,
conjugated, is an operator of the second; and the same with `Q⁻¹` the other way. Then `Q⁻¹ S Q` and `S₀` are the same
group, provided conjugation is a homomorphism. `M3.conj_mul_exact` proves the algebra that rests on, for the matrix parts:
`adj M · M = det M · I` and `(A W₁ M)(A W₂ M) = D · (A W₁ W₂ M)`, so that when both conjugates exist the conjugate of
the product is the product of the conjugates. The translation parts' version is `conj_affine_mul` (below), and the lift from the
generators to every element of the group is `checkTr_groups` (`Generate.lean`).
-/

namespace Antza

namespace M3

/-- The adjugate, entry by entry (as `adj` in `crates/group/src/transform.rs`). -/
def adj (m : M3) : M3 :=
  ⟨m.a22 * m.a33 - m.a23 * m.a32, m.a13 * m.a32 - m.a12 * m.a33, m.a12 * m.a23 - m.a13 * m.a22,
   m.a23 * m.a31 - m.a21 * m.a33, m.a11 * m.a33 - m.a13 * m.a31, m.a13 * m.a21 - m.a11 * m.a23,
   m.a21 * m.a32 - m.a22 * m.a31, m.a12 * m.a31 - m.a11 * m.a32, m.a11 * m.a22 - m.a12 * m.a21⟩

def smul (k : Int) (m : M3) : M3 :=
  ⟨k * m.a11, k * m.a12, k * m.a13, k * m.a21, k * m.a22, k * m.a23, k * m.a31, k * m.a32, k * m.a33⟩

theorem adj_mul (m : M3) : m.adj.mul m = smul m.det one := by
  simp only [adj, mul, smul, det, one, mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_adj (m : M3) : m.mul m.adj = smul m.det one := by
  simp only [adj, mul, smul, det, one, mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_smul (a b : M3) (k : Int) : a.mul (smul k b) = smul k (a.mul b) := by
  simp only [mul, smul, mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem smul_mul (a b : M3) (k : Int) : (smul k a).mul b = smul k (a.mul b) := by
  simp only [mul, smul, mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- `M3.conj_mul_exact` (matrix part): `(A W₁ M)(A W₂ M) = det M · (A (W₁ W₂) M)` with `A = adj M`: conjugation by `M`, scaled by
its determinant, is multiplicative. -/
theorem conj_mul (m w₁ w₂ : M3) :
    ((m.adj.mul w₁).mul m).mul ((m.adj.mul w₂).mul m) = smul m.det ((m.adj.mul (w₁.mul w₂)).mul m) := by
  calc ((m.adj.mul w₁).mul m).mul ((m.adj.mul w₂).mul m)
      = (m.adj.mul w₁).mul ((m.mul m.adj).mul (w₂.mul m)) := by simp only [mul_assoc]
    _ = (m.adj.mul w₁).mul (smul m.det (w₂.mul m)) := by rw [mul_adj, smul_mul, one_mul]
    _ = smul m.det ((m.adj.mul (w₁.mul w₂)).mul m) := by rw [mul_smul]; simp only [mul_assoc]

/-- Exact division of every entry, or `none`. -/
def divExact (m : M3) (k : Int) : Option M3 :=
  if k != 0 && m.a11 % k == 0 && m.a12 % k == 0 && m.a13 % k == 0 && m.a21 % k == 0 && m.a22 % k == 0 &&
     m.a23 % k == 0 && m.a31 % k == 0 && m.a32 % k == 0 && m.a33 % k == 0 then
    some ⟨m.a11 / k, m.a12 / k, m.a13 / k, m.a21 / k, m.a22 / k, m.a23 / k, m.a31 / k, m.a32 / k, m.a33 / k⟩
  else none

/-- `M3.conj_mul_exact` (consequence): when the conjugates of `w₁` and `w₂` exist as integer matrices, the conjugate of `w₁ w₂`
is their product. -/
theorem conj_mul_exact {m w₁ w₂ x₁ x₂ : M3} (hD : m.det ≠ 0)
    (h₁ : (m.adj.mul w₁).mul m = smul m.det x₁) (h₂ : (m.adj.mul w₂).mul m = smul m.det x₂) :
    (m.adj.mul (w₁.mul w₂)).mul m = smul m.det (x₁.mul x₂) := by
  have key := conj_mul m w₁ w₂
  rw [h₁, h₂, smul_mul, mul_smul] at key
  -- key : smul D (smul D (x₁ x₂)) = smul D (A W₁ W₂ M); cancel one factor D entrywise
  revert key
  generalize (m.adj.mul (w₁.mul w₂)).mul m = y
  generalize x₁.mul x₂ = x
  intro key
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := y
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := x
  simp only [smul, mk.injEq] at key ⊢
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := key
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (have := Int.eq_of_mul_eq_mul_left hD k1; grind)
  | (have := Int.eq_of_mul_eq_mul_left hD k2; grind)
  | (have := Int.eq_of_mul_eq_mul_left hD k3; grind)
  | (have := Int.eq_of_mul_eq_mul_left hD k4; grind)
  | (have := Int.eq_of_mul_eq_mul_left hD k5; grind)
  | (have := Int.eq_of_mul_eq_mul_left hD k6; grind)
  | (have := Int.eq_of_mul_eq_mul_left hD k7; grind)
  | (have := Int.eq_of_mul_eq_mul_left hD k8; grind)
  | (have := Int.eq_of_mul_eq_mul_left hD k9; grind)

end M3

/-- A change of basis and origin: `P = m / d`, `p = u / 24`. -/
structure Tr where
  m : M3
  d : Int
  u : V3
deriving Repr

def V3.smul (k : Int) (v : V3) : V3 := ⟨k * v.x, k * v.y, k * v.z⟩
def V3.sub (a b : V3) : V3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- `Q⁻¹ g Q`, or `none` when it is not an operator in seventy-seconds of the target basis. -/
def conjOp (q : Tr) (g : Op) : Option Op := do
  let D := q.m.det
  let A := q.m.adj
  let r ← M3.divExact ((A.mul g.r).mul q.m) D
  let u3 := V3.smul 3 q.u
  let v := V3.sub (V3.add (g.r.app u3) g.t) u3
  let n := V3.smul q.d (A.app v)
  let k := D
  if k != 0 && n.x % k == 0 && n.y % k == 0 && n.z % k == 0 then
    some ⟨r, (V3.mk (n.x / k) (n.y / k) (n.z / k)).red⟩
  else none

/-- `Q⁻¹ = (P⁻¹, −P⁻¹ p)` with a positive denominator, or `none` when `−P⁻¹ p` is not in 24ths. -/
def invTr (q : Tr) : Option Tr :=
  let D := q.m.det
  let s : Int := if D < 0 then -1 else 1
  let A := q.m.adj
  let pu := V3.smul (-q.d) (A.app q.u)
  if D != 0 && pu.x % D == 0 && pu.y % D == 0 && pu.z % D == 0 then
    some ⟨M3.smul (q.d * s) A, s * D, ⟨pu.x / D, pu.y / D, pu.z / D⟩⟩
  else none

/-- The lattice translations of a basis, unreduced (72 seventy-seconds). -/
def unitTranslations : List Op :=
  [⟨M3.one, ⟨72, 0, 0⟩⟩, ⟨M3.one, ⟨0, 72, 0⟩⟩, ⟨M3.one, ⟨0, 0, 72⟩⟩]

/-- `Q` carries the group generated by `gens` into the list `target`: every generator and lattice translation. -/
def carries (q : Tr) (gens target : List Op) : Bool :=
  (gens ++ unitTranslations).all fun g => match conjOp q g with
    | some x => target.contains x
    | none => false

/-- The transformation certificate: `Q` carries S into S₀ and `Q⁻¹` carries S₀ into S. -/
def checkTr (q : Tr) (gS listS gS₀ listS₀ : List Op) : Bool :=
  carries q gS listS₀ && match invTr q with
    | some qi => carries qi gS₀ listS
    | none => false

end Antza

namespace Antza

/-- `checkTr_sound`: what an accepted `carries` means: every generator and every lattice translation of the first group has a
conjugate that is an operator of the target list. For a normaliser element (`checkTr q gens G gens G`) it says that
`q` maps the group into itself, and with `invTr q` both ways. -/
theorem carries_sound {q : Tr} {gens target : List Op} (h : carries q gens target = true) :
    ∀ g ∈ gens ++ unitTranslations, ∃ x, conjOp q g = some x ∧ x ∈ target := by
  intro g hg
  simp only [carries, List.all_eq_true] at h
  have := h g hg
  split at this
  · rename_i x hx
    exact ⟨x, hx, by simpa using this⟩
  · simp at this

/-- `checkTr_sound`, both ways: an accepted transformation certificate carries S into S₀ and its inverse carries S₀ into S. -/
theorem checkTr_sound {q : Tr} {gS lS gS₀ lS₀ : List Op} (h : checkTr q gS lS gS₀ lS₀ = true) :
    (∀ g ∈ gS ++ unitTranslations, ∃ x, conjOp q g = some x ∧ x ∈ lS₀) ∧
    ∃ qi, invTr q = some qi ∧ ∀ g ∈ gS₀ ++ unitTranslations, ∃ x, conjOp qi g = some x ∧ x ∈ lS := by
  simp only [checkTr, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨carries_sound h1, ?_⟩
  split at h2
  · rename_i qi hqi
    exact ⟨qi, hqi, carries_sound h2⟩
  · simp at h2

end Antza

namespace Antza

/-! ## `conj_affine_mul`: conjugation is a homomorphism of whole operators

For exact (unreduced) affine operators `g = {W|w}` the conjugate's translation, scaled by `D = det M`, is
`Tn(g) = d · adj M · (3 W u + w − 3 u)` (seventy-seconds, the origin `p = u/24`). If the conjugates of `g₁` and `g₂`
exist (`D X₁ = adj M · W₁ · M`, `D y₁ = Tn g₁`, `D y₂ = Tn g₂`), then the conjugate of `g₁ g₂ = {W₁W₂ | W₁w₂ + w₁}` is
`{X₁X₂ | X₁ y₂ + y₁}`, the product of the conjugates: the translations here, the matrices in `M3.conj_mul_exact`. -/

namespace V3
theorem add_comm' (u v : V3) : add u v = add v u := by
  cases u; cases v; simp only [add, mk.injEq]; omega
end V3

namespace M3
theorem app_add (a : M3) (u v : V3) : a.app (V3.add u v) = V3.add (a.app u) (a.app v) := by
  obtain ⟨x, y, z⟩ := u; obtain ⟨x', y', z'⟩ := v
  simp only [app, V3.add, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
theorem app_sub (a : M3) (u v : V3) : a.app (V3.sub u v) = V3.sub (a.app u) (a.app v) := by
  obtain ⟨x, y, z⟩ := u; obtain ⟨x', y', z'⟩ := v
  simp only [app, V3.sub, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
theorem app_smul (a : M3) (k : Int) (v : V3) : a.app (V3.smul k v) = V3.smul k (a.app v) := by
  obtain ⟨x, y, z⟩ := v
  simp only [app, V3.smul, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
theorem smul_app (k : Int) (a : M3) (v : V3) : (smul k a).app v = V3.smul k (a.app v) := by
  obtain ⟨x, y, z⟩ := v
  simp only [app, smul, V3.smul, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
theorem one_app (v : V3) : one.app v = v := by
  obtain ⟨x, y, z⟩ := v
  simp only [app, one, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
end M3

/-- The scaled translation numerator of the conjugate of `{W|w}` by `(m/d, u/24)`. -/
def tnum (m : M3) (d : Int) (u : V3) (W : M3) (w : V3) : V3 :=
  V3.smul d (m.adj.app (V3.sub (V3.add (W.app (V3.smul 3 u)) w) (V3.smul 3 u)))

theorem V3.smul_cancel {k : Int} (hk : k ≠ 0) {a b : V3} (h : V3.smul k a = V3.smul k b) : a = b := by
  obtain ⟨x, y, z⟩ := a; obtain ⟨x', y', z'⟩ := b
  simp only [V3.smul, V3.mk.injEq] at h ⊢
  exact ⟨Int.eq_of_mul_eq_mul_left hk h.1, Int.eq_of_mul_eq_mul_left hk h.2.1, Int.eq_of_mul_eq_mul_left hk h.2.2⟩

/-- `conj_affine_mul`: when the conjugates of `{W₁|w₁}` and `{W₂|w₂}` exist, the conjugate of their product is the product of the
conjugates (translation part; the matrix part is `M3.conj_mul_exact`). -/
theorem conj_affine_mul {m : M3} {d : Int} {u : V3} {W₁ W₂ X₁ : M3} {w₁ w₂ y₁ y₂ : V3} (hD : m.det ≠ 0)
    (hX₁ : (m.adj.mul W₁).mul m = M3.smul m.det X₁)
    (hy₁ : V3.smul m.det y₁ = tnum m d u W₁ w₁) (hy₂ : V3.smul m.det y₂ = tnum m d u W₂ w₂) :
    V3.smul m.det (V3.add (X₁.app y₂) y₁) = tnum m d u (W₁.mul W₂) (V3.add (W₁.app w₂) w₁) := by
  -- X₁ (Tn g₂) = d · adj M · W₁ · (3 W₂ u + w₂ − 3 u), after cancelling D
  have key : X₁.app (tnum m d u W₂ w₂) =
      V3.smul d (m.adj.app (W₁.app (V3.sub (V3.add (W₂.app (V3.smul 3 u)) w₂) (V3.smul 3 u)))) := by
    apply V3.smul_cancel hD
    let v₂ := V3.sub (V3.add (W₂.app (V3.smul 3 u)) w₂) (V3.smul 3 u)
    have hM : m.app (tnum m d u W₂ w₂) = V3.smul d (V3.smul m.det v₂) := by
      unfold tnum
      rw [M3.app_smul, ← M3.app_mul, M3.mul_adj, M3.smul_app, M3.one_app]
    calc V3.smul m.det (X₁.app (tnum m d u W₂ w₂))
        = (M3.smul m.det X₁).app (tnum m d u W₂ w₂) := by rw [M3.smul_app]
      _ = ((m.adj.mul W₁).mul m).app (tnum m d u W₂ w₂) := by rw [hX₁]
      _ = (m.adj.mul W₁).app (m.app (tnum m d u W₂ w₂)) := by rw [M3.app_mul]
      _ = (m.adj.mul W₁).app (V3.smul d (V3.smul m.det v₂)) := by rw [hM]
      _ = V3.smul d (V3.smul m.det (m.adj.app (W₁.app v₂))) := by rw [M3.app_smul, M3.app_smul, M3.app_mul]
      _ = V3.smul m.det (V3.smul d (m.adj.app (W₁.app v₂))) := by
        generalize m.adj.app (W₁.app v₂) = z
        obtain ⟨x, y, z⟩ := z
        simp only [V3.smul, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
  have lhs : V3.smul m.det (V3.add (X₁.app y₂) y₁) = V3.add (X₁.app (V3.smul m.det y₂)) (V3.smul m.det y₁) := by
    rw [M3.app_smul]
    obtain ⟨a, b, c⟩ := X₁.app y₂; obtain ⟨a', b', c'⟩ := y₁
    simp only [V3.smul, V3.add, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
  rw [lhs, hy₂, hy₁, key]
  unfold tnum
  -- both sides are d · adj M · (something); the somethings agree: W₁(3W₂u + w₂ − 3u) + 3W₁u + w₁ − 3u
  rw [M3.app_mul W₁ W₂]
  generalize m.adj = A
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := A
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := W₁
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := W₂
  obtain ⟨u1, u2, u3⟩ := u; obtain ⟨s1, s2, s3⟩ := w₁; obtain ⟨t1, t2, t3⟩ := w₂
  simp only [M3.app, V3.add, V3.sub, V3.smul, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

end Antza
