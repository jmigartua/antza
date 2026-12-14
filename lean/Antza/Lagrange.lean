import Antza.Op
import Antza.Group

/-!
# Lagrange's theorem for finite groups of operators, and maximality of prime index

`IsGroupList S`: the list `S` is a finite group of reduced operators modulo the lattice (no repeats, closed, with
the identity and an inverse for every element). Proved here with Lean's core only (no Mathlib):

* `lagrange`: if `H ⊆ K` are group lists, `|H|` divides `|K|`. The proof peels off cosets: a list `L ⊆ K`
  closed under right multiplication by `H` loses the coset `x·H` of its first element, which has exactly `|H|` members
  (left cancellation), and what remains is still closed; by induction `|H|` divides `|L|`.
* `prime_index_maximal`: if `|G| = p·|H|` with `p` prime, every group list between `H` and `G` has `|H|` or
  `|G|` elements: a subgroup of prime index is maximal.
* `groupOk_isGroupList`: what the checker's `groupOk` accepts is a group list, so `checkCert_prime_maximal` applies to every certified
  subgroup of prime index (`checkCert_prime_maximal`).
-/

namespace Antza

/-- A finite group of reduced operators modulo the lattice, as a list. -/
structure IsGroupList (S : List Op) : Prop where
  nodup : S.Nodup
  reduced : ∀ a ∈ S, a.reduced = true
  one_mem : Op.one ∈ S
  mul_mem : ∀ a ∈ S, ∀ b ∈ S, a.mul b ∈ S
  inv_mem : ∀ a ∈ S, ∃ b ∈ S, a.mul b = Op.one ∧ b.mul a = Op.one

theorem cancel_left {K : List Op} (hK : IsGroupList K) {k h₁ h₂ : Op} (hk : k ∈ K)
    (r₁ : h₁.reduced = true) (r₂ : h₂.reduced = true) (e : k.mul h₁ = k.mul h₂) : h₁ = h₂ := by
  obtain ⟨k', _, _, hk'k⟩ := hK.inv_mem k hk
  have h : k'.mul (k.mul h₁) = k'.mul (k.mul h₂) := congrArg (fun z => k'.mul z) e
  rwa [← Op.mul_assoc, ← Op.mul_assoc, hk'k, Op.one_mul _ r₁, Op.one_mul _ r₂] at h

/-- The coset `x·H` as a list. -/
def coset (x : Op) (H : List Op) : List Op := H.map (fun h => x.mul h)

theorem coset_nodup {H K : List Op} (hH : IsGroupList H) (hK : IsGroupList K) {x : Op} (hx : x ∈ K) :
    (coset x H).Nodup := by
  unfold coset List.Nodup
  rw [List.pairwise_map]
  exact hH.nodup.imp_of_mem (fun ha hb hne e => hne (cancel_left hK hx (hH.reduced _ ha) (hH.reduced _ hb) e))

/-- The heart of `lagrange`: a repeat-free list inside `K`, closed under right multiplication by `H`, has a multiple of
`|H|` elements. By induction on a bound of its length. -/
theorem dvd_of_closed {H K : List Op} (hH : IsGroupList H) (hK : IsGroupList K) :
    ∀ (n : Nat) (L : List Op), L.length ≤ n → L.Nodup → (∀ x ∈ L, x ∈ K) →
      (∀ x ∈ L, ∀ h ∈ H, x.mul h ∈ L) → H.length ∣ L.length := by
  intro n
  induction n with
  | zero =>
    intro L hl _ _ _
    rw [Nat.le_zero.mp hl]
    exact Nat.dvd_zero _
  | succ n ih =>
    intro L hl nd inK cl
    match L, hl, nd, inK, cl with
    | [], _, _, _, _ => exact Nat.dvd_zero _
    | x :: xs, hl, nd, inK, cl =>
      have hxK : x ∈ K := inK x List.mem_cons_self
      let C := coset x H
      let L' := (x :: xs).filter (fun y => !(C.contains y))
      have hCsub : ∀ y ∈ C, y ∈ x :: xs := by
        intro y hy
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hy
        exact cl x List.mem_cons_self h hh
      have hxC : x ∈ C := by
        refine List.mem_map.mpr ⟨Op.one, hH.one_mem, ?_⟩
        exact Op.mul_one x (hK.reduced x hxK)
      have hCnd : C.Nodup := coset_nodup hH hK hxK
      have hL'nd : L'.Nodup := nd.filter _
      have hmemL' : ∀ y, y ∈ L' ↔ y ∈ x :: xs ∧ y ∉ C := by
        intro y
        simp [L', List.mem_filter]
      have hperm : (x :: xs).Perm (C ++ L') := by
        rw [List.perm_ext_iff_of_nodup nd]
        · intro a
          constructor
          · intro ha
            by_cases hc : a ∈ C
            · exact List.mem_append.mpr (Or.inl hc)
            · exact List.mem_append.mpr (Or.inr ((hmemL' a).mpr ⟨ha, hc⟩))
          · intro ha
            rcases List.mem_append.mp ha with hc | hl'
            · exact hCsub a hc
            · exact ((hmemL' a).mp hl').1
        · rw [List.nodup_append]
          refine ⟨hCnd, hL'nd, ?_⟩
          intro a ha b hb hab
          rw [← hab] at hb
          exact ((hmemL' a).mp hb).2 ha
      have hlen : (x :: xs).length = H.length + L'.length := by
        rw [hperm.length_eq, List.length_append]
        simp [C, coset]
      have hshort : L'.length < (x :: xs).length := by
        rw [List.length_filter_lt_length_iff_exists]
        exact ⟨x, List.mem_cons_self, by simp [hxC]⟩
      have hL'K : ∀ y ∈ L', y ∈ K := fun y hy => inK y ((hmemL' y).mp hy).1
      have hL'cl : ∀ y ∈ L', ∀ h ∈ H, y.mul h ∈ L' := by
        intro y hy h hh
        obtain ⟨hyL, hyC⟩ := (hmemL' y).mp hy
        refine (hmemL' _).mpr ⟨cl y hyL h hh, ?_⟩
        intro hyhC
        apply hyC
        obtain ⟨h₂, hh₂, e⟩ := List.mem_map.mp hyhC
        obtain ⟨h', hh', hhh', _⟩ := hH.inv_mem h hh
        refine List.mem_map.mpr ⟨h₂.mul h', hH.mul_mem _ hh₂ _ hh', ?_⟩
        -- x (h₂ h') = (x h₂) h' = (y h) h' = y (h h') = y
        rw [← Op.mul_assoc, e, Op.mul_assoc, hhh', Op.mul_one y (hK.reduced y (inK y hyL))]
      have := ih L' (by omega) hL'nd hL'K hL'cl
      rw [hlen]
      exact Nat.dvd_add (Nat.dvd_refl _) this

/-- `lagrange` (Lagrange): for group lists `H ⊆ K`, `|H|` divides `|K|`. -/
theorem lagrange {H K : List Op} (hH : IsGroupList H) (hK : IsGroupList K) (sub : ∀ x ∈ H, x ∈ K) :
    H.length ∣ K.length :=
  dvd_of_closed hH hK K.length K (Nat.le_refl _) hK.nodup (fun _ h => h)
    (fun x hx h hh => hK.mul_mem x hx h (sub h hh))

/-- A prime number, written out (Lean's core has no `Nat.Prime`). -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- `checkCert_prime_maximal`: a subgroup of prime index is maximal: every group list between `H` and `G` has `|H|` or `|G|` elements. -/
theorem prime_index_maximal {H K G : List Op} {p : Nat} (hH : IsGroupList H) (hK : IsGroupList K)
    (hG : IsGroupList G) (hHK : ∀ x ∈ H, x ∈ K) (hKG : ∀ x ∈ K, x ∈ G) (hp : IsPrime p)
    (hidx : G.length = p * H.length) : K.length = H.length ∨ K.length = G.length := by
  obtain ⟨a, ha⟩ := lagrange hH hK hHK
  obtain ⟨b, hb⟩ := lagrange hK hG hKG
  have hpos : 0 < H.length := List.length_pos_of_mem hH.one_mem
  have hab : p = a * b := by
    have : H.length * p = H.length * (a * b) := by
      rw [Nat.mul_comm H.length p, ← hidx, hb, ha, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hpos this
  rcases hp.2 a ⟨b, hab⟩ with h1 | hpa
  · left; rw [ha, h1, Nat.mul_one]
  · right; rw [hidx, ha, hpa, Nat.mul_comm]

/-- Every element has an inverse in the list (checked by `groupOk`). -/
def hasInv (S : List Op) : Bool := S.all fun a => S.any fun b => a.mul b == Op.one && b.mul a == Op.one

theorem groupOk_isGroupList {S : List Op} (h : groupOk S = true) : IsGroupList S := by
  simp only [groupOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr, hc⟩, h1⟩, hn⟩, hi⟩ := h
  refine ⟨hn, ?_, by simpa using h1, closed_iff.mp hc, ?_⟩
  · simpa [List.all_eq_true] using hr
  · intro a ha
    simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hi
    exact hi a ha

/-- `checkCert_prime_maximal` for certificates: if `checkCert` accepts a subgroup of prime index, it is maximal in G (among group lists). -/
theorem checkCert_prime_maximal {c : Claim} (h : checkCert c = true) (hp : IsPrime c.index) :
    ∀ K, IsGroupList K → (∀ x ∈ c.H, x ∈ K) → (∀ x ∈ K, x ∈ c.G) →
      K.length = c.H.length ∨ K.length = c.G.length := by
  have hs : checkSub c.G c.H c.index = true := by
    simp only [checkCert, Bool.and_eq_true] at h; exact h.2
  simp only [checkSub, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨hlen, _⟩, hG⟩, hH⟩ := hs
  intro K hK hHK hKG
  exact prime_index_maximal (groupOk_isGroupList hH) hK (groupOk_isGroupList hG) hHK hKG hp hlen

end Antza
