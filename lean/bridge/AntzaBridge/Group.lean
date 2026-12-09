import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import Antza

/-!
# The checker's groups in Mathlib's language (D17, N33)

`antzalean` checks lists of reduced operators: `IsGroupList S` says that a list is closed, holds the identity and the
inverses (`Lagrange.lean`), and `checkSub` that one list is a subgroup of another of a stated index. Here, with Mathlib:

* the reduced operators with unimodular rotation part form a group (`AOp`, a Mathlib `Group`): the affine group of
  the lattice's symmetries modulo the lattice, its translations in seventy-seconds;
* every list the checker accepts as a group is a Mathlib `Subgroup` of it (`toSubgroup`), with as many elements as the
  list has (`card_toSubgroup`);
* an accepted subgroup certificate's index is Mathlib's relative index (`checkSub_relIndex`).

So the checker's words "group", "subgroup" and "index" are those of standard mathematics. The checker itself stays on
Lean's core alone (D2): this package only reads it.
-/

namespace Antza.Bridge

open Antza

theorem det_mul (a b : M3) : (a.mul b).det = a.det * b.det := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  simp only [M3.det, M3.mul]; ring

theorem det_one : M3.one.det = 1 := by decide

/-- A reduced operator whose rotation part is invertible over the integers. -/
def Uni (o : Op) : Prop := o.reduced = true ∧ (o.r.det = 1 ∨ o.r.det = -1)

/-- The affine group of the lattice modulo the lattice: reduced operators with unimodular rotation part. -/
abbrev AOp : Type := {o : Op // Uni o}

/-- The inverse of a unimodular matrix: det · adj. -/
def rinv (R : M3) : M3 := M3.smul R.det R.adj

/-- The inverse operator `{R⁻¹ | −R⁻¹ t}`, reduced. -/
def opInv (o : Op) : Op := ⟨rinv o.r, (V3.smul (-1) ((rinv o.r).app o.t)).red⟩

theorem sq_det {R : M3} (h : R.det = 1 ∨ R.det = -1) : R.det * R.det = 1 := by
  rcases h with h | h <;> rw [h] <;> rfl

theorem smul_one_one : M3.smul 1 M3.one = M3.one := by decide

theorem rinv_mul {R : M3} (h : R.det = 1 ∨ R.det = -1) : (rinv R).mul R = M3.one := by
  unfold rinv
  rw [M3.smul_mul, M3.adj_mul, M3.smul_smul, sq_det h, smul_one_one]

theorem det_rinv {R : M3} (h : R.det = 1 ∨ R.det = -1) : (rinv R).det = 1 ∨ (rinv R).det = -1 := by
  unfold rinv
  rw [M3.det_smul, M3.det_adj]
  rcases h with h | h <;> rw [h] <;> decide

theorem red_reduced (r : M3) (v : V3) : (⟨r, v.red⟩ : Op).reduced = true := by
  simp [Op.reduced, V3.red, Int.emod_nonneg, Int.emod_lt_of_pos]

theorem uni_mul {a b : Op} (ha : Uni a) (hb : Uni b) : Uni (a.mul b) := by
  refine ⟨Op.mul_reduced a b, ?_⟩
  show (a.r.mul b.r).det = 1 ∨ (a.r.mul b.r).det = -1
  rw [det_mul]
  rcases ha.2 with h | h <;> rcases hb.2 with h' | h' <;> rw [h, h'] <;> simp

theorem uni_one : Uni Op.one := ⟨by decide, Or.inl det_one⟩

theorem uni_inv {a : Op} (ha : Uni a) : Uni (opInv a) := ⟨red_reduced _ _, det_rinv ha.2⟩

instance : Mul AOp := ⟨fun a b => ⟨a.1.mul b.1, uni_mul a.2 b.2⟩⟩
instance : One AOp := ⟨⟨Op.one, uni_one⟩⟩
instance : Inv AOp := ⟨fun a => ⟨opInv a.1, uni_inv a.2⟩⟩

theorem opInv_mul {a : Op} (ha : Uni a) : (opInv a).mul a = Op.one := by
  obtain ⟨r, ⟨x, y, z⟩⟩ := a
  simp only [opInv, Op.mul, Op.one, Op.mk.injEq]
  refine ⟨rinv_mul ha.2, ?_⟩
  generalize (rinv r).app ⟨x, y, z⟩ = w
  obtain ⟨w1, w2, w3⟩ := w
  simp only [V3.smul, V3.add, V3.red, V3.mk.injEq]
  omega

instance : Group AOp :=
  Group.ofLeftAxioms
    (fun a b c => Subtype.ext (Op.mul_assoc a.1 b.1 c.1))
    (fun a => Subtype.ext (Op.one_mul a.1 a.2.1))
    (fun a => Subtype.ext (opInv_mul a.2))

/-- Every element of a group list has a unimodular rotation: its inverse is in the list, and the determinants multiply
to 1. -/
theorem uni_of_mem {S : List Op} (hS : IsGroupList S) {a : Op} (ha : a ∈ S) : Uni a := by
  refine ⟨hS.reduced a ha, ?_⟩
  obtain ⟨b, _, hab, _⟩ := hS.inv_mem a ha
  have h := congrArg (fun o : Op => o.r.det) hab
  simp only [Op.mul, Op.one, det_mul, det_one] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

/-- A group list as a Mathlib subgroup of the affine group modulo the lattice. -/
def toSubgroup (S : List Op) (hS : IsGroupList S) : Subgroup AOp where
  carrier := {x | x.1 ∈ S}
  one_mem' := hS.one_mem
  mul_mem' := fun {a b} ha hb => hS.mul_mem a.1 ha b.1 hb
  inv_mem' := by
    intro x hx
    obtain ⟨b, hb, hab, _⟩ := hS.inv_mem x.1 hx
    have h1 : x * (⟨b, uni_of_mem hS hb⟩ : AOp) = 1 := Subtype.ext hab
    have h2 : (⟨b, uni_of_mem hS hb⟩ : AOp) = x⁻¹ := eq_inv_of_mul_eq_one_right h1
    show (x⁻¹).1 ∈ S
    rw [← h2]; exact hb

theorem mem_toSubgroup {S : List Op} {hS : IsGroupList S} {x : AOp} : x ∈ toSubgroup S hS ↔ x.1 ∈ S := Iff.rfl

/-- The subgroup has exactly as many elements as the list. -/
theorem card_toSubgroup (S : List Op) (hS : IsGroupList S) : Nat.card (toSubgroup S hS) = S.length := by
  have e : (toSubgroup S hS) ≃ {o : Op // o ∈ S.toFinset} :=
    { toFun := fun x => ⟨x.1.1, List.mem_toFinset.mpr x.2⟩
      invFun := fun o => ⟨⟨o.1, uni_of_mem hS (List.mem_toFinset.mp o.2)⟩, List.mem_toFinset.mp o.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hS.nodup]

/-- An accepted subgroup certificate states Mathlib's relative index: H's subgroup has index n in G's. -/
theorem checkSub_relIndex {G H : List Op} {n : Nat} (h : checkSub G H n = true) (hG : IsGroupList G)
    (hH : IsGroupList H) : (toSubgroup H hH).relIndex (toSubgroup G hG) = n := by
  obtain ⟨_, _, _, hsub, _, _, hlen⟩ := checkSub_sound h
  have hle : toSubgroup H hH ≤ toSubgroup G hG := fun x hx => hsub x.1 hx
  have hc := Subgroup.card_mul_index ((toSubgroup H hH).subgroupOf (toSubgroup G hG))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, card_toSubgroup, card_toSubgroup, hlen] at hc
  have hpos : 0 < H.length := List.length_pos_of_mem hH.one_mem
  have : H.length * ((toSubgroup H hH).subgroupOf (toSubgroup G hG)).index = H.length * n := by
    rw [hc, Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hpos this

end Antza.Bridge
