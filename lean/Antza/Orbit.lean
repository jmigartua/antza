import Antza.Lagrange

/-!
# Orbit and stabiliser

A finite group of operators `G` (a group list) acting on a type `X`: `act g y` with the identity acting trivially and
the product acting as the composition. For a point `x`, its stabiliser (the elements of `G` that fix it) and its orbit
(the points `G` sends it to, each once). `orbit_stab`: `|orbit| · |stab| = |G|`. With Lean's core only, as Lagrange (`lagrange`).

The proof: the elements sending `x` to a given point `act g x` are exactly the coset `g · stab`, so each fibre has
`|stab|` elements (`fibre_length`); `G` is the disjoint union of the fibres over the orbit (`length_eq_sum_fibres`).
-/

namespace Antza

variable {X : Type} [DecidableEq X]

/-- An action of the group list `G` on `X`. -/
structure IsAction (G : List Op) (act : Op → X → X) : Prop where
  one : ∀ y, act Op.one y = y
  mul : ∀ a ∈ G, ∀ b ∈ G, ∀ y, act (a.mul b) y = act a (act b y)

def stab (G : List Op) (act : Op → X → X) (x : X) : List Op := G.filter (fun g => act g x == x)

/-- Each value once, the first occurrence kept from the right. -/
def dedupL : List X → List X
  | [] => []
  | a :: l => if a ∈ dedupL l then dedupL l else a :: dedupL l

theorem mem_dedupL {y : X} : ∀ {l : List X}, y ∈ dedupL l ↔ y ∈ l
  | [] => by simp [dedupL]
  | a :: l => by
    unfold dedupL
    split
    · rename_i h
      rw [mem_dedupL, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ mem_dedupL.mp h) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_dedupL]

theorem dedupL_nodup : ∀ (l : List X), (dedupL l).Nodup
  | [] => by simp [dedupL]
  | a :: l => by
    unfold dedupL
    split
    · exact dedupL_nodup l
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, dedupL_nodup l⟩

def orbit (G : List Op) (act : Op → X → X) (x : X) : List X := dedupL (G.map (fun g => act g x))

/-- The elements of `G` sending `x` to `y`. -/
def fibre (G : List Op) (act : Op → X → X) (x y : X) : List Op := G.filter (fun g => act g x == y)

theorem mem_stab {G : List Op} {act : Op → X → X} {x : X} {g : Op} : g ∈ stab G act x ↔ g ∈ G ∧ act g x = x := by
  simp [stab]

theorem mem_fibre {G : List Op} {act : Op → X → X} {x y : X} {g : Op} :
    g ∈ fibre G act x y ↔ g ∈ G ∧ act g x = y := by
  simp [fibre]

theorem mem_orbit {G : List Op} {act : Op → X → X} {x y : X} : y ∈ orbit G act x ↔ ∃ g ∈ G, act g x = y := by
  simp [orbit, mem_dedupL]

theorem orbit_nodup (G : List Op) (act : Op → X → X) (x : X) : (orbit G act x).Nodup := dedupL_nodup _

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hl, h => by
    simp only [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨b, hb, hba⟩ => hl.1 ?_, nodup_map_on hl.2 (fun x hx y hy => h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    rw [← h b (List.mem_cons_of_mem a hb) a List.mem_cons_self hba]; exact hb

theorem sum_map_add {α : Type} (f g : α → Nat) : ∀ (l : List α),
    (l.map fun y => f y + g y).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_map_add f g l]; omega

theorem sum_map_zero {α : Type} : ∀ (l : List α), (l.map fun _ => (0 : Nat)).sum = 0
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, sum_map_zero l]

/-- The inverse of an element of a group list, in the list. -/
theorem inv_spec {G : List Op} (hG : IsGroupList G) {a : Op} (ha : a ∈ G) :
    ∃ b ∈ G, a.mul b = Op.one ∧ b.mul a = Op.one := hG.inv_mem a ha

/-- The stabiliser is a group list. -/
theorem stab_isGroupList {G : List Op} {act : Op → X → X} (hG : IsGroupList G) (hA : IsAction G act) (x : X) :
    IsGroupList (stab G act x) := by
  refine ⟨hG.nodup.filter _, fun a ha => hG.reduced a (mem_stab.mp ha).1, ?_, ?_, ?_⟩
  · exact mem_stab.mpr ⟨hG.one_mem, hA.one x⟩
  · intro a ha b hb
    obtain ⟨haG, hax⟩ := mem_stab.mp ha
    obtain ⟨hbG, hbx⟩ := mem_stab.mp hb
    exact mem_stab.mpr ⟨hG.mul_mem a haG b hbG, by rw [hA.mul a haG b hbG, hbx, hax]⟩
  · intro a ha
    obtain ⟨haG, hax⟩ := mem_stab.mp ha
    obtain ⟨b, hbG, hab, hba⟩ := hG.inv_mem a haG
    refine ⟨b, mem_stab.mpr ⟨hbG, ?_⟩, hab, hba⟩
    have := hA.mul b hbG a haG x
    rw [hba, hA.one, hax] at this
    exact this.symm

/-- Each fibre over a point of the orbit has as many elements as the stabiliser: `h ↦ g⁻¹ h` and back. -/
theorem fibre_length {G : List Op} {act : Op → X → X} (hG : IsGroupList G) (hA : IsAction G act) {x : X} {g : Op}
    (hg : g ∈ G) : (fibre G act x (act g x)).length = (stab G act x).length := by
  obtain ⟨gi, hgi, hggi, hgig⟩ := hG.inv_mem g hg
  have hS := stab_isGroupList hG hA x
  have hF : (fibre G act x (act g x)).Nodup := hG.nodup.filter _
  -- the maps h ↦ gi·h (fibre → stab) and s ↦ g·s (stab → fibre), injective by left cancellation in G
  have to_stab : ∀ h ∈ fibre G act x (act g x), gi.mul h ∈ stab G act x := by
    intro h hh
    obtain ⟨hG', hhx⟩ := mem_fibre.mp hh
    refine mem_stab.mpr ⟨hG.mul_mem gi hgi h hG', ?_⟩
    rw [hA.mul gi hgi h hG' x, hhx, ← hA.mul gi hgi g hg x, hgig, hA.one]
  have to_fibre : ∀ s ∈ stab G act x, g.mul s ∈ fibre G act x (act g x) := by
    intro s hs
    obtain ⟨hsG, hsx⟩ := mem_stab.mp hs
    exact mem_fibre.mpr ⟨hG.mul_mem g hg s hsG, by rw [hA.mul g hg s hsG x, hsx]⟩
  have inj1 : ((fibre G act x (act g x)).map (fun h => gi.mul h)).Nodup := by
    refine nodup_map_on hF (fun a ha b hb e => ?_)
    exact cancel_left hG hgi (hG.reduced a (mem_fibre.mp ha).1) (hG.reduced b (mem_fibre.mp hb).1) e
  have inj2 : ((stab G act x).map (fun s => g.mul s)).Nodup := by
    refine nodup_map_on hS.nodup (fun a ha b hb e => ?_)
    exact cancel_left hG hg (hS.reduced a ha) (hS.reduced b hb) e
  have le1 := List.Nodup.length_le_of_subset inj1 (fun y hy => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hy; exact to_stab h hh)
  have le2 := List.Nodup.length_le_of_subset inj2 (fun y hy => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact to_fibre s hs)
  simp only [List.length_map] at le1 le2
  omega

/-- Over a repeat-free list holding `v`, the indicator of `v` sums to 1. -/
theorem indicator_sum {β : Type} [DecidableEq β] {v : β} : ∀ {Y : List β}, Y.Nodup → v ∈ Y →
    (Y.map fun y => if v = y then 1 else 0).sum = 1
  | [], _, h => by simp at h
  | y :: Y, hY, h => by
    simp only [List.nodup_cons] at hY
    simp only [List.map_cons, List.sum_cons]
    by_cases e : v = y
    · subst e
      have : (Y.map fun y => if v = y then 1 else 0).sum = 0 := by
        have hz : ∀ z ∈ Y, (if v = z then 1 else 0) = 0 := fun z hz => by
          have : v ≠ z := fun e' => hY.1 (e' ▸ hz)
          simp [this]
        rw [List.map_congr_left hz]; exact sum_map_zero Y
      rw [this]; simp
    · simp only [e, ite_false, Nat.zero_add]
      exact indicator_sum hY.2 ((List.mem_cons.mp h).resolve_left e)

/-- Counting by the value: a list's length is the sum, over a repeat-free list holding every value, of the number of
elements with that value. -/
theorem length_eq_sum_count {α β : Type} [DecidableEq β] (f : α → β) (Y : List β) (hY : Y.Nodup) :
    ∀ (L : List α), (∀ a ∈ L, f a ∈ Y) → L.length = (Y.map fun y => (L.filter (fun a => f a == y)).length).sum
  | [], _ => by simp only [List.length_nil, List.filter_nil]; exact (sum_map_zero Y).symm
  | a :: L, h => by
    have ih := length_eq_sum_count f Y hY L (fun b hb => h b (List.mem_cons_of_mem a hb))
    have hfa : f a ∈ Y := h a List.mem_cons_self
    -- each term gains one exactly where y = f a, which happens once in Y
    have step : (Y.map fun y => ((a :: L).filter (fun b => f b == y)).length) =
        (Y.map fun y => (L.filter (fun b => f b == y)).length + (if f a = y then 1 else 0)) := by
      apply List.map_congr_left
      intro y _
      by_cases e : f a = y <;> simp [e]
    rw [step, sum_map_add, ← ih]
    have hc : (Y.map fun y => if f a = y then 1 else 0).sum = 1 := indicator_sum hY hfa
    rw [hc, List.length_cons]

/-- `orbit_stab` (orbit and stabiliser): for a group list `G` acting on `X` and a point `x`, `|orbit x| · |stab x| = |G|`. -/
theorem orbit_stab {G : List Op} {act : Op → X → X} (hG : IsGroupList G) (hA : IsAction G act) (x : X) :
    (orbit G act x).length * (stab G act x).length = G.length := by
  have hsum := length_eq_sum_count (fun g => act g x) (orbit G act x) (orbit_nodup G act x) G
    (fun g hg => mem_orbit.mpr ⟨g, hg, rfl⟩)
  rw [hsum]
  -- every term is |stab|: the fibre over a point act g x of the orbit
  have hterm : (orbit G act x).map (fun y => (G.filter (fun g => act g x == y)).length) =
      (orbit G act x).map (fun _ => (stab G act x).length) := by
    apply List.map_congr_left
    intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_orbit.mp hy
    exact fibre_length hG hA hg
  rw [hterm, List.map_const', List.sum_replicate_nat]

/-- Every point of an orbit has the same orbit: the equivalents of a point form one class. -/
theorem orbit_same {G : List Op} {act : Op → X → X} (hG : IsGroupList G) (hA : IsAction G act) {x y : X}
    (hy : y ∈ orbit G act x) : ∀ z, z ∈ orbit G act y ↔ z ∈ orbit G act x := by
  obtain ⟨g, hg, rfl⟩ := mem_orbit.mp hy
  obtain ⟨gi, hgi, _, hgig⟩ := hG.inv_mem g hg
  intro z
  constructor
  · intro hz
    obtain ⟨h, hh, rfl⟩ := mem_orbit.mp hz
    exact mem_orbit.mpr ⟨h.mul g, hG.mul_mem h hh g hg, hA.mul h hh g hg x⟩
  · intro hz
    obtain ⟨h, hh, rfl⟩ := mem_orbit.mp hz
    refine mem_orbit.mpr ⟨h.mul gi, hG.mul_mem h hh gi hgi, ?_⟩
    rw [hA.mul h hh gi hgi, ← hA.mul gi hgi g hg x, hgig, hA.one]

/-- `folding`, `orbit_stab` (the folding, its counting): the points equivalent to `x` under `G` form one orbit, shared by each of them,
and their number is the index of `x`'s stabiliser, `|G| / |stab x|`, the stabiliser's order dividing `|G|`. -/
theorem folding {G : List Op} {act : Op → X → X} (hG : IsGroupList G) (hA : IsAction G act) (x : X) :
    (∀ y ∈ orbit G act x, ∀ z, z ∈ orbit G act y ↔ z ∈ orbit G act x) ∧
    (stab G act x).length ∣ G.length ∧
    (orbit G act x).length = G.length / (stab G act x).length := by
  have h := orbit_stab hG hA x
  have hpos : 0 < (stab G act x).length := List.length_pos_of_mem (mem_stab.mpr ⟨hG.one_mem, hA.one x⟩)
  refine ⟨fun y hy => orbit_same hG hA hy, ⟨(orbit G act x).length, by rw [← h, Nat.mul_comm]⟩, ?_⟩
  rw [← h, Nat.mul_div_cancel _ hpos]

end Antza
