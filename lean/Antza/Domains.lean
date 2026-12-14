import Antza.Lagrange

/-!
# Domain states

The domain states of a subgroup `H` of `G` (orientation and translation domains together) are the left cosets `r·H`;
their number is the index. The engine (`antza domains`) emits one representative per coset; `cosetsOk` checks the
decomposition and `cosetsOk_sound` says what an accepted one means: the representatives are distinct elements of `G`,
every element of `G` lies in the coset of exactly one of them, and there are `|G| / |H|` of them.
-/

namespace Antza

/-- `g` lies in the coset `r·H`. -/
def inCoset (H : List Op) (r g : Op) : Bool := H.any (fun h => r.mul h == g)

/-- The coset certificate: representatives in `G`, without repeats, each element of `G` in exactly one coset, and
`|reps| · |H| = |G|`. -/
def cosetsOk (G H reps : List Op) : Bool :=
  reps.all (G.contains ·) && decide reps.Nodup &&
  G.all (fun g => (reps.filter (fun r => inCoset H r g)).length == 1) &&
  reps.length * H.length == G.length

theorem mem_inCoset {H : List Op} {r g : Op} : inCoset H r g = true ↔ ∃ h ∈ H, r.mul h = g := by
  simp [inCoset]

/-- In a list whose filter has one element, two members passing the filter are equal. -/
theorem eq_of_filter_one {α : Type} {p : α → Bool} {l : List α} (h : (l.filter p).length = 1) {a b : α}
    (ha : a ∈ l) (hpa : p a = true) (hb : b ∈ l) (hpb : p b = true) : a = b := by
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp h
  have ha' : a ∈ l.filter p := List.mem_filter.mpr ⟨ha, hpa⟩
  have hb' : b ∈ l.filter p := List.mem_filter.mpr ⟨hb, hpb⟩
  rw [hc, List.mem_singleton] at ha' hb'
  rw [ha', hb']

/-- `cosetsOk_sound` (domain states): an accepted coset certificate is a decomposition of `G` into the cosets of `H`, one per
representative, and the number of domain states is the index `|G| / |H|`. -/
theorem cosetsOk_sound {G H reps : List Op} (h : cosetsOk G H reps = true) (hH : IsGroupList H) :
    (∀ r ∈ reps, r ∈ G) ∧ reps.Nodup ∧
    (∀ g ∈ G, ∃ r ∈ reps, ∃ x ∈ H, r.mul x = g) ∧
    (∀ g ∈ G, ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, (∃ x ∈ H, r₁.mul x = g) → (∃ y ∈ H, r₂.mul y = g) → r₁ = r₂) ∧
    reps.length = G.length / H.length := by
  simp only [cosetsOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hin, hnd⟩, hone⟩, hlen⟩ := h
  refine ⟨hin, hnd, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (hone g hg)
    have : c ∈ reps.filter (fun r => inCoset H r g) := by rw [hc]; exact List.mem_singleton_self c
    obtain ⟨hcr, hcg⟩ := List.mem_filter.mp this
    exact ⟨c, hcr, mem_inCoset.mp hcg⟩
  · intro g hg r₁ h₁ r₂ h₂ e₁ e₂
    exact eq_of_filter_one (hone g hg) h₁ (mem_inCoset.mpr e₁) h₂ (mem_inCoset.mpr e₂)
  · have hpos : 0 < H.length := List.length_pos_of_mem hH.one_mem
    rw [← hlen, Nat.mul_div_cancel _ hpos]

end Antza
