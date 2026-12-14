import Antza.PointGroups
import Antza.Lagrange
import Antza.Closure
import Antza.TSupergroups

/-!
# The maximal t-subgroups of a space group, each class exactly once (CP3, D43)

`maxOk_complete` (T24) says that every maximal subgroup of the point group `P` is conjugate in `P` to a listed one. Two
steps separated it from the crystallographic statement, «these are the classes of maximal t-subgroups of G, each
exactly once»:

* `maxOk_sound` (T36): the other direction, from the conjuncts of `maxRest` that the completeness proof already
  destructures: each listed set is a proper maximal subgroup of `P`, and no two listed sets are conjugate in `P`.
* The lift (T37), on the library's own model: a group list `G` of reduced operators modulo the lattice ℤ³ of the
  basis used, whose rotations are `P` (`rotsOf G`). The rotation part `o ↦ o.r` is a homomorphism onto `P` whose kernel
  is the translations of `G` (the operators with rotation 1, the centrings included). A t-subgroup of `G` is a
  subgroup holding all of them (`MaxT`); it is the full preimage of its rotations (`full_preimage`), so taking
  rotations and taking full preimages are inverse bijections between the maximal t-subgroups of `G` and the maximal
  subgroups of `P` (`maxT_of_max`, `max_of_maxT`), and conjugacy in `P` lifts to conjugacy in `G` (`conjBy_eq`,
  `conj_lift`).
* `maxtOk_sound` (T38): what the checker's `maxt-complete` evaluates (`maxtOk`: `maxOk` on `G`'s rotations and the
  listed t-subgroups' rotations, and each listed t-subgroup the full preimage of its rotations in `G`), with `G` the
  validated closure of its generators, means: `G` is the group its generators generate; every listed t-subgroup is
  a maximal t-subgroup of `G`; every maximal t-subgroup of `G` is conjugate in `G` to a listed one; no two listed are
  conjugate in `G`.

What stays outside the theorem: the lists stand for the space groups modulo the lattice ℤ³ of the basis used. The
step from those to the infinite space groups (a subgroup of the space group containing ℤ³ is the full preimage of a
subgroup of the list, and every t-subgroup contains ℤ³ because it keeps all translations) is the correspondence
theorem for the quotient by ℤ³, classical and not formalised here, as for every other family (DOM-3).
-/

namespace Antza

/-! ## `maxOk_sound` -/

theorem isSub_sound {P s : List M3} (h : isSub P s = true) :
    M3.one ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a.mul b ∈ s) ∧ ∀ x ∈ s, x ∈ P := by
  simp only [isSub, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `maxOk_sound` (T36): when `maxOk P subs listed` accepts, every listed set is a subgroup of `P` (inside it, with
the identity, closed under the product), proper, and maximal: every subgroup of `P` that contains it is it or `P`;
and no two listed sets (at different places of the list) are conjugate in `P`. With `maxOk_complete` (T24): the
listed sets are the classes of maximal subgroups of `P`, each exactly once. -/
theorem maxOk_sound {P : List M3} {subs listed : List (List M3)} (h : maxOk P subs listed = true) :
    (∀ L ∈ listed,
      (∀ x ∈ L, x ∈ P) ∧ M3.one ∈ L ∧ (∀ a ∈ L, ∀ b ∈ L, a.mul b ∈ L) ∧ (∃ x ∈ P, x ∉ L) ∧
      ∀ K : List M3, (∀ x ∈ K, x ∈ P) → M3.one ∈ K → (∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) →
        (∀ x ∈ L, x ∈ K) → (∀ x ∈ K, x ∈ L) ∨ (∀ x ∈ P, x ∈ K)) ∧
    (∀ i j (hi : i < listed.length) (hj : j < listed.length), i ≠ j →
      ∀ g ∈ P, ¬ ∀ x, x ∈ conjBy P g listed[i] ↔ x ∈ listed[j]) := by
  simp only [maxOk, maxRest, Bool.and_eq_true] at h
  obtain ⟨hsubs, ⟨⟨⟨hgroups, hlisted⟩, hpair⟩, _⟩⟩ := h
  refine ⟨fun L hL => ?_, ?_⟩
  · have hl := List.all_eq_true.mp hlisted L hL
    simp only [Bool.and_eq_true, List.any_eq_true] at hl
    obtain ⟨⟨s, hs, hsL⟩, hmax⟩ := hl
    obtain ⟨h1, hc, hP⟩ := isSub_sound (List.all_eq_true.mp hgroups s hs)
    have e := sameM_iff.mp hsL
    have hLP : ∀ x ∈ L, x ∈ P := fun x hx => hP x ((e x).mpr hx)
    have h1L : M3.one ∈ L := (e _).mp h1
    have hcL : ∀ a ∈ L, ∀ b ∈ L, a.mul b ∈ L := fun a ha b hb =>
      (e _).mp (hc a ((e a).mpr ha) b ((e b).mpr hb))
    simp only [isMax, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hmax
    obtain ⟨hnotP, hnone⟩ := hmax
    refine ⟨hLP, h1L, hcL, ?_, ?_⟩
    · refine Classical.byContradiction fun hno => ?_
      have hall : ∀ x ∈ P, x ∈ L := fun x hx => Classical.byContradiction fun hxL => hno ⟨x, hx, hxL⟩
      have : sameM L P = true := sameM_iff.mpr fun x => ⟨hLP x, hall x⟩
      rw [this] at hnotP; cases hnotP
    · intro K hKP hK1 hKc hLK
      obtain ⟨t, ht, et⟩ := subsOk_complete hsubs hKP hK1 hKc
      have hn := hnone t ht
      have hLt : L.all (t.contains ·) = true := by
        simp only [List.all_eq_true, List.contains_iff_mem]
        exact fun x hx => (et x).mpr (hLK x hx)
      rw [hLt] at hn
      cases htL : sameM t L
      · cases htP : sameM t P
        · rw [htL, htP] at hn; simp at hn
        · exact Or.inr fun x hx => (et x).mp ((sameM_iff.mp htP x).mpr hx)
      · exact Or.inl fun x hx => (sameM_iff.mp htL x).mp ((et x).mpr hx)
  · intro i j hi hj hij g hg hconj
    have hmi : (listed[i], i) ∈ listed.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi])
    have hmj : (listed[j], j) ∈ listed.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hj])
    have hp := List.all_eq_true.mp (List.all_eq_true.mp hpair _ hmi) _ hmj
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false] at hp
    rcases hp with hp | hp
    · exact hij hp
    · exact absurd (sameM_iff.mpr hconj) (by simpa using hp g hg)

/-! ## The lift from the point group to the space group, on lists modulo the lattice -/

/-- `K` is a subgroup of the list `G`: inside it, with the identity, closed under the product (a finite set, so the
inverses are powers). -/
def SubOf (G K : List Op) : Prop :=
  (∀ x ∈ K, x ∈ G) ∧ Op.one ∈ K ∧ ∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K

/-- A maximal t-subgroup of `G`: a subgroup that holds every translation of `G` (every operator with rotation 1, the
centrings included), proper, and maximal among all the subgroups of `G`. -/
def MaxT (G K : List Op) : Prop :=
  SubOf G K ∧ (∀ x ∈ G, x.r = M3.one → x ∈ K) ∧ (∃ x ∈ G, x ∉ K) ∧
  ∀ K', SubOf G K' → (∀ x ∈ K, x ∈ K') → (∀ x ∈ K', x ∈ K) ∨ (∀ x ∈ G, x ∈ K')

/-- `K = o H o⁻¹` for some `o` of `G`, `o⁻¹` its inverse in `G`. -/
def ConjIn (G H K : List Op) : Prop :=
  ∃ o ∈ G, ∃ oi ∈ G, o.mul oi = Op.one ∧ oi.mul o = Op.one ∧ ∀ x, x ∈ K ↔ ∃ h ∈ H, x = (o.mul h).mul oi

/-- A subgroup of `G` that holds every translation of `G` is the full preimage of its rotations: an operator of `G`
whose rotation is the rotation of one of its members is a member. -/
theorem full_preimage {G K : List Op} (hG : IsGroupList G) (hK : SubOf G K)
    (hT : ∀ x ∈ G, x.r = M3.one → x ∈ K) : ∀ o ∈ G, o.r ∈ rotsOf K → o ∈ K := by
  intro o ho hr
  obtain ⟨k, hk, hkr⟩ := mem_rotsOf.mp hr
  obtain ⟨ki, hki, hkki, hkik⟩ := hG.inv_mem k (hK.1 k hk)
  have ht : (ki.mul o) ∈ K := by
    refine hT _ (hG.mul_mem _ hki _ ho) ?_
    show ki.r.mul o.r = M3.one
    rw [← hkr]
    exact congrArg Op.r hkik
  have e : k.mul (ki.mul o) = o := by
    rw [← Op.mul_assoc, hkki, Op.one_mul _ (hG.reduced o ho)]
  rw [← e]
  exact hK.2.2 _ hk _ ht

/-- The rotations of a subgroup of `G` form a subgroup of `G`'s point group. -/
theorem rots_sub {G K : List Op} (hK : SubOf G K) :
    (∀ m ∈ rotsOf K, m ∈ rotsOf G) ∧ M3.one ∈ rotsOf K ∧ ∀ a ∈ rotsOf K, ∀ b ∈ rotsOf K, a.mul b ∈ rotsOf K := by
  refine ⟨fun m hm => ?_, mem_rotsOf.mpr ⟨Op.one, hK.2.1, rfl⟩, fun a ha b hb => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_rotsOf.mp hm
    exact mem_rotsOf.mpr ⟨x, hK.1 x hx, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_rotsOf.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_rotsOf.mp hb
    exact mem_rotsOf.mpr ⟨x.mul y, hK.2.2 x hx y hy, rfl⟩

/-- A proper maximal subgroup of the point group, in the form `maxOk_sound` gives and `maxOk_complete` reads. -/
def MaxSub (P L : List M3) : Prop :=
  (∀ x ∈ L, x ∈ P) ∧ M3.one ∈ L ∧ (∀ a ∈ L, ∀ b ∈ L, a.mul b ∈ L) ∧ (∃ x ∈ P, x ∉ L) ∧
  ∀ K : List M3, (∀ x ∈ K, x ∈ P) → M3.one ∈ K → (∀ a ∈ K, ∀ b ∈ K, a.mul b ∈ K) →
    (∀ x ∈ L, x ∈ K) → (∀ x ∈ K, x ∈ L) ∨ (∀ x ∈ P, x ∈ K)

/-- `maxT_of_max` (T37): the full preimage in `G` of a proper maximal subgroup `L` of the point group is a maximal
t-subgroup of `G`, and its rotations are exactly `L`. -/
theorem maxT_of_max {G H : List Op} {L : List M3} (hG : IsGroupList G) (hL : MaxSub (rotsOf G) L)
    (hH : ∀ x, x ∈ H ↔ x ∈ G ∧ x.r ∈ L) : MaxT G H ∧ ∀ m, m ∈ rotsOf H ↔ m ∈ L := by
  obtain ⟨hLP, hL1, hLc, ⟨m0, hm0P, hm0L⟩, hLmax⟩ := hL
  have hsub : SubOf G H := by
    refine ⟨fun x hx => ((hH x).mp hx).1, (hH _).mpr ⟨hG.one_mem, hL1⟩, fun a ha b hb => ?_⟩
    obtain ⟨haG, haL⟩ := (hH a).mp ha
    obtain ⟨hbG, hbL⟩ := (hH b).mp hb
    exact (hH _).mpr ⟨hG.mul_mem a haG b hbG, hLc _ haL _ hbL⟩
  have hT : ∀ x ∈ G, x.r = M3.one → x ∈ H := fun x hx hr => (hH x).mpr ⟨hx, hr ▸ hL1⟩
  have hrots : ∀ m, m ∈ rotsOf H ↔ m ∈ L := by
    intro m
    constructor
    · intro hm
      obtain ⟨x, hx, rfl⟩ := mem_rotsOf.mp hm
      exact ((hH x).mp hx).2
    · intro hm
      obtain ⟨o, ho, hor⟩ := mem_rotsOf.mp (hLP m hm)
      exact mem_rotsOf.mpr ⟨o, (hH o).mpr ⟨ho, hor ▸ hm⟩, hor⟩
  refine ⟨⟨hsub, hT, ?_, ?_⟩, hrots⟩
  · obtain ⟨o, ho, hor⟩ := mem_rotsOf.mp hm0P
    exact ⟨o, ho, fun h => hm0L (hor ▸ ((hH o).mp h).2)⟩
  · intro K' hK' hHK'
    obtain ⟨hKP, hK1, hKc⟩ := rots_sub hK'
    have hLK : ∀ x ∈ L, x ∈ rotsOf K' := by
      intro m hm
      obtain ⟨o, ho, hor⟩ := mem_rotsOf.mp (hLP m hm)
      exact mem_rotsOf.mpr ⟨o, hHK' o ((hH o).mpr ⟨ho, hor ▸ hm⟩), hor⟩
    rcases hLmax (rotsOf K') hKP hK1 hKc hLK with hin | hall
    · left
      intro x hx
      exact (hH x).mpr ⟨hK'.1 x hx, hin _ (mem_rotsOf.mpr ⟨x, hx, rfl⟩)⟩
    · right
      intro x hx
      exact full_preimage hG hK' (fun y hy hr => hHK' y (hT y hy hr)) x hx
        (hall _ (mem_rotsOf.mpr ⟨x, hx, rfl⟩))

/-- `max_of_maxT` (T37): the rotations of a maximal t-subgroup `K` of `G` form a proper maximal subgroup of the point
group, and `K` is their full preimage. -/
theorem max_of_maxT {G K : List Op} (hG : IsGroupList G) (hK : MaxT G K) :
    MaxSub (rotsOf G) (rotsOf K) ∧ ∀ x, x ∈ K ↔ x ∈ G ∧ x.r ∈ rotsOf K := by
  obtain ⟨hsub, hT, ⟨o, ho, hoK⟩, hmax⟩ := hK
  have hfull := full_preimage hG hsub hT
  obtain ⟨hKP, hK1, hKc⟩ := rots_sub hsub
  refine ⟨⟨hKP, hK1, hKc, ⟨o.r, mem_rotsOf.mpr ⟨o, ho, rfl⟩, fun h => hoK (hfull o ho h)⟩, ?_⟩,
    fun x => ⟨fun hx => ⟨hsub.1 x hx, mem_rotsOf.mpr ⟨x, hx, rfl⟩⟩, fun ⟨hx, hr⟩ => hfull x hx hr⟩⟩
  intro K' hK'P hK'1 hK'c hKK'
  -- the full preimage of `K'` in `G`
  let pre := G.filter fun y => K'.contains y.r
  have hmem : ∀ y, y ∈ pre ↔ y ∈ G ∧ y.r ∈ K' := by
    intro y; simp [pre, List.mem_filter]
  have hpre : SubOf G pre := by
    refine ⟨fun y hy => ((hmem y).mp hy).1, (hmem _).mpr ⟨hG.one_mem, hK'1⟩, fun a ha b hb => ?_⟩
    obtain ⟨haG, haK⟩ := (hmem a).mp ha
    obtain ⟨hbG, hbK⟩ := (hmem b).mp hb
    exact (hmem _).mpr ⟨hG.mul_mem a haG b hbG, hK'c _ haK _ hbK⟩
  have hKpre : ∀ x ∈ K, x ∈ pre := fun x hx =>
    (hmem x).mpr ⟨hsub.1 x hx, hKK' _ (mem_rotsOf.mpr ⟨x, hx, rfl⟩)⟩
  rcases hmax pre hpre hKpre with hin | hall
  · left
    intro m hm
    obtain ⟨y, hy, rfl⟩ := mem_rotsOf.mp (hK'P m hm)
    exact mem_rotsOf.mpr ⟨y, hin y ((hmem y).mpr ⟨hy, hm⟩), rfl⟩
  · right
    intro m hm
    obtain ⟨y, hy, rfl⟩ := mem_rotsOf.mp hm
    exact ((hmem y).mp (hall y hy)).2

/-- `conjBy_eq` (T37): for `o` in the group list `G`, `conjBy (rotsOf G) o.r` conjugates by `o`'s rotation and the
rotation of `o`'s inverse: the inverse that `conjBy` looks up in the point group is that one. -/
theorem conjBy_eq {G : List Op} {o oi : Op} (hoi : oi ∈ G) (h1 : o.mul oi = Op.one) (h2 : oi.mul o = Op.one)
    (L : List M3) : conjBy (rotsOf G) o.r L = L.map (fun k => (o.r.mul k).mul oi.r) := by
  have e1 : o.r.mul oi.r = M3.one := congrArg Op.r h1
  have e2 : oi.r.mul o.r = M3.one := congrArg Op.r h2
  unfold conjBy
  cases hf : (rotsOf G).find? (fun h => o.r.mul h == M3.one) with
  | none =>
    have := List.find?_eq_none.mp hf oi.r (mem_rotsOf.mpr ⟨oi, hoi, rfl⟩)
    simp [e1] at this
  | some gi =>
    have hgi : o.r.mul gi = M3.one := by simpa using List.find?_some hf
    have : gi = oi.r := by
      calc gi = (oi.r.mul o.r).mul gi := by rw [e2, M3.one_mul]
        _ = oi.r.mul (o.r.mul gi) := M3.mul_assoc _ _ _
        _ = oi.r := by rw [hgi, M3.mul_one]
    subst this
    rfl

/-- `conj_lift` (T37): conjugacy in the point group lifts to conjugacy in `G`. If `H` and `K` are the full preimages of
`L` and `LK` in `G` and `o`'s rotation conjugates `L` onto `LK`, then `o` conjugates `H` onto `K`. -/
theorem conj_lift {G H K : List Op} {L LK : List M3} (hG : IsGroupList G)
    (hH : ∀ x, x ∈ H ↔ x ∈ G ∧ x.r ∈ L) (hK : ∀ x, x ∈ K ↔ x ∈ G ∧ x.r ∈ LK)
    {o : Op} (ho : o ∈ G) (hc : ∀ x, x ∈ conjBy (rotsOf G) o.r L ↔ x ∈ LK) : ConjIn G H K := by
  obtain ⟨oi, hoi, h1, h2⟩ := hG.inv_mem o ho
  rw [conjBy_eq hoi h1 h2] at hc
  have e2 : oi.r.mul o.r = M3.one := congrArg Op.r h2
  refine ⟨o, ho, oi, hoi, h1, h2, fun x => ⟨fun hx => ?_, fun ⟨h, hh, hx⟩ => ?_⟩⟩
  · obtain ⟨hxG, hxr⟩ := (hK x).mp hx
    obtain ⟨l, hl, hlx⟩ := List.mem_map.mp ((hc _).mpr hxr)
    refine ⟨(oi.mul x).mul o, (hH _).mpr ⟨hG.mul_mem _ (hG.mul_mem _ hoi _ hxG) _ ho, ?_⟩, ?_⟩
    · show (oi.r.mul x.r).mul o.r ∈ L
      rw [← hlx]
      simp only [M3.mul_assoc]
      rw [e2, M3.mul_one, ← M3.mul_assoc, e2, M3.one_mul]
      exact hl
    · calc x = Op.one.mul x := (Op.one_mul x (hG.reduced x hxG)).symm
        _ = (o.mul oi).mul x := by rw [h1]
        _ = ((o.mul oi).mul x).mul Op.one := (Op.mul_one _ (Op.mul_reduced _ _)).symm
        _ = ((o.mul oi).mul x).mul (o.mul oi) := by rw [h1]
        _ = (o.mul ((oi.mul x).mul o)).mul oi := by simp only [Op.mul_assoc]
  · obtain ⟨hhG, hhr⟩ := (hH h).mp hh
    have hxG : x ∈ G := hx ▸ hG.mul_mem _ (hG.mul_mem _ ho _ hhG) _ hoi
    refine (hK x).mpr ⟨hxG, (hc _).mp (List.mem_map.mpr ⟨h.r, hhr, ?_⟩)⟩
    rw [hx]; rfl

/-- Conjugacy in `G` goes down to conjugacy of the rotations in the point group. -/
theorem conj_down {G H K : List Op} (hc : ConjIn G H K) :
    ∃ g ∈ rotsOf G, ∀ x, x ∈ conjBy (rotsOf G) g (rotsOf H) ↔ x ∈ rotsOf K := by
  obtain ⟨o, ho, oi, hoi, h1, h2, hK⟩ := hc
  refine ⟨o.r, mem_rotsOf.mpr ⟨o, ho, rfl⟩, fun x => ?_⟩
  rw [conjBy_eq hoi h1 h2]
  constructor
  · intro hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h, hh, rfl⟩ := mem_rotsOf.mp hl
    exact mem_rotsOf.mpr ⟨(o.mul h).mul oi, (hK _).mpr ⟨h, hh, rfl⟩, rfl⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_rotsOf.mp hx
    obtain ⟨h, hh, rfl⟩ := (hK y).mp hy
    exact List.mem_map.mpr ⟨h.r, mem_rotsOf.mpr ⟨h, hh, rfl⟩, rfl⟩

/-! ## What `maxt-complete` evaluates -/

/-- The checker's predicate for one type: `maxOk` on the point group of `G` and the rotations of the listed
t-subgroups, and each listed t-subgroup the full preimage in `G` of its rotations. -/
def maxtOk (G : List Op) (subs : List (List M3)) (Hs : List (List Op)) : Bool :=
  maxOk (rotsOf G) subs (Hs.map rotsOf) && Hs.all fun H => sameH H (G.filter fun o => (rotsOf H).contains o.r)

/-- `maxtOk_sound` (T38): when `G` is the validated closure of its generators and `maxtOk G subs Hs` accepts, `G` is
the group its generators generate, every listed t-subgroup is a maximal t-subgroup of `G`, every maximal t-subgroup
of `G` is conjugate in `G` to a listed one, and no two listed are conjugate in `G`: the list holds the classes of
maximal t-subgroups of `G`, each exactly once. -/
theorem maxtOk_sound {cw : Closer} {gens G : List Op} {limit : Nat} {subs : List (List M3)} {Hs : List (List Op)}
    (hc : closureBy cw gens limit = some G) (h : maxtOk G subs Hs = true) :
    (∀ x, Generated gens x ↔ x ∈ G) ∧
    (∀ H ∈ Hs, MaxT G H) ∧
    (∀ K, MaxT G K → ∃ H ∈ Hs, ConjIn G H K) ∧
    (∀ i j (hi : i < Hs.length) (hj : j < Hs.length), i ≠ j → ¬ ConjIn G Hs[i] Hs[j]) := by
  obtain ⟨hgen, hG⟩ := closureBy_sound hc
  simp only [maxtOk, Bool.and_eq_true] at h
  obtain ⟨hmax, hpre⟩ := h
  have hfull : ∀ H ∈ Hs, ∀ x, x ∈ H ↔ x ∈ G ∧ x.r ∈ rotsOf H := by
    intro H hH x
    have := sameH_iff.mp (List.all_eq_true.mp hpre H hH) x
    rw [this]
    simp [List.mem_filter]
  obtain ⟨hsound, hpair⟩ := maxOk_sound hmax
  have hmaxsub : ∀ H ∈ Hs, MaxSub (rotsOf G) (rotsOf H) := fun H hH =>
    hsound _ (List.mem_map.mpr ⟨H, hH, rfl⟩)
  refine ⟨hgen, fun H hH => (maxT_of_max hG (hmaxsub H hH) (hfull H hH)).1, ?_, ?_⟩
  · intro K hK
    obtain ⟨⟨hKP, hK1, hKc, hprop, hKmax⟩, hKfull⟩ := max_of_maxT hG hK
    have hcomp := maxOk_complete hmax hKP hK1 hKc hprop hKmax
    obtain ⟨L, hL, g, hg, hgL⟩ := hcomp
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hL
    obtain ⟨o, ho, rfl⟩ := mem_rotsOf.mp hg
    exact ⟨H, hH, conj_lift hG (hfull H hH) hKfull ho hgL⟩
  · intro i j hi hj hij hconj
    obtain ⟨g, hg, hgc⟩ := conj_down hconj
    have hi' : i < (Hs.map rotsOf).length := by simpa using hi
    have hj' : j < (Hs.map rotsOf).length := by simpa using hj
    refine hpair i j hi' hj' hij g hg ?_
    simpa using hgc

end Antza
