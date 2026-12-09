import Antza
import Lean.Data.Json

/-!
# `antzalean`: the Lean side of the checks (roadmap R1)

  antzalean groups FILE   differential test 1: for each setting in `pseudo groups`'s JSON, the closure of its
                           generators computed here equals the operators diff-ref-struct lists.
  antzalean certs FILE    every certificate in `pseudo inclusions`'s JSON is checked by `checkCert`
                           (whose meaning is `checkCert_sound`, T06).
  antzalean mutants FILE  every certificate made false three ways (index + 1; G and H swapped; a generator of H
                           replaced by an operator outside G) must be refused.
  antzalean transforms FILE  every transformation certificate of `pseudo transforms` checked by `checkTr` (both
                           ways, generators and lattice translations), and two false variants of each refused (the
                           target replaced by a group whose point group has another order; P halved).
  antzalean normalisers FILE  every normaliser element of `pseudo normalisers` checked by `checkTr` (it carries the
                           group onto itself both ways, T08), and for each type one false variant refused (an element
                           moved by 1/24 along a direction that is not free).
  antzalean kcerts FILE   every maximal k-subgroup of `pseudo maximal-k`: G's generators and lattice translations
                           conjugated by the class's transformation Q (recomputed here by `conjOp`) must be the listed
                           generators of G in the subgroup lattice's basis, and there `checkCert` (T06) must accept H
                           as a subgroup of the stated index; one false variant per class refused (the index + 1).
  antzalean sublattices FILE  every sublattice certificate of `pseudo sublattices` checked by `keptOk` (T15), and
                           two false variants of each (a witness entry changed; the basis taken out of Hermite form)
                           refused.

Exit status 1 when anything disagrees, is refused, or a false mutant is accepted.
-/

open Lean Antza

def opOfJson (j : Json) : Except String Op := do
  let ints ← (← j.getArr?).toList.mapM (fun x => x.getInt?)
  match Op.ofInts ints with
  | some o => pure o
  | none => throw "an operator needs twelve integers"

def opsOfJson (j : Json) : Except String (List Op) := do
  (← j.getArr?).toList.mapM opOfJson

def readJson (path : String) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

def ok {α} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def sameSet (a b : List Op) : Bool :=
  let s : Std.HashSet Op := Std.HashSet.ofList b
  a.length == b.length && a.all (fun x => s.contains x)

def runGroups (path : String) : IO UInt32 := do
  let gs ← ok ((← readJson path).getObjValAs? (Array Json) "groups")
  let mut agree := 0
  let mut bad : Array String := #[]
  for g in gs do
    let hall ← ok (g.getObjValAs? String "hall")
    let gens ← ok (opsOfJson (g.getObjValD "gens"))
    let ops ← ok (opsOfJson (g.getObjValD "ops"))
    match closureW gens with
    | some (els, _) => if sameSet els ops then agree := agree + 1 else bad := bad.push hall
    | none => bad := bad.push hall
  IO.println s!"differential test 1: {agree} of {gs.size} settings agree (Lean closure = diff-ref-struct's operators)"
  for b in bad do IO.println s!"  differs: {b}"
  return if bad.isEmpty then 0 else 1

structure Cert where
  id : String
  gGens : List Op
  hGens : List Op
  index : Nat

def readCerts (path : String) : IO (Array Cert) := do
  let cs ← ok ((← readJson path).getObjValAs? (Array Json) "certificates")
  cs.mapM fun c => do
    let id ← ok (c.getObjValAs? String "id")
    let index ← ok (c.getObjValAs? Nat "index")
    let gGens ← ok (opsOfJson ((c.getObjValD "G").getObjValD "gens"))
    let hGens ← ok (opsOfJson ((c.getObjValD "H").getObjValD "gens"))
    pure { id, gGens, hGens, index }

def accepts (gGens hGens : List Op) (index : Nat) : Bool :=
  match mkClaim gGens hGens index with
  | some c => checkCert c
  | none => false

def runCerts (path : String) : IO UInt32 := do
  let cs ← readCerts path
  let refused := cs.filter (fun c => !accepts c.gGens c.hGens c.index)
  IO.println s!"certificates: {cs.size - refused.size} of {cs.size} accepted by checkCert (T06)"
  for c in refused do IO.println s!"  refused: {c.id}"
  return if refused.isEmpty then 0 else 1

/-- An operator outside G: a generator of H moved by 1/72 along a, then along b, until it leaves G. -/
def outside (G : List Op) (h : Op) : Option Op :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)].findSome? fun (dx, dy, dz) =>
    let x : Op := ⟨h.r, (V3.mk (h.t.x + dx) (h.t.y + dy) (h.t.z + dz)).red⟩
    if G.contains x then none else some x

def runMutants (path : String) : IO UInt32 := do
  let cs ← readCerts path
  let mut made := 0
  let mut wrong : Array String := #[]
  for c in cs do
    -- 1. the index changed
    made := made + 1
    if accepts c.gGens c.hGens (c.index + 1) then wrong := wrong.push s!"{c.id} index+1"
    -- 2. G and H swapped (false for an index above 1)
    made := made + 1
    if accepts c.hGens c.gGens c.index then wrong := wrong.push s!"{c.id} swapped"
    -- 3. a generator of H replaced by an operator outside G, so H is no longer inside G
    match closureW c.gGens, c.hGens with
    | some (G, _), h :: rest =>
      match outside G h with
      | some x =>
        made := made + 1
        if accepts c.gGens (x :: rest) c.index then wrong := wrong.push s!"{c.id} outside"
      | none => pure ()
    | _, _ => pure ()
  IO.println s!"mutation test: {made - wrong.size} of {made} false certificates refused"
  for w in wrong do IO.println s!"  accepted although false: {w}"
  return if wrong.isEmpty then 0 else 1

def m3OfJson (j : Json) : Except String M3 := do
  match ← (← j.getArr?).toList.mapM (fun x => x.getInt?) with
  | [a, b, c, d, e, f, g, h, i] => pure ⟨a, b, c, d, e, f, g, h, i⟩
  | _ => throw "a matrix needs nine integers"

def runSublattices (path : String) : IO UInt32 := do
  let cs ← ok ((← readJson path).getObjValAs? (Array Json) "certificates")
  let mut accepted := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  for c in cs do
    let H ← ok (m3OfJson (c.getObjValD "H"))
    let hn ← ok (c.getObjValAs? Nat "hall_number")
    let n ← ok (c.getObjValAs? Int "index")
    let pairs ← ok (c.getObjValAs? (Array Json) "kept")
    let rx ← pairs.toList.mapM fun p => do
      let a ← ok p.getArr?
      pure (← ok (m3OfJson a[0]!), ← ok (m3OfJson a[1]!))
    let good := H.isHNF && H.det == n && rx.all (fun (R, X) => keptOk H R X)
    if good then accepted := accepted + 1 else bad := bad.push s!"{hn} index {n}"
    -- false variants: a witness entry changed, and the basis out of Hermite form
    match rx with
    | (R, X) :: _ =>
      mutants := mutants + 1
      if keptOk H R { X with a11 := X.a11 + 1 } then bad := bad.push s!"{hn} index {n}: wrong witness accepted"
    | [] => pure ()
    mutants := mutants + 1
    if ({ H with a12 := H.a12 + H.a11 } : M3).isHNF then bad := bad.push s!"{hn} index {n}: basis out of Hermite form accepted"
  IO.println s!"sublattices: {accepted} of {cs.size} certificates accepted by keptOk (T15); {mutants} false variants refused unless listed"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

/-- N32, piece 1: for each of the 530 settings and each index 1..4, the engine's list of kept sublattices (data/
sublattices.json) equals Lean's own (`hnfList` filtered by `keptBy` under the setting's rotations, from data/groups.json,
itself checked by differential test 1): `completeOk`, whose meaning is T22. False variants: a sublattice dropped from a
list, and one not kept added; both must be refused. -/
def runComplete (groupsPath subPath : String) : IO UInt32 := do
  let gs ← ok ((← readJson groupsPath).getObjValAs? (Array Json) "groups")
  let cs ← ok ((← readJson subPath).getObjValAs? (Array Json) "certificates")
  let maxIndex ← ok ((← readJson subPath).getObjValAs? Nat "max_index")
  let mut listed : Std.HashMap (Nat × Nat) (List M3) := {}
  for c in cs do
    let hn ← ok (c.getObjValAs? Nat "hall_number")
    let n ← ok (c.getObjValAs? Nat "index")
    let H ← ok (m3OfJson (c.getObjValD "H"))
    listed := listed.insert (hn, n) (H :: (listed.getD (hn, n) []))
  let mut accepted := 0
  let mut total := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  for g in gs do
    let hn ← ok (g.getObjValAs? Nat "hall_number")
    let ops ← ok (opsOfJson (g.getObjValD "ops"))
    let rots := (ops.map (·.r)).eraseDups
    for n in (List.range (maxIndex + 1)).drop 1 do
      total := total + 1
      let E := listed.getD (hn, n) []
      if completeOk rots E n then accepted := accepted + 1 else bad := bad.push s!"{hn} index {n}"
      -- false variant 1: a listed sublattice dropped
      match E with
      | _ :: rest =>
        mutants := mutants + 1
        if completeOk rots rest n then bad := bad.push s!"{hn} index {n}: a list with one missing accepted"
      | [] => pure ()
      -- false variant 2: a Hermite form of this index that some rotation does not keep, added
      match (hnfList n).find? (fun S => !(rots.all (keptBy S))) with
      | some S =>
        mutants := mutants + 1
        if completeOk rots (S :: E) n then bad := bad.push s!"{hn} index {n}: a sublattice not kept accepted"
      | none => pure ()
  IO.println s!"complete: {accepted} of {total} lists of kept sublattices (530 settings, index 1..{maxIndex}) equal Lean's own enumeration (T20–T22); {mutants} false variants refused unless listed"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

/-- N32, piece 2: for each of the 230 types (its reference setting), Lean lists the subgroups of its point group itself
(`subgroupsOf`) and checks the engine's maximal t-subgroups (data/maximal_t.json) with `maxOk` (T23, T24): one per
class of maximal subgroups, all of them; and each listed t-subgroup is the full preimage of its rotations in G. False
variants: a class dropped, a class listed twice; both must be refused. -/
def runMaxtComplete (groupsPath certsPath : String) : IO UInt32 := do
  let gs ← ok ((← readJson groupsPath).getObjValAs? (Array Json) "groups")
  let cs ← ok ((← readJson certsPath).getObjValAs? (Array Json) "certificates")
  let mut listedBy : Std.HashMap Nat (List (List Op)) := {}
  for c in cs do
    let g := c.getObjValD "G"
    let hn ← ok (g.getObjValAs? Nat "hall_number")
    let hgens ← ok (opsOfJson ((c.getObjValD "H").getObjValD "gens"))
    match closureW hgens with
    | some (els, _) => listedBy := listedBy.insert hn (els :: listedBy.getD hn [])
    | none => throw (IO.userError s!"{hn}: H does not close")
  let mut seen : Std.HashSet Nat := {}
  let mut types := 0
  let mut accepted := 0
  let mut classes := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  for g in gs do
    let num ← ok (g.getObjValAs? Nat "number")
    if seen.contains num then continue
    seen := seen.insert num
    types := types + 1
    let hn ← ok (g.getObjValAs? Nat "hall_number")
    let ops ← ok (opsOfJson (g.getObjValD "ops"))
    let P := (ops.map (·.r)).eraseDups
    let subs := subgroupsOf P
    let Hs := listedBy.getD hn []
    let listed := Hs.map fun H => (H.map (·.r)).eraseDups
    classes := classes + listed.length
    -- each listed t-subgroup is the full preimage of its rotations in G
    let pre := Hs.all fun H => sameSet H (ops.filter fun o => (H.map (·.r)).contains o.r)
    if maxOk P subs listed && pre then accepted := accepted + 1 else bad := bad.push s!"type {num} (setting {hn})"
    match listed with
    | L :: rest =>
      mutants := mutants + 2
      -- the subgroup list is the same: only the part that reads the classes is run again
      if maxRest P subs rest then bad := bad.push s!"type {num}: a class dropped accepted"
      if maxRest P subs (L :: L :: rest) then bad := bad.push s!"type {num}: a class listed twice accepted"
    | [] => pure ()
  IO.println s!"maxt-complete: {accepted} of {types} types: their {classes} maximal t-subgroup classes are all of them, one per class, each a full preimage (T23, T24); {mutants} false variants refused unless listed"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

/-- N32, piece 3 (k): for each `antza supergroups-of` output, the engine's unmerged k-supergroups of each index n are
exactly H closed with each group of n translations of the grid that H keeps, none kept in between (`kOk`, T25), Lean
listing those groups itself. False variant: one candidate dropped. -/
def runSupergroupsComplete (paths : List String) : IO UInt32 := do
  let mut files := 0
  let mut lists := 0
  let mut accepted := 0
  let mut candidates := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  let mut grids : Std.HashMap Nat (List (List Op) × Bool) := {}
  for path in paths do
    let j ← readJson path
    let raw := j.getObjValD "raw"
    let H ← ok (opsOfJson (raw.getObjValD "h_ops"))
    let maxK ← ok (j.getObjValAs? Nat "max_k")
    let cs ← ok (raw.getObjValAs? (Array Json) "candidates")
    files := files + 1
    for n in (List.range (maxK + 1)).drop 2 do
      let mut rawK : List (List Op) := []
      for c in cs do
        if (← ok (c.getObjValAs? String "kind")) == "k" && (← ok (c.getObjValAs? Nat "index")) == n then
          rawK := (← ok (opsOfJson (c.getObjValD "ops"))) :: rawK
      -- the grid's subgroups and their certificate part (`kBase`) are the same for every structure: once per index
      let (subs, base) ← match grids.get? n with
        | some s => pure s
        | none => do
          let s := subgroupsOfO (gridT n)
          let b := kBase n s
          grids := grids.insert n (s, b)
          pure (s, b)
      lists := lists + 1
      candidates := candidates + rawK.length
      -- kOk = kBase && kRest (by definition): the base once per index, the rest per structure
      if base && kRest H n subs rawK then accepted := accepted + 1 else bad := bad.push s!"{path}: index {n}"
      match rawK with
      | _ :: rest =>
        mutants := mutants + 1
        if base && kRest H n subs rest then bad := bad.push s!"{path}: index {n}, a candidate dropped accepted"
      | [] => pure ()
  IO.println s!"supergroups-complete: {accepted} of {lists} lists of k-supergroups ({files} structures, {candidates} candidates) are all of them, Lean listing the groups of translations itself (T25); {mutants} false variants refused unless listed"
  -- the t-supergroups, relative to the rotations each structure was given (T26)
  let mut tAccepted := 0
  let mut tCount := 0
  let mut tMutants := 0
  let mut tFiles := 0
  let mut tPolar := 0
  let mut tPAccepted := 0
  let mut tPCount := 0
  for path in paths do
    let j ← readJson path
    let raw := j.getObjValD "raw"
    let H ← ok (opsOfJson (raw.getObjValD "h_ops"))
    let holo ← (← ok (raw.getObjValAs? (Array Json) "holohedry")).toList.mapM fun r => ok (m3OfJson r)
    let cs ← ok (raw.getObjValAs? (Array Json) "candidates")
    let mut rawT : List (List Op) := []
    for c in cs do
      if (← ok (c.getObjValAs? String "kind")) == "t" then
        rawT := (← ok (opsOfJson (c.getObjValD "ops"))) :: rawT
    -- a polar H (some direction every rotation fixes: the sum of its rotations, the projector onto them, is not zero):
    -- the engine counts embeddings that differ by an origin shift along it once, so its list is complete only up to
    -- those shifts, which T26 does not yet cover; such structures are counted apart
    let pg := rotsOf H
    let sumR := fun (f : M3 → Int) => (pg.map f).foldl (· + ·) 0
    let polar := [sumR (·.a11), sumR (·.a12), sumR (·.a13), sumR (·.a21), sumR (·.a22), sumR (·.a23), sumR (·.a31), sumR (·.a32), sumR (·.a33)].any (· != 0)
    if polar then
      tPolar := tPolar + 1
      tPCount := tPCount + rawT.length
      if tOkP H holo rawT then tPAccepted := tPAccepted + 1 else bad := bad.push s!"{path}: t-supergroups (polar)"
      -- false variant: every candidate with the first one's rotations dropped (one candidate alone may have a
      -- shifted twin in the list, which the normaliser merges later)
      match rawT with
      | L0 :: _ =>
        tMutants := tMutants + 1
        let rest := rawT.filter (fun L => !sameM (L.map (·.r)) (L0.map (·.r)))
        if tOkP H holo rest then bad := bad.push s!"{path}: a point group's t-candidates dropped accepted (polar)"
      | [] => pure ()
      continue
    tFiles := tFiles + 1
    tCount := tCount + rawT.length
    if tOk H holo rawT then tAccepted := tAccepted + 1 else bad := bad.push s!"{path}: t-supergroups"
    match rawT with
    | _ :: rest =>
      tMutants := tMutants + 1
      if tOk H holo rest then bad := bad.push s!"{path}: a t-candidate dropped accepted"
    | [] => pure ()
  IO.println s!"supergroups-complete (t): {tAccepted} of {tFiles} non-polar structures: their {tCount} t-supergroups are all of those whose rotations are among the ones given (T26); {tMutants} false variants refused unless listed; {tPAccepted} of {tPolar} polar structures: their {tPCount} t-supergroups are all of those, up to an origin shift that fixes H (T27)"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

def runDomains (path : String) : IO UInt32 := do
  let items ← ok ((← readJson path).getObjValAs? (Array Json) "items")
  let mut accepted := 0
  let mut groups := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  for it in items do
    let num ← ok (it.getObjValAs? Nat "number")
    let kind ← ok (it.getObjValAs? String "kind")
    let cls ← ok (it.getObjValAs? Nat "class")
    let gG ← ok (opsOfJson (it.getObjValD "G"))
    let gH ← ok (opsOfJson (it.getObjValD "H"))
    let reps ← ok (opsOfJson (it.getObjValD "reps"))
    let name := s!"{num} {kind} class {cls}"
    match closureW gG 100000, closureW gH 100000 with
    | some (lG, _), some (lH, _) =>
      -- H a group list (so that T29 applies) and H inside G
      if groupOk lH && lH.all (lG.contains ·) then groups := groups + 1 else bad := bad.push s!"{name}: H is not a subgroup"
      if cosetsOk lG lH reps then accepted := accepted + 1 else bad := bad.push s!"{name}: cosets refused"
      -- false variants: a representative repeated, a representative dropped
      match reps with
      | r :: rest =>
        mutants := mutants + 2
        if cosetsOk lG lH (r :: r :: rest) then bad := bad.push s!"{name}: a repeated representative accepted"
        if cosetsOk lG lH rest then bad := bad.push s!"{name}: a dropped representative accepted"
      | [] => bad := bad.push s!"{name}: no representative"
    | _, _ => bad := bad.push s!"{name}: generators do not close"
  IO.println s!"domains: {accepted} of {items.size} coset decompositions accepted by cosetsOk (T29: the domain states, as many as the index), {groups} with H a subgroup of G; {mutants} false variants refused unless listed"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

def runTransforms (path : String) : IO UInt32 := do
  let ts ← ok ((← readJson path).getObjValAs? (Array Json) "transforms")
  let mut items : Array (Nat × Nat × Tr × List Op × List Op × List Op × List Op) := #[]
  for t in ts do
    let hn ← ok (t.getObjValAs? Nat "hall_number")
    let num ← ok (t.getObjValAs? Nat "number")
    let m ← ok (m3OfJson (t.getObjValD "M"))
    let d ← ok (t.getObjValAs? Int "d")
    let u ← ok ((t.getObjValD "u24").getArr?)
    let uv : V3 := ⟨← ok (u[0]!.getInt?), ← ok (u[1]!.getInt?), ← ok (u[2]!.getInt?)⟩
    let gS ← ok (opsOfJson (t.getObjValD "gens"))
    let gR ← ok (opsOfJson (t.getObjValD "ref_gens"))
    match closureW gS, closureW gR with
    | some (lS, _), some (lR, _) => items := items.push (hn, num, ⟨m, d, uv⟩, gS, lS, gR, lR)
    | _, _ => throw (IO.userError s!"setting {hn}: generators do not close")
  let mut accepted := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  let rotCount (l : List Op) : Nat := (l.map (·.r)).eraseDups.length
  let mut groups := 0
  let mut affine := 0
  for (hn, num, q, gS, lS, gR, lR) in items do
    -- both lists are groups (`groupOk`), so that T18 lifts the certificate from the generators to every element
    if groupOk lS && groupOk lR then groups := groups + 1 else bad := bad.push s!"{hn}: a list is not a group"
    if checkTr q gS lS gR lR then accepted := accepted + 1 else bad := bad.push s!"{hn} refused"
    -- T19: the whole lists as generators, so that `checkTr_self_affine` gives Q⁻¹SQ = S₀ for the affine groups
    if checkTr q lS lS lR lR then affine := affine + 1 else bad := bad.push s!"{hn}: the whole lists refused"
    -- false variant 1: the target replaced by a group whose point group has another order
    match items.find? (fun (_, n2, _, _, _, _, l2) => n2 != num && rotCount l2 != rotCount lR) with
    | some (_, _, _, _, _, g2, l2) =>
      mutants := mutants + 1
      if checkTr q gS lS g2 l2 then bad := bad.push s!"{hn}: a target of another point-group order accepted"
    | none => pure ()
    -- false variant 2: P halved
    mutants := mutants + 1
    if checkTr { q with d := 2 * q.d } gS lS gR lR then bad := bad.push s!"{hn}: P halved accepted"
  IO.println s!"transforms: {accepted} of {items.size} certificates accepted by checkTr, {groups} with both lists groups (T18: every element carried), {affine} with the whole lists carried both ways (T19: Q⁻¹SQ = S₀, every representative); {mutants} false variants refused unless listed"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

def runNormalisers (path : String) : IO UInt32 := do
  let ns ← ok ((← readJson path).getObjValAs? (Array Json) "normalisers")
  let mut elements := 0
  let mut accepted := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  let mut groups := 0
  for n in ns do
    let num ← ok (n.getObjValAs? Nat "number")
    let gens ← ok (opsOfJson (n.getObjValD "gens"))
    let free ← ok (n.getObjValAs? (Array Bool) "free")
    let els ← ok (n.getObjValAs? (Array Json) "elements")
    let some (list, _) := closureW gens | throw (IO.userError s!"type {num}: generators do not close")
    if groupOk list then groups := groups + 1 else bad := bad.push s!"type {num}: the list is not a group"
    let qs ← els.mapM fun e => do
      match ← ok ((← ok e.getArr?).toList.mapM (fun x => x.getInt?)) with
      | [a, b, c, d, e, f, g, h, i, x, y, z] => pure ({ m := ⟨a, b, c, d, e, f, g, h, i⟩, d := 1, u := ⟨x, y, z⟩ } : Tr)
      | _ => throw (IO.userError "an element needs twelve integers")
    for q in qs do
      elements := elements + 1
      if checkTr q gens list gens list then accepted := accepted + 1 else bad := bad.push s!"type {num}: an element refused"
    -- false variant: the first element moved by 1/24 along the first direction that is not free
    match qs[0]?, (List.range 3).find? (fun i => !free[i]!) with
    | some q, some i =>
      mutants := mutants + 1
      let u := if i == 0 then { q.u with x := q.u.x + 1 } else if i == 1 then { q.u with y := q.u.y + 1 } else { q.u with z := q.u.z + 1 }
      if checkTr { q with u := u } gens list gens list then bad := bad.push s!"type {num}: a moved element accepted"
    | _, _ => pure ()
  IO.println s!"normalisers: {accepted} of {elements} elements accepted by checkTr over {ns.size} types (T08), {groups} lists groups (T18: every element of the group carried); {mutants} false variants refused unless listed"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

def runKcerts (path : String) : IO UInt32 := do
  let cs ← ok ((← readJson path).getObjValAs? (Array Json) "classes")
  let mut accepted := 0
  let mut mutants := 0
  let mut bad : Array String := #[]
  for c in cs do
    let num ← ok (c.getObjValAs? Nat "number")
    let index ← ok (c.getObjValAs? Nat "index")
    let qj := c.getObjValD "Q"
    let m ← ok (m3OfJson (qj.getObjValD "M"))
    let d ← ok (qj.getObjValAs? Int "d")
    let u ← ok ((qj.getObjValD "u24").getArr?)
    let q : Tr := ⟨m, d, ⟨← ok (u[0]!.getInt?), ← ok (u[1]!.getInt?), ← ok (u[2]!.getInt?)⟩⟩
    let g0 ← ok (opsOfJson (c.getObjValD "G0"))
    let gNew ← ok (opsOfJson (c.getObjValD "G"))
    let hGens ← ok (opsOfJson (c.getObjValD "H"))
    -- the change of basis, recomputed: G's generators then its lattice translations, conjugated by Q
    let recomputed := (g0 ++ unitTranslations).map (conjOp q)
    let basisOk := recomputed == gNew.map some
    if basisOk && accepts gNew hGens index then accepted := accepted + 1
    else bad := bad.push s!"type {num}, index {index}: refused (basis {basisOk})"
    mutants := mutants + 1
    if accepts gNew hGens (index + 1) then bad := bad.push s!"type {num}: index + 1 accepted"
  IO.println s!"kcerts: {accepted} of {cs.size} maximal k-subgroup certificates accepted (change of basis recomputed, checkCert T06); {mutants} false variants refused unless listed"
  for b in bad do IO.println s!"  {b}"
  return if bad.isEmpty then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["groups", f] => runGroups f
  | ["certs", f] => runCerts f
  | ["mutants", f] => runMutants f
  | ["sublattices", f] => runSublattices f
  | ["transforms", f] => runTransforms f
  | ["domains", f] => runDomains f
  | ["normalisers", f] => runNormalisers f
  | ["kcerts", f] => runKcerts f
  | ["complete", g, f] => runComplete g f
  | ["maxt-complete", g, f] => runMaxtComplete g f
  | "supergroups-complete" :: fs => runSupergroupsComplete fs
  | _ =>
    IO.eprintln "usage: antzalean groups FILE | certs FILE | mutants FILE | sublattices FILE | transforms FILE | domains FILE | normalisers FILE | kcerts FILE | complete GROUPS SUBLATTICES | maxt-complete GROUPS MAXIMAL_T | supergroups-complete FILE…"
    return 2
