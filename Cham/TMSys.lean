import Cham.TMBase
import Cham.Yes

/-!
# The signal system of an instance, by machine

The constraints are read as tuples `(tag, i, j, k)`. The linear tests, the `F`-tests and the
occurrences of each constraint are templates whose signal indices are offsets from `B k`; the
bounds and the links are `flatMap`s over the occurrences.
-/

namespace Hull.Cham.TM

open ConnLean Sig

abbrev encTerm : ℕ × ℚ → List Bool := encProd encNat encRat
abbrev LinP := ℚ × ℚ × List (ℕ × ℚ)
abbrev encLinP : LinP → List Bool := encProd encRat (encProd encRat (encList encTerm))
abbrev encFT : ℕ × ℕ → List Bool := encProd encNat encNat
abbrev Tup := ℕ × ℕ × ℕ × ℕ
abbrev encTup : Tup → List Bool := encProd encNat (encProd encNat (encProd encNat encNat))
abbrev encTI : Tup × ℕ → List Bool := encProd encTup encNat

lemma splitTerm : HasPolySplitter encTerm := HasPolySplitter.prod splitEncRat
lemma splitLinP : HasPolySplitter encLinP :=
  HasPolySplitter.prod (HasPolySplitter.prod (splitEncList splitTerm))
lemma splitFT : HasPolySplitter encFT := HasPolySplitter.prod splitEncNat
lemma splitTup : HasPolySplitter encTup :=
  HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod splitEncNat))
lemma splitTI : HasPolySplitter encTI := HasPolySplitter.prod splitEncNat

def linP (l : LinT) : LinP := (l.c1, l.c2, l.terms)

def ofTup (t : Tup) : InvConstraint :=
  if t.1 = 0 then .one t.2.1 else if t.1 = 1 then .add t.2.1 t.2.2.1 t.2.2.2 else .inv t.2.1 t.2.2.1

theorem ofTup_tuple (c : InvConstraint) : ofTup c.tuple = c := by
  cases c <;> rfl

/-! ## Templates -/

def eqnP (c1 c2 : ℚ) (t : List (ℕ × ℚ)) : List LinP :=
  [(c1, c2, t), (-c1, -c2, t.map fun p => (p.1, -p.2))]

def sqLinP (a b : ℕ) (e : ℚ) (o : ℕ) : List LinP :=
  eqnP 0 0 [(a, -1), (b, -e), (o, 1)] ++ eqnP 0 0 [(a, 1), (b, e), (o + 2, 1)] ++
    eqnP 0 0 [(o + 1, -1 / 2), (o + 3, -1 / 2), (o + 4, 1)]

/-- The linear tests of a constraint with tag `g`, offsets from `B k`. -/
def linTm (g : ℕ) : List LinP :=
  if g = 0 then eqnP (-1) 0 [(0, 1)]
  else if g = 1 then eqnP 0 0 [(0, 1), (1, 1), (2, -1)]
  else sqLinP 0 1 1 3 ++ sqLinP 0 1 (-1) 9 ++ eqnP 0 (-4) [(8, -1), (14, 1)]

def shL (k : ℕ) (l : LinP) : LinP := (l.1, l.2.1, l.2.2.map fun t => (B * k + t.1, t.2))

/-- The `F`-tests of a constraint with tag `g`, offsets from `B k`. -/
def fTm (g : ℕ) : List (ℕ × ℕ) :=
  if g = 0 then [] else if g = 1 then []
  else [(3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14)]

/-- The occupied slots of a tuple. -/
def slotsT (t : Tup) : List (ℕ × ℕ) :=
  if t.1 = 0 then [(0, t.2.1)] else if t.1 = 1 then [(0, t.2.1), (1, t.2.2.1), (2, t.2.2.2)]
  else [(0, t.2.1), (1, t.2.2.1)]

theorem eqn_shift (k : ℕ) (c1 c2 : ℚ) (t : List (ℕ × ℚ)) :
    (eqn c1 c2 (t.map fun p => (B * k + p.1, p.2))).map linP = (eqnP c1 c2 t).map (shL k) := by
  simp [eqn, eqnP, linP, shL, Function.comp_def]

theorem localLin_eq (k : ℕ) (t : Tup) : (localLin k (ofTup t)).map linP = (linTm t.1).map (shL k) := by
  unfold ofTup linTm
  split_ifs with h0 h1
  · simp only [localLin]
    have := eqn_shift k (-1) 0 [(0, 1)]
    simpa using this
  · simp only [localLin]
    have := eqn_shift k 0 0 [(0, 1), (1, 1), (2, -1)]
    simpa using this
  · simp only [localLin, sqLin, sqLinP, List.map_append]
    have e1 := eqn_shift k 0 0 [(0, -1), (1, -1), (3, 1)]
    have e2 := eqn_shift k 0 0 [(0, 1), (1, 1), (3 + 2, 1)]
    have e3 := eqn_shift k 0 0 [(3 + 1, -1 / 2), (3 + 3, -1 / 2), (3 + 4, 1)]
    have e4 := eqn_shift k 0 0 [(0, -1), (1, -(-1)), (9, 1)]
    have e5 := eqn_shift k 0 0 [(0, 1), (1, -1), (9 + 2, 1)]
    have e6 := eqn_shift k 0 0 [(9 + 1, -1 / 2), (9 + 3, -1 / 2), (9 + 4, 1)]
    have e7 := eqn_shift k 0 (-4) [(8, -1), (14, 1)]
    simp only [List.map_cons, List.map_nil, add_zero] at e1 e2 e3 e4 e5 e6 e7
    simp only [neg_neg, add_assoc, Nat.reduceAdd] at *
    rw [e1, e2, e3, e4, e5, e6, e7]

theorem localF_eq (k : ℕ) (t : Tup) :
    localF k (ofTup t) = (fTm t.1).map fun p => (B * k + p.1, B * k + p.2) := by
  unfold ofTup fTm
  split_ifs with h0 h1 <;> simp [localF, sqF, add_assoc]

theorem slots_eq (t : Tup) : slots (ofTup t) = slotsT t := by
  unfold ofTup slotsT
  split_ifs <;> rfl

theorem linTm_cases (g : ℕ) :
    linTm g = if g = 0 then linTm 0 else if g = 1 then linTm 1 else linTm 2 := by
  rcases Nat.lt_or_ge g 2 with h | h
  · interval_cases g <;> rfl
  · rw [if_neg (by omega), if_neg (by omega)]
    unfold linTm; rw [if_neg (by omega), if_neg (by omega)]; rfl

theorem fTm_cases (g : ℕ) :
    fTm g = if g = 0 then fTm 0 else if g = 1 then fTm 1 else fTm 2 := by
  rcases Nat.lt_or_ge g 2 with h | h
  · interval_cases g <;> rfl
  · rw [if_neg (by omega), if_neg (by omega)]
    unfold fTm; rw [if_neg (by omega), if_neg (by omega)]; rfl

/-! ## The system as lists -/

def linA (z : List (Tup × ℕ)) : List LinP := z.flatMap fun p => (linTm p.1.1).map (shL p.2)

def fA (z : List (Tup × ℕ)) : List (ℕ × ℕ) :=
  z.flatMap fun p => (fTm p.1.1).map fun q => (B * p.2 + q.1, B * p.2 + q.2)

def occA (z : List (Tup × ℕ)) : List (ℕ × ℕ) :=
  z.flatMap fun p => (slotsT p.1).map fun q => (B * p.2 + q.1, q.2)

def bndA (o : List (ℕ × ℕ)) : List LinP :=
  o.flatMap fun p => [((1 : ℚ) / 2, (0 : ℚ), [(p.1, (-1 : ℚ))]), ((-2 : ℚ), (0 : ℚ), [(p.1, (1 : ℚ))])]

def lnkA (o : List (ℕ × ℕ)) : List LinP :=
  o.flatMap fun p => o.flatMap fun q =>
    if p.1 < q.1 ∧ p.2 = q.2 then eqnP 0 0 [(p.1, 1), (q.1, -1)] else []

theorem zipIdx_ofTup (tl : List Tup) (k : ℕ) :
    (tl.map ofTup).zipIdx k = (tl.zipIdx k).map fun p => (ofTup p.1, p.2) := by
  induction tl generalizing k with
  | nil => rfl
  | cons t tl ih => simp [List.zipIdx_cons, ih]

theorem linAt_eq (tl : List Tup) (k : ℕ) :
    (linAt k (tl.map ofTup)).map linP = linA (tl.zipIdx k) := by
  induction tl generalizing k with
  | nil => rfl
  | cons t tl ih =>
    simp only [List.map_cons, linAt, List.map_append, localLin_eq, ih, linA, List.zipIdx_cons,
      List.flatMap_cons]

theorem fAt_eq (tl : List Tup) (k : ℕ) : fAt k (tl.map ofTup) = fA (tl.zipIdx k) := by
  induction tl generalizing k with
  | nil => rfl
  | cons t tl ih =>
    simp only [List.map_cons, fAt, localF_eq, ih, fA, List.zipIdx_cons, List.flatMap_cons]

theorem occAt_eq (tl : List Tup) (k : ℕ) : occAt k (tl.map ofTup) = occA (tl.zipIdx k) := by
  induction tl generalizing k with
  | nil => rfl
  | cons t tl ih =>
    simp only [List.map_cons, occAt, slots_eq, ih, occA, List.zipIdx_cons, List.flatMap_cons]

theorem bounds_eq (o : List (ℕ × ℕ)) : (bounds o).map linP = bndA o := by
  induction o with
  | nil => rfl
  | cons p o ih => simp only [bounds, bndA, List.flatMap_cons, List.map_append] at ih ⊢; rw [ih]; rfl

theorem links_eq (o : List (ℕ × ℕ)) : (links o).map linP = lnkA o := by
  unfold links lnkA
  simp only [List.map_flatMap]
  congr 1; funext p; congr 1; funext q
  split_ifs
  · simp [eqn, eqnP, linP]
  · rfl

/-- The linear tests of `sys`, as tuples. -/
def sysLin (tl : List Tup) : List LinP :=
  linA tl.zipIdx ++ bndA (occA tl.zipIdx) ++ lnkA (occA tl.zipIdx)

theorem sys_lin (tl : List Tup) : (sys (tl.map ofTup)).lin.map linP = sysLin tl := by
  simp only [sys, List.map_append, linAt_eq, occAt_eq, bounds_eq, links_eq, sysLin]

theorem sys_fs (tl : List Tup) : (sys (tl.map ofTup)).fs = fA tl.zipIdx := by
  simp only [sys, fAt_eq]

/-- The tuples of the nonempty instance. -/
def nzT (cs : List InvConstraint) : List Tup := (Lay.nz cs).map InvConstraint.tuple

theorem nzT_ofTup (cs : List InvConstraint) : (nzT cs).map ofTup = Lay.nz cs := by
  simp [nzT, Function.comp_def, ofTup_tuple]

theorem nzT_eq (cs : List InvConstraint) :
    (if (cs.map InvConstraint.tuple).isEmpty = true then [((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ))]
      else cs.map InvConstraint.tuple) = nzT cs := by
  unfold nzT Lay.nz
  by_cases hc : cs = []
  · subst hc; rfl
  · have : (cs.map InvConstraint.tuple).isEmpty = false := by simp [hc]
    rw [this, if_neg hc]; rfl

/-! ## Machines -/

lemma nzTM : PolyTM etrInv.code (encList encTup) nzT := by
  have h0 : PolyTM etrInv.code (encList encTup) (fun cs => cs.map InvConstraint.tuple) :=
    PolyTM.reindex (fun cs => (Hull.Inv.encList_map encTup InvConstraint.tuple cs).symm)
  have h := iteT (PolyTM.comp h0 (PolyTM.listIsEmpty encTup)) (cT [((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ))]) h0
  exact PolyTM.of_eq (fun cs => nzT_eq cs) h

section

variable {γ : Type} {eg : γ → List Bool}

lemma zipT {l : γ → List Tup} (hl : PolyTM eg (encList encTup) l) :
    PolyTM eg (encList encTI) (fun x => (l x).zipIdx) := by
  have hz := PolyTM.comp hl (PolyTM.listZipIdx splitTup)
  have hc : PolyTM (encCat encTup encNat) encTI id :=
    PolyTM.of_eq (fun _ => rfl) (pairT (PolyTM.fst_cat splitTup) (PolyTM.snd_cat splitTup))
  have hs : PolyTM (encProd encNat (encCat encTup encNat)) encTI (fun p => id p.2) :=
    PolyTM.comp (f := Prod.snd) (g := id) PolyTM.snd hc
  exact PolyTM.of_eq (fun x => List.map_id _)
    (mapT (ea := encNat) (f := fun (_ : ℕ) p => id p) (HasPolySplitter.append splitTup splitEncNat)
      (cT 0) hz hs)

end

lemma eqnPTM {γ : Type} {eg : γ → List Bool} (c1 c2 : ℚ) {t : γ → List (ℕ × ℚ)}
    (ht : PolyTM eg (encList encTerm) t) :
    PolyTM eg (encList encLinP) (fun x => eqnP c1 c2 (t x)) := by
  have hneg : PolyTM eg (encList encTerm) (fun x => (t x).map fun p => (p.1, -p.2)) :=
    PolyTM.of_eq (fun _ => rfl) (mapT (ea := encNat) (f := fun (_ : ℕ) (p : ℕ × ℚ) => (p.1, -p.2))
      splitTerm (cT 0) ht (pairT (PolyTM.comp PolyTM.snd PolyTM.fst)
        (rnegT (PolyTM.comp PolyTM.snd PolyTM.snd))))
  exact consT (pairT (cT c1) (pairT (cT c2) ht))
    (consT (pairT (cT (-c1)) (pairT (cT (-c2)) hneg)) (cT []))

lemma shLTM : PolyTM (encProd encNat encLinP) encLinP (fun p => shL p.1 p.2) := by
  have ht : PolyTM (encProd encNat encLinP) (encList encTerm)
      (fun p => p.2.2.2.map fun t => (B * p.1 + t.1, t.2)) :=
    mapT (f := fun (k : ℕ) (t : ℕ × ℚ) => (B * k + t.1, t.2)) splitTerm PolyTM.fst
      (sndT (sndT PolyTM.snd))
      (pairT (addT (mulT (cT B) PolyTM.fst) (PolyTM.comp PolyTM.snd PolyTM.fst))
        (PolyTM.comp PolyTM.snd PolyTM.snd))
  exact pairT (fstT PolyTM.snd) (pairT (fstT (sndT PolyTM.snd)) ht)

lemma linATM {γ : Type} {eg : γ → List Bool} {z : γ → List (Tup × ℕ)}
    (hz : PolyTM eg (encList encTI) z) : PolyTM eg (encList encLinP) (fun x => linA (z x)) := by
  have hf : PolyTM (encProd encNat encTI) (encList encLinP)
      (fun p => (linTm p.2.1.1).map (shL p.2.2)) := by
    have hg : PolyTM (encProd encNat encTI) encNat (fun p => p.2.1.1) := fstT (fstT PolyTM.snd)
    have hT : PolyTM (encProd encNat encTI) (encList encLinP) (fun p => linTm p.2.1.1) :=
      PolyTM.of_eq (fun p => (linTm_cases _).symm)
        (iteEq hg 0 (cT (linTm 0)) (iteEq hg 1 (cT (linTm 1)) (cT (linTm 2))))
    exact mapT (f := fun k l => shL k l) splitLinP (sndT PolyTM.snd) hT shLTM
  exact PolyTM.of_eq (fun _ => rfl)
    (flatMapT (ea := encNat) (f := fun (_ : ℕ) p => (linTm p.1.1).map (shL p.2)) splitTI (cT 0) hz hf)

lemma fATM {γ : Type} {eg : γ → List Bool} {z : γ → List (Tup × ℕ)}
    (hz : PolyTM eg (encList encTI) z) : PolyTM eg (encList encFT) (fun x => fA (z x)) := by
  have hf : PolyTM (encProd encNat encTI) (encList encFT)
      (fun p => (fTm p.2.1.1).map fun q => (B * p.2.2 + q.1, B * p.2.2 + q.2)) := by
    have hg : PolyTM (encProd encNat encTI) encNat (fun p => p.2.1.1) := fstT (fstT PolyTM.snd)
    have hT : PolyTM (encProd encNat encTI) (encList encFT) (fun p => fTm p.2.1.1) :=
      PolyTM.of_eq (fun p => (fTm_cases _).symm)
        (iteEq hg 0 (cT (fTm 0)) (iteEq hg 1 (cT (fTm 1)) (cT (fTm 2))))
    exact mapT (f := fun (k : ℕ) (q : ℕ × ℕ) => (B * k + q.1, B * k + q.2)) splitFT
      (sndT PolyTM.snd) hT
      (pairT (addT (mulT (cT B) PolyTM.fst) (PolyTM.comp PolyTM.snd PolyTM.fst))
        (addT (mulT (cT B) PolyTM.fst) (PolyTM.comp PolyTM.snd PolyTM.snd)))
  exact PolyTM.of_eq (fun _ => rfl)
    (flatMapT (ea := encNat) (f := fun (_ : ℕ) p => (fTm p.1.1).map fun q => (B * p.2 + q.1, B * p.2 + q.2))
      splitTI (cT 0) hz hf)

lemma occATM {γ : Type} {eg : γ → List Bool} {z : γ → List (Tup × ℕ)}
    (hz : PolyTM eg (encList encTI) z) : PolyTM eg (encList encFT) (fun x => occA (z x)) := by
  have hf : PolyTM (encProd encNat encTI) (encList encFT)
      (fun p => (slotsT p.2.1).map fun q => (B * p.2.2 + q.1, q.2)) := by
    have ht : PolyTM (encProd encNat encTI) encTup (fun p => p.2.1) := fstT PolyTM.snd
    have hg : PolyTM (encProd encNat encTI) encNat (fun p => p.2.1.1) := fstT ht
    have hi : PolyTM (encProd encNat encTI) encNat (fun p => p.2.1.2.1) := fstT (sndT ht)
    have hj : PolyTM (encProd encNat encTI) encNat (fun p => p.2.1.2.2.1) := fstT (sndT (sndT ht))
    have hk : PolyTM (encProd encNat encTI) encNat (fun p => p.2.1.2.2.2) := sndT (sndT (sndT ht))
    have hT : PolyTM (encProd encNat encTI) (encList encFT) (fun p => slotsT p.2.1) :=
      PolyTM.of_eq (fun p => by unfold slotsT; split_ifs <;> rfl)
        (iteEq hg 0 (consT (pairT (cT 0) hi) (cT []))
          (iteEq hg 1 (consT (pairT (cT 0) hi) (consT (pairT (cT 1) hj) (consT (pairT (cT 2) hk) (cT []))))
            (consT (pairT (cT 0) hi) (consT (pairT (cT 1) hj) (cT [])))))
    exact mapT (f := fun (k : ℕ) (q : ℕ × ℕ) => (B * k + q.1, q.2)) splitFT (sndT PolyTM.snd) hT
      (pairT (addT (mulT (cT B) PolyTM.fst) (PolyTM.comp PolyTM.snd PolyTM.fst))
        (PolyTM.comp PolyTM.snd PolyTM.snd))
  exact PolyTM.of_eq (fun _ => rfl)
    (flatMapT (ea := encNat) (f := fun (_ : ℕ) p => (slotsT p.1).map fun q => (B * p.2 + q.1, q.2))
      splitTI (cT 0) hz hf)

lemma bndATM {γ : Type} {eg : γ → List Bool} {o : γ → List (ℕ × ℕ)}
    (ho : PolyTM eg (encList encFT) o) : PolyTM eg (encList encLinP) (fun x => bndA (o x)) := by
  have hp : PolyTM (encProd encNat encFT) encNat (fun p => p.2.1) := fstT PolyTM.snd
  have hf : PolyTM (encProd encNat encFT) (encList encLinP)
      (fun p => [((1 : ℚ) / 2, (0 : ℚ), [(p.2.1, (-1 : ℚ))]), ((-2 : ℚ), (0 : ℚ), [(p.2.1, (1 : ℚ))])]) :=
    consT (pairT (cT _) (pairT (cT _) (consT (pairT hp (cT _)) (cT []))))
      (consT (pairT (cT _) (pairT (cT _) (consT (pairT hp (cT _)) (cT [])))) (cT []))
  exact PolyTM.of_eq (fun _ => rfl) (flatMapT (ea := encNat) (f := fun (_ : ℕ) (p : ℕ × ℕ) =>
    [((1 : ℚ) / 2, (0 : ℚ), [(p.1, (-1 : ℚ))]), ((-2 : ℚ), (0 : ℚ), [(p.1, (1 : ℚ))])]) splitFT (cT 0) ho hf)

lemma lnkATM {γ : Type} {eg : γ → List Bool} {o : γ → List (ℕ × ℕ)}
    (ho : PolyTM eg (encList encFT) o) : PolyTM eg (encList encLinP) (fun x => lnkA (o x)) := by
  -- innermost: on ((p, -), q)
  have hin : PolyTM (encProd encFT encFT) (encList encLinP)
      (fun pq => if pq.1.1 < pq.2.1 ∧ pq.1.2 = pq.2.2 then eqnP 0 0 [(pq.1.1, 1), (pq.2.1, -1)] else []) := by
    have hc : PolyTM (encProd encFT encFT) encBool
        (fun pq => decide (pq.1.1 < pq.2.1) && (pq.1.2 == pq.2.2)) :=
      andT (bltT (fstT PolyTM.fst) (fstT PolyTM.snd)) (beqT (sndT PolyTM.fst) (sndT PolyTM.snd))
    refine PolyTM.of_eq (fun pq => ?_) (iteT hc (eqnPTM 0 0 (consT (pairT (fstT PolyTM.fst) (cT 1))
      (consT (pairT (fstT PolyTM.snd) (cT (-1))) (cT [])))) (cT []))
    by_cases h1 : pq.1.1 < pq.2.1 <;> by_cases h2 : pq.1.2 = pq.2.2 <;> simp [h1, h2]
  have hmid : PolyTM (encProd (encList encFT) encFT) (encList encLinP)
      (fun x => x.1.flatMap fun q =>
        if x.2.1 < q.1 ∧ x.2.2 = q.2 then eqnP 0 0 [(x.2.1, 1), (q.1, -1)] else []) :=
    flatMapT (f := fun (p : ℕ × ℕ) (q : ℕ × ℕ) =>
        if p.1 < q.1 ∧ p.2 = q.2 then eqnP 0 0 [(p.1, 1), (q.1, -1)] else [])
      splitFT PolyTM.snd PolyTM.fst hin
  exact PolyTM.of_eq (fun _ => rfl)
    (flatMapT (f := fun (o : List (ℕ × ℕ)) (p : ℕ × ℕ) => o.flatMap fun q =>
        if p.1 < q.1 ∧ p.2 = q.2 then eqnP 0 0 [(p.1, 1), (q.1, -1)] else [])
      splitFT ho ho hmid)

/-- **The signal system, by machine.** -/
lemma sysLinTM : PolyTM etrInv.code (encList encLinP) (fun cs => (sys (Lay.nz cs)).lin.map linP) := by
  have hz := zipT nzTM
  have ho := occATM hz
  refine PolyTM.of_eq (fun cs => ?_) (appT (appT (linATM hz) (bndATM ho)) (lnkATM ho))
  rw [← nzT_ofTup, sys_lin]; rfl

lemma sysFsTM : PolyTM etrInv.code (encList encFT) (fun cs => (sys (Lay.nz cs)).fs) := by
  refine PolyTM.of_eq (fun cs => ?_) (fATM (zipT nzTM))
  rw [← nzT_ofTup, sys_fs]

end Hull.Cham.TM
