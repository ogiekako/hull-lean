import EtrCircuit
open ConnLean

/-!
# ETR reduces to ETR-INV in polynomial time

`reduce` (`EtrCircuit.lean`) is computed by `PolyTM` combinators: the instructions are a
`flatMap` over the postfix tokens, the machine is a `foldl` with a step given by a table of
templates, and the scaling (`Gate.scaleSystem`) and the gadgets (`Chain.invSystem`) are
rewritten as `flatMap`s of templates `env[i] + c` over `zipIdx`.
-/

namespace Hull.Inv

open ArtGallery

/-! ## Templates for the scaling and the gadgets -/

/-- Instances of a list of templates. -/
def instL (env : List ℕ) (ts : List Tmpl) : List G4 := ts.map (inst env)

/-- `Gate.scaleGate` in the environment `[N, N + k, N + k + 1 + j, x, y, z]`: `one`, `add`, and
`mul` (the default). -/
def scaleTm : List (List Tmpl) := [[(1, (3, 0), (0, 1), (1, 0))], [(1, (3, 0), (4, 0), (5, 0))]]

def scaleTmMul : List Tmpl := [(2, (3, 0), (4, 0), (2, 0)), (2, (1, 0), (5, 0), (2, 0))]

def scaleGateT (N k j : ℕ) (t : G4) : List G4 :=
  instL [N, N + k, N + k + 1 + j, t.2.1, t.2.2.1, t.2.2.2] (scaleTm.getD t.1 scaleTmMul)

theorem scaleGateT_map (N k j : ℕ) (t : G4) :
    (scaleGateT N k j t).map ofG4 = Gate.scaleGate N k j (ofG4 t) := by
  obtain ⟨o, x, y, z⟩ := t
  rcases o with _ | _ | o <;>
    simp [scaleGateT, instL, inst, slot, scaleTm, scaleTmMul, ofG4, Gate.scaleGate]

def scaleHeaderT (N k : ℕ) : List G4 :=
  [(0, N, 0, 0), (1, N + 1, N + 1, N + 1), (1, N + 2, N + 2, N)] ++
    (List.range (k - 2)).map (fun t => (2, N + 2 + t, N + 2 + t, N + 3 + t))

def scaleT (N k : ℕ) (S : List G4) : List G4 :=
  scaleHeaderT N k ++ (S.zipIdx.flatMap fun p => scaleGateT N k p.2 p.1)

theorem blocks_scale (N k j : ℕ) (S : List G4) :
    Gate.blocks (Gate.scaleGate N k) j (S.map ofG4) =
      ((S.zipIdx j).flatMap fun p => scaleGateT N k p.2 p.1).map ofG4 := by
  induction S generalizing j with
  | nil => rfl
  | cons t S ih => simp [Gate.blocks, List.zipIdx_cons, ih, scaleGateT_map]

theorem scaleT_map (N k : ℕ) (S : List G4) :
    (scaleT N k S).map ofG4 = Gate.scaleSystem N k (S.map ofG4) := by
  simp [scaleT, Gate.scaleSystem, blocks_scale, scaleHeaderT, Gate.scaleHeader, ofG4,
    Function.comp_def]

/-- `Chain.invGate` in the environment `[M, b, x, y, z, 0]` with `b = M + 7 + 35 j`: `one`, `add`,
and the product gadget (the default). -/
def invTm : List (List Tmpl) :=
  [[(0, (2, 0), (5, 0), (5, 0))], [(1, (2, 0), (3, 0), (1, 0)), (1, (4, 0), (0, 6), (1, 0))]]

def prodTm : List Tmpl :=
  [(1, (2, 0), (3, 0), (1, 0)), (1, (1, 1), (1, 1), (1, 0)), (1, (1, 1), (0, 0), (1, 2)),
   (1, (1, 3), (0, 6), (1, 2)), (1, (2, 0), (0, 0), (1, 4)), (1, (1, 5), (1, 1), (1, 4)),
   (1, (1, 3), (0, 4), (1, 6)), (2, (1, 7), (1, 6), (5, 0)), (1, (1, 8), (0, 0), (1, 6)),
   (2, (1, 8), (1, 9), (5, 0)), (1, (1, 10), (1, 7), (1, 9)), (2, (1, 10), (1, 11), (5, 0)),
   (1, (1, 3), (0, 6), (1, 12)), (1, (1, 13), (0, 4), (1, 12)), (1, (1, 14), (1, 14), (1, 13)),
   (1, (1, 15), (1, 14), (1, 11)), (1, (1, 15), (0, 4), (1, 16)), (1, (1, 17), (1, 17), (1, 16)),
   (1, (1, 5), (0, 4), (1, 18)), (2, (1, 19), (1, 18), (5, 0)), (1, (1, 20), (0, 0), (1, 18)),
   (2, (1, 20), (1, 21), (5, 0)), (1, (1, 22), (1, 19), (1, 21)), (2, (1, 22), (1, 23), (5, 0)),
   (1, (1, 5), (0, 6), (1, 24)), (1, (1, 25), (0, 4), (1, 24)), (1, (1, 26), (1, 26), (1, 25)),
   (1, (1, 27), (1, 26), (1, 23)), (1, (1, 27), (0, 4), (1, 28)), (1, (1, 29), (1, 29), (1, 28)),
   (1, (1, 30), (1, 29), (0, 3)), (1, (1, 30), (1, 17), (1, 31)), (1, (1, 32), (3, 0), (1, 31)),
   (1, (1, 32), (1, 32), (1, 33)), (1, (1, 33), (0, 2), (1, 34)), (1, (4, 0), (0, 6), (1, 34))]

def invGateT (M j : ℕ) (t : G4) : List G4 :=
  instL [M, M + 7 + 35 * j, t.2.1, t.2.2.1, t.2.2.2, 0] (invTm.getD t.1 prodTm)

/-- `Chain.constHeader` in the environment `[M, 0]`. -/
def constTm : List Tmpl :=
  [(0, (0, 0), (1, 0), (1, 0)), (1, (0, 0), (0, 0), (0, 1)), (1, (0, 2), (0, 2), (0, 0)),
   (1, (0, 0), (0, 2), (0, 3)), (1, (0, 4), (0, 4), (0, 3)), (1, (0, 0), (0, 4), (0, 5)),
   (1, (0, 6), (0, 6), (0, 5))]

def invT (M : ℕ) (T : List G4) : List G4 :=
  instL [M, 0] constTm ++ (T.zipIdx.flatMap fun p => invGateT M p.2 p.1)

theorem invGateT_eq (M j : ℕ) (t : G4) :
    (Chain.invGate M j (ofG4 t)).map (fun c => (conv c).tuple) = invGateT M j t := by
  obtain ⟨o, x, y, z⟩ := t
  rcases o with _ | _ | o <;>
    simp [invGateT, instL, inst, slot, invTm, prodTm, ofG4, Chain.invGate, Chain.prodGadget,
      Chain.sqGadget, Chain.blockBase, conv, InvConstraint.tuple, Nat.add_assoc]

theorem blocks_inv (M j : ℕ) (T : List G4) :
    (Gate.blocks (Chain.invGate M) j (T.map ofG4)).map (fun c => (conv c).tuple) =
      (T.zipIdx j).flatMap fun p => invGateT M p.2 p.1 := by
  induction T generalizing j with
  | nil => rfl
  | cons t T ih => simp [Gate.blocks, List.zipIdx_cons, ih, invGateT_eq]

theorem invT_eq (M : ℕ) (T : List G4) :
    (Chain.invSystem M (T.map ofG4)).map (fun c => (conv c).tuple) = invT M T := by
  simp only [Chain.invSystem, List.map_append, blocks_inv, invT]
  congr 1

/-! ## Encodings and combinators -/

abbrev encIns : Ins → List Bool := encProd encNat encNat
abbrev encG4 : G4 → List Bool := encProd encNat (encProd encNat (encProd encNat encNat))
abbrev encSt : St → List Bool := encProd (encList encNat) (encProd encNat (encList encG4))
abbrev encSlot : Slot → List Bool := encProd encNat encNat
abbrev encTmpl : Tmpl → List Bool := encProd encNat (encProd encSlot (encProd encSlot encSlot))
abbrev encOp : Op → List Bool :=
  encProd (encList encTmpl) (encProd (encList encSlot) (encProd encNat encNat))

lemma splitIns : HasPolySplitter encIns := HasPolySplitter.prod splitEncNat
lemma splitG4 : HasPolySplitter encG4 :=
  HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod splitEncNat))
lemma splitSlot : HasPolySplitter encSlot := HasPolySplitter.prod splitEncNat
lemma splitTmpl : HasPolySplitter encTmpl :=
  HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod splitSlot))
lemma splitOp : HasPolySplitter encOp :=
  HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod splitEncNat))

section Helpers

variable {γ α β : Type} {eg : γ → List Bool} {ea : α → List Bool} {eb : β → List Bool}

lemma fstTM {f : γ → α × β} (h : PolyTM eg (encProd ea eb) f) : PolyTM eg ea (fun x => (f x).1) :=
  PolyTM.fst_of h

lemma sndTM {f : γ → α × β} (h : PolyTM eg (encProd ea eb) f) : PolyTM eg eb (fun x => (f x).2) :=
  PolyTM.snd_of h

lemma pairTM {f : γ → α} {g : γ → β} (hf : PolyTM eg ea f) (hg : PolyTM eg eb g) :
    PolyTM eg (encProd ea eb) (fun x => (f x, g x)) := PolyTM.pair hf hg

lemma consTM {f : γ → α} {g : γ → List α} (hf : PolyTM eg ea f) (hg : PolyTM eg (encList ea) g) :
    PolyTM eg (encList ea) (fun x => f x :: g x) := PolyTM.comp₂ hf hg (PolyTM.listCons ea)

lemma appendTM {f g : γ → List α} (hf : PolyTM eg (encList ea) f)
    (hg : PolyTM eg (encList ea) g) : PolyTM eg (encList ea) (fun x => f x ++ g x) :=
  PolyTM.comp₂ hf hg (PolyTM.listAppend ea)

lemma addTM {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => f x + g x) := PolyTM.comp₂ hf hg PolyTM.natAdd

lemma mulTM {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => f x * g x) := PolyTM.comp₂ hf hg PolyTM.natMul

lemma subTM {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => f x - g x) := PolyTM.comp₂ hf hg PolyTM.natSub

lemma cTM (b : α) : PolyTM eg ea (fun _ => b) := PolyTM.const eg ea b

lemma getDTM (hA : HasPolySplitter ea) (d : α) {l : γ → List α} {i : γ → ℕ}
    (hl : PolyTM eg (encList ea) l) (hi : PolyTM eg encNat i) :
    PolyTM eg ea (fun x => (l x).getD (i x) d) := PolyTM.comp₂ hl hi (PolyTM.listGetD hA d)

lemma dropTM (hA : HasPolySplitter ea) {l : γ → List α} {i : γ → ℕ}
    (hl : PolyTM eg (encList ea) l) (hi : PolyTM eg encNat i) :
    PolyTM eg (encList ea) (fun x => (l x).drop (i x)) := PolyTM.comp₂ hl hi (PolyTM.listDrop hA)

lemma mapTM {δ : Type} {ed : δ → List Bool} (hA : HasPolySplitter eb) {fa : γ → α}
    {fl : γ → List β} (f : α → β → δ) (hfa : PolyTM eg ea fa) (hfl : PolyTM eg (encList eb) fl)
    (hf : PolyTM (encProd ea eb) ed (fun p => f p.1 p.2)) :
    PolyTM eg (encList ed) (fun x => (fl x).map (f (fa x))) :=
  PolyTM.comp₂ hfa hfl (PolyTM.listMap hA hf)

lemma eqTM {f : γ → ℕ} (hf : PolyTM eg encNat f) (c : ℕ) :
    PolyTM eg encBool (fun x => f x == c) := PolyTM.comp₂ hf (cTM c) PolyTM.natBeq

/-- `if f x = c` as a combinator on the decidable `ite`. -/
lemma iteEqTM {f : γ → ℕ} (hf : PolyTM eg encNat f) (c : ℕ) {u w : γ → α}
    (hu : PolyTM eg ea u) (hw : PolyTM eg ea w) :
    PolyTM eg ea (fun x => if f x = c then u x else w x) :=
  PolyTM.of_eq (fun x => by by_cases h : f x = c <;> simp [h]) (PolyTM.ite (eqTM hf c) hu hw)

end Helpers

/-! ## The machine step -/

lemma slotTM : PolyTM (encProd (encList encNat) encSlot) encNat (fun p => slot p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (addTM (getDTM splitEncNat 0 PolyTM.fst (fstTM PolyTM.snd)) (sndTM PolyTM.snd))

lemma instTM : PolyTM (encProd (encList encNat) encTmpl) encG4 (fun p => inst p.1 p.2) := by
  have hE : PolyTM (encProd (encList encNat) encTmpl) (encList encNat) Prod.fst := PolyTM.fst
  have ht : PolyTM (encProd (encList encNat) encTmpl) encTmpl Prod.snd := PolyTM.snd
  exact PolyTM.of_eq (fun _ => rfl) (pairTM (fstTM ht)
    (pairTM (PolyTM.comp₂ hE (fstTM (sndTM ht)) slotTM)
      (pairTM (PolyTM.comp₂ hE (fstTM (sndTM (sndTM ht))) slotTM)
        (PolyTM.comp₂ hE (sndTM (sndTM (sndTM ht))) slotTM))))

lemma instLTM {γ : Type} {eg : γ → List Bool} {E : γ → List ℕ} {ts : γ → List Tmpl}
    (hE : PolyTM eg (encList encNat) E) (hts : PolyTM eg (encList encTmpl) ts) :
    PolyTM eg (encList encG4) (fun x => instL (E x) (ts x)) :=
  mapTM splitTmpl inst hE hts instTM

/-- The step on `(n, state, instruction)`. -/
def stepU (p : ℕ × St × Ins) : St := step p.1 p.2.1 p.2.2

lemma stepTM : PolyTM (encProd encNat (encProd encSt encIns)) encSt stepU := by
  let e := encProd encNat (encProd encSt encIns)
  have hn : PolyTM e encNat (fun p : ℕ × St × Ins => p.1) := PolyTM.fst
  have hst : PolyTM e encSt (fun p : ℕ × St × Ins => p.2.1) := fstTM PolyTM.snd
  have hi : PolyTM e encIns (fun p : ℕ × St × Ins => p.2.2) := sndTM PolyTM.snd
  have hs := fstTM hst
  have hN := fstTM (sndTM hst)
  have hg := sndTM (sndTM hst)
  have ho : PolyTM e encOp (fun p : ℕ × St × Ins => ops.getD p.2.2.1 ([], [], 0, 0)) :=
    getDTM splitOp _ (cTM ops) (fstTM hi)
  have hgetD : ∀ k : ℕ, PolyTM e encNat (fun p : ℕ × St × Ins => p.2.1.1.getD k 0) :=
    fun k => getDTM splitEncNat 0 hs (cTM k)
  have henv : PolyTM e (encList encNat) (fun p : ℕ × St × Ins => env p.1 p.2.1 p.2.2) :=
    PolyTM.of_eq (fun _ => rfl) (consTM hN (consTM (hgetD 0) (consTM (hgetD 1) (consTM (hgetD 2)
      (consTM (hgetD 3) (consTM hn (consTM (sndTM hi) (cTM []))))))))
  have hstack := appendTM (mapTM splitSlot slot henv (fstTM (sndTM ho)) slotTM)
    (dropTM splitEncNat hs (fstTM (sndTM (sndTM ho))))
  have hN' := addTM hN (sndTM (sndTM (sndTM ho)))
  have hg' := appendTM (instLTM henv (fstTM ho)) hg
  exact PolyTM.of_eq (fun _ => rfl) (pairTM hstack (pairTM hN' hg'))

/-! ## The instructions -/

lemma bitInsTM : PolyTM (encProd encNat encNat) (encList encIns) (fun p => bitIns p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl) (consTM (cTM (7, 0)) (consTM (cTM (4, 0))
    (consTM (pairTM (PolyTM.ite PolyTM.natTestBit (cTM 1) (cTM 2)) (cTM 0)) (cTM [(4, 0)]))))

section Gen

variable {γ : Type} {eg : γ → List Bool}

lemma rangeTM {f : γ → ℕ} (hf : PolyTM eg encNat f) (P : Polynomial ℕ)
    (hP : ∀ x, f x ≤ P.eval (eg x).length) :
    PolyTM eg (encList encNat) (fun x => List.range (f x)) := PolyTM.listRange hf P hP

lemma unTM {f : γ → ℕ} (hf : PolyTM eg encUnary f) : PolyTM eg encNat f := by
  have h := PolyTM.comp hf PolyTM.unaryToNat; exact h

/-- A range of a number given in unary. -/
lemma rangeUTM {f : γ → ℕ} (hf : PolyTM eg encUnary f) :
    PolyTM eg (encList encNat) (fun x => List.range (f x)) := by
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hf
  refine rangeTM (unTM hf) Q fun x => le_trans ?_ (hQ x)
  simp [encUnary]

lemma bitsInsTM {m L : γ → ℕ} (hm : PolyTM eg encNat m) (hL : PolyTM eg encNat L)
    (P : Polynomial ℕ) (hP : ∀ x, L x ≤ P.eval (eg x).length) :
    PolyTM eg (encList encIns) (fun x => bitsIns (m x) (L x)) :=
  s2p_flatMapOn splitEncNat bitIns hm
    (PolyTM.comp' (rangeTM hL P hP) (PolyTM.listReverse splitEncNat)) bitInsTM

lemma constInsTM {c : γ → ℤ} (hc : PolyTM eg encInt c) :
    PolyTM eg (encList encIns) (fun x => constIns (c x)) := by
  have habs : PolyTM eg encNat (fun x => (c x).natAbs) := PolyTM.comp' hc PolyTM.intNatAbs
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly habs
  have hb := bitsInsTM habs (PolyTM.comp' habs PolyTM.natBitLen) Q
    (fun x => le_trans (natBitLen_le_encNat_length _) (hQ x))
  have hneg : PolyTM eg encBool (fun x => decide (c x < 0)) :=
    PolyTM.comp₂ hc (cTM 0) PolyTM.intBlt
  refine PolyTM.of_eq (fun x => ?_) (appendTM (consTM (cTM (2, 0)) hb)
    (PolyTM.ite hneg (cTM [(2, 0), (8, 0), (6, 0)]) (cTM [])))
  by_cases h : c x < 0 <;> simp [constIns, h]

lemma powInsTM {i e : γ → ℕ} (hi : PolyTM eg encNat i) (he : PolyTM eg encNat e)
    (P : Polynomial ℕ) (hP : ∀ x, e x ≤ P.eval (eg x).length) :
    PolyTM eg (encList encIns) (fun x => powIns (i x) (e x)) :=
  s2p_flatMapOn splitEncNat (fun i (_ : ℕ) => [((0 : ℕ), i), (5, 0)]) hi (rangeTM he P hP)
    (consTM (pairTM (cTM 0) PolyTM.fst) (cTM [(5, 0)]))

end Gen

lemma monInsTM : PolyTM (encProd encUnary encUMon) (encList encIns) (fun p => monIns p.1 p.2) := by
  let e := encProd encUnary encUMon
  have hm : PolyTM e encUMon (fun p : ℕ × UMon => p.2) := PolyTM.snd
  have hm' : PolyTM e (fun q : ℤ × List ℕ => encInt q.1 ++ encList encUnary q.2)
      (fun p : ℕ × UMon => p.2) := hm
  have hc : PolyTM e encInt (fun p : ℕ × UMon => p.2.1) := by
    have h := PolyTM.comp hm' splitEncInt.fst_concat; exact h
  have hes : PolyTM e (encList encUnary) (fun p : ℕ × UMon => p.2.2) := by
    have h := PolyTM.comp hm' splitEncInt.snd_concat; exact h
  have hn : PolyTM e encUnary (fun p : ℕ × UMon => p.1) := PolyTM.fst
  -- `powIns i (es.getD i 0)` on `(es, i)`
  let e2 := encProd (encList encUnary) encNat
  have hgetU : PolyTM e2 encUnary (fun q : List ℕ × ℕ => q.1.getD q.2 0) :=
    getDTM splitEncUnary 0 PolyTM.fst PolyTM.snd
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hgetU
  have hpow : PolyTM e2 (encList encIns) (fun q : List ℕ × ℕ => powIns q.2 (q.1.getD q.2 0)) :=
    powInsTM PolyTM.snd (unTM hgetU) Q fun q => le_trans
      (by simp [encUnary]) (hQ q)
  exact PolyTM.of_eq (fun _ => rfl) (appendTM (constInsTM hc)
    (s2p_flatMapOn splitEncNat (fun es i => powIns i (es.getD i 0)) hes (rangeUTM hn) hpow))

lemma polyInsTM : PolyTM (encProd encUnary encUPoly) (encList encIns) (fun p => polyIns p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl) (consTM (cTM (2, 0))
    (s2p_flatMapOn splitEncUMon (fun n m => monIns n m ++ [(4, 0)]) PolyTM.fst PolyTM.snd
      (appendTM monInsTM (cTM [(4, 0)]))))

lemma tokInsTM :
    PolyTM (encProd encUnary encUQFToken) (encList encIns) (fun p => tokIns p.1 p.2) := by
  let e := encProd encUnary encUQFToken
  have ht : PolyTM e encUQFToken (fun p : ℕ × UQFToken => p.2) := PolyTM.snd
  have ht' : PolyTM e (encCat encNat encUPoly) (fun p : ℕ × UQFToken => p.2) := ht
  have hk : PolyTM e encNat (fun p : ℕ × UQFToken => p.2.1) := by
    have h := PolyTM.comp ht' (PolyTM.fst_cat splitEncNat); exact h
  have hf : PolyTM e encUPoly (fun p : ℕ × UQFToken => p.2.2) := by
    have h := PolyTM.comp ht' (PolyTM.snd_cat splitEncNat); exact h
  have hp : PolyTM e (encList encIns) (fun p : ℕ × UQFToken => polyIns p.1 p.2.2) := by
    have h := PolyTM.comp (pairTM PolyTM.fst hf) polyInsTM; exact h
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEqTM hk 0 (appendTM hp (cTM eqTail)) (iteEqTM hk 1 (appendTM hp (cTM geTail))
      (iteEqTM hk 2 (cTM [(1, 0), (2, 0)]) (iteEqTM hk 3 (cTM [(2, 0), (1, 0)])
        (iteEqTM hk 4 (cTM [(8, 0)]) (iteEqTM hk 5 (cTM [(9, 0)]) (cTM [(10, 0)])))))))

/-! ## The top level -/

lemma pairX : PolyTM etr.code (fun p : ℕ × UQFFormula => encUnary p.1 ++ encUQFFormula p.2)
    (fun x => (x.n, uQFFormulaOf x.φ)) :=
  PolyTM.reindex fun x => by
    show encUnary x.n ++ encQFFormula x.φ = encUnary x.n ++ encUQFFormula (uQFFormulaOf x.φ)
    rw [encUQFFormula_uQFFormulaOf]

lemma nUTM : PolyTM etr.code encUnary (fun x => x.n) := by
  have h := PolyTM.comp pairX (splitEncUnary.fst_concat (eb := encUQFFormula)); exact h

lemma nTM : PolyTM etr.code encNat (fun x => x.n) := unTM nUTM

lemma insTM : PolyTM etr.code (encList encIns) (fun x => insOf x.φ) := by
  have hf := PolyTM.comp pairX (splitEncUnary.snd_concat (eb := encUQFFormula))
  have h := PolyTM.comp hf uQFToRPN_polyTM
  exact s2p_flatMapOn splitEncUQFToken tokIns nUTM h tokInsTM

lemma initTM {γ : Type} {eg : γ → List Bool} {n : γ → ℕ} (hn : PolyTM eg encNat n) :
    PolyTM eg encSt (fun x => init (n x)) :=
  PolyTM.of_eq (fun _ => rfl) (pairTM (cTM []) (pairTM (addTM hn (cTM 2))
    (consTM (pairTM (cTM 1) (pairTM (addTM hn (cTM 1)) (pairTM (addTM hn (cTM 1))
      (addTM hn (cTM 1))))) (consTM (pairTM (cTM 0) (pairTM hn (pairTM (cTM 0) (cTM 0))))
        (cTM [])))))

/-! ## Sizes along the machine -/

theorem ops_facts : ∀ o ∈ ops, o.1.length ≤ 4 ∧ o.2.1.length ≤ 2 ∧ o.2.2.2 ≤ 4 ∧
    ∀ t ∈ o.1, t.1 ≤ 2 := by
  decide

theorem opsD_facts (k : ℕ) :
    (ops.getD k ([], [], 0, 0)).1.length ≤ 4 ∧ (ops.getD k ([], [], 0, 0)).2.1.length ≤ 2 ∧
      (ops.getD k ([], [], 0, 0)).2.2.2 ≤ 4 ∧ ∀ t ∈ (ops.getD k ([], [], 0, 0)).1, t.1 ≤ 2 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ops[k]? with
  | none => simp
  | some o => simpa using ops_facts o (List.mem_of_getElem? h)

theorem step_len (n : ℕ) (st : St) (i : Ins) :
    (step n st i).1.length ≤ st.1.length + 2 ∧ (step n st i).2.1 ≤ st.2.1 + 4 ∧
      (step n st i).2.2.length ≤ st.2.2.length + 4 ∧
        ∀ t ∈ (step n st i).2.2, t.1 ≤ 2 ∨ t ∈ st.2.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := opsD_facts i.1
  simp only [step, List.length_append, List.length_map, List.length_drop]
  refine ⟨by omega, by omega, by omega, fun t ht => ?_⟩
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact Or.inl (h4 u hu)
  · exact Or.inr ht

theorem run_len (n : ℕ) (st : St) (l : List Ins) :
    (run n st l).1.length ≤ st.1.length + 2 * l.length ∧
      (run n st l).2.1 ≤ st.2.1 + 4 * l.length ∧
        (run n st l).2.2.length ≤ st.2.2.length + 4 * l.length ∧
          ∀ t ∈ (run n st l).2.2, t.1 ≤ 2 ∨ t ∈ st.2.2 := by
  induction l generalizing st with
  | nil => exact ⟨by simp [run_nil], by simp [run_nil], by simp [run_nil],
      fun t ht => Or.inr (by simpa [run_nil] using ht)⟩
  | cons i l ih =>
    obtain ⟨a1, a2, a3, a4⟩ := step_len n st i
    obtain ⟨b1, b2, b3, b4⟩ := ih (step n st i)
    rw [run_cons]
    refine ⟨by simp; omega, by simp; omega, by simp; omega, fun t ht => ?_⟩
    rcases b4 t ht with h | h
    · exact Or.inl h
    · exact a4 t h

theorem encG4_le (t : G4) (B : ℕ) (h : t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2.1 ≤ B ∧ t.2.2.2 ≤ B) :
    (encG4 t).length ≤ 14 * B + 24 := by
  obtain ⟨o, x, y, z⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  simp only [encG4, encProd_length]
  have := encNat_length_le_linear o
  have := encNat_length_le_linear x
  have := encNat_length_le_linear y
  have := encNat_length_le_linear z
  omega

theorem encSt_le (st : St) (B : ℕ) (hs : ∀ j ∈ st.1, j ≤ B) (hN : st.2.1 ≤ B)
    (hg : ∀ t ∈ st.2.2, t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2.1 ≤ B ∧ t.2.2.2 ≤ B) :
    (encSt st).length ≤ 2 * (1 + st.1.length * (2 * B + 4)) + 1 +
      (2 * (2 * B + 3) + 1 + (1 + st.2.2.length * (14 * B + 25))) := by
  obtain ⟨s, N, g⟩ := st
  simp only [encSt, encProd_length]
  have e1 := encList_length_le_of_bound encNat s (2 * B + 3) fun j hj =>
    le_trans (encNat_length_le_linear j) (by have := hs j hj; omega)
  have e2 := encList_length_le_of_bound encG4 g (14 * B + 24) fun t ht => encG4_le t B (hg t ht)
  have e3 := encNat_length_le_linear N
  dsimp only at hN e1 e2 ⊢
  have : s.length * (2 * B + 3 + 1) = s.length * (2 * B + 4) := by ring
  have : g.length * (14 * B + 24 + 1) = g.length * (14 * B + 25) := by ring
  omega

/-- The state after `l` from the start, for `l` pushing only variables of the formula. -/
theorem run_bound (n : ℕ) (l : List Ins) (hl : Ok n l) :
    (encSt (run n (init n) l)).length ≤
      2 * (1 + 2 * l.length * (2 * (n + 2 + 4 * l.length) + 4)) + 1 +
        (2 * (2 * (n + 2 + 4 * l.length) + 3) + 1 +
          (1 + (2 + 4 * l.length) * (14 * (n + 2 + 4 * l.length) + 25))) := by
  let V : ℕ → ℝ := fun j => if j = n then 1 else 0
  have hg := (runV_inv hl (good_init n V (by simp [V]) (by simp [V]))).1
  rw [runV_pair] at hg
  obtain ⟨hN0, hs, hgates, -⟩ := hg
  dsimp only at hN0 hs hgates
  obtain ⟨l1, l2, l3, l4⟩ := run_len n (init n) l
  rw [show (init n).1.length = 0 from rfl] at l1
  rw [show (init n).2.1 = n + 2 from rfl] at l2
  rw [show (init n).2.2.length = 2 from rfl] at l3
  set st := run n (init n) l
  have hB := encSt_le st (n + 2 + 4 * l.length) (fun j hj => by have := hs j hj; omega) l2
    (fun t ht => by
      obtain ⟨a, b, c⟩ := hgates t ht
      refine ⟨?_, by omega, by omega, by omega⟩
      rcases l4 t ht with h | h
      · omega
      · simp only [init, List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl <;> (dsimp only; omega))
  refine le_trans hB ?_
  have h1 : st.1.length * (2 * (n + 2 + 4 * l.length) + 4) ≤
      2 * l.length * (2 * (n + 2 + 4 * l.length) + 4) := Nat.mul_le_mul_right _ (by omega)
  have h2 : st.2.2.length * (14 * (n + 2 + 4 * l.length) + 25) ≤
      (2 + 4 * l.length) * (14 * (n + 2 + 4 * l.length) + 25) := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## Running the machine -/

/-- The bound of `run_bound` as a polynomial expression. -/
def rb {R : Type} [CommSemiring R] (n L : R) : R :=
  2 * (1 + 2 * L * (2 * (n + 2 + 4 * L) + 4)) + 1 +
    (2 * (2 * (n + 2 + 4 * L) + 3) + 1 + (1 + (2 + 4 * L) * (14 * (n + 2 + 4 * L) + 25)))

theorem rb_mono {n n' L L' : ℕ} (hn : n ≤ n') (hL : L ≤ L') : rb n L ≤ rb n' L' := by
  unfold rb; gcongr

theorem rb_eval (P Q : Polynomial ℕ) (s : ℕ) : (rb P Q).eval s = rb (P.eval s) (Q.eval s) := by
  simp [rb]

theorem n_le (x : Formula) : x.n ≤ (etr.code x).length := by
  show x.n ≤ (encUnary x.n ++ encQFFormula x.φ).length
  simp [encUnary]

theorem ok_take {n : ℕ} {l : List Ins} (h : Ok n l) (k : ℕ) : Ok n (l.take k) :=
  fun i hi => h i (List.mem_of_mem_take hi)

lemma stTM : PolyTM etr.code encSt (fun x => run x.n (init x.n) (insOf x.φ)) := by
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly insTM
  have hL : ∀ x : Formula, (insOf x.φ).length ≤ Q.eval (etr.code x).length := fun x =>
    le_trans (by have := encList_length_ge encIns (insOf x.φ); omega) (hQ x)
  refine PolyTM.of_eq (fun _ => rfl) (PolyTM.listFoldl_on splitIns nTM (initTM nTM) insTM stepTM
    (rb Polynomial.X Q) fun x k hk => ?_)
  rw [rb_eval, Polynomial.eval_X]
  have hr := run_bound x.n ((insOf x.φ).take k) (ok_take (insOf_spec x.φ).1 k)
  exact le_trans hr (rb_mono (L := ((insOf x.φ).take k).length) (n_le x)
    (le_trans (List.length_take_le' _ _) (hL x)))

/-- The circuit as a function of the final state. -/
def circOf (n : ℕ) (st : St) : List G4 × ℕ := ((1, st.1.getD 1 0, n + 1, n + 1) :: st.2.2, st.2.1)

lemma circTM : PolyTM etr.code (encProd (encList encG4) encNat)
    (fun x => circuit x.n (insOf x.φ)) := by
  have hs := fstTM stTM
  exact PolyTM.of_eq (fun _ => rfl) (pairTM (consTM (pairTM (cTM 1) (pairTM
    (getDTM splitEncNat 0 hs (cTM 1)) (pairTM (addTM nTM (cTM 1)) (addTM nTM (cTM 1)))))
    (sndTM (sndTM stTM))) (fstTM (sndTM stTM)))

/-- The size of the circuit. -/
theorem circuit_size (x : Formula) :
    (circuit x.n (insOf x.φ)).2 ≤ x.n + 2 + 4 * (insOf x.φ).length ∧
      (circuit x.n (insOf x.φ)).1.length ≤ 3 + 4 * (insOf x.φ).length := by
  obtain ⟨-, l2, l3, -⟩ := run_len x.n (init x.n) (insOf x.φ)
  rw [show (init x.n).2.1 = x.n + 2 from rfl] at l2
  rw [show (init x.n).2.2.length = 2 from rfl] at l3
  simp only [circuit, List.length_cons]
  omega

/-! ## Scaling and gadgets -/

lemma splitGI : HasPolySplitter (encCat encG4 encNat) := splitG4.append splitEncNat

lemma scaleGateTM : PolyTM (encProd (encProd encNat encNat) (encCat encG4 encNat)) (encList encG4)
    (fun p => scaleGateT p.1.1 p.1.2 p.2.2 p.2.1) := by
  let e := encProd (encProd encNat encNat) (encCat encG4 encNat)
  have hN : PolyTM e encNat (fun p : (ℕ × ℕ) × (G4 × ℕ) => p.1.1) := fstTM PolyTM.fst
  have hk : PolyTM e encNat (fun p : (ℕ × ℕ) × (G4 × ℕ) => p.1.2) := sndTM PolyTM.fst
  have hp : PolyTM e (encCat encG4 encNat) (fun p : (ℕ × ℕ) × (G4 × ℕ) => p.2) := PolyTM.snd
  have ht : PolyTM e encG4 (fun p : (ℕ × ℕ) × (G4 × ℕ) => p.2.1) := by
    have h := PolyTM.comp hp (PolyTM.fst_cat splitG4); exact h
  have hj : PolyTM e encNat (fun p : (ℕ × ℕ) × (G4 × ℕ) => p.2.2) := by
    have h := PolyTM.comp hp (PolyTM.snd_cat (eb := encNat) splitG4); exact h
  have hNk := addTM hN hk
  exact PolyTM.of_eq (fun _ => rfl) (instLTM
    (consTM hN (consTM hNk (consTM (addTM (addTM hNk (cTM 1)) hj) (consTM (fstTM (sndTM ht))
      (consTM (fstTM (sndTM (sndTM ht))) (consTM (sndTM (sndTM (sndTM ht))) (cTM [])))))))
    (getDTM (splitEncList splitTmpl) scaleTmMul (cTM scaleTm) (fstTM ht)))

lemma invGateTM : PolyTM (encProd encNat (encCat encG4 encNat)) (encList encG4)
    (fun p => invGateT p.1 p.2.2 p.2.1) := by
  let e := encProd encNat (encCat encG4 encNat)
  have hM : PolyTM e encNat (fun p : ℕ × (G4 × ℕ) => p.1) := PolyTM.fst
  have hp : PolyTM e (encCat encG4 encNat) (fun p : ℕ × (G4 × ℕ) => p.2) := PolyTM.snd
  have ht : PolyTM e encG4 (fun p : ℕ × (G4 × ℕ) => p.2.1) := by
    have h := PolyTM.comp hp (PolyTM.fst_cat splitG4); exact h
  have hj : PolyTM e encNat (fun p : ℕ × (G4 × ℕ) => p.2.2) := by
    have h := PolyTM.comp hp (PolyTM.snd_cat (eb := encNat) splitG4); exact h
  exact PolyTM.of_eq (fun _ => rfl) (instLTM
    (consTM hM (consTM (addTM (addTM hM (cTM 7)) (mulTM (cTM 35) hj)) (consTM (fstTM (sndTM ht))
      (consTM (fstTM (sndTM (sndTM ht))) (consTM (sndTM (sndTM (sndTM ht))) (cTM [0]))))))
    (getDTM (splitEncList splitTmpl) prodTm (cTM invTm) (fstTM ht)))

section Sys

variable {γ : Type} {eg : γ → List Bool}

lemma scaleTTM {N k : γ → ℕ} {S : γ → List G4} (hN : PolyTM eg encNat N)
    (hk : PolyTM eg encNat k) (hS : PolyTM eg (encList encG4) S) (P : Polynomial ℕ)
    (hP : ∀ x, k x ≤ P.eval (eg x).length) :
    PolyTM eg (encList encG4) (fun x => scaleT (N x) (k x) (S x)) := by
  have hr := rangeTM (subTM hk (cTM 2)) P fun x => le_trans (Nat.sub_le _ _) (hP x)
  have hmap : PolyTM (encProd encNat encNat) encG4
      (fun p : ℕ × ℕ => (2, p.1 + 2 + p.2, p.1 + 2 + p.2, p.1 + 3 + p.2)) :=
    pairTM (cTM 2) (pairTM (addTM (addTM PolyTM.fst (cTM 2)) PolyTM.snd)
      (pairTM (addTM (addTM PolyTM.fst (cTM 2)) PolyTM.snd)
        (addTM (addTM PolyTM.fst (cTM 3)) PolyTM.snd)))
  have hhead : PolyTM eg (encList encG4) (fun x => scaleHeaderT (N x) (k x)) :=
    PolyTM.of_eq (fun _ => rfl) (appendTM
      (consTM (pairTM (cTM 0) (pairTM hN (pairTM (cTM 0) (cTM 0))))
        (consTM (pairTM (cTM 1) (pairTM (addTM hN (cTM 1)) (pairTM (addTM hN (cTM 1))
          (addTM hN (cTM 1)))))
          (consTM (pairTM (cTM 1) (pairTM (addTM hN (cTM 2)) (pairTM (addTM hN (cTM 2)) hN)))
            (cTM []))))
      (mapTM splitEncNat (fun N t => ((2 : ℕ), N + 2 + t, N + 2 + t, N + 3 + t)) hN hr hmap))
  have hz : PolyTM eg (encList (encCat encG4 encNat)) (fun x => (S x).zipIdx) := by
    have h := PolyTM.comp hS (PolyTM.listZipIdx splitG4); exact h
  exact PolyTM.of_eq (fun _ => rfl) (appendTM hhead
    (s2p_flatMapOn splitGI (fun (q : ℕ × ℕ) (p : G4 × ℕ) => scaleGateT q.1 q.2 p.2 p.1)
      (pairTM hN hk) hz scaleGateTM))

lemma invTTM {M : γ → ℕ} {T : γ → List G4} (hM : PolyTM eg encNat M)
    (hT : PolyTM eg (encList encG4) T) :
    PolyTM eg (encList encG4) (fun x => invT (M x) (T x)) := by
  have hz : PolyTM eg (encList (encCat encG4 encNat)) (fun x => (T x).zipIdx) := by
    have h := PolyTM.comp hT (PolyTM.listZipIdx splitG4); exact h
  exact PolyTM.of_eq (fun _ => rfl) (appendTM (instLTM (consTM hM (cTM [0])) (cTM constTm))
    (s2p_flatMapOn splitGI (fun (M : ℕ) (p : G4 × ℕ) => invGateT M p.2 p.1) hM hz invGateTM))

end Sys

/-! ## The reduction -/

theorem reduce_tuple (X : Formula) :
    (reduce X).map InvConstraint.tuple =
      invT ((circuit X.n (insOf X.φ)).2 + kOf (circuit X.n (insOf X.φ)).2
          (circuit X.n (insOf X.φ)).1.length + 1 + (circuit X.n (insOf X.φ)).1.length)
        (scaleT (circuit X.n (insOf X.φ)).2
          (kOf (circuit X.n (insOf X.φ)).2 (circuit X.n (insOf X.φ)).1.length)
          (circuit X.n (insOf X.φ)).1) := by
  rw [← invT_eq, scaleT_map]
  simp only [reduce, invOf, List.map_map]
  rfl

theorem encList_map {α β : Type} (e : β → List Bool) (f : α → β) (l : List α) :
    encList e (l.map f) = encList (fun a => e (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encList, ih]

lemma reduceTM : PolyTM etr.code etrInv.code reduce := by
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly insTM
  have hL : ∀ x : Formula, (insOf x.φ).length ≤ Q.eval (etr.code x).length := fun x =>
    le_trans (by have := encList_length_ge encIns (insOf x.φ); omega) (hQ x)
  have hS := fstTM circTM
  have hN := sndTM circTM
  have hm : PolyTM etr.code encNat (fun x => (circuit x.n (insOf x.φ)).1.length) :=
    PolyTM.comp' hS (PolyTM.listLen splitG4)
  have hk : PolyTM etr.code encNat
      (fun x => kOf (circuit x.n (insOf x.φ)).2 (circuit x.n (insOf x.φ)).1.length) :=
    PolyTM.of_eq (fun _ => rfl) (addTM (mulTM (cTM 8) (addTM (addTM hN hm) (cTM 2))) (cTM 2))
  have hP : ∀ x : Formula, kOf (circuit x.n (insOf x.φ)).2 (circuit x.n (insOf x.φ)).1.length ≤
      (8 * Polynomial.X + 64 * Q + 58 : Polynomial ℕ).eval (etr.code x).length := by
    intro x
    obtain ⟨h1, h2⟩ := circuit_size x
    have h3 := n_le x
    have h4 := hL x
    simp only [kOf, Gate.ballExp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  have hT := invTTM (addTM (addTM (addTM hN hk) (cTM 1)) hm) (scaleTTM hN hk hS _ hP)
  obtain ⟨m⟩ := hT
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩⟩
  have e : etrInv.code (reduce x) = encList encG4 ((reduce x).map InvConstraint.tuple) := by
    show encList InvConstraint.code (reduce x) = _
    rw [encList_map]
    rfl
  rw [e, reduce_tuple]
  exact m.outputsFun x

/-- **ETR reduces to ETR-INV in polynomial time.** -/
theorem etr_etrInv : Reduces etr etrInv := by
  obtain ⟨m⟩ := reduceTM
  exact ⟨⟨reduce, reduce_iff, m⟩⟩

/-- The classification with the starting points `ETR ≤` unit-square packing and the two
reductions of the paper. -/
theorem classification_of_area
    (square : Reduces etr Cuts.squarePacking)
    (area : Reduces etrInv (problem .translation .area .convex))
    (als_hard : Reduces als (problem .translation .perimeter .convex)) :
    Classification :=
  classification_of_etrInv etr_etrInv square area als_hard

#print axioms etr_etrInv
#print axioms classification_of_area

end Hull.Inv
