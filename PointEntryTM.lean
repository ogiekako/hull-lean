import GaussianTM
open ConnLean
noncomputable section
namespace Hull.Difference.Joined
open QF
abbrev encMode := fun m : Mode => encNat (Lookup.number m)
abbrev encLab := encProd encBool (encProd encNat encMode)
variable {D : Type} {e : Context D} {i j : D → ℕ} {d : D → Joined} {r c : D → Label}

lemma valueTM (hd : Fast e encJoined d) (hi : Fast e encNat i) (hj : Fast e encNat j)
    (t : Fin 2) (m : Mode) :
    Fast e encGaussianInt (fun x => value (d x) (i x) (j x) t m) := by
  cases m with
  | edge =>
    have u := (hd.comp edgeList).two hi
      (PolyTM.listGetD (HasPolySplitter.prod splitEncNat) (0,0))
    have a := u.comp PolyTM.fst
    have b := u.comp PolyTM.snd
    exact Fast.gaussian (rawDiffTM a b hj 0 t) (rawDiffTM a b hj 1 t)
  | coord s k => exact (unitTM hi hj s k t).scalar
  | cut s => exact (rawCutTM hd hi hj t).scalar
  | bound s b k =>
    exact ((hd.comp (pTM.comp PolyTM.intOfNat)).two (unitTM hi hj b k t) PolyTM.intMul).scalar

lemma rhsTM (hd : Fast e encJoined d) (hi : Fast e encNat i) (m : Mode) :
    Fast e encInt (fun x => rhsInt (d x) (i x) m) := by
  have p := hd.comp (pTM.comp PolyTM.intOfNat)
  have u (s : Bool) : Fast e encInt
      (fun x => if s then ((S (d x) ^ 3 : ℕ):ℤ) else 0) := by
    cases s
    · exact Fast.const _ _ _
    exact hd.comp (cubeTM.comp PolyTM.intOfNat)
  cases m with
  | edge => exact Fast.const _ _ 0
  | coord s k => exact hd.comp (sTM.comp PolyTM.intOfNat)
  | cut s =>
    have a := ((rowTM hd hi).comp PolyTM.snd).comp PolyTM.snd
    have b := a.comp PolyTM.snd
    have v := cutRhsTM (hd.comp dTM) (a.comp PolyTM.fst) (b.comp PolyTM.fst) (b.comp PolyTM.snd)
    exact p.two ((u s).two v PolyTM.intAdd) PolyTM.intMul
  | bound s b k =>
    have v := (hd.comp (tTM.comp PolyTM.intOfNat)).comp PolyTM.intNeg
    exact p.two ((u s).two v PolyTM.intAdd) PolyTM.intMul

lemma mode (hr : Fast e encLab r) : Lookup e (fun x => (r x).2.2) :=
  Lookup.finite (((hr.comp PolyTM.snd).comp PolyTM.snd).comp
    (PolyTM.reindex (f:=Lookup.number) fun _ => rfl))

lemma index (hr : Fast e encLab r) : Fast e encNat (fun x => (r x).2.1) :=
  (hr.comp PolyTM.snd).comp PolyTM.fst

lemma rightItemTM (hd : Fast e encJoined d) (hr : Fast e encLab r) :
    Fast e encGaussianInt (fun x => rightItem (d x) (r x)) := by
  have u := mode hr _ encInt (fun m x => rhsInt (d x) (r x).2.1 m) (rhsTM hd (index hr))
  exact ((Fast.const e encInt 2).two u PolyTM.intMul).scalar

lemma offsetTM (hd : Fast e encJoined d) (hr : Fast e encLab r) (hc : Fast e encLab c) :
    Fast e encGaussianInt (fun x => offset (d x) (r x) (c x)) := by
  apply (Lookup.bit (hc.comp PolyTM.fst)).pair (mode hc) _ encGaussianInt
    (fun p x => offset (d x) (r x) (p.1,(c x).2.1,p.2))
  rintro ⟨_|_,m⟩
  · exact Fast.const _ _ 0
  cases m with
  | coord s k =>
    have u := mode hr _ encGaussianInt
      (fun m x => value (d x) (r x).2.1 (c x).2.1 k m) (valueTM hd (index hr) (index hc) k)
    have z := (hr.comp PolyTM.fst).branch u u.gaussianConj
    cases s
    · exact z.gaussianNeg
    exact z
  | _ => exact Fast.const _ _ 0

lemma itemTM (hd : Fast e encJoined d) (hr : Fast e encLab r) (hc : Fast e encLab c) :
    Fast e encGaussianInt (fun x => item (d x) (r x) (c x)) := by
  have u := (Lookup.bit (hr.comp PolyTM.fst)).pair (mode hr)
  have v := (Lookup.bit (hc.comp PolyTM.fst)).pair (mode hc)
  have t := ((u.pair v).pair (Lookup.equal (index hr) (index hc))).table encGaussianInt
    (fun p => if p.1.1 = p.1.2 ∧ p.2 then Hoffman.scalar 2 else 0)
  apply (t.gaussianSub (offsetTM hd hr hc)).of_eq
  intro x
  simp only [item,beq_iff_eq,Prod.ext_iff]
  congr 1
  split_ifs <;> grind

end Hull.Difference.Joined
#print axioms Hull.Difference.Joined.itemTM
#print axioms Hull.Difference.Joined.rightItemTM
