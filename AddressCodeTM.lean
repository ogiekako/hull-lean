import MacroTM
open ConnLean
noncomputable section
namespace Hull.Tensor.Local.Trace
open SLPInput

variable {D : Type} {e : D → List Bool} {k n j i : D → ℕ} {C : D → SLP}

lemma addTM (a : PolyTM e encNat k) (b : PolyTM e encNat n) :
    PolyTM e encNat (fun d => k d+n d) := PolyTM.comp₂ a b PolyTM.natAdd

lemma mulTM (a : PolyTM e encNat k) (b : PolyTM e encNat n) :
    PolyTM e encNat (fun d => k d*n d) := PolyTM.comp₂ a b PolyTM.natMul

lemma previousTM (a : PolyTM e encNat k) (b : PolyTM e encNat n)
    (c : PolyTM e encNat j) (d : PolyTM e encNat i) :
    PolyTM e encSource (fun z => previous (k z) (n z) (j z) (i z)) := by
  have p := PolyTM.comp₂ c (PolyTM.const _ encNat 1) PolyTM.natSub
  have t := (addTM (mulTM p b) d).comp (PolyTM.natAddConst 1)
  exact regTM (addTM a (t.comp (PolyTM.natMulConst 7)))

lemma atScaleTM (a : PolyTM e encNat k) (b : PolyTM e encNat j) :
    PolyTM e encNat (fun z => atScale (k z) (j z)) :=
  addTM (a.comp (PolyTM.natAddConst 1)) (b.comp (PolyTM.natMulConst 6))

lemma warmTM (b : PolyTM e encNat n) :
    PolyTM e encNat (fun z => warmup (n z+2)) :=
  ((b.comp (PolyTM.natAddConst 2)).comp (PolyTM.natMulConst 2)).comp (PolyTM.natAddConst 3)

lemma scaleCountTM (b : PolyTM e encNat n) :
    PolyTM e encNat (fun z => scaleCount (n z)) :=
  (addTM (warmTM b) b).comp (PolyTM.natAddConst 1)

lemma startTM (a : PolyTM e encNat k) (b : PolyTM e encNat n) :
    PolyTM e encNat (fun z => start (k z) (n z)) := atScaleTM a (scaleCountTM b)

lemma scaleRegTM (a : PolyTM e encNat k) (b : PolyTM e encNat n) (c : PolyTM e encNat j) :
    PolyTM e encSource (fun z => scaleReg (k z) (n z) (j z)) :=
  regTM (atScaleTM a (addTM (warmTM b) c))

lemma finishAtTM (a : PolyTM e encNat k) (b : PolyTM e encNat n) :
    PolyTM e encNat (fun z => finishAt (k z) (n z)) :=
  addTM (startTM a b) ((mulTM b b).comp (PolyTM.natMulConst 7))

lemma writeTM {s : D → Source} (hc : PolyTM e encodeSLP C) (a : PolyTM e encNat k)
    (c : PolyTM e encNat j) (hs : PolyTM e encSource s) (d : PolyTM e encNat i) :
    PolyTM e cmds (fun z => writeAt (C z) (k z) (j z) (s z) (i z)) := by
  have b := hc.comp countTM
  have pos := addTM a ((addTM (mulTM c b) d).comp (PolyTM.natMulConst 7))
  have r := rawTM (src:=fun z => previous (k z) (C z).numGates (j z))
    pos hs (PolyTM.comp₂ hc d readGateTM) (fun h => previousTM a b c h)
  have test := PolyTM.comp₂ (PolyTM.comp₂ d c PolyTM.natSub)
    (PolyTM.const _ encNat 0) PolyTM.natBeq
  apply PolyTM.of_eq _ (PolyTM.ite test r (zeroTM pos hs))
  intro z
  simp only [beq_iff_eq,Nat.sub_eq_zero_iff_le,writeAt,cursor,Function.comp_apply]

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.writeTM
