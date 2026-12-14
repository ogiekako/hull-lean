import AddressCodeTM
open ConnLean
noncomputable section
namespace Hull.Tensor.Local.Trace
open SLPInput

variable {D α : Type} {e : D → List Bool} {k n j : D → ℕ} {C : D → SLP}

lemma liftTM {b : α → List Bool} {f : D → α} (h : PolyTM e b f) :
    PolyTM (encProd e encNat) b (fun p => f p.1) := PolyTM.fst.comp h

lemma loopTM {f : D → ℕ → List Cmd}
    (h : PolyTM e (encList encNat) (fun d => List.range (n d)))
    (b : PolyTM (encProd e encNat) cmds (fun p => f p.1 p.2)) :
    PolyTM e cmds (fun d => (List.range (n d)).flatMap (f d)) :=
  PolyTM.comp₂ (PolyTM.id _) h (PolyTM.listFlatMap splitEncNat (f:=f) b)

lemma gateRange : PolyTM encodeSLP (encList encNat) (fun c => List.range c.numGates) := by
  apply PolyTM.of_eq _ (gatesTM.comp (indices split_gate))
  intro c
  simp [gates]

lemma scaleRange : PolyTM encodeSLP (encList encNat) (fun c => List.range (scaleCount c.numGates)) := by
  apply PolyTM.listRange (scaleCountTM countTM) (Polynomial.C 3 * Polynomial.X + Polynomial.C 8)
  intro c
  have h := encList_length_ge s2pEncRaw (gates c)
  simp only [gates,List.length_map,List.length_finRange] at h
  rw [SLPInput.code]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    List.length_append,scaleCount,warmup]
  unfold gates
  omega

lemma scalesTM (c : PolyTM e encodeSLP C) (a : PolyTM e encNat k) :
    PolyTM e cmds (fun d => scales (k d) (scaleCount (C d).numGates)) := by
  have i := atScaleTM (liftTM a) PolyTM.snd
  apply consTM (PolyTM.const e encCmd seed)
  apply loopTM (f:=fun d t =>
    mixer (atScale (k d) t) (reg (atScale (k d) t)) (reg (atScale (k d) t))) (c.comp scaleRange)
  exact mixerTM i (regTM i) (regTM i)

lemma partTM {s : D → Source} (c : PolyTM e encodeSLP C) (a : PolyTM e encNat k)
    (t : PolyTM e encNat j) (hs : PolyTM e encSource s) :
    PolyTM e cmds (fun d => part (C d) (k d) (j d) (s d) (C d).numGates) :=
  loopTM (f:=fun d => writeAt (C d) (k d) (j d) (s d)) (c.comp gateRange)
    (writeTM (liftTM c) (liftTM a) (liftTM t) (liftTM hs) PolyTM.snd)

lemma layersTM (c : PolyTM e encodeSLP C) (a : PolyTM e encNat k) :
    PolyTM e cmds (fun d => layers (C d) (k d) (C d).numGates) := by
  have b := c.comp countTM
  apply loopTM (f:=fun d t => part (C d) (start (k d) (C d).numGates) t
    (scaleReg (k d) (C d).numGates t) (C d).numGates) (c.comp gateRange)
  exact partTM (liftTM c) (liftTM (startTM a b)) PolyTM.snd
    (scaleRegTM (liftTM a) (liftTM b) PolyTM.snd)

lemma setupTM (c : PolyTM e encodeSLP C) (a : PolyTM e encNat k) :
    PolyTM e cmds (fun d => setup (C d) (k d)) := appendTM (scalesTM c a) (layersTM c a)

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.setupTM
