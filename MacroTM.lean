import BatchCode
open ConnLean
noncomputable section
namespace Hull.Tensor.Local.Trace
open SLPInput

abbrev cmds := encList encCmd
variable {D : Type} {e : D → List Bool} {k : D → ℕ} {x y s : D → Source}

lemma regTM (hk : PolyTM e encNat k) : PolyTM e encSource (fun d => reg (k d)) :=
  hk.pair (PolyTM.const _ _ true)

lemma flipTM (hx : PolyTM e encSource x) : PolyTM e encSource (fun d => flip (x d)) := by
  have b := PolyTM.ite (hx.comp PolyTM.snd)
    (PolyTM.const e encBool false) (PolyTM.const e encBool true)
  exact PolyTM.of_eq (fun d => by simp [flip]) ((hx.comp PolyTM.fst).pair b)

lemma cmdTM (m : Mode) (hx : PolyTM e encSource x) (hy : PolyTM e encSource y) :
    PolyTM e encCmd (fun d => ⟨m,x d,y d⟩) := by
  obtain ⟨t⟩ := (PolyTM.const e encNat (QF.Lookup.number m)).pair (hx.pair hy)
  exact ⟨⟨t.toTM2ComputableAux,t.time,fun d => t.outputsFun d⟩⟩

lemma consTM {c : D → Cmd} {l : D → List Cmd} (h : PolyTM e encCmd c) (t : PolyTM e cmds l) :
    PolyTM e cmds (fun d => c d :: l d) := PolyTM.comp₂ h t (PolyTM.listCons _)

lemma mixerTM (hk : PolyTM e encNat k) (hx : PolyTM e encSource x) (hy : PolyTM e encSource y) :
    PolyTM e cmds (fun d => mixer (k d) (x d) (y d)) := by
  have r (i : ℕ) := regTM (hk.comp (PolyTM.natAddConst i))
  have aux {u : D → Source} (h : PolyTM e encSource u) :=
    cmdTM .helper h (PolyTM.const _ encSource (reg 0))
  exact consTM (cmdTM .product hx hy) (consTM (aux (r 1)) (consTM (aux hx) (consTM (aux hy)
    (consTM (cmdTM .product (r 3) (r 4)) (consTM (cmdTM .product (r 2) (flipTM (r 5)))
      (PolyTM.const _ cmds []))))))

lemma gateTM (hk : PolyTM e encNat k) (hx : PolyTM e encSource x)
    (hy : PolyTM e encSource y) (hs : PolyTM e encSource s) :
    PolyTM e cmds (fun d => gateCode (k d) (x d) (y d) (s d)) := by
  have t := hk.comp (PolyTM.natAddConst 1)
  exact consTM (cmdTM .product hx hy) (mixerTM t (regTM t) hs)

lemma opTM (op : Op) (hk : PolyTM e encNat k) (hx : PolyTM e encSource x)
    (hy : PolyTM e encSource y) (hs : PolyTM e encSource s) :
    PolyTM e cmds (fun d => opCode (k d) op (x d) (y d) (s d)) := by
  have z := PolyTM.const e encSource (reg 0)
  cases op
  · exact gateTM hk hx hy hs
  · exact gateTM hk hx (flipTM hy) hs
  · exact gateTM hk hx z hy
  · exact gateTM hk hx z hs

lemma zeroTM (hk : PolyTM e encNat k) (hs : PolyTM e encSource s) :
    PolyTM e cmds (fun d => zeroCode (k d) (s d)) :=
  opTM .copy hk (PolyTM.const _ _ (reg 0)) (PolyTM.const _ _ (reg 0)) hs

lemma rawTM {g : D → RawSLPGate} {src : D → ℕ → Source}
    (hk : PolyTM e encNat k) (hs : PolyTM e encSource s) (hg : PolyTM e s2pEncRaw g)
    (hr : ∀ {i}, PolyTM e encNat i → PolyTM e encSource (fun d => src d (i d))) :
    PolyTM e cmds (fun d => rawCode (k d) (s d) (src d) (g d)) := by
  have a := hg.comp argsTM
  have op (o : Op) := opTM o hk (hr (a.comp PolyTM.fst)) (hr (a.comp PolyTM.snd)) hs
  exact switchTM hg (zeroTM hk hs) (opTM .copy hk hs hs hs) (op .add) (op .sub) (op .mul)

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.rawTM
