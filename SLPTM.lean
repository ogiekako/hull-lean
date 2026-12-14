import SLPWitness
open ConnLean
namespace Hull.Rel

/-! Polynomial-time machines for the gate-list layer: decoding the witness, turning a
    relative gate list into the code of its SLP, and the constant blocks. Every block
    reads its digit positions from a list `range B` held in the context, so the
    number of digits never has to be bounded by the binary length of `B`. -/

variable {α : Type} {e : α → List Bool}

lemma refTM {fi fd : α → ℕ} (hi : PolyTM e encNat fi) (hd : PolyTM e encNat fd) :
    PolyTM e encNat (fun a => ref (fi a) (fd a)) := by
  have c1 := PolyTM.comp₂ hd (PolyTM.const e encNat 0) PolyTM.natBeq
  have c2 := PolyTM.comp₂ hi hd PolyTM.natBlt
  have c := PolyTM.comp₂ c1 c2 PolyTM.bor
  have v := PolyTM.comp₂ (hi.comp (PolyTM.natAddConst 1)) hd PolyTM.natSub
  refine PolyTM.of_eq (fun a => ?_) (PolyTM.ite c (PolyTM.const e encNat 0) v)
  simp only [ref,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,Function.comp_apply]

lemma absTM : PolyTM (encCat s2pEG encNat) s2pEncRaw absGate := by
  let e := encCat s2pEG encNat
  have hg : PolyTM e s2pEG Prod.fst := PolyTM.fst_cat s2pSplitG
  have hi : PolyTM e encNat Prod.snd := PolyTM.snd_cat s2pSplitG
  have htag : PolyTM e encNat (fun p => p.1.1) := PolyTM.fst_of hg
  have hdx : PolyTM e encNat (fun p => p.1.2.1) := PolyTM.fst_of (PolyTM.snd_of hg)
  have hdy : PolyTM e encNat (fun p => p.1.2.2) := PolyTM.snd_of (PolyTM.snd_of hg)
  have hA := refTM hi hdx
  have hB := refTM hi hdy
  have hAB : PolyTM e _root_.id (fun p => encNat (ref p.2 p.1.2.1) ++ encNat (ref p.2 p.1.2.2)) :=
    PolyTM.append_bits (s2p_toRaw hA) (s2p_toRaw hB)
  have hc : ∀ k : ℕ, PolyTM e encBool (fun p => p.1.1 == k) := fun k =>
    PolyTM.comp₂ htag (PolyTM.const e encNat k) PolyTM.natBeq
  have h := PolyTM.ite (hc 0) (PolyTM.const e _root_.id [false, false])
    (PolyTM.ite (hc 1) (PolyTM.const e _root_.id [false, true])
      (PolyTM.ite (hc 2) (PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits false hAB)))
        (PolyTM.ite (hc 3)
          (PolyTM.cons_bits true (PolyTM.cons_bits false (PolyTM.cons_bits true hAB)))
          (PolyTM.cons_bits true (PolyTM.cons_bits true hAB)))))
  refine s2p_ofRaw (PolyTM.of_eq (fun p => ?_) h)
  simp only [beq_iff_eq,absGate]
  split_ifs <;> rfl

lemma rawTM : PolyTM s2pEL (encList s2pEncRaw) raw := by
  have h1 : PolyTM s2pEL (encList s2pEncRaw) (fun l => (l.zipIdx).map absGate) :=
    PolyTM.comp' (PolyTM.listZipIdx s2pSplitG)
      (PolyTM.listMap0 (HasPolySplitter.append s2pSplitG splitEncNat) absTM)
  exact PolyTM.comp₂ (PolyTM.const _ s2pEncRaw .zero) h1 (PolyTM.listCons s2pEncRaw)

lemma mkTM : PolyTM s2pEL encodeSLP mk := by
  have h := PolyTM.append_bits (s2p_toRaw rawTM) (s2p_toRaw (PolyTM.listLen s2pSplitG))
  exact s2p_ofRaw (PolyTM.of_eq (fun l => (mk_code l).symm) h)

lemma unpairTM : PolyTM encNat (encProd encNat encNat) Nat.unpair := by
  have hs := PolyTM.natSqrt
  have hd := PolyTM.comp₂ (PolyTM.id encNat) (PolyTM.comp₂ hs hs PolyTM.natMul) PolyTM.natSub
  have c := PolyTM.comp₂ hd hs PolyTM.natBlt
  have h := PolyTM.ite c (PolyTM.pair hd hs) (PolyTM.pair hs (PolyTM.comp₂ hd hs PolyTM.natSub))
  refine PolyTM.of_eq (fun n => ?_) h
  simp only [Nat.unpair,decide_eq_true_eq,id]

lemma gdecTM : PolyTM encNat s2pEG gdec :=
  PolyTM.pair (PolyTM.fst_of unpairTM) (PolyTM.comp (PolyTM.snd_of unpairTM) unpairTM)

lemma decodeTM : PolyTM _root_.id s2pEL decode := by
  have hb : PolyTM encBits _root_.id _root_.id := by
    obtain ⟨m⟩ := PolyTM.fst (eb := _root_.id) (ec := fun _ : Unit => ([] : List Bool))
    exact ⟨⟨m.toTM2ComputableAux,m.time,fun w => by simpa [encBits] using m.outputsFun (w,())⟩⟩
  have hc : PolyTM encBits s2pEG (fun c => gdec (lsbVal c)) :=
    PolyTM.comp hb (PolyTM.comp PolyTM.ofLsbBits gdecTM)
  have h := PolyTM.comp' parseChunks_polyTM (PolyTM.listMap0 splitEncBits hc)
  exact PolyTM.of_eq (fun _ => rfl) h

/-! ### Constant blocks -/

lemma bitTM {fb : α → Bool} (hb : PolyTM e encBool fb) :
    PolyTM e s2pEL (fun a => bitGates (fb a)) :=
  PolyTM.of_eq (fun a => by cases fb a <;> rfl)
    (PolyTM.ite hb (PolyTM.const e s2pEL [(2,1,1),(1,0,0),(2,2,1)])
      (PolyTM.const e s2pEL [(2,1,1),(0,0,0),(2,2,1)]))

lemma powGatesTM {fb : α → Bool} (hb : PolyTM e encBool fb) :
    PolyTM e s2pEL (fun a => powGates (fb a)) :=
  PolyTM.of_eq (fun a => by cases fb a <;> rfl)
    (PolyTM.ite hb (PolyTM.const e s2pEL [(4,1,1),(1,0,0),(1,0,0),(2,1,2),(4,1,4)])
      (PolyTM.const e s2pEL [(4,1,1),(1,0,0),(0,0,0),(2,1,2),(4,1,4)]))

/-- The digit `testBit n (B-1-t)` from the context `((B,n),t)`. -/
lemma digitTM : PolyTM (encProd (encProd encNat encNat) encNat) encBool
    (fun p => p.1.2.testBit (p.1.1 - 1 - p.2)) :=
  PolyTM.comp₂ (PolyTM.snd_of PolyTM.fst)
    (PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.fst_of PolyTM.fst) (PolyTM.const _ encNat 1) PolyTM.natSub)
      PolyTM.snd PolyTM.natSub) PolyTM.natTestBit

/-- `natBlock` with its digit positions `R` given explicitly. -/
def natR (R : List ℕ) (B n : ℕ) : List G := (0,0,0) :: R.flatMap (fun t => bitGates (n.testBit (B-1-t)))
def powR (R : List ℕ) (B k : ℕ) : List G := (1,0,0) :: R.flatMap (fun t => powGates (k.testBit (B-1-t)))
def intR (R : List ℕ) (B : ℕ) (z : ℤ) : List G :=
  natR R B z.natAbs ++ [(0,0,0),(if z < 0 then 3 else 2,1,2)]

lemma natR_range (B n : ℕ) : natR (List.range B) B n = natBlock B n := rfl
lemma powR_range (B k : ℕ) : powR (List.range B) B k = powBlock B k := rfl
lemma intR_range (B : ℕ) (z : ℤ) : intR (List.range B) B z = intBlock B z := rfl

lemma natRTM {fB fn : α → ℕ} {fR : α → List ℕ} (hB : PolyTM e encNat fB)
    (hn : PolyTM e encNat fn) (hR : PolyTM e (encList encNat) fR) :
    PolyTM e s2pEL (fun a => natR (fR a) (fB a) (fn a)) := by
  have hm := s2p_flatMapOn splitEncNat (fun (q : ℕ × ℕ) t => bitGates (q.2.testBit (q.1 - 1 - t)))
    (PolyTM.pair hB hn) hR (bitTM digitTM)
  exact PolyTM.of_eq (fun a => rfl) (s2p_c (PolyTM.const e s2pEG (0,0,0)) hm)

lemma powRTM {fB fk : α → ℕ} {fR : α → List ℕ} (hB : PolyTM e encNat fB)
    (hk : PolyTM e encNat fk) (hR : PolyTM e (encList encNat) fR) :
    PolyTM e s2pEL (fun a => powR (fR a) (fB a) (fk a)) := by
  have hm := s2p_flatMapOn splitEncNat (fun (q : ℕ × ℕ) t => powGates (q.2.testBit (q.1 - 1 - t)))
    (PolyTM.pair hB hk) hR (powGatesTM digitTM)
  exact PolyTM.of_eq (fun a => rfl) (s2p_c (PolyTM.const e s2pEG (1,0,0)) hm)

lemma intRTM {fB : α → ℕ} {fz : α → ℤ} {fR : α → List ℕ} (hB : PolyTM e encNat fB)
    (hz : PolyTM e encInt fz) (hR : PolyTM e (encList encNat) fR) :
    PolyTM e s2pEL (fun a => intR (fR a) (fB a) (fz a)) := by
  have h1 := natRTM hB (hz.comp PolyTM.intNatAbs) hR
  have c := PolyTM.comp₂ hz (PolyTM.const e encInt 0) PolyTM.intBlt
  have h2 := PolyTM.ite c (PolyTM.const e s2pEL [(0,0,0),(3,1,2)])
    (PolyTM.const e s2pEL [(0,0,0),(2,1,2)])
  refine PolyTM.of_eq (fun a => ?_) (s2p_app h1 h2)
  simp only [intR,decide_eq_true_eq]
  split_ifs <;> rfl

end Hull.Rel
#print axioms Hull.Rel.mkTM
#print axioms Hull.Rel.decodeTM
#print axioms Hull.Rel.intRTM
#print axioms Hull.Rel.powRTM
