import ScaleTM
open ConnLean
namespace Hull.SLPInput

def args : RawSLPGate → ℕ × ℕ
  | .zero | .one => (0,0)
  | .add i j | .sub i j | .mul i j => (i,j)

lemma tagTM : PolyTM s2pEncRaw _root_.id s2pEncRaw := PolyTM.reindex fun _ => rfl

lemma argsTM : PolyTM s2pEncRaw (encProd encNat encNat) args := by
  have h := PolyTM.headD_bits false tagTM
  have t := PolyTM.tail_bits tagTM
  have u := PolyTM.tail_bits t
  have w := PolyTM.ite h
    (PolyTM.ite (PolyTM.headD_bits false t) u (PolyTM.tail_bits u))
    (PolyTM.const _ _root_.id (encNat 0 ++ encNat 0))
  have rawpair : PolyTM s2pEncRaw (fun x : ℕ × ℕ => encNat x.1 ++ encNat x.2) args := by
    obtain ⟨m⟩ := w
    refine ⟨⟨m.toTM2ComputableAux,m.time,fun g => ?_⟩⟩
    cases g <;> exact m.outputsFun _
  exact rawpair.comp (splitEncNat.split_concat (eb := encNat))

def readGate (c : SLP) (i : ℕ) : RawSLPGate := (gates c).getD i .zero

lemma readGateTM : PolyTM (encProd encodeSLP encNat) s2pEncRaw
    (fun p => readGate p.1 p.2) :=
  PolyTM.comp₂ (PolyTM.fst.comp gatesTM) PolyTM.snd (PolyTM.listGetD split_gate .zero)

lemma readGate_eq (c : SLP) (i : Fin c.numGates) : readGate c i.val = raw (c.gates i) := by
  unfold readGate gates
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_finRange]
  rfl

lemma outputTM : PolyTM encodeSLP encNat (fun c => c.output.val) := by
  have t : PolyTM encodeSLP
      (fun p : List RawSLPGate × ℕ => encList s2pEncRaw p.1 ++ encNat p.2)
      (fun c => (gates c,c.output.val)) := PolyTM.reindex code
  exact t.comp ((splitEncList split_gate).snd_concat (eb := encNat))

def selectGate {β : Type} (z o a s m : β) : RawSLPGate → β
  | .zero => z | .one => o | .add .. => a | .sub .. => s | .mul .. => m

/-- All cases receive the original context and can use both address projections. -/
lemma switchTM {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {g : α → RawSLPGate} (hg : PolyTM ea s2pEncRaw g)
    {z o a s m : α → β} (hz : PolyTM ea eb z) (ho : PolyTM ea eb o)
    (ha : PolyTM ea eb a) (hs : PolyTM ea eb s) (hm : PolyTM ea eb m) :
    PolyTM ea eb (fun x => selectGate (z x) (o x) (a x) (s x) (m x) (g x)) := by
  have b := hg.comp tagTM
  have t := PolyTM.tail_bits b
  have h := PolyTM.ite (PolyTM.headD_bits false b)
    (PolyTM.ite (PolyTM.headD_bits false t) hm
      (PolyTM.ite (PolyTM.headD_bits false (PolyTM.tail_bits t)) hs ha))
    (PolyTM.ite (PolyTM.headD_bits false t) ho hz)
  apply PolyTM.of_eq _ h
  intro x
  have step (w : RawSLPGate) :
      (if (s2pEncRaw w).headD false then
        if (s2pEncRaw w).tail.headD false then m x
        else if (s2pEncRaw w).tail.tail.headD false then s x else a x
      else if (s2pEncRaw w).tail.headD false then o x else z x) =
      selectGate (z x) (o x) (a x) (s x) (m x) w := by cases w <;> rfl
  exact step (g x)

end Hull.SLPInput
#print axioms Hull.SLPInput.argsTM
#print axioms Hull.SLPInput.switchTM
