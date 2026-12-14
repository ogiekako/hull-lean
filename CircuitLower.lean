import Guess
import BatchReduction
open ConnLean
namespace Hull
open SLPInput

theorem transcript_to_intCBP : Reduces (Guess.all (transcript posSLP)) intCBP := by
  apply Reduces.trans _ batch_to_intCBP
  refine ⟨⟨id,fun l => ?_,Turing.idComputableInPolyTime batchCode⟩⟩
  change List Query at l
  change (∀ q ∈ (l : List Query), PosSLP.Accepted q.1 ↔ q.2 = true) ↔
    ∀ i : Fin l.length, PosSLP.Accepted (l.get i).1 ↔ (l.get i).2 = true
  constructor
  · exact fun h i => h _ (List.get_mem l i)
  intro h q hq
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
  exact h i

theorem posSLP_to_intCBP : Reduces posSLP intCBP := by
  apply Reduces.trans _ transcript_to_intCBP
  have h := (PolyTM.id encodeSLP).pair (PolyTM.const _ encBool true)
  have t := PolyTM.comp₂ h (PolyTM.const _ batchCode []) (PolyTM.listCons encodeQ)
  refine ⟨⟨fun c => [(c,true)],fun c => ?_,Classical.choice t⟩⟩
  change PosSLP.Accepted c ↔
    ∀ q ∈ ([(c,true)] : List Query), (PosSLP.Accepted q.1 ↔ q.2 = true)
  simp

def impossibleCBP : IntCBP := ⟨1,0,fun _ => Fin.elim0,fun _ => 1,0⟩

lemma impossibleCBP_no : ¬ impossibleCBP.yes := by
  rintro ⟨v,h,_⟩
  have u := h ⟨0,by decide⟩
  simp [impossibleCBP] at u
  have b := congrArg Complex.re u
  simp at b

/-- The signed-query verifier uses one CBP instance per guess, including rejecting branches. -/
theorem oracleNP_to_guess_intCBP {a : Problem} (h : OracleNP posSLP a) : Guess intCBP a :=
  Guess.of_batch h transcript_to_intCBP impossibleCBP impossibleCBP_no

end Hull
#print axioms Hull.posSLP_to_intCBP
#print axioms Hull.oracleNP_to_guess_intCBP
