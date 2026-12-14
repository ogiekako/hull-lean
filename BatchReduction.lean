import EvaluateTM
open ConnLean
noncomputable section
namespace Hull.Tensor.Local.Trace
open SLPInput

variable {D : Type} {e : D → List Bool} {k : D → ℕ} {q : D → Query}

lemma finishTM (c : PolyTM e encodeQ q) (a : PolyTM e encNat k) :
    PolyTM e cmds (fun d => finish (q d).1 (q d).2 (k d)) := by
  have g := c.comp PolyTM.fst
  have n := g.comp countTM
  have i := finishAtTM a n
  have u := previousTM (startTM a n) n n (g.comp SLPInput.outputTM)
  have first := opTM .add i u u (scaleRegTM a n n)
  have j := i.comp (PolyTM.natAddConst 7)
  have s := scaleRegTM a n (n.comp (PolyTM.natAddConst 1))
  have last := PolyTM.ite (c.comp PolyTM.snd) (opTM .sub j (regTM j) s s)
    (opTM .sub j s (regTM j) s)
  exact appendTM first last

lemma oneTM (c : PolyTM e encodeQ q) (a : PolyTM e encNat k) :
    PolyTM e cmds (fun d => oneCode (k d) (q d)) :=
  appendTM (setupTM (c.comp PolyTM.fst) a) (finishTM c a)

lemma costTM : PolyTM encodeQ encNat cost := by
  have t := finishAtTM (PolyTM.const encodeQ encNat 0) (PolyTM.fst.comp countTM)
  exact t.comp (PolyTM.natAddConst 14)

lemma beforeTM : PolyTM (encProd batchCode encNat) encNat (fun p => before p.1 p.2) :=
  ((PolyTM.listTake split_query).comp (PolyTM.listMap0 split_query costTM)).comp PolyTM.listSumNat

lemma destinationTM : PolyTM (encProd batchCode encNat) encSource
    (fun p => destination p.1 p.2) :=
  regTM (PolyTM.comp₂ PolyTM.fst (PolyTM.snd.comp (PolyTM.natAddConst 1)) beforeTM)

theorem generateTM : PolyTM batchCode encProgram generate := by
  have h := indices split_query
  have code := loopTM (f:=fun l i => oneCode (before l i) (l.getD i dummy)) h
    (oneTM (PolyTM.listGetD split_query dummy) beforeTM)
  have out := PolyTM.comp₂ (PolyTM.id batchCode) h
    (PolyTM.listMap splitEncNat (f:=destination) destinationTM)
  exact code.pair out

end Hull.Tensor.Local.Trace

namespace Hull

/-- A single integer complex basis pursuit instance checks the entire signed transcript. -/
theorem batch_to_intCBP : Reduces Tensor.Local.batchCheck intCBP :=
  Tensor.Local.Trace.batch_of_generate Tensor.Local.Trace.generateTM

end Hull
#print axioms Hull.batch_to_intCBP
