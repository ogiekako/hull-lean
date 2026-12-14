import ParseSLP
open ConnLean
namespace Hull.SLPInput
open Tensor

abbrev Query := SLP × Bool
abbrev encodeQ := encProd encodeSLP encBool
abbrev batchCode := encList encodeQ

lemma gatesTM : PolyTM encodeSLP (encList s2pEncRaw) gates := by
  have t : PolyTM encodeSLP
      (fun p : List RawSLPGate × ℕ => encList s2pEncRaw p.1 ++ encNat p.2)
      (fun c => (gates c,c.output.val)) := PolyTM.reindex code
  exact t.comp ((splitEncList split_gate).fst_concat (eb := encNat))

lemma countTM : PolyTM encodeSLP encNat SLP.numGates := by
  apply PolyTM.of_eq _ (gatesTM.comp (PolyTM.listLen split_gate))
  intro c; simp [gates]

lemma boundTM : PolyTM encodeQ encNat (fun q => groupBound q.1.numGates) := by
  have n : PolyTM encodeQ encNat (fun q => q.1.numGates) := PolyTM.fst.comp countTM
  have a := (n.comp PolyTM.natSq).comp (PolyTM.natMulConst 18)
  have b := n.comp (PolyTM.natMulConst 36)
  exact PolyTM.of_eq (fun _ => by simp [groupBound,pow_two])
    ((PolyTM.comp₂ a b PolyTM.natAdd).comp (PolyTM.natAddConst 144))

def total (l : List Query) := sizeBound l.get
def bits (l : List Query) := precision l.get

lemma code_eq (l : List Query) : answers l.get = batchCode l := by
  simp [answers,encFinFun,batchCode,encodeQ]

lemma totalTM : PolyTM batchCode encNat total := by
  apply PolyTM.of_eq _ ((PolyTM.listMap0 split_query boundTM).comp PolyTM.listSumNat)
  intro l
  change (l.map _).sum = _
  conv => lhs; rw [← List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  rfl

lemma bitsTM : PolyTM batchCode encNat bits := by
  have t := (totalTM.comp (PolyTM.natMulConst 10)).comp (PolyTM.natAddConst 4)
  exact PolyTM.of_eq (fun l => by simp [bits,precision,depth,total]; omega) t

noncomputable def totalPoly : Polynomial ℕ := (Polynomial.C 18*Polynomial.X+Polynomial.C 36)*Polynomial.X+
  Polynomial.C 144*Polynomial.X

lemma total_le (l : List Query) : total l ≤ totalPoly.eval (batchCode l).length := by
  have t := size_bound l.get
  rw [code_eq] at t
  simpa [totalPoly,groupsMax,total] using t

lemma powerTM (d c : ℕ) :
    PolyTM batchCode encNat (fun l => d^(bits l+c)) := by
  refine PolyTM.natPow_on (PolyTM.const _ _ d)
    (bitsTM.comp (PolyTM.natAddConst c))
    (Polynomial.C 10 * totalPoly + Polynomial.C (4+c)) ?_
  intro l
  have t := total_le l
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  change 1+10*total l+3+c ≤ _
  omega

theorem denominatorTM : PolyTM batchCode encNat (fun l => base^(bits l+1)) := powerTM base 1

private lemma computeCost (b d : ℕ) : PolyTM batchCode encNat
    (fun l => 2 * (3*l.length * (1+b*d^(bits l+0))^total l)) := by
  have m := (PolyTM.listLen split_query).comp (PolyTM.natMulConst 3)
  have u := (powerTM d 0).comp (PolyTM.natMulConst b)
  have v := PolyTM.comp₂ (PolyTM.const batchCode encNat 1) u PolyTM.natAdd
  have t := PolyTM.natPow_on v totalTM totalPoly total_le
  apply PolyTM.of_eq _ ((PolyTM.comp₂ m t PolyTM.natMul).comp (PolyTM.natMulConst 2))
  intro l; rfl

theorem budgetTM : PolyTM batchCode encNat (fun l => 2 * budget l.get) := by
  refine PolyTM.of_eq ?_ (computeCost (2^23) (2*base))
  intro l
  unfold budget allowance
  rw [Fintype.card_fin]
  rfl

end Hull.SLPInput
#print axioms Hull.SLPInput.denominatorTM
#print axioms Hull.SLPInput.budgetTM
