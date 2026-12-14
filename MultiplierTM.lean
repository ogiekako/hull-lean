import HeightTM
open ConnLean
namespace Hull.Difference.Joined

lemma rows_le (d : Joined) : rows d ≤ 5 * (encJoined d).length := by
  have a := left_le_encProd_length encUnary
    (encProd (encList encR) (encProd (encList encLink) encRat)) d
  have b := (left_le_encProd_length (encList encR) (encProd (encList encLink) encRat) d.2).trans
    (right_le_encProd_length encUnary _ d)
  have c := encList_length_ge encR d.2.1
  change (encUnary d.1).length ≤ (encJoined d).length at a
  change (encList encR d.2.1).length ≤ (encJoined d).length at b
  simp only [encUnary,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at a
  unfold rows
  omega

lemma stepTM : PolyTM encJoined encNat (fun d => Hoffman.stepBound (rows d) (S d)) := by
  have e := (rowsTM.comp (PolyTM.natMulConst 4)).comp (PolyTM.natAddConst 2)
  refine PolyTM.natPow_on sTM e (Polynomial.C 20 * Polynomial.X + Polynomial.C 2) ?_
  intro d
  simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
  have := rows_le d
  omega

lemma factorTM : PolyTM encJoined encNat (fun d => Hoffman.factor (rows d) (cols d + 1) (S d)) := by
  have a := PolyTM.comp₂ (colsTM.comp (PolyTM.natAddConst 1)) sTM PolyTM.natMul
  have u := PolyTM.comp₂ a stepTM PolyTM.natMul
  have v := PolyTM.comp₂ (PolyTM.const _ encNat 1) u PolyTM.natAdd
  have g := PolyTM.comp₂ stepTM v PolyTM.natAdd
  refine PolyTM.natPow_on g rowsTM (Polynomial.C 5 * Polynomial.X) ?_
  intro d; simpa using rows_le d

lemma pTM : PolyTM encJoined encNat P := by
  have a := edgeList.comp (PolyTM.listLen (HasPolySplitter.prod splitEncNat))
  have t := PolyTM.comp₂ (PolyTM.comp₂ a colsTM PolyTM.natMul) sTM PolyTM.natMul
  have u := (PolyTM.comp₂ t tTM PolyTM.natAdd).comp (PolyTM.natAddConst 1)
  have v := PolyTM.comp₂ u factorTM PolyTM.natMul
  exact v

lemma cubeTM : PolyTM encJoined encNat (fun d => S d ^ 3) :=
  PolyTM.natPow_on sTM (PolyTM.const _ _ 3) (Polynomial.C 3) (fun _ => by simp)

lemma capTM : PolyTM encJoined encNat cap := by
  have a := PolyTM.comp₂ colsTM (sTM.comp (PolyTM.natMulConst 2)) PolyTM.natMul
  have b := PolyTM.comp₂ pTM (PolyTM.comp₂ rowsTM cubeTM PolyTM.natMul) PolyTM.natMul
  have t := PolyTM.comp₂ (PolyTM.comp₂ tTM a PolyTM.natAdd) b PolyTM.natAdd
  exact t.comp (PolyTM.natMulConst 2)

end Hull.Difference.Joined
#print axioms Hull.Difference.Joined.capTM
