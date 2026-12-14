import GuessClosure
open ConnLean
namespace Hull.Guess

variable {a b o : Problem}

theorem oracle (g : Guess b a) (h : OracleNP o b) : OracleNP o a := by
  obtain ⟨p,f,hf,ok⟩ := g
  obtain ⟨M⟩ := h
  let n := fun x => p.eval (a.code x).length
  let E := encProd a.code id
  have k : PolyTM E encNat (fun x => n x.1) := PolyTM.fst.comp (lengthTM a p)
  have l : PolyTM E encNat (fun x => x.2.length) := PolyTM.snd.comp PolyTM.listLength
  have test := PolyTM.comp₂ k l PolyTM.natBle
  have first := PolyTM.comp₂ PolyTM.snd k takeTM
  have rest := PolyTM.comp₂ PolyTM.snd k dropTM
  have v := (PolyTM.fst.pair first).comp hf
  have t := PolyTM.ite test ((v.pair rest).comp M.polyTime)
    (PolyTM.const _ _ none)
  obtain ⟨q,hq⟩ := hf.output_poly
  refine ⟨⟨_,t,p + M.bound.comp (q.comp (Polynomial.C 2 * Polynomial.X + 1 + p)),?_,?_⟩⟩
  · intro x w qs e good
    change (if decide (n x ≤ w.length) then M.gen (f (x,w.take (n x)),w.drop (n x))
      else none) = some qs at e
    split at e
    next u =>
      have le := of_decide_eq_true u
      exact (ok x).mpr ⟨_,by rw [List.length_take,min_eq_left le],M.sound _ _ _ e good⟩
    contradiction
  intro x hx
  obtain ⟨w,hw,hb⟩ := (ok x).mp hx
  obtain ⟨u,hu,qs,e,good⟩ := M.complete _ hb
  refine ⟨w ++ u,?_,qs,?_,good⟩
  · have bound := hq (x,w)
    simp only [encProd_length,id_eq,hw] at bound
    rw [List.length_append,hw,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_comp]
    refine Nat.add_le_add le_rfl (hu.trans (poly_eval_mono _ (bound.trans (poly_eval_mono _ ?_))))
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_one]
    exact le_rfl
  change (if decide (n x ≤ (w++u).length) then
    M.gen (f (x,(w++u).take (n x)),(w++u).drop (n x)) else none) = some qs
  change w.length = n x at hw
  rw [← hw,if_pos (by simp),List.take_left,List.drop_left,e]

end Hull.Guess
#print axioms Hull.Guess.oracle
