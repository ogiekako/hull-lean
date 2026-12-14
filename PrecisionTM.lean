import CBPGap
open ConnLean
namespace Hull.IntCBP

lemma weightTM : PolyTM encUnary encNat weight := by
  have n := PolyTM.unaryToNat
  have r := (PolyTM.natPow_on (PolyTM.const _ encNat 2) n Polynomial.X (fun _ => by
    simp [encUnary])).comp (PolyTM.natAddConst 1)
  have a := PolyTM.comp₂ (r.comp (PolyTM.natMulConst 2)) r PolyTM.natAdd
  have u := PolyTM.comp₂ r a PolyTM.natMul
  have v := PolyTM.comp₂ n (PolyTM.comp₂ u u PolyTM.natAdd) PolyTM.natMul
  have l := PolyTM.comp₂ v r PolyTM.natAdd
  have s := PolyTM.comp₂ l l PolyTM.natMul
  have x := PolyTM.comp₂ n (PolyTM.comp₂ s s PolyTM.natAdd) PolyTM.natMul
  have b := PolyTM.comp₂ a a PolyTM.natMul
  have d := PolyTM.comp₂ b (PolyTM.comp₂ b b PolyTM.natAdd) PolyTM.natAdd
  have y := PolyTM.comp₂ n (PolyTM.comp₂ d d PolyTM.natMul) PolyTM.natMul
  have c := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.comp₂ n a PolyTM.natMul) a PolyTM.natAdd)
    a PolyTM.natAdd
  have g := PolyTM.comp₂ (PolyTM.comp₂ x y PolyTM.natAdd) (PolyTM.comp₂ c c PolyTM.natMul)
    PolyTM.natAdd
  exact g

lemma precisionTM : PolyTM encUnary encNat precision := by
  have t := (PolyTM.unaryToNat.comp (PolyTM.natMulConst 3)).comp (PolyTM.natAddConst 1)
  have u := PolyTM.natToUnary t (Polynomial.C 3 * Polynomial.X) (by
    intro n
    simp [encUnary])
  exact ((u.pair weightTM).comp Gap.gapBitsTM).comp (PolyTM.natAddConst 1)

theorem code_precision : PolyTM code encNat (fun p => precision p.code.length) := by
  have v := PolyTM.natToUnary PolyTM.listLength Polynomial.X (fun x => by simp)
  have t : PolyTM code id code := PolyTM.reindex fun _ => rfl
  exact t.comp (v.comp precisionTM)

end Hull.IntCBP
#print axioms Hull.IntCBP.code_precision
