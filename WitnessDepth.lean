import IterationBits
import PrecisionTM
open ConnLean
noncomputable section
namespace Hull.IntCBP

def rounds (N : ℕ) := (encNat (depth N (N*2))).length

theorem depthTM : PolyTM encUnary encNat (fun N => depth N (N*2)) := by
  have u := PolyTM.unaryToNat
  have m := PolyTM.comp₂ u (PolyTM.const encUnary encNat 2) PolyTM.natMul
  have t := PolyTM.comp₂ (m.comp (PolyTM.natAddConst 2)) m PolyTM.natMul
  have v := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const encUnary encNat 9) t PolyTM.natAdd)
    (m.comp (PolyTM.natAddConst 1)) PolyTM.natAdd
  have g := PolyTM.comp₂ (PolyTM.comp₂ (PolyTM.const encUnary encNat 24) t PolyTM.natAdd)
    (PolyTM.comp₂ v m PolyTM.natMul) PolyTM.natAdd
  have s := PolyTM.comp₂ precisionTM (u.comp (PolyTM.natAddConst 6)) PolyTM.natAdd
  have a := PolyTM.comp₂ (PolyTM.const encUnary encNat 20) (PolyTM.comp₂ s (PolyTM.const encUnary encNat 24) PolyTM.natMul)
    PolyTM.natAdd
  exact PolyTM.comp₂ a g PolyTM.natAdd

theorem rounds_poly : ∃ P : Polynomial ℕ, ∀ N, rounds N ≤ P.eval N := by
  obtain ⟨t⟩ := depthTM
  refine ⟨(outputLengthPoly t).comp (Polynomial.X+1),fun N => ?_⟩
  simpa [rounds,Polynomial.eval_comp,encUnary] using output_length_le_poly t N

variable (p : IntCBP)
local notation "N" => p.code.length
local notation "D" => Fintype.card p.Axes

lemma rounds_bound : depth N D ≤ 2^rounds N := by
  apply le_trans _ (nat_size (depth N (N*2)))
  have a : D ≤ N*2 := by
    simp only [Axes,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ p.shape.1
  unfold depth gridBits
  gcongr

theorem witness_iff :
    let n := seedBits N
    let q := gridSize D
    let k := rounds N
    p.yes ↔ ∃ (u : Fin p.cols → ℕ) (a : p.Axes → ℕ) (l : List (Finset p.Axes)),
      (∀ j, u j ≤ 2*n) ∧ (∀ i, a i ≤ 4*2^q) ∧ l.length = D ∧
      let y := p.generate n k q u a l
      p.accept y (p.candidate n k y) :=
  p.generated_iff (p.parameters p.rounds_bound)

end Hull.IntCBP
#print axioms Hull.IntCBP.rounds_poly
#print axioms Hull.IntCBP.witness_iff
