import WireWitness
open ConnLean
noncomputable section
namespace Hull.IntCBP

lemma poly_bound_of_le {f g : ℕ → ℕ} (h : PolyBound g) (le : ∀ n, f n ≤ g n) : PolyBound f := by
  obtain ⟨C,d,b⟩ := h
  exact ⟨C,d,fun n => (le n).trans (b n)⟩

lemma poly_bound_eval (P : Polynomial ℕ) : PolyBound (fun n => P.eval n) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial k a =>
    refine ⟨a,k,fun n => ?_⟩
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ n) k)

lemma seedTM : PolyTM encUnary encNat seedBits :=
  PolyTM.comp₂ precisionTM (PolyTM.unaryToNat.comp (PolyTM.natAddConst 6)) PolyTM.natAdd

lemma seed_poly : PolyBound (fun N => (encNat (seedBits N)).length) := by
  obtain ⟨t⟩ := seedTM
  apply poly_bound_of_le (poly_bound_eval ((outputLengthPoly t).comp (Polynomial.X+1)))
  intro N
  simpa [Polynomial.eval_comp,encUnary] using output_length_le_poly t N

lemma rounds_bound_poly : PolyBound rounds := by
  obtain ⟨P,h⟩ := rounds_poly
  exact poly_bound_of_le (poly_bound_eval P) h

macro "poly_close" : tactic => `(tactic|
  repeat (first
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul))

lemma grid_poly : PolyBound (fun N => gridSize (N*2)) := by
  unfold gridSize gridBits
  poly_close

lemma total_mono {r c N b k q r' c' N' b' k' q' : ℕ} (hr : r ≤ r') (hc : c ≤ c') (hN : N ≤ N')
    (hb : b ≤ b') (hk : k ≤ k') (hq : q ≤ q') :
    totalSize r c N b k q ≤ totalSize r' c' N' b' k' q' := by
  unfold totalSize inputSize Available.startSize stepSize weightSize Wire.solveSize
    Wire.frameSize Available.cost
  gcongr

lemma total_poly : PolyBound (fun N =>
    totalSize N N N (encNat (seedBits N)).length (rounds N) (gridSize (N*2))) := by
  have b := seed_poly
  have k := rounds_bound_poly
  have q := grid_poly
  unfold totalSize inputSize Available.startSize stepSize weightSize Wire.solveSize
    Wire.frameSize Available.cost
  repeat (first
    | exact PolyBound.const _
    | exact PolyBound.id
    | exact b
    | exact k
    | exact q
    | apply PolyBound.add
    | apply PolyBound.mul)

lemma grid_mono {m n : ℕ} (h : m ≤ n) : gridSize m ≤ gridSize n := by
  unfold gridSize gridBits
  gcongr

theorem budget_poly : ∃ C d : ℕ, ∀ p : IntCBP, p.budget ≤ C * (p.code.length + 1)^d := by
  obtain ⟨C,d,h⟩ := total_poly
  refine ⟨C,d,fun p => le_trans ?_ (h p.code.length)⟩
  have s := p.shape
  have D : Fintype.card p.Axes ≤ p.code.length * 2 := by
    simp only [Axes,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ s.1
  exact total_mono s.2.1 s.1 le_rfl le_rfl le_rfl (grid_mono D)

end Hull.IntCBP
#print axioms Hull.IntCBP.budget_poly
