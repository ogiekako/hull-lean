import Hoffman
open Matrix
noncomputable section
namespace Hull.Hoffman

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : ℕ}
  {A : Matrix ι (Option κ) ℤ} {f : (κ → ℝ) → ℝ} {L T : ℝ}

structure Cost (f : (κ → ℝ) → ℝ) (L : ℝ) : Prop where
  pos : 0 ≤ L
  nonneg : ∀ x, 0 ≤ f x
  scale : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t * f x
  lip : ∀ x y δ, 0 ≤ δ → (∀ j, |x j - y j| ≤ δ) → f y ≤ f x + L*δ

def liftOne (x : κ → ℝ) : Option κ → ℝ
  | none => 1
  | some j => x j

def weight (m n S : ℕ) (L T : ℝ) := (L+T+1) * factor m (n+1) S

/-- Homogenization handles the empty feasible set as well. The extra unit
    forces the repaired homogenizing coordinate to remain strictly positive. -/
theorem exact_penalty (b : Bounds A S) (c : Cost f L) (ht : 0 ≤ T) :
    (∃ x, (∀ i, real A i ⬝ᵥ liftOne x ≤ 0) ∧ f x ≤ T) ↔
    ∃ x ε, 0 ≤ ε ∧ (∀ i, real A i ⬝ᵥ liftOne x ≤ ε) ∧
      f x + weight (Fintype.card ι) (Fintype.card κ) S L T * ε ≤ T := by
  constructor
  · rintro ⟨x,h,u⟩
    exact ⟨x,0,le_rfl,h,by simpa using u⟩
  rintro ⟨x,ε,he,err,price⟩
  obtain ⟨y,hy,move⟩ := homogeneous b _ he err
  rw [Fintype.card_option] at move
  let δ : ℝ := factor (Fintype.card ι) (Fintype.card κ + 1) S * ε
  have hd : 0 ≤ δ := by unfold δ; positivity
  have p : f x + (L+T+1)*δ ≤ T := by rwa [weight,mul_assoc] at price
  have small : δ < 1 := by
    by_contra! h
    have l := c.pos
    linarith only [p,c.nonneg x,l,le_mul_of_one_le_right (show 0 ≤ L+T+1 by linarith) h]
  have back : 1 - y none ≤ δ := (abs_le.mp (move none)).2
  have t : 0 < y none := by linarith
  let z := fun j => y (some j)
  have e : liftOne ((y none)⁻¹ • z) = (y none)⁻¹ • y := by
    funext i
    cases i with
    | none => exact (inv_mul_cancel₀ t.ne').symm
    | some => rfl
  refine ⟨(y none)⁻¹ • z,fun i => ?_,?_⟩
  · rw [e,dotProduct_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr t).le (hy i)
  rw [c.scale _ (inv_pos.mpr t),inv_mul_le_iff₀ t]
  have u := c.lip x z δ hd (fun j => move (some j))
  linarith only [p,u,mul_le_mul_of_nonneg_right back ht,hd]

end Hull.Hoffman
#print axioms Hull.Hoffman.exact_penalty
