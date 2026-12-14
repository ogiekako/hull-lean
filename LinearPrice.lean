import AffineGraph
open Matrix
noncomputable section
namespace Hull.Hoffman

variable {α ι κ : Type} [Fintype α] [Fintype κ]

def image (B : α → κ → ℂ) (x : κ → ℝ) (i : α) := ∑ j, B i j * (x j : ℂ)
def price (B : α → κ → ℂ) (x : κ → ℝ) := ∑ i, ‖image B x i‖

omit [Fintype α] in
lemma image_lip {B : α → κ → ℂ} {R : ℝ} (h : ∀ i j, ‖B i j‖ ≤ R)
    (x y : κ → ℝ) {δ : ℝ} (d : ∀ j, |x j - y j| ≤ δ) (i : α) :
    ‖image B y i‖ ≤ ‖image B x i‖ + Fintype.card κ * (R*δ) := by
  apply (norm_le_norm_sub_add (image B y i) (image B x i)).trans
  have e : image B y i - image B x i = ∑ j, B i j * ((y j-x j:ℝ):ℂ) := by
    simp [image,mul_sub,Finset.sum_sub_distrib]
  rw [e,add_comm]
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  have t (j) : ‖B i j * ((y j-x j:ℝ):ℂ)‖ ≤ R*δ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul (h i j) (d j) (abs_nonneg _) ((norm_nonneg _).trans (h i j))
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => t j)

lemma price_cost {B : α → κ → ℂ} {R : ℝ} (hr : 0 ≤ R) (h : ∀ i j, ‖B i j‖ ≤ R) :
    Cost (price B) (Fintype.card α * Fintype.card κ * R) where
  pos := by positivity
  nonneg _ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  scale t ht x := by
    unfold price
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : image B (t • x) i = (t:ℂ) * image B x i := by
      simp only [image,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (by intros; ring)
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  lip x y δ _ d := by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => image_lip h x y d i)).trans
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,price]
    exact le_of_eq (by ring)

lemma affine_expand (A : Matrix ι (Option κ) ℤ) (x : κ → ℝ) (i : ι) :
    affine A x i = real A i none + ∑ j, real A i (some j) * x j := by
  simp [affine,dotProduct,Fintype.sum_option,liftOne]

end Hull.Hoffman
#print axioms Hull.Hoffman.price_cost
