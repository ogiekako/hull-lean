import Factor
import Smooth
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.IntCBP
open Newton

abbrev Block := WithLp 2 (ℂ × ℝ)
def lift (z : ℂ) (δ : ℝ) : Block := WithLp.toLp 2 (z,δ)

lemma lift_sq (z : ℂ) (δ : ℝ) : ‖lift z δ‖^2 = ‖z‖^2 + δ^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖z‖^2 + ‖δ‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

lemma lift_norm (z : ℂ) (δ : ℝ) : ‖lift z δ‖ = rho δ z := by
  rw [rho,add_comm,← lift_sq,Real.sqrt_sq (norm_nonneg _)]

lemma lift_lower (z : ℂ) {δ : ℝ} (hd : 0 < δ) : δ ≤ ‖lift z δ‖ := by
  apply (sq_le_sq₀ hd.le (norm_nonneg _)).mp
  rw [lift_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma lift_zero (z : ℂ) : ‖lift z 0‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [lift_sq]

lemma lift_pair (z h : ℂ) (δ : ℝ) : ⟪lift z δ,lift h 0⟫ = ⟪z,h⟫ := by
  rw [WithLp.prod_inner_apply]
  change ⟪z,h⟫ + ⟪δ,(0:ℝ)⟫ = _
  rw [inner_zero_right,add_zero]

lemma lift_size (z h : ℂ) {δ : ℝ} (hd : 0 < δ) :
    δ * ‖h‖ ≤ ‖lift z δ‖ * Real.sqrt ‖lift z δ‖ * size (lift z δ) (lift h 0) := by
  have hv := hd.trans_le (lift_lower z hd)
  have sp := Real.sqrt_pos_of_pos hv
  rw [size,mul_assoc,mul_div_cancel₀ _ sp.ne']
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,perp_sq hv,lift_pair,lift_zero,mul_sub,
    mul_div_cancel₀ _ (pow_ne_zero _ hv.ne'),lift_sq]
  have t := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z h) 2
  rw [sq_abs,mul_pow] at t
  linarith only [t]

end Hull.IntCBP
#print axioms Hull.IntCBP.lift_size
