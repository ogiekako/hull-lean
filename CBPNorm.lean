import CBPWeights
import Approximate
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.IntCBP
open Newton

variable {p : IntCBP} {δ M : ℝ} {d : Fin p.cols → ℝ} {z : p.Data}

structure Bounds (p : IntCBP) (δ : ℝ) (z : p.Data) (M : ℝ) : Prop where
  one : 1 ≤ M
  inv : δ⁻¹ ≤ M
  rows : p.rows ≤ M
  cols : p.cols ≤ M
  mat : ∀ i j, ‖(p.mat i j).toComplex‖ ≤ M
  base : ∀ j, 2 * ‖lift (z j) δ‖ ≤ M

namespace Bounds
variable (b : p.Bounds δ z M) (s : p.Scaling δ z d)
include b

lemma nonneg : 0 ≤ M := zero_le_one.trans b.one

omit b in
lemma sum_bound {n : ℕ} (dim : (n:ℝ) ≤ M) {f : Fin n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j, f j ≤ c) : ∑ j, f j ≤ M*c := by
  apply (Finset.sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right dim hc

lemma block_le {x : Vec p.Axes} (hx : ‖x‖ ≤ 1/8) (j) : ‖s.model.v x j‖ ≤ M :=
  (s.model.near hx j).2.1.trans (b.base j)

lemma motion_le (h : Vec p.Axes) (j) : ‖s.model.B j h‖ ≤ M*‖h‖ := by
  apply (s.model.scale j h).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (b.base j) (norm_nonneg _)

include s in
lemma row_le (h : Vec p.Axes) (i) : ‖p.rowMap d i h‖ ≤ M^3*‖h‖ := by
  have := b.nonneg
  rw [rowMap,LinearMap.sum_apply]
  apply (norm_sum_le _ _).trans
  rw [show M^3*‖h‖ = M*(M*(M*‖h‖)) by ring]
  apply sum_bound b.cols (by positivity)
  intro j
  rw [LinearMap.smul_apply,smul_eq_mul,norm_mul]
  have u := b.motion_le s h j
  change ‖lift (p.dir d j h) 0‖ ≤ _ at u
  rw [lift_zero] at u
  exact mul_le_mul (b.mat i j) u (norm_nonneg _) b.nonneg

lemma cost_sq (h : Vec p.Axes) : ‖s.model.R h‖^2 ≤ 2*M^8*‖h‖^2 := by
  have := b.nonneg
  change ‖p.penalty d δ h‖^2 ≤ _
  rw [← real_inner_self_eq_norm_sq,penalty_pair s.pos,div_eq_mul_inv]
  simp only [real_inner_self_eq_norm_sq]
  have u := sum_bound b.rows (by positivity : 0 ≤ 2*(M^3*‖h‖)^2) (fun i =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b.row_le s h i) 2)
      (by norm_num : (0:ℝ) ≤ 2))
  apply (mul_le_mul u b.inv (inv_nonneg.mpr s.pos.le) (by positivity)).trans
  exact le_of_eq (by ring)

lemma q_sq (x h : Vec p.Axes) (j) : s.model.q x h j ^ 2 ≤ (M*‖h‖)^2*M := by
  have hv : δ ≤ ‖s.model.v x j‖ := by rw [s.block]; exact lift_lower _ s.pos
  have hp := s.pos.trans_le hv
  rw [Model.q,size,div_pow,Real.sq_sqrt hp.le,div_eq_mul_inv]
  apply mul_le_mul _ ((inv_anti₀ s.pos hv).trans b.inv)
    (by positivity) (by positivity)
  exact pow_le_pow_left₀ (norm_nonneg _) ((proj_residual hp _).trans (b.motion_le s h j)) 2

lemma upper (x h : Vec p.Axes) : ‖s.model.J x h‖ ≤ 2*M^4*‖h‖ := by
  have := b.nonneg
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Model.norm_eq]
  have a := sum_bound b.cols (by positivity : 0 ≤ (M*‖h‖)^2*M) (b.q_sq s x h)
  have u := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b.one (by decide : 4 ≤ 8))
    (sq_nonneg ‖h‖)
  linarith only [u,a,b.cost_sq s h,show 0 ≤ M^8*‖h‖^2 by positivity]

end Bounds
end Hull.IntCBP
#print axioms Hull.IntCBP.Bounds.upper
