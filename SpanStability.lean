import Tensor
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Calibration

variable {ι E : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]

/-- A perturbation of the generators loses at most its size in radius. -/
lemma stable {v w : ι → E} {r s ε : ℝ}
    (ball : Metric.closedBall (0:E) r ⊆ convexHull ℝ (range v))
    (he : 0 ≤ ε) (hs : s+ε ≤ r) (close : ∀ i, ‖v i-w i‖ ≤ ε) :
    Metric.closedBall (0:E) s ⊆ convexHull ℝ (range w) := by
  intro x hx
  by_contra bad
  have compact := Finite.isCompact_convexHull (𝕜 := ℝ) (finite_range w)
  have cv := convex_convexHull ℝ (range w)
  have hn := (range_nonempty w).mono (subset_convexHull ℝ _)
  obtain ⟨y,hy,hm⟩ := exists_norm_eq_iInf_of_complete_convex hn compact.isComplete cv x
  have sep := (norm_eq_iInf_iff_real_inner_le_zero cv hy).mp hm
  let d := x-y
  have pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; contradiction))
  let z := x + (ε/‖d‖) • d
  have inside : z ∈ convexHull ℝ (range v) := by
    apply ball
    rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ pos.ne']
    linarith
  let l := innerSL ℝ d
  have bound : convexHull ℝ (range v) ⊆ {p | l p ≤ l y + ‖d‖*ε} := by
    apply convexHull_min _ (convex_halfSpace_le l.isLinear _)
    rintro _ ⟨i,rfl⟩
    have dl : l (w i-y) ≤ 0 := sep _ (subset_convexHull ℝ _ (mem_range_self i))
    have err : l (v i-w i) ≤ ‖d‖*ε := (le_abs_self _).trans
      ((abs_real_inner_le_norm d _).trans (mul_le_mul_of_nonneg_left (close i) pos.le))
    rw [map_sub] at dl err
    change l (v i) ≤ _
    linarith
  have h : ⟪d,z-y⟫ ≤ ‖d‖*ε := by
    change l (z-y) ≤ _
    rw [map_sub]
    exact sub_le_iff_le_add'.mpr (bound inside)
  rw [show z-y = d + (ε/‖d‖) • d by unfold z d; abel,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  have e : ε/‖d‖ * ‖d‖^2 = ‖d‖*ε := by field_simp
  nlinarith

end Hull.Calibration
namespace Hull.Tensor

theorem stable_ball (w : Index → Space)
    (close : ∀ i, ‖vector i-w i‖ ≤ 64 * 6 * (2:ℝ)⁻¹ ^ 40) :
    Metric.closedBall (0:Space) ((2:ℝ)⁻¹ ^ 20) ⊆ convexHull ℝ (range w) :=
  Calibration.stable ball (by positivity) (by norm_num) close

end Hull.Tensor
#print axioms Hull.Tensor.stable_ball
