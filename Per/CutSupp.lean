import Per.Lay
import Per.Roof

/-!
# The supporting lines of the cut triangles at the nominal cut points

The slopes of the cut triangles are chosen (`cfL`, `cgL`, `cgR`, `cfR`) so that the two supporting
lines of each triangle, moved to the point `-8 ε u · e(θ)` (left) or `8 ε v · e(θ')` (right) with
`e(θ) = (cos θ, sin θ)`, `θ = 4 arctan t`, pass at the heights given by the cut values
`-k₁ ε u`, `c_u ε u` (left) and `c_v ε v`, `(c_v - k₄) ε v` (right) (`cutL_alg`, `cutR_alg`).
-/

namespace Hull.Per

open Real

noncomputable section

theorem edc_pos {t : ℚ} (ht : t ^ 2 ≤ 1 / 8) : 0 < edc t := by
  unfold edc
  have : 0 < 1 - 6 * t ^ 2 + t ^ 4 := by nlinarith [sq_nonneg (t ^ 2)]
  positivity

theorem cos_cut (t : ℚ) : cos (4 * arctan (t : ℝ)) = (edc t : ℝ) := by
  rw [cos_four_arctan]; unfold edc; push_cast; ring

theorem sin_cut (t : ℚ) : sin (4 * arctan (t : ℝ)) = (eds t : ℝ) := by
  rw [sin_four_arctan]; unfold eds; push_cast; ring

/-- **The left triangle.** -/
theorem cutL_alg (n p : ℕ) {t : ℚ} (hc : edc t ≠ 0) (ε u : ℝ) :
    -(8 * ε * u) * sin (4 * arctan (t : ℝ)) + (cfL n p t : ℝ) * (-(8 * ε * u) * cos (4 * arctan (t : ℝ))) =
        -(ck1 n p : ℝ) * (ε * u) ∧
      -(8 * ε * u) * sin (4 * arctan (t : ℝ)) - (cgL n p t : ℝ) * (-(8 * ε * u) * cos (4 * arctan (t : ℝ))) =
        (ccu n p : ℝ) * (ε * u) := by
  rw [cos_cut, sin_cut]
  have hc' : (edc t : ℝ) ≠ 0 := by exact_mod_cast hc
  unfold cfL cgL
  push_cast
  constructor <;> field_simp <;> ring

/-- **The right triangle.** -/
theorem cutR_alg (n p : ℕ) {t : ℚ} (hc : edc t ≠ 0) (ε v : ℝ) :
    8 * ε * v * sin (4 * arctan (t : ℝ)) + (cgR n p t : ℝ) * (8 * ε * v * cos (4 * arctan (t : ℝ))) =
        (ccv n p : ℝ) * (ε * v) ∧
      8 * ε * v * sin (4 * arctan (t : ℝ)) - (cfR n p t : ℝ) * (8 * ε * v * cos (4 * arctan (t : ℝ))) =
        ((ccv n p : ℝ) - (ck4 n p : ℝ)) * (ε * v) := by
  rw [cos_cut, sin_cut]
  have hc' : (edc t : ℝ) ≠ 0 := by exact_mod_cast hc
  unfold cgR cfR cgR
  push_cast
  constructor <;> field_simp <;> ring

end

end Hull.Per
