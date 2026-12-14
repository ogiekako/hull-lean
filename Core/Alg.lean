import Mathlib

/-!
# The clip gadget of the perimeter core: algebra

The core of the perimeter reduction compares a sum of *clip increments* with a threshold. A clip
increment depends only on the angle between the two sides of a cut corner. We parametrize that
angle by a rational number `σ`: the two unit directions are `e(0)` and `e(-σ)`, where
`e(t) = (cos 4 arctan t, sin 4 arctan t)` is the rational parametrization of the circle used for
the roof of the construction. Everything here is a rational identity or inequality; no angle and no
trigonometric function appears.

* `gam σ = e(0) · e(-σ) = cos 4 arctan σ`, `cosH σ = cos 2 arctan σ`, `sinH σ = sin 2 arctan σ`.
* `clip σ X Y = ‖X e(0) + Y e(-σ)‖ - X - Y`.
* `dir_dot`: `e(t) · e(t') = gam ((t - t') / (1 + t t'))`, so the clip of any cut of the roof is
  a clip with a rational parameter.
* `clip_diag`: a balanced cut `X = Y` has clip `-kap σ * X` with a rational `kap σ`.
-/

namespace Hull.Core

/-- `cos (4 arctan t)` and `sin (4 arctan t)` as rational functions. -/
noncomputable def ex (t : ℝ) : ℝ := ((1 - t ^ 2) ^ 2 - 4 * t ^ 2) / (1 + t ^ 2) ^ 2
noncomputable def ey (t : ℝ) : ℝ := 4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2

/-- The cosine of the angle between `e(0)` and `e(-σ)`. -/
noncomputable def gam (σ : ℝ) : ℝ := ex σ

/-- `cos (2 arctan σ)` and `sin (2 arctan σ)`: the half-angle of the cone spanned by
`e(0), e(-σ)`. -/
noncomputable def cosH (σ : ℝ) : ℝ := (1 - σ ^ 2) / (1 + σ ^ 2)
noncomputable def sinH (σ : ℝ) : ℝ := 2 * σ / (1 + σ ^ 2)

/-- The balancing constant: `clip σ X X = -kap σ * X`. -/
noncomputable def kap (σ : ℝ) : ℝ := 4 * σ ^ 2 / (1 + σ ^ 2)

/-- The clip increment of a corner with sides `X, Y` along directions at angle `4 arctan σ`. -/
noncomputable def clip (σ X Y : ℝ) : ℝ := Real.sqrt (X ^ 2 + Y ^ 2 + 2 * gam σ * X * Y) - X - Y

lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

lemma ex_sq_add_ey_sq (t : ℝ) : ex t ^ 2 + ey t ^ 2 = 1 := by
  have h := one_add_sq_pos t
  unfold ex ey
  field_simp
  ring

lemma ex_zero : ex 0 = 1 := by simp [ex]
lemma ey_zero : ey 0 = 0 := by simp [ey]

lemma ex_neg (t : ℝ) : ex (-t) = ex t := by unfold ex; ring_nf
lemma ey_neg (t : ℝ) : ey (-t) = -ey t := by unfold ey; ring_nf

/-- The key observation: the dot product of two roof directions is a `gam` of a rational
number, the tangent difference. -/
theorem dir_dot (t t' : ℝ) (h : 1 + t * t' ≠ 0) :
    ex t * ex t' + ey t * ey t' = gam ((t - t') / (1 + t * t')) := by
  have h1 := one_add_sq_pos t
  have h2 := one_add_sq_pos t'
  have h3 : (1 + t * t') ^ 2 + (t - t') ^ 2 = (1 + t ^ 2) * (1 + t' ^ 2) := by ring
  unfold gam ex ey
  rw [div_pow]
  have h4 : (1 + t * t') ^ 2 ≠ 0 := pow_ne_zero 2 h
  field_simp
  rw [← h3] at *
  ring

lemma cosH_sq_add_sinH_sq (σ : ℝ) : cosH σ ^ 2 + sinH σ ^ 2 = 1 := by
  have h := one_add_sq_pos σ
  unfold cosH sinH
  field_simp
  ring

lemma gam_eq (σ : ℝ) : gam σ = cosH σ ^ 2 - sinH σ ^ 2 := by
  have h := one_add_sq_pos σ
  unfold gam ex cosH sinH
  field_simp
  ring

lemma one_add_gam (σ : ℝ) : 1 + gam σ = 2 * cosH σ ^ 2 := by
  rw [gam_eq]; nlinarith [cosH_sq_add_sinH_sq σ]

lemma cosH_nonneg {σ : ℝ} (h : |σ| ≤ 1) : 0 ≤ cosH σ := by
  unfold cosH
  apply div_nonneg _ (one_add_sq_pos σ).le
  nlinarith [abs_nonneg σ, sq_abs σ]

lemma sinH_pos {σ : ℝ} (h : 0 < σ) : 0 < sinH σ := by
  unfold sinH; positivity

lemma cosH_pos {σ : ℝ} (h : |σ| < 1) : 0 < cosH σ := by
  unfold cosH
  apply div_pos _ (one_add_sq_pos σ)
  nlinarith [abs_nonneg σ, sq_abs σ]

lemma gam_le_one (σ : ℝ) : gam σ ≤ 1 := by
  rw [gam_eq]; nlinarith [cosH_sq_add_sinH_sq σ, sq_nonneg (sinH σ)]

lemma two_sub_two_cosH (σ : ℝ) : 2 - 2 * cosH σ = kap σ := by
  have h := one_add_sq_pos σ
  unfold cosH kap
  field_simp
  ring

/-- Coordinates in the cone: if `a = cosH σ (x + y)` and `b = sinH σ (x - y)`, then
`(a, b)` is `x f₊ + y f₋` for the two unit directions `f± = (cosH σ, ± sinH σ)`, whose dot
product is `gam σ`. Its squared length is the one in `clip`. -/
theorem cone_sq (σ x y : ℝ) :
    (cosH σ * (x + y)) ^ 2 + (sinH σ * (x - y)) ^ 2 = x ^ 2 + y ^ 2 + 2 * gam σ * x * y := by
  rw [gam_eq]; nlinarith [cosH_sq_add_sinH_sq σ]

/-- A vector in the closed cone of half-width `2 arctan σ` around the positive axis has
nonnegative cone coordinates. A slope at most `σ` suffices. -/
theorem cone_coords {σ a b : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (ha : 0 ≤ a) (hb : |b| ≤ σ * a) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ a = cosH σ * (x + y) ∧ b = sinH σ * (x - y) := by
  have hC : 0 < cosH σ := cosH_pos (by rw [abs_of_pos hσ]; exact hσ1)
  have hS : 0 < sinH σ := sinH_pos hσ
  have h2 : σ * cosH σ ≤ sinH σ := by
    unfold cosH sinH
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (one_add_sq_pos σ)]
    nlinarith [sq_nonneg σ]
  have key : |b| / sinH σ ≤ a / cosH σ := by
    rw [div_le_div_iff₀ hS hC]
    have h1 : |b| * cosH σ ≤ σ * a * cosH σ := mul_le_mul_of_nonneg_right hb hC.le
    nlinarith
  have k1 : -(|b| / sinH σ) ≤ b / sinH σ := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le b) hS.le
  have k2 : b / sinH σ ≤ |b| / sinH σ := div_le_div_of_nonneg_right (le_abs_self b) hS.le
  refine ⟨(a / cosH σ + b / sinH σ) / 2, (a / cosH σ - b / sinH σ) / 2, by linarith, by linarith,
    ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

/-- The clip of a balanced corner. -/
theorem clip_diag {σ X : ℝ} (hσ : |σ| ≤ 1) (hX : 0 ≤ X) : clip σ X X = -kap σ * X := by
  have hC := cosH_nonneg hσ
  have : X ^ 2 + X ^ 2 + 2 * gam σ * X * X = (2 * cosH σ * X) ^ 2 := by
    nlinarith [one_add_gam σ]
  unfold clip
  rw [this, Real.sqrt_sq (by positivity), ← two_sub_two_cosH]
  ring

/-- Clip increments are nonpositive. -/
theorem clip_nonpos (σ : ℝ) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : clip σ X Y ≤ 0 := by
  unfold clip
  have h : X ^ 2 + Y ^ 2 + 2 * gam σ * X * Y ≤ (X + Y) ^ 2 := by
    nlinarith [gam_le_one σ, mul_nonneg hX hY]
  have := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity)] at this
  linarith

/-- Clip is positively homogeneous. -/
theorem clip_smul (σ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (X Y : ℝ) :
    clip σ (μ * X) (μ * Y) = μ * clip σ X Y := by
  unfold clip
  have : (μ * X) ^ 2 + (μ * Y) ^ 2 + 2 * gam σ * (μ * X) * (μ * Y)
      = μ ^ 2 * (X ^ 2 + Y ^ 2 + 2 * gam σ * X * Y) := by ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hμ]
  ring

end Hull.Core
