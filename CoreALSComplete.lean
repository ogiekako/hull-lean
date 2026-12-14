import CoreALSSound

/-!
# Completeness of the general core of an `ALS` instance

A solution `x, b` of the `ALS` instance extends to a solution of `FromALS.gen I σs`: the vector of
the map `i`, divided by `Λ`, is `ρ (cos α, sin α)`; the rotation stages follow the greedy angles of
`CoreCone.lean`, the bits record their signs, and the final rotation puts the vector into the cone of
`e₀` and `e(σ_i)` (`cone_mem`), which gives nonnegative outputs. The balancing variable is
`W = (2 h μ - ∑ (X_i + Y_i)) / κ ∈ [0, 1]`.
-/

open Real ConnLean

namespace Hull.Core.FromALS

/-! ## The values of one map -/

/-- The coordinate `e` of the vector of length `ρ` at the greedy angle number `k` from `α`. -/
noncomputable def uv (ρ α : ℝ) (k e : ℕ) : ℝ :=
  if e = 0 then ρ * cos (greedy α k) else ρ * sin (greedy α k)

/-- The first coordinate of the last vector rotated by `-2 arctan σ`. -/
noncomputable def bA (σ : ℚ) (ρ α : ℝ) : ℝ :=
  rc σ * uv ρ α (stages σ) 0 + rs σ * uv ρ α (stages σ) 1

/-- The second coordinate of the last vector rotated by `-2 arctan σ`. -/
noncomputable def bB (σ : ℚ) (ρ α : ℝ) : ℝ :=
  -(rs σ * uv ρ α (stages σ) 0) + rc σ * uv ρ α (stages σ) 1

/-- The output `Y`. -/
noncomputable def yv (σ μ : ℚ) (ρ α : ℝ) : ℝ := μ * bB σ ρ α / es σ

/-- The output `X`. -/
noncomputable def xv (σ μ : ℚ) (ρ α : ℝ) : ℝ := μ * bA σ ρ α - ec σ * yv σ μ ρ α

theorem trig_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (a : ℝ) :
    |ρ * cos a| ≤ 1 ∧ |ρ * sin a| ≤ 1 := by
  simp only [abs_mul, abs_of_nonneg hρ]
  exact ⟨mul_le_one₀ hρ1 (abs_nonneg _) (abs_cos_le_one a),
    mul_le_one₀ hρ1 (abs_nonneg _) (abs_sin_le_one a)⟩

theorem prod_bound {C p : ℝ} (hC : |C| ≤ 1) (hp : |p| ≤ 1) : -1 ≤ C * p ∧ C * p ≤ 1 :=
  abs_le.1 (by rw [abs_mul]; exact mul_le_one₀ hC (abs_nonneg _) hp)

/-- The greedy choice satisfies the tests of a rotation stage. -/
theorem stage_complete {i k : ℕ} {z : ℕ → ℝ} {β : ℕ → Bool} {ρ α : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hu : ∀ k e, e < 2 → z (uIdx i k e) = uv ρ α k e)
    (hc : β (cIdx i k) = decide (greedy α k < 0)) :
    ∀ T ∈ stageTests i k, evalL T z β ≤ 0 := by
  set a := greedy α k with ha
  have b0 := trig_bound hρ hρ1 a
  have b1 := trig_bound hρ hρ1 (greedy α (k + 1))
  have hC := abs_rc_le (tq k)
  have hS := abs_rs_le (tq k)
  obtain ⟨p1, p2⟩ := prod_bound hC b0.1
  obtain ⟨p3, p4⟩ := prod_bound hC b0.2
  obtain ⟨p5, p6⟩ := prod_bound hS b0.1
  obtain ⟨p7, p8⟩ := prod_bound hS b0.2
  obtain ⟨q1, q2⟩ := abs_le.1 b1.1
  obtain ⟨q3, q4⟩ := abs_le.1 b1.2
  have u0 := hu k 0 (by norm_num)
  have u1 := hu k 1 (by norm_num)
  have u2 := hu (k + 1) 0 (by norm_num)
  have u3 := hu (k + 1) 1 (by norm_num)
  simp only [uv, if_true, one_ne_zero, if_false] at u0 u1 u2 u3
  have hg : greedy α (k + 1) = gstep (tq k) a := rfl
  simp only [stageTests, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val, u0, u1, u2, u3,
    hc]
  by_cases hneg : a < 0
  · have e := rot_plus (tq k) ρ a
    simp only [hg, gstep, if_pos hneg] at q1 q2 q3 q4 ⊢
    rw [e.1, e.2] at *
    simp only [hneg, decide_true, if_true]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · have e := rot_minus (tq k) ρ a
    simp only [hg, gstep, if_neg hneg] at q1 q2 q3 q4 ⊢
    rw [e.1, e.2] at *
    simp only [hneg, decide_false, Bool.false_eq_true, if_false]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The outputs of the greedy choice: the length, nonnegativity and the bound `X + Y ≤ 2 μ ρ`. -/
theorem out_props {σ μ : ℚ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 10) (hμ : 0 ≤ μ) {ρ α : ℝ}
    (hρ : 0 ≤ ρ) (hα : |α| ≤ π) :
    (xv σ μ ρ α + yv σ μ ρ α * ec σ) ^ 2 + (yv σ μ ρ α * es σ) ^ 2 = ((μ : ℝ) * ρ) ^ 2 ∧
      0 ≤ xv σ μ ρ α ∧ 0 ≤ yv σ μ ρ α ∧ xv σ μ ρ α + yv σ μ ρ α ≤ 2 * μ * ρ := by
  have hes : (es σ : ℝ) < 0 := by exact_mod_cast es_neg hσ0 (by linarith)
  have hes' : (es σ : ℝ) ≠ 0 := hes.ne
  have hec : (0 : ℝ) ≤ ec σ := by exact_mod_cast ec_nonneg hσ0.le hσ1
  have hu := ec_sq_add_es_sq σ
  have hu' : (ec σ : ℝ) ^ 2 + (es σ : ℝ) ^ 2 = 1 := by exact_mod_cast hu
  have hC := rc_cast_sq_add σ
  have hμ' : (0 : ℝ) ≤ μ := by exact_mod_cast hμ
  have e1 : xv σ μ ρ α + yv σ μ ρ α * ec σ = μ * bA σ ρ α := by unfold xv; ring
  have e2 : yv σ μ ρ α * es σ = μ * bB σ ρ α := by
    unfold yv; field_simp
  have hAB : bA σ ρ α ^ 2 + bB σ ρ α ^ 2 = ρ ^ 2 := by
    unfold bA bB uv
    simp only [if_true, one_ne_zero, if_false]
    linear_combination (ρ ^ 2 * (cos (greedy α (stages σ)) ^ 2 +
      sin (greedy α (stages σ)) ^ 2)) * hC + ρ ^ 2 * sin_sq_add_cos_sq (greedy α (stages σ))
  have hlen : (xv σ μ ρ α + yv σ μ ρ α * ec σ) ^ 2 + (yv σ μ ρ α * es σ) ^ 2 =
      ((μ : ℝ) * ρ) ^ 2 := by
    rw [e1, e2]; linear_combination (μ : ℝ) ^ 2 * hAB
  have hg := greedy_stages hσ0 (by linarith) hα
  obtain ⟨c1, c2⟩ := cone_mem (by linarith) hρ hg
  have hB : bB σ ρ α ≤ 0 := by unfold bB uv; simpa using c1
  have hA : bA σ ρ α * es σ - bB σ ρ α * ec σ ≤ 0 := by unfold bA bB uv; simpa using c2
  have hY : 0 ≤ yv σ μ ρ α := by
    unfold yv
    exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hμ' hB) hes.le
  have hX : 0 ≤ xv σ μ ρ α := by
    have : xv σ μ ρ α = μ * (bA σ ρ α * es σ - bB σ ρ α * ec σ) / es σ := by
      unfold xv yv; field_simp
    rw [this]
    exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hμ' hA) hes.le
  refine ⟨hlen, hX, hY, ?_⟩
  have hsq : (xv σ μ ρ α + yv σ μ ρ α) ^ 2 ≤ (2 * μ * ρ) ^ 2 := by
    have : xv σ μ ρ α ^ 2 + yv σ μ ρ α ^ 2 ≤ ((μ : ℝ) * ρ) ^ 2 := by
      rw [← hlen]
      nlinarith [mul_nonneg (mul_nonneg hX hY) hec]
    nlinarith [sq_nonneg (xv σ μ ρ α - yv σ μ ρ α)]
  have h2 : 0 ≤ 2 * (μ : ℝ) * ρ := by positivity
  nlinarith

/-- The greedy choice satisfies the tests of a map. -/
theorem map_complete {Λ μ σ : ℚ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 10) (hμ : 0 ≤ μ) {i : ℕ}
    {m : ALS.Form × ALS.Form} {z : ℕ → ℝ} {β : ℕ → Bool} {ρ α : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hα : |α| ≤ π)
    (h0 : ρ * cos α = ALS.eval m.1 (fun j => z (2 * j)) (fun j => β (2 * j)) / Λ)
    (h1 : ρ * sin α = ALS.eval m.2 (fun j => z (2 * j)) (fun j => β (2 * j)) / Λ)
    (hu : ∀ k e, e < 2 → z (uIdx i k e) = uv ρ α k e)
    (hc : ∀ k, β (cIdx i k) = decide (greedy α k < 0))
    (hX : z (xIdx i) = xv σ μ ρ α) (hY : z (yIdx i) = yv σ μ ρ α) :
    ∀ T ∈ mapTests Λ μ i m σ, evalL T z β ≤ 0 := by
  obtain ⟨-, hX0, hY0, -⟩ := out_props hσ0 hσ1 hμ hρ hα
  have hes : (es σ : ℝ) ≠ 0 := by exact_mod_cast (es_neg hσ0 (by linarith)).ne
  intro T hT
  simp only [mapTests, List.mem_append, List.mem_flatMap, List.mem_range] at hT
  rcases hT with ((((ha | hb) | ⟨k, _, hk⟩) | hx) | hy) | hl
  · refine (Lin.eqs_iff _ z β).2 ?_ T ha
    rw [eval_unit, form_eval, val, hu 0 0 (by norm_num)]
    simp only [uv, greedy, if_true]
    rw [h0]
    push_cast
    ring
  · refine (Lin.eqs_iff _ z β).2 ?_ T hb
    rw [eval_unit, form_eval, val, hu 0 1 (by norm_num)]
    simp only [uv, greedy, one_ne_zero, if_false]
    rw [h1]
    push_cast
    ring
  · exact stage_complete hρ hρ1 hu (hc k) T hk
  · refine (Lin.eqs_iff _ z β).2 ?_ T hx
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val,
      hu _ 0 (by norm_num : 0 < 2), hu _ 1 (by norm_num : 1 < 2), hX, hY]
    unfold xv bA
    push_cast
    ring
  · refine (Lin.eqs_iff _ z β).2 ?_ T hy
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val,
      hu _ 0 (by norm_num : 0 < 2), hu _ 1 (by norm_num : 1 < 2), hY]
    unfold yv bB
    push_cast
    field_simp
    ring
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;>
    · simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val, hX, hY]
      push_cast
      linarith

end Hull.Core.FromALS
