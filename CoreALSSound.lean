import CoreALS

/-!
# Soundness of the general core of an `ALS` instance

A solution of `FromALS.gen I σs` restricts to a solution of `I`. Whatever the bits, every rotation
stage preserves the length of the vector of a map, so each output pair has the length
`μ ‖A_i‖ / Λ`, and the sum of the clip increments is `μ/Λ · ∑ ‖A_i‖ - 2 h μ`.
-/

open Real

namespace Hull.Core.FromALS

/-- A rotation stage preserves the squared length, whichever the bit. -/
theorem stage_sound {z : ℕ → ℝ} {β : ℕ → Bool} {i k : ℕ}
    (h : ∀ T ∈ stageTests i k, evalL T z β ≤ 0) :
    z (uIdx i (k + 1) 0) ^ 2 + z (uIdx i (k + 1) 1) ^ 2 = z (uIdx i k 0) ^ 2 + z (uIdx i k 1) ^ 2 := by
  have hC := rc_cast_sq_add (tq k)
  simp only [stageTests, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val] at *
  cases hc : β (cIdx i k)
  · simp only [hc, Bool.false_eq_true, if_false] at h5 h6 h7 h8
    push_cast at h5 h6 h7 h8
    have ea : z (uIdx i (k + 1) 0) = rc (tq k) * z (uIdx i k 0) + rs (tq k) * z (uIdx i k 1) := by
      linarith
    have eb : z (uIdx i (k + 1) 1) = -(rs (tq k) * z (uIdx i k 0)) + rc (tq k) * z (uIdx i k 1) := by
      linarith
    rw [ea, eb]
    linear_combination (z (uIdx i k 0) ^ 2 + z (uIdx i k 1) ^ 2) * hC
  · simp only [hc, if_true] at h1 h2 h3 h4
    push_cast at h1 h2 h3 h4
    have ea : z (uIdx i (k + 1) 0) = rc (tq k) * z (uIdx i k 0) - rs (tq k) * z (uIdx i k 1) := by
      linarith
    have eb : z (uIdx i (k + 1) 1) = rs (tq k) * z (uIdx i k 0) + rc (tq k) * z (uIdx i k 1) := by
      linarith
    rw [ea, eb]
    linear_combination (z (uIdx i k 0) ^ 2 + z (uIdx i k 1) ^ 2) * hC

/-- On a solution of the tests of a map, the output pair has the length `μ ‖A‖ / Λ` and is
nonnegative. -/
theorem map_sound {Λ μ : ℚ} {i : ℕ} {m : ALS.Form × ALS.Form} {σ : ℚ}
    {z : ℕ → ℝ} {β : ℕ → Bool} (h : ∀ T ∈ mapTests Λ μ i m σ, evalL T z β ≤ 0) :
    (z (xIdx i) + z (yIdx i) * ec σ) ^ 2 + (z (yIdx i) * es σ) ^ 2 =
        ((μ : ℝ) / Λ) ^ 2 * (ALS.eval m.1 (fun j => z (2 * j)) (fun j => β (2 * j)) ^ 2 +
          ALS.eval m.2 (fun j => z (2 * j)) (fun j => β (2 * j)) ^ 2) ∧
      0 ≤ z (xIdx i) ∧ 0 ≤ z (yIdx i) := by
  have sub : ∀ (P : List Lin), (∀ T ∈ P, T ∈ mapTests Λ μ i m σ) → ∀ T ∈ P, evalL T z β ≤ 0 :=
    fun P hP T hT => h T (hP T hT)
  have ha := (Lin.eqs_iff (Lin.add ([(Var.re (uIdx i 0 0), 1)], 0) (form (-1 / Λ) m.1)) z β).1
    (sub _ (fun T hT => by simp only [mapTests, List.mem_append]; tauto))
  have hb := (Lin.eqs_iff (Lin.add ([(Var.re (uIdx i 0 1), 1)], 0) (form (-1 / Λ) m.2)) z β).1
    (sub _ (fun T hT => by simp only [mapTests, List.mem_append]; tauto))
  have hx := (Lin.eqs_iff ([(Var.re (uIdx i (stages σ) 0), μ * rc σ),
      (Var.re (uIdx i (stages σ) 1), μ * rs σ), (Var.re (xIdx i), -1), (Var.re (yIdx i), -ec σ)], 0)
      z β).1 (sub _ (fun T hT => by simp only [mapTests, List.mem_append]; tauto))
  have hy := (Lin.eqs_iff ([(Var.re (uIdx i (stages σ) 0), -(μ * rs σ)),
      (Var.re (uIdx i (stages σ) 1), μ * rc σ), (Var.re (yIdx i), -es σ)], 0) z β).1
    (sub _ (fun T hT => by simp only [mapTests, List.mem_append]; tauto))
  have hX := h ([(Var.re (xIdx i), -1)], 0) (by simp [mapTests])
  have hY := h ([(Var.re (yIdx i), -1)], 0) (by simp [mapTests])
  have hst : ∀ k ≤ stages σ, z (uIdx i k 0) ^ 2 + z (uIdx i k 1) ^ 2 =
      z (uIdx i 0 0) ^ 2 + z (uIdx i 0 1) ^ 2 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stage_sound (sub _ (fun T hT => by
        simp only [mapTests, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, by omega, hT⟩)))) ), ih (by omega)]
  rw [eval_unit, form_eval] at ha hb
  simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val] at ha hb hx hy hX hY
  push_cast at ha hb hx hy hX hY
  refine ⟨?_, by linarith, by linarith⟩
  have hC := rc_cast_sq_add σ
  have e1 : z (xIdx i) + z (yIdx i) * ec σ =
      μ * (rc σ * z (uIdx i (stages σ) 0) + rs σ * z (uIdx i (stages σ) 1)) := by linarith
  have e2 : z (yIdx i) * es σ =
      μ * (-(rs σ * z (uIdx i (stages σ) 0)) + rc σ * z (uIdx i (stages σ) 1)) := by linarith
  have e3 : z (uIdx i 0 0) = ALS.eval m.1 (fun j => z (2 * j)) (fun j => β (2 * j)) / Λ := by
    linear_combination ha
  have e4 : z (uIdx i 0 1) = ALS.eval m.2 (fun j => z (2 * j)) (fun j => β (2 * j)) / Λ := by
    linear_combination hb
  rw [e1, e2]
  have := hst (stages σ) le_rfl
  rw [e3, e4] at this
  linear_combination ((μ : ℝ) ^ 2 * (z (uIdx i (stages σ) 0) ^ 2 + z (uIdx i (stages σ) 1) ^ 2)) * hC
    + (μ : ℝ) ^ 2 * this

theorem sig0_mem {σs : List ℚ} (hne : σs ≠ []) : sig0 σs ∈ σs := by
  cases σs with
  | nil => exact absurd rfl hne
  | cons a l => simp [sig0]

theorem mu_pos {I : ALS.Instance} {σs : List ℚ} (h : 0 < sig0 σs) : 0 < mu I σs := by
  unfold mu kap; positivity

/-- **Soundness**: a solution of the general core gives a solution of the `ALS` instance. -/
theorem gen_sound (I : ALS.Instance) (σs : List ℚ) (hσ : ∀ σ ∈ σs, 0 < σ ∧ σ ≤ 1 / 10)
    (hne : σs ≠ []) : Gen.yes (gen I σs) → ALS.yes I := by
  rintro ⟨z, hz, β, hT, hc⟩
  have hσ0 := hσ _ (sig0_mem hne)
  have h0 : sig0 σs ^ 2 ≤ 1 := by nlinarith
  have hΛ := scale_pos I
  have hΛ' : (0 : ℝ) < scale I := by exact_mod_cast hΛ
  have hμ : (0 : ℝ) < mu I σs := by exact_mod_cast mu_pos hσ0.1
  refine ⟨fun j => z (2 * j), fun j => hz _, fun j => β (2 * j), ?_, ?_, ?_⟩
  · intro f hf
    have := (Lin.eqs_iff _ z β).1 (fun T h => hT T (mem_gen_eq hf h))
    rw [form_eval] at this
    simpa using this
  · intro f hf
    have := hT _ (mem_gen_ineq (σs := σs) hf)
    rw [form_eval] at this
    simpa using this
  · have hmap : ∀ i < I.2.2.1.length,
        clip (sigAt σs i) (z (xIdx i)) (z (yIdx i)) =
          mu I σs / scale I * ALS.length2 (ALS.eval (mapAt I i).1 (fun j => z (2 * j))
            (fun j => β (2 * j))) (ALS.eval (mapAt I i).2 (fun j => z (2 * j))
              (fun j => β (2 * j))) - (z (xIdx i) + z (yIdx i)) := by
      intro i hi
      obtain ⟨e, -, -⟩ := map_sound (fun T h => hT T (mem_gen_map hi h))
      set A := ALS.eval (mapAt I i).1 (fun j => z (2 * j)) (fun j => β (2 * j))
      set B := ALS.eval (mapAt I i).2 (fun j => z (2 * j)) (fun j => β (2 * j))
      have hr : 0 ≤ (mu I σs : ℝ) / scale I * ALS.length2 A B := by
        unfold ALS.length2; positivity
      rw [clip_of_sq hr]
      · ring
      · rw [e]; unfold ALS.length2; rw [mul_pow, sq_sqrt (by positivity)]
    have hbal := (Lin.eqs_iff _ z β).1 (fun T h => hT T (mem_gen_bal (by
      simp only [balance, List.mem_append]; exact Or.inl h)))
    have hW := hT ([(Var.re wIdx, -1)], 0) (mem_gen_bal (I := I) (σs := σs) (by simp [balance]))
    simp only [evalL, List.map_cons, List.sum_cons, xyTerms, List.map_nil, List.sum_nil] at hbal hW
    rw [eval_xyTerms] at hbal
    simp only [NF.val_re] at hbal hW
    push_cast at hbal hW
    have hs := clipSum_gen I σs h0 z (fun j => z (2 * j)) (fun j => β (2 * j)) (by linarith)
      (by linarith) hmap
    have hc' := hc
    rw [hs, show (gen I σs).2.2 = mu I σs * I.2.2.2 / scale I - 2 * I.2.2.1.length * mu I σs
      from rfl] at hc'
    push_cast at hc'
    have key : (mu I σs : ℝ) / scale I * (I.2.2.1.map fun m => ALS.length2
        (ALS.eval m.1 (fun j => z (2 * j)) (fun j => β (2 * j)))
        (ALS.eval m.2 (fun j => z (2 * j)) (fun j => β (2 * j)))).sum ≤
        (mu I σs : ℝ) / scale I * I.2.2.2 := by
      have : (mu I σs : ℝ) * I.2.2.2 / scale I = (mu I σs : ℝ) / scale I * I.2.2.2 := by ring
      linarith
    exact le_of_mul_le_mul_left key (by positivity)

end Hull.Core.FromALS
