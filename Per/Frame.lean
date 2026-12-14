import Per.Cal

/-!
# Support integrals of two translates

`W` does not change under a common translation (`W_shift`), and adding the translate of a family by
`v` adds `2 ‖v‖` (`W_pair`), since the support function grows by `max 0 (nrm φ · v)`. With
`per_ge` this gives the perimeter bound `per K + 2 ‖v‖` for the frame of two copies used in
`lem:perlock` ("From perimeter to small gaps").
-/

open ConnLean Schoenflies Set MeasureTheory Real intervalIntegral
noncomputable section
namespace Hull.Per

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem integral_nrm_full (v : Plane) : ∫ φ in (0)..(2 * π), dotp (nrm φ) v = 0 := by
  rw [integral_nrm, dotp_dir, dotp_dir, cos_two_pi, sin_two_pi, cos_zero, sin_zero]; ring

theorem supp_shift (q : ι → Plane) (t : Plane) (φ : ℝ) :
    supp (fun i => q i + t) φ = supp q φ + dotp (nrm φ) t := by
  apply le_antisymm
  · apply supp_le
    intro i
    have := le_supp q φ i
    simp only [dotp] at this ⊢
    simp only [PiLp.add_apply]
    linarith
  · obtain ⟨i, hi⟩ := exists_supp q φ
    have := le_supp (fun i => q i + t) φ i
    rw [hi]
    simp only [dotp] at this ⊢
    simp only [PiLp.add_apply] at this
    linarith

theorem W_shift (q : ι → Plane) (t : Plane) : W (fun i => q i + t) = W q := by
  unfold W
  simp_rw [supp_shift]
  rw [integral_add (intInt_supp q _ _), integral_nrm_full, add_zero]
  apply Continuous.intervalIntegrable
  simp_rw [dotp_nrm]; fun_prop

theorem supp_pair (q : ι → Plane) (v : Plane) (φ : ℝ) :
    supp (Sum.elim q (fun i => q i + v)) φ = supp q φ + max 0 (dotp (nrm φ) v) := by
  have hs := supp_shift q v φ
  apply le_antisymm
  · apply supp_le
    rintro (i | i)
    · have := le_supp q φ i
      have := le_max_left 0 (dotp (nrm φ) v)
      simp only [Sum.elim_inl]; linarith
    · have := le_supp (fun i => q i + v) φ i
      have := le_max_right 0 (dotp (nrm φ) v)
      simp only [Sum.elim_inr]; linarith
  · rcases le_total (dotp (nrm φ) v) 0 with h | h
    · rw [max_eq_left h, add_zero]
      obtain ⟨i, hi⟩ := exists_supp q φ
      have := le_supp (Sum.elim q (fun i => q i + v)) φ (Sum.inl i)
      simp only [Sum.elim_inl] at this
      linarith
    · rw [max_eq_right h, ← hs]
      obtain ⟨i, hi⟩ := exists_supp (fun i => q i + v) φ
      have := le_supp (Sum.elim q (fun i => q i + v)) φ (Sum.inr i)
      simp only [Sum.elim_inr] at this
      linarith

theorem view_add_pi (φ : ℝ) (x : Plane) : view (φ + π) x = -view φ x := by
  rw [view_eq, view_eq, sin_add_pi, cos_add_pi]; ring

theorem integral_abs_view_full (x : Plane) : ∫ φ in (0)..(2 * π), |view φ x| = 4 * ‖x‖ := by
  have hc : Continuous fun φ => |view φ x| := by simp_rw [view_eq]; fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π _)]
  have h2 : ∫ φ in π..(2 * π), |view φ x| = ∫ φ in (0)..π, |view (φ + π) x| := by
    rw [intervalIntegral.integral_comp_add_right (fun φ => |view φ x|), zero_add]
    congr 1; ring
  rw [h2]
  simp only [view_add_pi, abs_neg]
  rw [view_integral]; ring

theorem integral_max_nrm (v : Plane) :
    ∫ φ in (0)..(2 * π), max 0 (dotp (nrm φ) v) = 2 * ‖v‖ := by
  have e : ∀ φ, max 0 (dotp (nrm φ) v) = (|view φ v| - view φ v) / 2 := by
    intro φ
    rw [nrm_eq_neg_view]
    rcases le_total 0 (view φ v) with h | h
    · rw [max_eq_left (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right (by linarith), abs_of_nonpos h]; ring
  simp_rw [e]
  have hc1 : Continuous fun φ => |view φ v| := by simp_rw [view_eq]; fun_prop
  have hc2 : Continuous fun φ => view φ v := by simp_rw [view_eq]; fun_prop
  rw [intervalIntegral.integral_div, integral_sub (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), integral_abs_view_full]
  have : ∫ φ in (0)..(2 * π), view φ v = 0 := by
    have := integral_nrm_full v
    simp_rw [nrm_eq_neg_view, intervalIntegral.integral_neg] at this
    linarith
  rw [this]; ring

theorem W_pair (q : ι → Plane) (v : Plane) :
    W (Sum.elim q (fun i => q i + v)) = W q + 2 * ‖v‖ := by
  unfold W
  simp_rw [supp_pair]
  rw [integral_add (intInt_supp q _ _), integral_max_nrm]
  apply Continuous.intervalIntegrable
  simp_rw [dotp_nrm]; fun_prop

end Hull.Per
