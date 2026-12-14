import Per.RoofAng
import Per.AcctB

/-!
# The budget hypotheses of the nominal roof

`budHyp_mk` assembles `BudHyp` (the hypotheses of `acct_budget`) for the roof of a layout under
`RoofPar`, from the local facts of the accounting: at a test block `j` the nominal lift is
`A j = γ_j ε T⁺_j` with error `e j ≤ C_e E`, at a cut block the error is `e j ≤ C_e E + ε J j`,
the join residuals are bounded by the test residuals, and the parameters satisfy
`m (4σ + D)(C_e + 1) ≤ p / 100` and `32 σ ≤ D`. The constant of the tests is `c_D = D / 4` and the
turn of a cut is at most `τ_c = 4 σ`.
-/

namespace Hull.Per

open Real

noncomputable section

namespace RoofPar

variable {G : GSys} {P : LPar} (h : RoofPar G P)

include h in
theorem turn_le {j : ℕ} (hj : j < P.m) :
    θr G P j - θr G P (j + 1) ≤ 4 * (G.σ : ℝ) + P.D := by
  have hD := h.angD_nonneg
  have hσ := h.angσ_nonneg
  by_cases hc : j < G.cuts.length
  · have := (h.θr_cut_bounds hc).2; linarith
  · have h1 := (h.θr_test (by omega) hj).2
    have hγ : (1 : ℝ) ≤ G.γB j := by exact_mod_cast h.γ1 j
    have : (P.D : ℝ) / G.γB j ≤ P.D := div_le_self hD hγ
    linarith

include h in
/-- **The budget hypotheses.** -/
theorem budHyp_mk {ε Ce rf Y0 Y1 : ℝ} {A e Tp J : ℕ → ℝ} (hε : 0 < ε) (hrf : 0 ≤ rf)
    (hY0 : 0 ≤ Y0) (hY1 : 0 ≤ Y1) (hCe : 0 ≤ Ce)
    (hturn : (P.m : ℝ) * (4 * G.σ + P.D) * (Ce + 1) ≤ P.p / 100) (hD : 32 * (G.σ : ℝ) ≤ P.D)
    (htip : ∀ j < P.m, G.cuts.length ≤ j →
      0 ≤ Tp j ∧ A j = (G.γB j : ℝ) * ε * Tp j ∧ e j ≤ Ce * (rf + Y0 + Y1))
    (hcut : ∀ j < G.cuts.length, 0 ≤ J j ∧ e j ≤ Ce * (rf + Y0 + Y1) + ε * J j)
    (hjoin : ∑ j ∈ Finset.range G.cuts.length, J j ≤
      ∑ j ∈ Finset.range P.m, if G.cuts.length ≤ j then Tp j else 0) :
    BudHyp (θa P) (θR1 P) (θb P) (θr G P) G.cuts.length P.m P.p ε (P.D / 4) Ce (4 * G.σ)
      rf Y0 Y1 A e Tp J where
  p0 := h.angP_pos
  p1 := h.angP_le
  ε0 := hε
  rf0 := hrf
  Y00 := hY0
  Y10 := hY1
  wa := by have := h.post1; rw [θr_zero] at this; simpa using this
  wR1 := h.post2
  wR2 := h.rfill
  sa := h.abs_θa_le
  sb := h.abs_θb_le
  sR1 := h.abs_θR1_le
  sθ j hj := h.abs_θr_le hj
  θ_succ j _ := h.θr_succ_le j
  Ce0 := hCe
  turn := by
    rw [← sum_turn]
    have : ∑ j ∈ Finset.range P.m, (θr G P j - θr G P (j + 1)) ≤
        ∑ _j ∈ Finset.range P.m, (4 * (G.σ : ℝ) + P.D) :=
      Finset.sum_le_sum fun j hj => h.turn_le (Finset.mem_range.1 hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have hC1 : 0 ≤ Ce + 1 := by linarith
    calc (∑ j ∈ Finset.range P.m, (θr G P j - θr G P (j + 1))) * (Ce + 1)
        ≤ (P.m : ℝ) * (4 * G.σ + P.D) * (Ce + 1) := mul_le_mul_of_nonneg_right this hC1
      _ ≤ P.p / 100 := hturn
  tip j hj hc := by
    obtain ⟨hT, hA, he⟩ := htip j hj hc
    refine ⟨hT, ?_, he⟩
    obtain ⟨h1, -⟩ := h.θr_test hc hj
    have hγ : (0 : ℝ) < G.γB j := by have := h.γ1 j; exact_mod_cast (by linarith : (0 : ℚ) < G.γB j)
    have hp := h.angP_le
    have hD0 := h.angD_nonneg
    rw [hA]
    have e1 : (θr G P j - θr G P (j + 1)) / 2 * ((G.γB j : ℝ) * ε * Tp j) =
        ((θr G P j - θr G P (j + 1)) * G.γB j) * (ε * Tp j) / 2 := by ring
    have e2 : (P.D : ℝ) / G.γB j * (1 - P.p) * G.γB j = P.D * (1 - P.p) := by field_simp
    have h2 : (P.D : ℝ) * (1 - P.p) ≤ (θr G P j - θr G P (j + 1)) * G.γB j := by
      rw [← e2]; exact mul_le_mul_of_nonneg_right h1 hγ.le
    have hεT : 0 ≤ ε * Tp j := mul_nonneg hε.le hT
    have h3 : (P.D : ℝ) / 2 ≤ P.D * (1 - P.p) := by nlinarith
    rw [e1]
    have := mul_le_mul_of_nonneg_right (h3.trans h2) hεT
    nlinarith
  cut j hj := by
    obtain ⟨hJ, he⟩ := hcut j hj
    exact ⟨hJ, (h.θr_cut_bounds hj).2, he⟩
  τc0 := by have := h.angσ_nonneg; linarith
  join := by
    have hσ := h.angσ_nonneg
    have hJ0 : 0 ≤ ∑ j ∈ Finset.range G.cuts.length, J j :=
      Finset.sum_nonneg fun j hj => (hcut j (Finset.mem_range.1 hj)).1
    have : 4 * (G.σ : ℝ) ≤ P.D / 4 / 2 := by linarith
    calc 4 * (G.σ : ℝ) * ∑ j ∈ Finset.range G.cuts.length, J j
        ≤ P.D / 4 / 2 * ∑ j ∈ Finset.range G.cuts.length, J j :=
          mul_le_mul_of_nonneg_right this hJ0
      _ ≤ P.D / 4 / 2 * ∑ j ∈ Finset.range P.m, if G.cuts.length ≤ j then Tp j else 0 :=
          mul_le_mul_of_nonneg_left hjoin (by have := h.angD_nonneg; positivity)
  ncb := h.cuts

end RoofPar

end

end Hull.Per
