import Per.Acct

/-!
# The perimeter accounting against the budget

Combining the accounting `acct` with the budget `W ≤ P₀ + 8 ε ρ G₀`: the frame term (coefficient
at least `1` on `σ ≥ 0`), the bottom filler (nonnegative) and the posts and right filler (weights
of order `p` on `E = rf + Y₀ + Y₁`) pay for all losses proportional to `E`, since the total turn of
the blocks is small against `p`; the tips of the tests contribute `ε c_D T⁺` each, and the losses
`ε J` of the cuts (the join residuals) are paid by half of them. What remains is the form
`c_D / 2 ∑ T⁺ + 8 ∑_cuts (u (cos (φ - α) - 1) + v (cos (φ - β) - 1)) ≤ 8 ρ G₀` (`acct_budget`).
-/

open ConnLean Schoenflies Real

namespace Hull.Per

noncomputable section

/-- The numeric hypotheses of the accounting against the budget. -/
structure BudHyp (θa θR1 θb : ℝ) (θ : ℕ → ℝ) (nc nb : ℕ) (p ε cD Ce τc : ℝ) (rf Y0 Y1 : ℝ)
    (A e Tp J : ℕ → ℝ) : Prop where
  p0 : 0 < p
  p1 : p ≤ 1 / 6000
  ε0 : 0 < ε
  rf0 : 0 ≤ rf
  Y00 : 0 ≤ Y0
  Y10 : 0 ≤ Y1
  wa : p ≤ θa - θ 0 ∧ θa - θ 0 ≤ 2 * p
  wR1 : p / 3 ≤ θ nb - θR1 ∧ θ nb - θR1 ≤ p
  wR2 : p / 3 ≤ θR1 + θb ∧ θR1 + θb ≤ p
  sa : |θa| ≤ 2 * p
  sb : |θb| ≤ 2 * p
  sR1 : |θR1| ≤ 2 * p
  sθ : ∀ j ≤ nb, |θ j| ≤ p / 50
  θ_succ : ∀ j < nb, θ (j + 1) ≤ θ j
  Ce0 : 0 ≤ Ce
  turn : (θ 0 - θ nb) * (Ce + 1) ≤ p / 100
  tip : ∀ j < nb, nc ≤ j → 0 ≤ Tp j ∧ ε * cD * Tp j ≤ (θ j - θ (j + 1)) / 2 * A j ∧
    e j ≤ Ce * (rf + Y0 + Y1)
  cut : ∀ j < nc, 0 ≤ J j ∧ θ j - θ (j + 1) ≤ τc ∧ e j ≤ Ce * (rf + Y0 + Y1) + ε * J j
  τc0 : 0 ≤ τc
  join : τc * ∑ j ∈ Finset.range nc, J j ≤ cD / 2 * ∑ j ∈ Finset.range nb, if nc ≤ j then Tp j else 0
  ncb : nc ≤ nb

theorem sum_ite_lt (f : ℕ → ℝ) {nc : ℕ} : ∀ nb, nc ≤ nb →
    ∑ j ∈ Finset.range nb, (if j < nc then f j else 0) = ∑ j ∈ Finset.range nc, f j
  | nb, h => by
    induction nb with
    | zero => rw [show nc = 0 by omega]; simp
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le h with e | e
      · rw [← e]
        exact Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; rw [if_pos hj]
      · rw [Finset.sum_range_succ, ih (by omega), if_neg (by omega), add_zero]

theorem sum_turn {θ : ℕ → ℝ} : ∀ n, ∑ j ∈ Finset.range n, (θ j - θ (j + 1)) = θ 0 - θ n
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, sum_turn n]; ring

/-- **The accounting against the budget.** -/
theorem acct_budget {θa θR1 θb : ℝ} {θ φ : ℕ → ℝ} {nc nb : ℕ} {p ε cD Ce τc : ℝ} {d : Dsp}
    {A e u v Tp J : ℕ → ℝ} {P₀ ρG Wq σc bf : ℝ}
    (h : BudHyp θa θR1 θb θ nc nb p ε cD Ce τc d.rf d.Y0 d.Y1 A e Tp J)
    (hσ : 0 ≤ σc) (hbf : 0 ≤ bf)
    (hW : P₀ + σc + bf + d.roofLow θa θR1 θb θ φ nc nb (12 / 5) ε A e u v ≤ Wq)
    (hbud : Wq ≤ P₀ + 8 * ε * ρG) :
    cD / 2 * (∑ j ∈ Finset.range nb, if nc ≤ j then Tp j else 0) +
      8 * ∑ j ∈ Finset.range nc, (u j * (cos (φ j - θ j) - 1) + v j * (cos (φ j - θ (j + 1)) - 1)) ≤
      8 * ρG := by
  set E := d.rf + d.Y0 + d.Y1 with hE
  have hE0 : 0 ≤ E := by have := h.rf0; have := h.Y00; have := h.Y10; positivity
  have hp := h.p0
  -- the blocks
  have hturn0 : ∀ j < nb, 0 ≤ θ j - θ (j + 1) := fun j hj => by linarith [h.θ_succ j hj]
  have hblk : ∀ j ∈ Finset.range nb,
      (if j < nc then 8 * ε * (u j * (cos (φ j - θ j) - 1) + v j * (cos (φ j - θ (j + 1)) - 1)) -
          τc * (ε * J j) else ε * cD * Tp j) -
        (θ j - θ (j + 1)) * ((Ce + 1) * E) ≤ Dsp.blkLow θ φ nc ε d.rf A e u v j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have t0 := hturn0 j hj
    have s1 := h.sθ j hj.le
    have s2 := h.sθ (j + 1) hj
    unfold Dsp.blkLow
    split_ifs with hc
    · obtain ⟨hJ, hτ, he⟩ := h.cut j hc
      have : (θ j - θ (j + 1)) * e j ≤ (θ j - θ (j + 1)) * (Ce * E) + τc * (ε * J j) := by
        have h1 := mul_le_mul_of_nonneg_left he t0
        have h2 : (θ j - θ (j + 1)) * (ε * J j) ≤ τc * (ε * J j) :=
          mul_le_mul_of_nonneg_right hτ (mul_nonneg h.ε0.le hJ)
        nlinarith
      nlinarith [mul_nonneg t0 hE0]
    · obtain ⟨-, hA, he⟩ := h.tip j hj (not_lt.1 hc)
      have hab : (|θ j| + |θ (j + 1)|) * d.rf ≤ E := by
        have : |θ j| + |θ (j + 1)| ≤ 1 := by linarith [h.p1]
        nlinarith [h.rf0, h.Y00, h.Y10]
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add he hab) t0]
  have hsum := Finset.sum_le_sum hblk
  rw [Finset.sum_sub_distrib] at hsum
  have hT : ∑ j ∈ Finset.range nb, (θ j - θ (j + 1)) * ((Ce + 1) * E) = (θ 0 - θ nb) * ((Ce + 1) * E) := by
    rw [← Finset.sum_mul, sum_turn]
  rw [hT] at hsum
  -- split the main sum into cuts and tests
  have hsplit : ∑ j ∈ Finset.range nb,
      (if j < nc then 8 * ε * (u j * (cos (φ j - θ j) - 1) + v j * (cos (φ j - θ (j + 1)) - 1)) -
          τc * (ε * J j) else ε * cD * Tp j) =
      8 * ε * ∑ j ∈ Finset.range nc, (u j * (cos (φ j - θ j) - 1) + v j * (cos (φ j - θ (j + 1)) - 1)) -
        τc * ε * ∑ j ∈ Finset.range nc, J j +
        ε * cD * ∑ j ∈ Finset.range nb, (if nc ≤ j then Tp j else 0) := by
    have e1 : ∀ j ∈ Finset.range nb,
        (if j < nc then 8 * ε * (u j * (cos (φ j - θ j) - 1) + v j * (cos (φ j - θ (j + 1)) - 1)) -
          τc * (ε * J j) else ε * cD * Tp j) =
        (if j < nc then 8 * ε * (u j * (cos (φ j - θ j) - 1) + v j * (cos (φ j - θ (j + 1)) - 1))
          else 0) - (if j < nc then τc * ε * J j else 0) +
        ε * cD * (if nc ≤ j then Tp j else 0) := by
      intro j _
      split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum (s := Finset.range nb) (a := ε * cD),
      sum_ite_lt _ nb h.ncb, sum_ite_lt _ nb h.ncb, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit] at hsum
  -- the posts and the right filler
  obtain ⟨wa1, wa2⟩ := h.wa
  obtain ⟨w11, w12⟩ := h.wR1
  obtain ⟨w21, w22⟩ := h.wR2
  have s0 := h.sθ 0 (Nat.zero_le _)
  have snb := h.sθ nb le_rfl
  have hbr : (θa - θ 0) * (|θa| + |θ 0|) + (θ nb - θR1) * (|θ nb| + |θR1|) +
      (θR1 + θb) * (|θR1| + |θb|) ≤ 13 * p * p := by
    have a1 : (θa - θ 0) * (|θa| + |θ 0|) ≤ 2 * p * (3 * p) :=
      mul_le_mul wa2 (by linarith [h.sa]) (by positivity) (by linarith)
    have a2 : (θ nb - θR1) * (|θ nb| + |θR1|) ≤ p * (3 * p) :=
      mul_le_mul w12 (by linarith [h.sR1]) (by positivity) (by linarith)
    have a3 : (θR1 + θb) * (|θR1| + |θb|) ≤ p * (4 * p) :=
      mul_le_mul w22 (by linarith [h.sR1, h.sb]) (by positivity) (by linarith)
    linarith
  have hposts : p / 6 * E - 13 * p * p * d.rf ≤
      (θa - θ 0) / 2 * d.Y0 + (θ nb - θR1) / 2 * d.Y1 + (θR1 + θb) / 2 * (12 / 5 * d.rf) -
        ((θa - θ 0) * (|θa| + |θ 0|) + (θ nb - θR1) * (|θ nb| + |θR1|) +
          (θR1 + θb) * (|θR1| + |θb|)) * d.rf := by
    have b1 := mul_le_mul_of_nonneg_right hbr h.rf0
    have b2 := mul_le_mul_of_nonneg_right wa1 h.Y00
    have b3 := mul_le_mul_of_nonneg_right w11 h.Y10
    have b4 := mul_le_mul_of_nonneg_right w21 h.rf0
    have b5 : 0 ≤ p * d.Y0 := mul_nonneg hp.le h.Y00
    have b6 : 0 ≤ p * d.rf := mul_nonneg hp.le h.rf0
    rw [hE]
    linarith
  have hturn := h.turn
  have hjoin := h.join
  have hroof : d.roofLow θa θR1 θb θ φ nc nb (12 / 5) ε A e u v =
      (θa - θ 0) / 2 * d.Y0 + (θ nb - θR1) / 2 * d.Y1 + (θR1 + θb) / 2 * (12 / 5 * d.rf) -
        ((θa - θ 0) * (|θa| + |θ 0|) + (θ nb - θR1) * (|θ nb| + |θR1|) +
          (θR1 + θb) * (|θR1| + |θb|)) * d.rf +
        ∑ j ∈ Finset.range nb, Dsp.blkLow θ φ nc ε d.rf A e u v j := rfl
  rw [hroof] at hW
  have hEloss : (θ 0 - θ nb) * ((Ce + 1) * E) ≤ p / 100 * E := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hturn hE0
  have hpp : 13 * p * p * d.rf ≤ p / 100 * E := by
    have h13 : 13 * p ≤ 1 / 100 := by linarith [h.p1]
    have c1 := mul_le_mul_of_nonneg_right h13 (mul_nonneg hp.le h.rf0)
    have c2 : p * d.rf ≤ p * E := mul_le_mul_of_nonneg_left (by rw [hE]; linarith [h.Y00, h.Y10]) hp.le
    nlinarith
  have hTp : 0 ≤ ∑ j ∈ Finset.range nb, (if nc ≤ j then Tp j else 0) := by
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_range] at hj
    split_ifs with hc
    · exact (h.tip j hj hc).1
    · exact le_rfl
  have hε := h.ε0
  have key : ε * (cD / 2 * (∑ j ∈ Finset.range nb, if nc ≤ j then Tp j else 0) +
      8 * ∑ j ∈ Finset.range nc,
        (u j * (cos (φ j - θ j) - 1) + v j * (cos (φ j - θ (j + 1)) - 1))) ≤ ε * (8 * ρG) := by
    have hj' := mul_le_mul_of_nonneg_left hjoin hε.le
    have hpE : 0 ≤ p * E := mul_nonneg hp.le hE0
    linarith
  exact le_of_mul_le_mul_left key hε

end

end Hull.Per
