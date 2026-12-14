import Per.SysRes
import Per.Exact

/-!
# From the accounting to the core

The accounting against the budget (`acct_budget`) gives, for every choice of split directions on
the arcs of the cuts,

  `c_D/2 · ∑_{tests} T⁺ + 8 ∑_p (u_p (cos(φ_p − α_p) − 1) + v_p (cos(φ_p − β_p) − 1)) ≤ 8 ρ G₀`.

With `R = Rsum` (the sum of the positive parts of all tests at the read core signals `U`, the bit
tests carrying the plug bonuses), the rows of `Σ'` (`rows_le`), the halving chains (`halv_err`
with `halvX_le`) and this inequality are the hypotheses of `exact` with `K = c_D/16` and
`ρ = 2^{-k}`; so the core is a yes-instance (`exact_of_acct`). `sum_tests` rewrites the sum over the
blocks of the roof, the tests following the `nc` cuts, as `Rsum`.
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand Real

noncomputable section

namespace Sys

variable {C : Instance} {k : ℕ}

/-- The blocks after the cuts carry the tests in order. -/
theorem sum_tests (bon U : ℕ → ℝ) {nc nb : ℕ} (hnb : nb = nc + (tests C k).length)
    {Tp : ℕ → ℝ} (hT : ∀ j, nc ≤ j → j < nb → Tp j = tpos C k bon U (j - nc)) :
    (∑ j ∈ Finset.range nb, if nc ≤ j then Tp j else 0) = Rsum C k bon U := by
  subst hnb
  rw [Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range nc, (if nc ≤ j then Tp j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
  rw [h1, zero_add]
  unfold Rsum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [if_pos (by omega), hT _ (by omega) (by omega), Nat.add_sub_cancel_left]

/-- **Exactness from the accounting.** -/
theorem exact_of_acct (hC : WF C) {σ : ℚ} (hσ : ∀ o ∈ C.2.1, o.2.2 = σ) {B : ℕ → Bool}
    {bon U : ℕ → ℝ} (hB : BitBon C B bon) (hb : ∀ i, 2 * nB C ≤ i → bon i = 0) {ρ θ₀ cD : ℝ}
    (hρ : ρ = (1 / 2) ^ k) (hP : ExactPar C ρ θ₀ (cD / 16)) {α β : ℕ → ℝ}
    (hab : ∀ p < nO C, cos (α p - β p) = ec σ)
    (hαβ : ∀ p < nO C, β p ≤ α p ∧ α p - β p ≤ θ₀)
    (hacc : ∀ φ : ℕ → ℝ, (∀ p < nO C, φ p ∈ Set.Icc (β p) (α p)) →
      cD / 2 * Rsum C k bon U + 8 * ∑ p ∈ Finset.range (nO C),
        (U (hX C k p k) * (cos (φ p - α p) - 1) + U (hY C k p k) * (cos (φ p - β p) - 1)) ≤
        8 * (ρ * C.2.2)) :
    yes C := by
  have hb' : ∀ i, 2 * nB C ≤ i → i < 2 * nB C + nOrd C k → bon i = 0 := fun i h _ => hb i h
  refine exact hC hσ (Rsum_nonneg bon U) (fun r hr => rows_le bon U hB hb' hr) hP
    (u := fun p => U (hX C k p k)) (v := fun p => U (hY C k p k)) (fun p hp => ?_)
    (fun p hp => ?_) hab hαβ fun φ hφ => ?_
  · have := halv_err (h := fun i => U (hX C k p i)) (Rsum_nonneg bon U) k
      fun i hi => halvX_le bon U hb' hp hi
    rw [hρ]; simpa [hX] using this
  · have := halv_err (h := fun i => U (hY C k p i)) (Rsum_nonneg bon U) k
      fun i hi => halvY_le bon U hb' hp hi
    rw [hρ]; simpa [hY] using this
  · have := hacc φ hφ
    have e : ∀ p ∈ Finset.range (nO C),
        (cos (φ p - α p) - 1) * U (hX C k p k) + (cos (φ p - β p) - 1) * U (hY C k p k) =
          U (hX C k p k) * (cos (φ p - α p) - 1) + U (hY C k p k) * (cos (φ p - β p) - 1) :=
      fun p _ => by ring
    rw [Finset.sum_congr rfl e]
    linarith

end Sys

end

end Hull.Per
