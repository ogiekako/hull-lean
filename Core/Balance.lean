import Core.Narrow

/-!
# One term of an affine length sum as a clip, and the balancing cut (steps (A2)–(A3))

`term_cone`: a planar vector `w` is, after a quarter turn and `n` narrowing rotations chosen by bits,
equal to `(cosH σ (x + y), sinH σ (x - y))` with `x, y ≥ 0`, as soon as `tau n ≤ σ`. Conversely,
for every choice of the bits and every `x, y` satisfying these linear equations, the length of `w`
is the length of `x e(0) + y e(-σ)`; hence `clip σ (μ x) (μ y) = μ (‖w‖ - x - y)`.

`balance`: one extra cut with equal sides `X₀ = (2h - S)/(4h + 4)`, where `S` is the sum of all
`x + y`, cancels the linear terms. With `μ = kap σ₀ / (4h + 4)`,
`Σᵢ clip σᵢ (μ xᵢ) (μ yᵢ) + clip σ₀ X₀ X₀ = μ (Σᵢ ‖wᵢ‖ - 2h)`.
-/

namespace Hull.Core

open Finset

noncomputable def len (w : ℝ × ℝ) : ℝ := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)

/-- The linear equations of one term: the rotated vector has cone coordinates `x, y`. -/
def ConeEq (σ : ℝ) (q : ℕ) (l : List Bool) (w : ℝ × ℝ) (x y : ℝ) : Prop :=
  chain 0 l (quarterTurn q w) = (cosH σ * (x + y), sinH σ * (x - y))

theorem term_exists {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {n : ℕ} (hn : tau n ≤ σ) (w : ℝ × ℝ) :
    ∃ q < 4, ∃ l : List Bool, l.length = n ∧ ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ ConeEq σ q l w x y := by
  obtain ⟨q, hq, h1, h2⟩ := quarter w
  obtain ⟨l, hl, k1, k2⟩ := chain_exists 0 n (quarterTurn q w) h1 (by simpa [tau] using h2)
  have k2' : |(chain 0 l (quarterTurn q w)).2| ≤ σ * (chain 0 l (quarterTurn q w)).1 :=
    k2.trans (mul_le_mul_of_nonneg_right (by simpa using hn) k1)
  obtain ⟨x, y, hx, hy, ha, hb⟩ := cone_coords hσ hσ1 k1 k2'
  exact ⟨q, hq, l, hl, x, y, hx, hy, Prod.ext ha hb⟩

theorem term_len {σ : ℝ} {q : ℕ} {l : List Bool} {w : ℝ × ℝ} {x y : ℝ}
    (h : ConeEq σ q l w x y) : len w = Real.sqrt (x ^ 2 + y ^ 2 + 2 * gam σ * x * y) := by
  unfold len
  rw [← quarterTurn_sq q w, ← chain_sq 0 l, h, ← cone_sq]

theorem term_clip {σ : ℝ} {q : ℕ} {l : List Bool} {w : ℝ × ℝ} {x y : ℝ}
    (h : ConeEq σ q l w x y) {μ : ℝ} (hμ : 0 ≤ μ) :
    clip σ (μ * x) (μ * y) = μ * (len w - x - y) := by
  rw [clip_smul σ hμ, clip, ← term_len h]

/-- The sum of the cone coordinates is at most `2 ‖w‖` when the half-angle is at most `π/6`
(`σ ≤ 1/4` gives `cosH σ ≥ 1/2`). -/
theorem term_sum_le {σ : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) {q : ℕ} {l : List Bool}
    {w : ℝ × ℝ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ConeEq σ q l w x y) :
    x + y ≤ 2 * len w := by
  have hC : 1 / 2 ≤ cosH σ := by
    unfold cosH
    rw [le_div_iff₀ (one_add_sq_pos σ)]
    nlinarith
  have e1 : (chain 0 l (quarterTurn q w)).1 = cosH σ * (x + y) := congrArg Prod.fst h
  have hl : |(chain 0 l (quarterTurn q w)).1| ≤ len w := by
    unfold len
    rw [← quarterTurn_sq q w, ← chain_sq 0 l]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (chain 0 l (quarterTurn q w)).2])
  rw [e1, abs_of_nonneg (by nlinarith)] at hl
  nlinarith

/-- The balancing identity. -/
theorem balance {h : ℕ} (σ : Fin h → ℝ) (x y nrm : Fin h → ℝ) {σ₀ μ : ℝ}
    (hσ₀ : |σ₀| ≤ 1) (hdef : μ = kap σ₀ / (4 * h + 4))
    (hterm : ∀ i, clip (σ i) (μ * x i) (μ * y i) = μ * (nrm i - x i - y i))
    (hS : ∑ i, (x i + y i) ≤ 2 * h) :
    ∑ i, clip (σ i) (μ * x i) (μ * y i)
        + clip σ₀ ((2 * h - ∑ i, (x i + y i)) / (4 * h + 4))
            ((2 * h - ∑ i, (x i + y i)) / (4 * h + 4))
      = μ * (∑ i, nrm i - 2 * h) := by
  have hpos : (0 : ℝ) < 4 * h + 4 := by positivity
  rw [clip_diag hσ₀ (div_nonneg (by linarith) hpos.le)]
  simp only [hterm]
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, hdef]
  field_simp
  ring

end Hull.Core

#print axioms Hull.Core.balance
