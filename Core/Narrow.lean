import Core.Alg

/-!
# Narrow cones by rational rotations chosen by bits (step (A2) of the perimeter core)

A planar vector is moved into a cone of small half-width by a sequence of rational rotations, each
chosen by one bit. No length and no angle is computed: the rotations are the rational matrices
with half-angle tangent `u`, and the cone after `k` steps is given by the slope bound
`τ k = (3/4)^k`. All rotations preserve the squared length, whatever the bits.

* `rot u` rotates counterclockwise by `2 arctan u`; `rot_sq` it preserves `a² + b²`.
* `quarter`: one of the four quarter turns gives `0 ≤ a` and `|b| ≤ a`.
* `step`: from slope bound `τ ≤ 1`, one of `rot (± τ/4)` gives slope bound `3τ/4`.
* `chain_exists`, `chain_sq`: `k` steps reach `τ k`, and every choice preserves length.
-/

namespace Hull.Core

/-- Rotation by `2 arctan u`, as a rational map. -/
noncomputable def rot (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (((1 - u ^ 2) * p.1 - 2 * u * p.2) / (1 + u ^ 2), (2 * u * p.1 + (1 - u ^ 2) * p.2) / (1 + u ^ 2))

/-- Quarter turns: `q` times by `π/2`. -/
def quarterTurn : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | n + 1, p => quarterTurn n (-p.2, p.1)

lemma rot_sq (u : ℝ) (p : ℝ × ℝ) : (rot u p).1 ^ 2 + (rot u p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  have h := one_add_sq_pos u
  unfold rot
  field_simp
  ring

lemma quarterTurn_sq (n : ℕ) (p : ℝ × ℝ) :
    (quarterTurn n p).1 ^ 2 + (quarterTurn n p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [quarterTurn]; rw [ih]; ring

/-- Some quarter turn puts the vector in the cone `|b| ≤ a`. -/
theorem quarter (p : ℝ × ℝ) : ∃ n < 4, 0 ≤ (quarterTurn n p).1 ∧
    |(quarterTurn n p).2| ≤ (quarterTurn n p).1 := by
  obtain ⟨a, b⟩ := p
  rcases le_or_gt |b| a with h | h
  · exact ⟨0, by norm_num, (abs_nonneg b).trans h, h⟩
  rcases le_or_gt |a| (-b) with h' | h'
  · refine ⟨1, by norm_num, ?_⟩
    simp only [quarterTurn]
    exact ⟨(abs_nonneg a).trans h', h'⟩
  rcases le_or_gt |b| (-a) with h'' | h''
  · refine ⟨2, by norm_num, ?_⟩
    simp only [quarterTurn, abs_neg]
    exact ⟨(abs_nonneg b).trans h'', h''⟩
  · refine ⟨3, by norm_num, ?_⟩
    simp only [quarterTurn, abs_neg]
    refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      linarith

/-- One narrowing step. -/
theorem step {τ a b : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (ha : 0 ≤ a) (hb : |b| ≤ τ * a) :
    ∃ s : Bool, let q := rot (if s then τ / 4 else -(τ / 4)) (a, b);
      0 ≤ q.1 ∧ |q.2| ≤ 3 * τ / 4 * q.1 := by
  have hu : 0 < 1 + (τ / 4) ^ 2 := one_add_sq_pos _
  rcases le_total 0 b with h | h
  · refine ⟨false, ?_⟩
    simp only [rot, Bool.false_eq_true, ↓reduceIte, even_two, Even.neg_pow]
    have hb' : b ≤ τ * a := (le_abs_self b).trans hb
    constructor
    · apply div_nonneg _ hu.le; nlinarith
    · rw [abs_div, abs_of_pos hu, show ∀ x : ℝ, 3 * τ / 4 * (x / (1 + (τ / 4) ^ 2))
          = (3 * τ / 4 * x) / (1 + (τ / 4) ^ 2) from fun x => by ring,
        div_le_div_iff_of_pos_right hu, abs_le]
      constructor <;> nlinarith [mul_nonneg hτ.le ha, mul_nonneg hτ.le h, mul_nonneg (mul_nonneg hτ.le hτ.le) ha]
  · refine ⟨true, ?_⟩
    simp only [rot, ↓reduceIte]
    have hb' : -b ≤ τ * a := (neg_le_abs b).trans hb
    constructor
    · apply div_nonneg _ hu.le; nlinarith
    · rw [abs_div, abs_of_pos hu, show ∀ x : ℝ, 3 * τ / 4 * (x / (1 + (τ / 4) ^ 2))
          = (3 * τ / 4 * x) / (1 + (τ / 4) ^ 2) from fun x => by ring,
        div_le_div_iff_of_pos_right hu, abs_le]
      constructor <;> nlinarith [mul_nonneg hτ.le ha, mul_nonneg hτ.le (neg_nonneg.mpr h), mul_nonneg (mul_nonneg hτ.le hτ.le) ha]

/-- The slope bound after `k` steps. -/
noncomputable def tau (k : ℕ) : ℝ := (3 / 4 : ℝ) ^ k

/-- Apply the narrowing rotations of steps `k, k+1, …` chosen by the bits. -/
noncomputable def chain : ℕ → List Bool → ℝ × ℝ → ℝ × ℝ
  | _, [], p => p
  | k, s :: l, p => chain (k + 1) l (rot (if s then tau k / 4 else -(tau k / 4)) p)

lemma chain_sq (k : ℕ) (l : List Bool) (p : ℝ × ℝ) :
    (chain k l p).1 ^ 2 + (chain k l p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  induction l generalizing k p with
  | nil => rfl
  | cons s l ih => simp only [chain]; rw [ih, rot_sq]

lemma tau_pos (k : ℕ) : 0 < tau k := by unfold tau; positivity
lemma tau_le_one (k : ℕ) : tau k ≤ 1 := by unfold tau; exact pow_le_one₀ (by norm_num) (by norm_num)
lemma tau_succ (k : ℕ) : tau (k + 1) = 3 * tau k / 4 := by unfold tau; rw [pow_succ]; ring

theorem chain_exists (k n : ℕ) (p : ℝ × ℝ) (ha : 0 ≤ p.1) (hb : |p.2| ≤ tau k * p.1) :
    ∃ l : List Bool, l.length = n ∧ 0 ≤ (chain k l p).1 ∧
      |(chain k l p).2| ≤ tau (k + n) * (chain k l p).1 := by
  induction n generalizing k p with
  | zero => exact ⟨[], rfl, ha, by simpa [chain] using hb⟩
  | succ n ih =>
    obtain ⟨s, hs1, hs2⟩ := step (tau_pos k) (tau_le_one k) ha hb
    rw [← tau_succ] at hs2
    obtain ⟨l, hl, h1, h2⟩ := ih (k + 1) _ hs1 hs2
    exact ⟨s :: l, by simp [hl], h1, by simpa [chain, Nat.add_right_comm, Nat.add_assoc] using h2⟩

/-- Some `n` with `tau n ≤ δ`, for `0 < δ`; the paper takes the least one, `O(log (1/δ))`. -/
lemma exists_tau_le {δ : ℝ} (hδ : 0 < δ) : ∃ n, tau n ≤ δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (3 / 4 : ℝ) < 1)
  exact ⟨n, hn.le⟩

end Hull.Core

#print axioms Hull.Core.chain_exists
