import Core

/-!
# Rational rotations and narrow cones (step A2 of Lemma A)

The rotation by the angle `2 arctan t` has the rational matrix entries `rc t = (1 - t²)/(1 + t²)`
and `rs t = 2t/(1 + t²)`. Rotations preserve lengths, which is all that the soundness of the
narrow cones uses.

For the completeness we follow the angle of a vector through a *greedy* sequence of rotations by
`± 2 arctan (3/4)^k`, always turning towards the angle `0`. Since `t ≤ 2 arctan t ≤ 2t` on `[0, 1]`,
the angle stays within `4 (3/4)^k`; after `stages σ = 3 (log₂ den σ + 3)` rotations it is within
`2 arctan σ`. A final rotation by `-2 arctan σ` (the bisector of the cone of the core) then puts the
vector into the cone spanned by `e₀` and `e(σ)`, whose angle is `-4 arctan σ`.
-/

open Real

namespace Hull.Core

/-! ## Rational rotations -/

/-- The cosine of the rotation by `2 arctan t`. -/
def rc (t : ℚ) : ℚ := (1 - t ^ 2) / (1 + t ^ 2)

/-- The sine of the rotation by `2 arctan t`. -/
def rs (t : ℚ) : ℚ := 2 * t / (1 + t ^ 2)

theorem rc_sq_add_rs_sq (t : ℚ) : rc t ^ 2 + rs t ^ 2 = 1 := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  unfold rc rs
  field_simp
  ring

theorem rc_cast_sq_add (t : ℚ) : ((rc t : ℚ) : ℝ) ^ 2 + ((rs t : ℚ) : ℝ) ^ 2 = 1 := by
  exact_mod_cast rc_sq_add_rs_sq t

theorem abs_rc_le (t : ℚ) : |((rc t : ℚ) : ℝ)| ≤ 1 := by
  have := rc_cast_sq_add t
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((rs t : ℚ) : ℝ), sq_nonneg (((rc t : ℚ) : ℝ) + 1),
    sq_nonneg (((rc t : ℚ) : ℝ) - 1)]

theorem abs_rs_le (t : ℚ) : |((rs t : ℚ) : ℝ)| ≤ 1 := by
  have := rc_cast_sq_add t
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((rc t : ℚ) : ℝ), sq_nonneg (((rs t : ℚ) : ℝ) + 1),
    sq_nonneg (((rs t : ℚ) : ℝ) - 1)]

theorem cos_two_arctan (t : ℝ) : cos (2 * arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have h : 0 < 1 + t ^ 2 := by positivity
  rw [cos_two_mul, cos_arctan, div_pow, sq_sqrt h.le]
  field_simp
  ring

theorem sin_two_arctan (t : ℝ) : sin (2 * arctan t) = 2 * t / (1 + t ^ 2) := by
  have h : 0 < 1 + t ^ 2 := by positivity
  have hp : 0 < √(1 + t ^ 2) := sqrt_pos.2 h
  rw [sin_two_mul, sin_arctan, cos_arctan]
  field_simp
  rw [sq_sqrt h.le]

theorem rc_cast (t : ℚ) : ((rc t : ℚ) : ℝ) = cos (2 * arctan t) := by
  rw [cos_two_arctan]; push_cast [rc]; rfl

theorem rs_cast (t : ℚ) : ((rs t : ℚ) : ℝ) = sin (2 * arctan t) := by
  rw [sin_two_arctan]; push_cast [rs]; rfl

/-- The second direction of the core is `e(σ) = (cos θ, sin θ)` with `θ = -4 arctan σ`. -/
theorem ec_cast (σ : ℚ) : ((ec σ : ℚ) : ℝ) = cos (-(4 * arctan σ)) := by
  have h : (0 : ℝ) < 1 + (σ : ℝ) ^ 2 := by positivity
  rw [cos_neg, show 4 * arctan (σ : ℝ) = 2 * (2 * arctan σ) by ring, cos_two_mul,
    cos_two_arctan]
  push_cast [ec]
  field_simp
  ring

theorem es_cast (σ : ℚ) : ((es σ : ℚ) : ℝ) = sin (-(4 * arctan σ)) := by
  have h : (0 : ℝ) < 1 + (σ : ℝ) ^ 2 := by positivity
  rw [sin_neg, show 4 * arctan (σ : ℝ) = 2 * (2 * arctan σ) by ring, sin_two_mul,
    sin_two_arctan, cos_two_arctan]
  push_cast [es]
  field_simp
  ring

theorem es_neg {σ : ℚ} (h0 : 0 < σ) (h1 : σ < 1) : es σ < 0 := by
  unfold es
  have : 0 < 4 * σ * (1 - σ ^ 2) := by
    have : 0 < 1 - σ ^ 2 := by nlinarith
    positivity
  have : 0 < (1 + σ ^ 2) ^ 2 := by positivity
  rw [neg_div]
  exact neg_neg_of_pos (by positivity)

theorem ec_nonneg {σ : ℚ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 10) : 0 ≤ ec σ := by
  unfold ec
  apply div_nonneg _ (by positivity)
  nlinarith

/-- Rotations preserve the squared length. -/
theorem rot_norm {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) (a b : ℝ) :
    (C * a - S * b) ^ 2 + (S * a + C * b) ^ 2 = a ^ 2 + b ^ 2 := by
  linear_combination (a ^ 2 + b ^ 2) * h

/-! ## Bounds on `arctan` -/

theorem arctan_le_self {t : ℝ} (ht : 0 ≤ t) : arctan t ≤ t := by
  have h := le_tan (arctan_nonneg.2 ht) (arctan_lt_pi_div_two t)
  rwa [tan_arctan] at h

theorem half_le_arctan {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t / 2 ≤ arctan t := by
  have hs := sin_le (arctan_nonneg.2 h0)
  rw [sin_arctan] at hs
  have hp : 0 < √(1 + t ^ 2) := sqrt_pos.2 (by positivity)
  have h2 : √(1 + t ^ 2) ≤ 2 := by
    rw [sqrt_le_left (by norm_num)]
    nlinarith
  calc t / 2 ≤ t / √(1 + t ^ 2) := div_le_div_of_nonneg_left h0 hp h2
    _ ≤ arctan t := hs

/-! ## The greedy sequence of angles -/

/-- The parameters `(3/4)^k` of the rotation stages. -/
def tq (k : ℕ) : ℚ := (3 / 4) ^ k

/-- The number of rotation stages for the angle `σ`. -/
def stages (σ : ℚ) : ℕ := 3 * (Nat.log 2 σ.den + 3)

/-- One greedy step: turn by `2 arctan t` towards the angle `0`. -/
noncomputable def gstep (t a : ℝ) : ℝ := if a < 0 then a + 2 * arctan t else a - 2 * arctan t

/-- The greedy sequence of angles, starting at `α`. -/
noncomputable def greedy (α : ℝ) : ℕ → ℝ
  | 0 => α
  | k + 1 => gstep (tq k) (greedy α k)

theorem gstep_bound {t a : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : |a| ≤ 4 * t) :
    |gstep t a| ≤ 3 * t := by
  have l := half_le_arctan h0 h1
  have u := arctan_le_self h0
  rw [abs_le] at ha ⊢
  unfold gstep
  split_ifs <;> constructor <;> linarith

theorem tq_pos (k : ℕ) : 0 < tq k := by unfold tq; positivity

theorem tq_le_one (k : ℕ) : tq k ≤ 1 := by
  unfold tq; exact pow_le_one₀ (by norm_num) (by norm_num)

theorem greedy_bound {α : ℝ} (hα : |α| ≤ 4) (k : ℕ) : |greedy α k| ≤ 4 * (tq k : ℝ) := by
  induction k with
  | zero => simpa [greedy, tq] using hα
  | succ k ih =>
    have h := gstep_bound (by exact_mod_cast (tq_pos k).le) (by exact_mod_cast tq_le_one k) ih
    have e : ((tq (k + 1) : ℚ) : ℝ) = 3 / 4 * (tq k : ℝ) := by
      push_cast [tq]; ring
    rw [greedy, e]
    linarith

theorem four_tq_stages_le {σ : ℚ} (h : 0 < σ) : 4 * tq (stages σ) ≤ σ := by
  set n := Nat.log 2 σ.den
  have hd : σ.den < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hnum : (1 : ℚ) ≤ σ.num := by exact_mod_cast Rat.num_pos.2 h
  have hσ : (1 : ℚ) / σ.den ≤ σ := by
    conv_rhs => rw [← Rat.num_div_den σ]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hdq : (σ.den : ℚ) * 4 < 2 ^ (n + 3) := by
    have : (σ.den : ℚ) < 2 ^ (n + 1) := by exact_mod_cast hd
    rw [pow_add, pow_succ] at *
    nlinarith
  have hp : tq (stages σ) ≤ (1 / 2) ^ (n + 3) := by
    unfold tq stages
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hden : (0 : ℚ) < σ.den := by exact_mod_cast σ.den_pos
  calc 4 * tq (stages σ) ≤ 4 * (1 / 2) ^ (n + 3) := by linarith
    _ = 4 / 2 ^ (n + 3) := by rw [div_pow, one_pow]; ring
    _ ≤ 1 / σ.den := by
      rw [div_le_div_iff₀ (by positivity) hden]
      linarith
    _ ≤ σ := hσ

/-- After `stages σ` greedy steps from an angle in `[-π, π]`, the angle is within
`2 arctan σ`. -/
theorem greedy_stages {σ : ℚ} (h0 : 0 < σ) (h1 : σ ≤ 1) {α : ℝ} (hα : |α| ≤ π) :
    |greedy α (stages σ)| ≤ 2 * arctan σ := by
  have hb := greedy_bound (hα.trans pi_le_four) (stages σ)
  have hq : (4 * (tq (stages σ) : ℝ)) ≤ σ := by exact_mod_cast four_tq_stages_le h0
  have ha := half_le_arctan (t := σ) (by exact_mod_cast h0.le) (by exact_mod_cast h1)
  linarith

/-! ## The greedy rotations act on vectors -/

theorem rot_plus (t : ℚ) (ρ a : ℝ) :
    ρ * cos (a + 2 * arctan t) = rc t * (ρ * cos a) - rs t * (ρ * sin a) ∧
      ρ * sin (a + 2 * arctan t) = rs t * (ρ * cos a) + rc t * (ρ * sin a) := by
  rw [rc_cast, rs_cast, cos_add, sin_add]
  constructor <;> ring

theorem rot_minus (t : ℚ) (ρ a : ℝ) :
    ρ * cos (a - 2 * arctan t) = rc t * (ρ * cos a) + rs t * (ρ * sin a) ∧
      ρ * sin (a - 2 * arctan t) = -(rs t * (ρ * cos a)) + rc t * (ρ * sin a) := by
  rw [rc_cast, rs_cast, cos_sub, sin_sub]
  constructor <;> ring

/-! ## The cone of the core -/

/-- A vector at angle `α` with `|α| ≤ 2 arctan σ`, rotated by `-2 arctan σ` to `(a, b)`, lies in the
cone spanned by `e₀` and `e(σ)`: `b ≤ 0` and `a·es - b·ec ≤ 0` (the coordinates of `(a, b)` in the
basis `e₀, e(σ)` are `(a·es - b·ec)/es` and `b/es`, and `es < 0`). -/
theorem cone_mem {σ : ℚ} (h1 : σ ≤ 1) {ρ α : ℝ} (hρ : 0 ≤ ρ)
    (hα : |α| ≤ 2 * arctan σ) :
    -(rs σ * (ρ * cos α)) + rc σ * (ρ * sin α) ≤ 0 ∧
      (rc σ * (ρ * cos α) + rs σ * (ρ * sin α)) * es σ -
        (-(rs σ * (ρ * cos α)) + rc σ * (ρ * sin α)) * ec σ ≤ 0 := by
  obtain ⟨e1, e2⟩ := rot_minus σ ρ α
  rw [← e1, ← e2, ec_cast, es_cast]
  have hA : arctan (σ : ℝ) ≤ π / 4 := by
    rw [← arctan_one]
    exact arctan_le_arctan_iff.2 (by exact_mod_cast h1)
  rw [abs_le] at hα
  constructor
  · have := sin_nonpos_of_nonpos_of_neg_pi_le (x := α - 2 * arctan σ) (by linarith)
      (by linarith)
    nlinarith
  · have e : ρ * cos (α - 2 * arctan σ) * sin (-(4 * arctan σ)) -
        ρ * sin (α - 2 * arctan σ) * cos (-(4 * arctan σ)) =
        ρ * sin (-(4 * arctan (σ : ℝ)) - (α - 2 * arctan σ)) := by
      rw [sin_sub (-(4 * arctan (σ : ℝ)))]; ring
    rw [e]
    have := sin_nonpos_of_nonpos_of_neg_pi_le (x := -(4 * arctan (σ : ℝ)) - (α - 2 * arctan σ))
      (by linarith) (by linarith)
    nlinarith

end Hull.Core
