import ALS

/-!
# The core of the perimeter reduction

The perimeter reduction `ALS → problem .translation .perimeter .convex` is split at an intermediate
problem, the *core* (`research/perimeter-core/README.md`, 🟡). The algebraic half `ALS → core`
normalizes the linear system and turns the lengths into *clip increments*; the geometric half
`core → pieces` only sees tests in normal form, bits, output pairs and their angles.

A core instance has real variables `z k ∈ [-1, 1]`, bits `β j`, a list of linear *tests*
`∑ (c/2) w + c₀/2 ≤ 0`, a list of *outputs* `(X, Y, σ)` and a rational threshold `G₀`. It asks for
a solution of the tests with

  `∑ clip σ (z X) (z Y) ≤ G₀`,  `clip σ X Y = ‖X e₀ + Y e(σ)‖ - X - Y`,

where `e₀ = (1, 0)` and `e(σ) = (cos θ, sin θ)` with `θ = -4 arctan σ` (a rational unit vector).
The clip increment is the change of perimeter when the corner between two roof edges of directions
`e₀` and `e(σ)` is cut by the vector `X e₀ + Y e(σ)`; it depends only on the angle, which is why the
core carries one rational `σ` per output.

The *normal form* (`WF`) bounds the tests: at most four terms on distinct variables, coefficients
in `{±1/2, ±1, ±2}`, constants at most `2`, angles in `(0, 1/10]`, and both coordinates of each
output nonnegative by a test. Coefficients and constants are stored in half units.
-/

namespace Hull.Core

/-- A variable of a test: a real variable or a bit. -/
inductive Var
  | re (k : ℕ)
  | bit (j : ℕ)
  deriving DecidableEq

/-- A test `∑ (c/2) w + c₀/2 ≤ 0`: the terms `(w, c)` and the constant `c₀`, in half units. -/
abbrev Test := List (Var × ℤ) × ℤ

/-- An output pair: the real variables read as `X` and `Y`, and the angle `σ`. -/
abbrev Out := ℕ × ℕ × ℚ

/-- The tests, the outputs and the threshold `G₀`. -/
abbrev Instance := List Test × List Out × ℚ

/-- The cosine of the second direction `e(σ)`, the angle being `-4 arctan σ`. -/
def ec (σ : ℚ) : ℚ := ((1 - σ ^ 2) ^ 2 - 4 * σ ^ 2) / (1 + σ ^ 2) ^ 2

/-- The sine of the second direction `e(σ)`. -/
def es (σ : ℚ) : ℚ := -(4 * σ * (1 - σ ^ 2)) / (1 + σ ^ 2) ^ 2

/-- The clip increment `‖X e₀ + Y e(σ)‖ - X - Y`. -/
noncomputable def clip (σ : ℚ) (X Y : ℝ) : ℝ :=
  Real.sqrt ((X + Y * (ec σ : ℝ)) ^ 2 + (Y * (es σ : ℝ)) ^ 2) - X - Y

/-- The value of a variable. -/
def val (z : ℕ → ℝ) (β : ℕ → Bool) : Var → ℝ
  | .re k => z k
  | .bit j => if β j then 1 else 0

/-- The left-hand side of a test. -/
noncomputable def evalT (T : Test) (z : ℕ → ℝ) (β : ℕ → Bool) : ℝ :=
  (T.1.map fun t => ((t.2 : ℝ) / 2) * val z β t.1).sum + (T.2 : ℝ) / 2

/-- The sum of the clip increments of the outputs. -/
noncomputable def clipSum (O : List Out) (z : ℕ → ℝ) : ℝ :=
  (O.map fun o => clip o.2.2 (z o.1) (z o.2.1)).sum

/-- `z, β` solve the core: the tests hold and the clip increments add up to at most `G₀`. -/
def Holds (I : Instance) (z : ℕ → ℝ) (β : ℕ → Bool) : Prop :=
  (∀ T ∈ I.1, evalT T z β ≤ 0) ∧ clipSum I.2.1 z ≤ I.2.2

/-- The core question. -/
def yes (I : Instance) : Prop :=
  ∃ z : ℕ → ℝ, (∀ k, |z k| ≤ 1) ∧ ∃ β : ℕ → Bool, Holds I z β

/-- The allowed coefficients `{±1/2, ±1, ±2}`, in half units. -/
def okCoef (c : ℤ) : Prop := c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2 ∨ c = 4 ∨ c = -4

/-- A test in normal form. -/
def okTest (T : Test) : Prop :=
  T.1.length ≤ 4 ∧ (T.1.map Prod.fst).Nodup ∧ (∀ t ∈ T.1, okCoef t.2) ∧ |T.2| ≤ 4

/-- **The normal form.** Tests in normal form, angles in `(0, 1/10]`, nonnegative outputs, and
`|G₀| ≤ 2`. -/
def WF (I : Instance) : Prop :=
  (∀ T ∈ I.1, okTest T) ∧
    (∀ o ∈ I.2.1, 0 < o.2.2 ∧ o.2.2 ≤ 1 / 10 ∧
      ([(Var.re o.1, -2)], 0) ∈ I.1 ∧ ([(Var.re o.2.1, -2)], 0) ∈ I.1) ∧
    |I.2.2| ≤ 2

/-! ## The second direction is a unit vector -/

theorem ec_sq_add_es_sq (σ : ℚ) : ec σ ^ 2 + es σ ^ 2 = 1 := by
  have h : (1 + σ ^ 2) ^ 2 ≠ 0 := by positivity
  unfold ec es
  field_simp
  ring

theorem clip_of_nonneg_le {σ : ℚ} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : clip σ X Y ≤ 0 := by
  have hu : ((ec σ : ℝ)) ^ 2 + ((es σ : ℝ)) ^ 2 = 1 := by exact_mod_cast ec_sq_add_es_sq σ
  have hc : (ec σ : ℝ) ≤ 1 := by nlinarith [sq_nonneg ((es σ : ℝ))]
  unfold clip
  have hs : Real.sqrt ((X + Y * (ec σ : ℝ)) ^ 2 + (Y * (es σ : ℝ)) ^ 2) ≤ X + Y := by
    rw [Real.sqrt_le_left (by linarith)]
    have e : (X + Y * (ec σ : ℝ)) ^ 2 + (Y * (es σ : ℝ)) ^ 2 =
        X ^ 2 + 2 * X * Y * (ec σ : ℝ) + Y ^ 2 * ((ec σ : ℝ) ^ 2 + (es σ : ℝ) ^ 2) := by ring
    rw [e, hu]
    nlinarith [mul_nonneg (mul_nonneg hX hY) (sub_nonneg.2 hc)]
  linarith

/-- The clip increment is positively homogeneous. -/
theorem clip_smul (σ : ℚ) {μ : ℝ} (hμ : 0 ≤ μ) (X Y : ℝ) :
    clip σ (μ * X) (μ * Y) = μ * clip σ X Y := by
  unfold clip
  have e : (μ * X + μ * Y * (ec σ : ℝ)) ^ 2 + (μ * Y * (es σ : ℝ)) ^ 2 =
      μ ^ 2 * ((X + Y * (ec σ : ℝ)) ^ 2 + (Y * (es σ : ℝ)) ^ 2) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ]
  ring

end Hull.Core
