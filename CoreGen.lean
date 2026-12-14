import CoreCone

/-!
# General cores with rational coefficients

A *general core* (`Gen`) has the same variables, outputs and threshold as a core, but its tests are
arbitrary linear forms `∑ c w + c₀ ≤ 0` with rational coefficients (in whole units, not half units)
and no bound on the number of terms. The translation of `ALS` produces a general core
(`CoreALS.lean`); the compiler `nf` (`CoreNF.lean`) puts it into the normal form `Core.WF`.
-/

namespace Hull.Core

/-- A linear form `∑ c w + c₀` with rational coefficients. -/
abbrev Lin := List (Var × ℚ) × ℚ

/-- The value of a linear form. -/
noncomputable def evalL (f : Lin) (z : ℕ → ℝ) (β : ℕ → Bool) : ℝ :=
  (f.1.map fun t => (t.2 : ℝ) * val z β t.1).sum + (f.2 : ℝ)

/-- A general core: tests `f ≤ 0`, outputs and the threshold. -/
abbrev Gen := List Lin × List Out × ℚ

namespace Gen

/-- `z, β` solve the general core. -/
def Holds (G : Gen) (z : ℕ → ℝ) (β : ℕ → Bool) : Prop :=
  (∀ T ∈ G.1, evalL T z β ≤ 0) ∧ clipSum G.2.1 z ≤ G.2.2

/-- The question of a general core. -/
def yes (G : Gen) : Prop :=
  ∃ z : ℕ → ℝ, (∀ k, |z k| ≤ 1) ∧ ∃ β : ℕ → Bool, Holds G z β

end Gen

namespace Lin

/-- The sum of two linear forms. -/
def add (f g : Lin) : Lin := (f.1 ++ g.1, f.2 + g.2)

/-- A rational multiple of a linear form. -/
def smul (q : ℚ) (f : Lin) : Lin := (f.1.map fun t => (t.1, q * t.2), q * f.2)

/-- The sum of a list of linear forms. -/
def sum (l : List Lin) : Lin := l.foldr add ([], 0)

/-- The two tests of the equation `f = 0`. -/
def eqs (f : Lin) : List Lin := [f, smul (-1) f]

theorem eval_add (f g : Lin) (z : ℕ → ℝ) (β : ℕ → Bool) :
    evalL (add f g) z β = evalL f z β + evalL g z β := by
  simp only [evalL, add, List.map_append, List.sum_append, Rat.cast_add]
  ring

theorem eval_smul (q : ℚ) (f : Lin) (z : ℕ → ℝ) (β : ℕ → Bool) :
    evalL (smul q f) z β = q * evalL f z β := by
  simp only [evalL, smul, List.map_map, Function.comp_def, Rat.cast_mul, mul_assoc,
    List.sum_map_mul_left]
  ring

theorem eval_sum (l : List Lin) (z : ℕ → ℝ) (β : ℕ → Bool) :
    evalL (sum l) z β = (l.map fun f => evalL f z β).sum := by
  induction l with
  | nil => simp [sum, evalL]
  | cons f l ih =>
    simp only [sum, List.foldr_cons] at ih ⊢
    rw [eval_add, ih, List.map_cons, List.sum_cons]

theorem eqs_iff (f : Lin) (z : ℕ → ℝ) (β : ℕ → Bool) :
    (∀ T ∈ eqs f, evalL T z β ≤ 0) ↔ evalL f z β = 0 := by
  simp only [eqs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    eval_smul]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; rw [h]; norm_num

end Lin

end Hull.Core
