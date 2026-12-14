-- Vendored from RBarish-UTokyo/ArtGalleryProblem-ExistsR-Lean4 (commit 7bfe29c), adapted to Lean v4.32.2. See ArtGallery/README.md.
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Specification of ETR and ETR-INV (trimmed)

The definitions of `ETR.Term`, `ETR.Formula` and `ETRINV.Constraint` from `ArtGallery/Spec.lean` of
RBarish-UTokyo/ArtGalleryProblem-ExistsR-Lean4. The machine model, the binary codes, the languages
and the polygon definitions are omitted: only the mathematical core of ETR → ETR-INV is vendored.
-/

namespace ArtGallery

namespace ETR

/-- Terms of the first-order language of ordered rings: the variable `x i`, the constants
`0` and `1`, and the operations `+`, `−`, `·`. -/
inductive Term where
  | var (index : ℕ)
  | zero
  | one
  | add (s t : Term)
  | sub (s t : Term)
  | mul (s t : Term)

/-- Quantifier-free formulas: the atomic relations `=`, `<`, `≤` between terms, closed under
`¬`, `∧`, `∨`. -/
inductive Formula where
  | eq (s t : Term)
  | lt (s t : Term)
  | le (s t : Term)
  | not (φ : Formula)
  | and (φ ψ : Formula)
  | or (φ ψ : Formula)

/-- The value of a term under the assignment `x` of real numbers to the variables. -/
def Term.eval (x : ℕ → ℝ) : Term → ℝ
  | .var i => x i
  | .zero => 0
  | .one => 1
  | .add s t => s.eval x + t.eval x
  | .sub s t => s.eval x - t.eval x
  | .mul s t => s.eval x * t.eval x

/-- The formula holds under the assignment `x`. -/
def Formula.Holds (x : ℕ → ℝ) : Formula → Prop
  | .eq s t => s.eval x = t.eval x
  | .lt s t => s.eval x < t.eval x
  | .le s t => s.eval x ≤ t.eval x
  | .not φ => ¬ φ.Holds x
  | .and φ ψ => φ.Holds x ∧ ψ.Holds x
  | .or φ ψ => φ.Holds x ∨ ψ.Holds x

/-- The existential sentence `∃ x₀ x₁ …, φ` is true: some real assignment satisfies `φ`. -/
def Formula.Satisfiable (φ : Formula) : Prop := ∃ x : ℕ → ℝ, φ.Holds x

/-- Every variable of the term has index less than `n`. -/
def Term.VarsLt (n : ℕ) : Term → Prop
  | .var i => i < n
  | .zero => True
  | .one => True
  | .add s t => s.VarsLt n ∧ t.VarsLt n
  | .sub s t => s.VarsLt n ∧ t.VarsLt n
  | .mul s t => s.VarsLt n ∧ t.VarsLt n

/-- Every variable of the formula has index less than `n`. -/
def Formula.VarsLt (n : ℕ) : Formula → Prop
  | .eq s t => s.VarsLt n ∧ t.VarsLt n
  | .lt s t => s.VarsLt n ∧ t.VarsLt n
  | .le s t => s.VarsLt n ∧ t.VarsLt n
  | .not φ => φ.VarsLt n
  | .and φ ψ => φ.VarsLt n ∧ ψ.VarsLt n
  | .or φ ψ => φ.VarsLt n ∧ ψ.VarsLt n

end ETR

namespace ETRINV

/-- An equation of ETR-INV: `x = 1`, `x + y = z` or `x · y = 1`, on the variables `x i`. -/
inductive Constraint where
  | one (x : ℕ)
  | add (x y z : ℕ)
  | inv (x y : ℕ)

/-- The equation holds under the assignment `v`. -/
def Constraint.Holds (v : ℕ → ℝ) : Constraint → Prop
  | .one x => v x = 1
  | .add x y z => v x + v y = v z
  | .inv x y => v x * v y = 1

/-- Every variable of the equation has index less than `n`. -/
def Constraint.VarsLt (n : ℕ) : Constraint → Prop
  | .one x => x < n
  | .add x y z => x < n ∧ y < n ∧ z < n
  | .inv x y => x < n ∧ y < n

/-- An instance (a list of equations) has a solution with every variable in `[1/2, 2]`. -/
def Satisfiable (Φ : List Constraint) : Prop :=
  ∃ v : ℕ → ℝ, (∀ i, 1 / 2 ≤ v i ∧ v i ≤ 2) ∧ ∀ c ∈ Φ, c.Holds v

end ETRINV

end ArtGallery
