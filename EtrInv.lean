import ALSClassification
open ConnLean

/-!
# ETR-INV as the starting point of the area reduction

`ETR-INV` (Abrahamsen–Adamaszek–Miltzow, *The art gallery problem is ∃ℝ-complete*,
arXiv:1704.06969, §3) asks for reals in `[1/2, 2]` satisfying constraints of the forms
`x = 1`, `x + y = z` and `x · y = 1`. Its `∃ℝ`-hardness is used as an external theorem:
the published proof bounds solutions of semialgebraic sets (Schaefer–Štefankovič,
Corollary 9 there), which is not formalized here. Unused variable indices are unconstrained
apart from the range, as in the original definition with variables `x₀, x₁, …`.
-/

namespace Hull

/-- A constraint of `ETR-INV` on variables indexed by `ℕ`. -/
inductive InvConstraint
  | one (i : ℕ)
  | add (i j k : ℕ)
  | inv (i j : ℕ)

namespace InvConstraint

def Holds (x : ℕ → ℝ) : InvConstraint → Prop
  | one i => x i = 1
  | add i j k => x i + x j = x k
  | inv i j => x i * x j = 1

/-- Tag and indices, with unused indices `0`. -/
def tuple : InvConstraint → ℕ × ℕ × ℕ × ℕ
  | one i => (0, i, 0, 0)
  | add i j k => (1, i, j, k)
  | inv i j => (2, i, j, 0)

def code (c : InvConstraint) : List Bool :=
  encProd encNat (encProd encNat (encProd encNat encNat)) c.tuple

end InvConstraint

/-- `ETR-INV`: is there an assignment in `[1/2, 2]` satisfying every constraint? -/
def etrInv : Problem :=
  ⟨List InvConstraint, encList InvConstraint.code,
    fun cs => ∃ x : ℕ → ℝ, (∀ i, 1 / 2 ≤ x i ∧ x i ≤ 2) ∧ ∀ c ∈ cs, c.Holds x⟩

/-- The classification with the starting points `ETR ≤ ETR-INV` and `ETR ≤` unit-square packing
taken as external theorems, and two reductions of this development left. -/
theorem classification_of_etrInv
    (inv_hard : Reduces etr etrInv)
    (square : Reduces etr Cuts.squarePacking)
    (area : Reduces etrInv (problem .translation .area .convex))
    (als_hard : Reduces als (problem .translation .perimeter .convex)) :
    Classification :=
  classification_of_als (inv_hard.trans area) square als_hard

end Hull

#print axioms Hull.classification_of_etrInv
