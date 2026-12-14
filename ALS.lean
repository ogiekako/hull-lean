import Classification
open ConnLean

/-!
# Affine length sums with bits (the problem `ALS` of the length section)

An instance is a list of linear equations and of weak inequalities in real variables `x` bounded
by one in absolute value and Boolean variables `b`, a list of affine maps into the plane, and a
threshold. It asks whether some `x, b` satisfy the system and the sum of the Euclidean lengths of
the affine images is at most the threshold. All data are integers (rational data reduce to this by
clearing denominators, scaling the maps and the threshold together). Variables are indexed by
natural numbers and linear forms are sparse, so unused indices are free.
-/

namespace Hull.ALS

/-- A linear form: real terms, bit terms and a constant. -/
abbrev Form := List (ℕ × ℤ) × List (ℕ × ℤ) × ℤ

def sumTerms (l : List (ℕ × ℤ)) (v : ℕ → ℝ) : ℝ := (l.map fun t => (t.2 : ℝ) * v t.1).sum

def bitVal (b : ℕ → Bool) (i : ℕ) : ℝ := if b i then 1 else 0

def eval (f : Form) (x : ℕ → ℝ) (b : ℕ → Bool) : ℝ :=
  sumTerms f.1 x + sumTerms f.2.1 (bitVal b) + f.2.2

/-- Equations `= 0`, inequalities `≤ 0`, affine maps into the plane, and the threshold. -/
abbrev Instance := List Form × List Form × List (Form × Form) × ℤ

noncomputable def length2 (u v : ℝ) : ℝ := Real.sqrt (u ^ 2 + v ^ 2)

def Holds (I : Instance) (x : ℕ → ℝ) (b : ℕ → Bool) : Prop :=
  (∀ f ∈ I.1, eval f x b = 0) ∧ (∀ f ∈ I.2.1, eval f x b ≤ 0) ∧
    (I.2.2.1.map fun m => length2 (eval m.1 x b) (eval m.2 x b)).sum ≤ I.2.2.2

def yes (I : Instance) : Prop :=
  ∃ x : ℕ → ℝ, (∀ i, |x i| ≤ 1) ∧ ∃ b : ℕ → Bool, Holds I x b

def encTerms : List (ℕ × ℤ) → List Bool := encList (encProd encNat encInt)

def encForm : Form → List Bool := encProd encTerms (encProd encTerms encInt)

def code : Instance → List Bool :=
  encProd (encList encForm) (encProd (encList encForm) (encProd (encList (encProd encForm encForm)) encInt))

end ALS

def als : Problem := ⟨ALS.Instance, ALS.code, ALS.yes⟩

end Hull
