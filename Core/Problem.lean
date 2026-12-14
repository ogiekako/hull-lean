import ALS
import Core.Alg
open ConnLean

/-!
# The core problem of the perimeter reduction

The core separates the algebra of the reduction `ALS → HPP^tr[conv]` from its geometry. It keeps
of `ALS` only what the geometry uses: a normal-form linear system in real variables bounded by one
and bits, and a sum of corner increments `clip σ X Y` of output pairs of real variables, compared
with a threshold. The angle parameters `σ` of the increments are not data chosen by the instance:
they are read from a schedule `sched N j` fixed by the geometry, and the instance names only `N`.

* `Test`: a linear test `eval f z β ≤ 0` (an `ALS.Form`; integer coefficients are twice the
  coefficients of the paper, which does not change the test).
* `NF`: at most four terms, distinct variables, coefficients in `{±1, ±2, ±4}`, constant at most
  `4`; the outputs have a nonnegativity test each; `|G₀| ≤ 2`; and `N ≥ N₀ (size)`.
* `yes`: `NF` and some `z` in the box and bits `β` satisfy the tests with
  `Σⱼ clip (sched N j) (z Xⱼ) (z Yⱼ) ≤ G₀`.

The schedule and `N₀` are parameters, so the core does not depend on the geometry; the perimeter
reduction instantiates them with its roof angles and its grid bound.
-/

namespace Hull.Core

/-- An instance: `N`, the tests, the output pairs (indices of real variables), and `G₀`. -/
abbrev Instance := ℕ × List ALS.Form × List (ℕ × ℕ) × ℚ

def coeffOK (c : ℤ) : Prop := c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2 ∨ c = 4 ∨ c = -4

/-- The normal form of one test. -/
def TestNF (f : ALS.Form) : Prop :=
  f.1.length + f.2.1.length ≤ 4 ∧ (f.1.map Prod.fst).Nodup ∧ (f.2.1.map Prod.fst).Nodup ∧
    (∀ t ∈ f.1, coeffOK t.2) ∧ (∀ t ∈ f.2.1, coeffOK t.2) ∧ |f.2.2| ≤ 4

/-- The size counted by the geometry: tests plus outputs plus the largest variable index. -/
def size (I : Instance) : ℕ :=
  I.2.1.length + I.2.2.1.length +
    ((I.2.1.map fun f => ((f.1 ++ f.2.1).map Prod.fst).foldr max 0).foldr max 0) + 1

/-- The normal form of an instance, for the grid bound `N₀`. -/
def NF (N₀ : ℕ → ℕ) (I : Instance) : Prop :=
  N₀ (size I) ≤ I.1 ∧ (∀ f ∈ I.2.1, TestNF f) ∧
    (∀ o ∈ I.2.2.1, ([(o.1, -2)], [], 0) ∈ I.2.1 ∧ ([(o.2, -2)], [], 0) ∈ I.2.1) ∧
    |I.2.2.2| ≤ 2

/-- The sum of the corner increments of the outputs, with angles from the schedule. -/
noncomputable def clipSum (sched : ℕ → ℕ → ℚ) (N : ℕ) (outs : List (ℕ × ℕ)) (z : ℕ → ℝ) : ℝ :=
  ((List.range outs.length).zip outs |>.map fun p => clip (sched N p.1) (z p.2.1) (z p.2.2)).sum

def yes (sched : ℕ → ℕ → ℚ) (N₀ : ℕ → ℕ) (I : Instance) : Prop :=
  NF N₀ I ∧ ∃ z : ℕ → ℝ, (∀ i, |z i| ≤ 1) ∧ ∃ β : ℕ → Bool,
    (∀ f ∈ I.2.1, ALS.eval f z β ≤ 0) ∧ clipSum sched I.1 I.2.2.1 z ≤ I.2.2.2

def code : Instance → List Bool :=
  encProd encNat (encProd (encList ALS.encForm) (encProd (encList (encProd encNat encNat)) encRat))

end Core

/-- The core problem for a schedule of angles and a grid bound. -/
def core (sched : ℕ → ℕ → ℚ) (N₀ : ℕ → ℕ) : Problem :=
  ⟨Core.Instance, Core.code, Core.yes sched N₀⟩

end Hull
