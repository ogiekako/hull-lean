import Core.Problem

/-!
# The two halves of the perimeter reduction, split at the core

`ALS → HPP^tr[conv]` (the hypothesis `als_hard` of the classification) is the composition of

* Lemma A (`CoreA`): `ALS` reduces to the core, for the roof schedule of angles and any polynomial
  grid bound. Algebra only: narrow cones by rational rotations chosen by bits (`Core.Narrow`),
  the balancing cut (`Core.Balance`), and the translation into normal form.
* Lemma C (`CoreC`): the core with the roof schedule and the grid bound of the construction reduces
  to `HPP^tr[conv]`. Geometry only: frame, roof, grid of cells, locking, soundness; it uses of the
  core the normal form, the outputs' nonnegativity tests, `|G₀| ≤ 2`, the uniform linear error
  estimate (Lemma B, a statement about normal-form systems alone), and that cut `j` has the angle
  `roofSched N j`.

The roof of the construction lowers its parameter from `-j d/4` to `-(j+1) d/4` at cut `j`, with
`d = N^{-1008}`; the angle parameter of the pair of directions is the tangent difference.
-/

namespace Hull.Core

/-- The roof parameter step `d = N^{-1008}`. -/
def roofD (N : ℕ) : ℚ := 1 / (N : ℚ) ^ 1008

/-- The angle parameter of cut `j`: `(t - t')/(1 + t t')` for `t = -j d/4`, `t' = -(j+1) d/4`. -/
def roofSched (N j : ℕ) : ℚ := (roofD N / 4) / (1 + j * (j + 1) * (roofD N) ^ 2 / 16)

theorem roofSched_eq (N j : ℕ) :
    roofSched N j = ((-(j : ℚ) * roofD N / 4) - (-((j : ℚ) + 1) * roofD N / 4)) /
      (1 + (-(j : ℚ) * roofD N / 4) * (-((j : ℚ) + 1) * roofD N / 4)) := by
  unfold roofSched; congr 1 <;> ring

/-- Polynomial grid bounds. -/
def polyBound (c : ℕ) (n : ℕ) : ℕ := c * (n + 1) ^ c

/-- Lemma A, for every polynomial grid bound. -/
def CoreA : Prop := ∀ c, Reduces als (core roofSched (polyBound c))

/-- Lemma C, for some polynomial grid bound. -/
def CoreC : Prop := ∃ c, Reduces (core roofSched (polyBound c)) (problem .translation .perimeter .convex)

theorem als_hard_of_core (hA : CoreA) (hC : CoreC) :
    Reduces als (problem .translation .perimeter .convex) := by
  obtain ⟨c, h⟩ := hC
  exact (hA c).trans h

end Hull.Core

#print axioms Hull.Core.als_hard_of_core
