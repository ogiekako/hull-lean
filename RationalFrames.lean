import Quad

open ConnLean Schoenflies Set
noncomputable section
namespace Hull.Cuts

def four (a b c d : ℚ × ℚ) : Quad :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def slope (a b : ℝ) := a • coord 0 + b • coord 1

@[simp] lemma slope_apply (a b : ℝ) (x : Plane) :
    slope a b x = a*x 0+b*x 1 := rfl

lemma four_cases (i : Four) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (by decide : ∀ j : Four, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i

def Quadrilateral (S : Set Plane) :=
  ∃ p : RatSimplePolygon, p.m = 1 ∧ p.region = S ∧ Convex ℝ p.region

variable {q : ℚ}

private lemma bounds (hp : 0 < (q : ℝ)) (hu : (q : ℝ) ≤ 1/4) :
    0 < q ∧ q ≤ 1/4 := by
  refine ⟨by exact_mod_cast hp,?_⟩
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hu

-- Evaluate the four cyclic indices before solving the affine inequalities.
local macro "corners" : tactic =>
  `(tactic| (simp (config := {decide := true}) [four] <;>
    norm_num <;> repeat' first | constructor | linarith))

local macro "support_at " f:term " , " r:term : tactic =>
  `(tactic| (refine ⟨$f,$r,?_,?_⟩
             · rintro x ⟨⟨u,v,w⟩,l,b⟩; rw [slope_apply]; linarith
             refine ⟨?_,?_,?_⟩
             · corners
             · corners
             · intro j
               rcases four_cases j with h|h|h|h <;> subst j <;> corners))

lemma square_lower (hp : 0 < (q : ℝ)) (hu : (q : ℝ) ≤ 1/4) : Quadrilateral (Ps q) := by
  obtain ⟨hq,hl⟩ := bounds hp hu
  apply realize (m := 1) (q := four (q,0) (3,0) (12/7,12/7) (q,q))
  refine ⟨by decide,(cut_convex q 0 1).1,?_,?_⟩
  · intro i
    rcases four_cases i with rfl|rfl|rfl|rfl <;> unfold Ps T <;> corners
  · intro i
    rcases four_cases i with rfl|rfl|rfl|rfl
    · support_at (slope 0 (-1)), 0
    · support_at (slope 4 3), 12
    · support_at (slope (-1) 1), 0
    · support_at (slope (-1) 0), -q

lemma square_upper (hp : 0 < (q : ℝ)) (hu : (q : ℝ) ≤ 1/4) : Quadrilateral (Qs q) := by
  obtain ⟨hq,hl⟩ := bounds hp hu
  apply realize (m := 1) (q := four (0,q) (0,4) (12/7,12/7) (q,q))
  refine ⟨by decide,(cut_convex q 1 0).1,?_,?_⟩
  · intro i
    rcases four_cases i with rfl|rfl|rfl|rfl <;> unfold Qs T <;> corners
  · intro i
    rcases four_cases i with rfl|rfl|rfl|rfl
    · support_at (slope (-1) 0), 0
    · support_at (slope 4 3), 12
    · support_at (slope 1 (-1)), 0
    · support_at (slope 0 (-1)), -q

lemma corner_lower (hp : 0 < (q : ℝ)) (hu : (q : ℝ) ≤ 1/4) : Quadrilateral (P q) := by
  obtain ⟨hq,hl⟩ := bounds hp hu
  apply realize (m := 1) (q := four (0,0) (3,0) (((1-q)*12/7)+3*q,((1-q)*12/7)) (((1-q)*12/7),((1-q)*12/7)))
  refine ⟨by decide,(cut_convex q 0 1).2,?_,?_⟩
  · intro i
    rcases four_cases i with rfl|rfl|rfl|rfl <;> unfold P T <;> corners
  · intro i
    rcases four_cases i with rfl|rfl|rfl|rfl
    · support_at (slope 0 (-1)), 0
    · support_at (slope 4 3), 12
    · support_at (slope 0 1), (1-(q:ℝ))*12/7
    · support_at (slope (-1) 1), 0

lemma corner_upper (hp : 0 < (q : ℝ)) (hu : (q : ℝ) ≤ 1/4) : Quadrilateral (Q q) := by
  obtain ⟨hq,hl⟩ := bounds hp hu
  apply realize (m := 1) (q := four (0,0) (0,4) (((1-q)*12/7),((1-q)*12/7)+4*q) (((1-q)*12/7),((1-q)*12/7)))
  refine ⟨by decide,(cut_convex q 1 0).2,?_,?_⟩
  · intro i
    rcases four_cases i with rfl|rfl|rfl|rfl <;> unfold Q T <;> corners
  · intro i
    rcases four_cases i with rfl|rfl|rfl|rfl
    · support_at (slope (-1) 0), 0
    · support_at (slope 4 3), 12
    · support_at (slope 1 0), (1-(q:ℝ))*12/7
    · support_at (slope 1 (-1)), 0

end Hull.Cuts
#print axioms Hull.Cuts.corner_upper
