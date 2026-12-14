import HexLock
import RationalFrames
open ConnLean Schoenflies Set MeasureTheory Hull.Cuts
noncomputable section
namespace Hull.Hex

def H := {x : Plane | |x 0| ≤ 37 ∧ -25 ≤ x 1 ∧ x 1 ≤ 75 ∧
    -139 ≤ 3*x 0+4*x 1 ∧ 3*x 0+4*x 1 ≤ 339 ∧
    -277 ≤ 4*x 0-3*x 1 ∧ 4*x 0-3*x 1 ≤ 127}

lemma convex_H : Convex ℝ H := by
  have cv (f : Plane →L[ℝ] ℝ) (a b : ℝ) :
      Convex ℝ {x | a ≤ f x ∧ f x ≤ b} :=
    (convex_halfSpace_ge f.isLinear _).inter (convex_halfSpace_le f.isLinear _)
  have eq : H = {x : Plane | -37 ≤ x 0 ∧ x 0 ≤ 37} ∩
      ({x : Plane | -25 ≤ x 1 ∧ x 1 ≤ 75} ∩
      ({x : Plane | -139 ≤ 3*x 0+4*x 1 ∧ 3*x 0+4*x 1 ≤ 339} ∩
       {x : Plane | -277 ≤ 4*x 0-3*x 1 ∧ 4*x 0-3*x 1 ≤ 127})) := by
    ext x; simp [H,abs_le,and_assoc]
  rw [eq]
  exact (cv (coord 0) _ _).inter ((cv (coord 1) _ _).inter
    ((cv (slope 3 4) _ _).inter (cv ((4:ℝ) • coord 0 - (3:ℝ) • coord 1) _ _)))

def hex (i : ZMod 6) : ℚ × ℚ :=
    if i = 0 then (37,7) else if i = 1 then (13,25) else if i = 2 then (-13,25)
    else if i = 3 then (-37,-7) else if i = 4 then (-13,-25) else (13,-25)

def oct (i : ZMod 8) : ℚ × ℚ :=
    if i = 0 then (13,-25) else if i = 1 then (37,7) else if i = 2 then (37,57)
    else if i = 3 then (13,75) else if i = 4 then (-13,75) else if i = 5 then (-37,43)
    else if i = 6 then (-37,-7) else (-13,-25)

lemma six (i : ZMod 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i; decide

lemma eight (i : ZMod 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  revert i; decide

local macro "check_hex" : tactic =>
  `(tactic| (simp (config := {decide := true}) [hex] <;> norm_num))
local macro "check_oct" : tactic =>
  `(tactic| (simp (config := {decide := true}) [oct] <;> norm_num))

local macro "hex_edge " f:term " , " r:term : tactic =>
  `(tactic| (refine ⟨$f,$r,?_,?_,?_,?_⟩
             · intro x hx; simp only [G,mem_setOf_eq,abs_le] at hx; rw [slope_apply]; linarith
             · check_hex
             · check_hex
             · intro j
               rcases six j with h|h|h|h|h|h <;> subst j <;> check_hex))

local macro "oct_edge " f:term " , " r:term : tactic =>
  `(tactic| (refine ⟨$f,$r,?_,?_,?_,?_⟩
             · intro x hx; simp only [H,mem_setOf_eq,abs_le] at hx; rw [slope_apply]; linarith
             · check_oct
             · check_oct
             · intro j
               rcases eight j with h|h|h|h|h|h|h|h <;> subst j <;> check_oct))

set_option maxHeartbeats 2000000 in
lemma hex_border : Border (m := 3) (ratPointToPlane ∘ hex) G := by
  refine ⟨by decide,convex,?_,?_⟩
  · intro i
    rcases six i with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold G <;> check_hex
  intro i
  rcases six i with rfl|rfl|rfl|rfl|rfl|rfl
  · hex_edge (slope 3 4), 139
  · hex_edge (slope 0 1), 25
  · hex_edge (slope (-4) 3), 127
  · hex_edge (slope (-3) (-4)), 139
  · hex_edge (slope 0 (-1)), 25
  · hex_edge (slope 4 (-3)), 127

set_option maxHeartbeats 3000000 in
lemma oct_border : Border (m := 5) (ratPointToPlane ∘ oct) H := by
  refine ⟨by decide,convex_H,?_,?_⟩
  · intro i
    rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold H <;> check_oct
  intro i
  rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · oct_edge (slope 4 (-3)), 127
  · oct_edge (slope 1 0), 37
  · oct_edge (slope 3 4), 339
  · oct_edge (slope 0 1), 75
  · oct_edge (slope (-4) 3), 277
  · oct_edge (slope (-1) 0), 37
  · oct_edge (slope (-3) (-4)), 139
  · oct_edge (slope 0 (-1)), 25

end Hull.Hex
#print axioms Hull.Hex.oct_border
