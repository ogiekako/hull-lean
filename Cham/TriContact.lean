import Cham.Pieces
import Cham.Contact

/-!
# Contacts from triangles of vertices

Two convex pieces that each contain a triangle of three of their points, the triangles meeting
along parallel opposite edges, satisfy the contact inequality of `contact` after small
translations with disjoint interiors. The hypotheses are the slacks of the two other edges of
each triangle at the contact point.
-/

namespace Hull.Cham

open Matrix Set

/-- A point on the left of the three edges of a counterclockwise triangle is in its hull. -/
theorem mem_of_tri {K : Set P} (hK : Convex ℝ K) {a1 a2 a3 x : P} (h1 : a1 ∈ K) (h2 : a2 ∈ K)
    (h3 : a3 ∈ K) (hD : 0 < det2 (a2 - a1) (a3 - a1))
    (hx : x ∈ HSet [segRow a1 a2, segRow a2 a3, segRow a3 a1]) : x ∈ K := by
  have e1 := (segRow_le_iff a1 a2 x).1 (hx _ (by simp))
  have e2 := (segRow_le_iff a2 a3 x).1 (hx _ (by simp))
  have e3 := (segRow_le_iff a3 a1 x).1 (hx _ (by simp))
  set D := det2 (a2 - a1) (a3 - a1)
  set w1 := (a3 0 - a2 0) * (x 1 - a2 1) - (a3 1 - a2 1) * (x 0 - a2 0)
  set w2 := (a1 0 - a3 0) * (x 1 - a3 1) - (a1 1 - a3 1) * (x 0 - a3 0)
  set w3 := (a2 0 - a1 0) * (x 1 - a1 1) - (a2 1 - a1 1) * (x 0 - a1 0)
  have hsum : w1 + w2 + w3 = D := by
    simp only [w1, w2, w3, D, det2, Pi.sub_apply]; ring
  have k0 : D * x 0 = w1 * a1 0 + w2 * a2 0 + w3 * a3 0 := by
    simp only [w1, w2, w3, D, det2, Pi.sub_apply]; ring
  have k1 : D * x 1 = w1 * a1 1 + w2 * a2 1 + w3 * a3 1 := by
    simp only [w1, w2, w3, D, det2, Pi.sub_apply]; ring
  have hx' : x = (w1 / D) • a1 + ((w2 / D) • a2 + (w3 / D) • a3) := by
    have hD' : D ≠ 0 := hD.ne'
    funext c
    fin_cases c
    · show x 0 = w1 / D * a1 0 + (w2 / D * a2 0 + w3 / D * a3 0)
      field_simp; linarith
    · show x 1 = w1 / D * a1 1 + (w2 / D * a2 1 + w3 / D * a3 1)
      field_simp; linarith
  rw [hx']
  have hw1 : 0 ≤ w1 / D := div_nonneg e2 hD.le
  have hw2 : 0 ≤ w2 / D := div_nonneg e3 hD.le
  have hw3 : 0 ≤ w3 / D := div_nonneg e1 hD.le
  have hs : w1 / D + (w2 / D + w3 / D) = 1 := by
    rw [← add_assoc, ← add_div, ← add_div, hsum, div_self hD.ne']
  by_cases h23 : w2 / D + w3 / D = 0
  · have hw2' : w2 / D = 0 := by linarith
    have hw3' : w3 / D = 0 := by linarith
    have : w1 / D = 1 := by linarith
    rw [this, hw2', hw3', one_smul, zero_smul, zero_smul, add_zero, add_zero]; exact h1
  · have hpos : 0 < w2 / D + w3 / D := lt_of_le_of_ne (by linarith) (Ne.symm h23)
    have hin : (w2 / D / (w2 / D + w3 / D)) • a2 + (w3 / D / (w2 / D + w3 / D)) • a3 ∈ K :=
      hK h2 h3 (div_nonneg hw2 hpos.le) (div_nonneg hw3 hpos.le) (by
        rw [← add_div, div_self hpos.ne'])
    have := hK h1 hin hw1 hpos.le hs
    convert this using 2
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']

/-- The slack of a segment row at a point. -/
theorem segRow_slack (a b p : P) (r : ℝ) :
    (segRow a b).1 ⬝ᵥ p + r * (|(segRow a b).1 0| + |(segRow a b).1 1|) ≤ (segRow a b).2 ↔
      r * (|b 1 - a 1| + |b 0 - a 0|) ≤ (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0) := by
  simp only [segRow, dot_two, cons_val_zero, cons_val_one, abs_neg]
  constructor <;> intro h <;> nlinarith

/-- **Contact from triangles.** -/
theorem tri_contact {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B)
    {a1 a2 a3 b1 b2 b3 p n v ta tb : P} {c c' r : ℝ}
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha3 : a3 ∈ A) (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hb3 : b3 ∈ B)
    (hDa : 0 < det2 (a2 - a1) (a3 - a1)) (hDb : 0 < det2 (b2 - b1) (b3 - b1))
    (hna : ∃ μ : ℝ, 0 < μ ∧ (segRow a1 a2).1 = μ • n ∧ (segRow a1 a2).2 = μ * c)
    (hnb : ∃ μ : ℝ, 0 < μ ∧ (segRow b1 b2).1 = μ • (-n) ∧ (segRow b1 b2).2 = μ * (-c'))
    (sa2 : r * (|a3 1 - a2 1| + |a3 0 - a2 0|) ≤
      (a3 0 - a2 0) * (p 1 - a2 1) - (a3 1 - a2 1) * (p 0 - a2 0))
    (sa3 : r * (|a1 1 - a3 1| + |a1 0 - a3 0|) ≤
      (a1 0 - a3 0) * (p 1 - a3 1) - (a1 1 - a3 1) * (p 0 - a3 0))
    (sb2 : r * (|b3 1 - b2 1| + |b3 0 - b2 0|) ≤
      (b3 0 - b2 0) * (p 1 - b2 1) - (b3 1 - b2 1) * (p 0 - b2 0))
    (sb3 : r * (|b1 1 - b3 1| + |b1 0 - b3 0|) ≤
      (b1 0 - b3 0) * (p 1 - b3 1) - (b1 1 - b3 1) * (p 0 - b3 0))
    (hv : n ⬝ᵥ v = 1) (hp : n ⬝ᵥ p = c)
    (hsmall : ‖ta - tb‖ + (|c - c'| + |n ⬝ᵥ ta| + |n ⬝ᵥ tb|) * ‖v‖ < r)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) :
    c + n ⬝ᵥ ta ≤ c' + n ⬝ᵥ tb := by
  set LA : RRep := [segRow a1 a2, segRow a2 a3, segRow a3 a1]
  set LB : RRep := [segRow b1 b2, segRow b2 b3, segRow b3 b1]
  have hLA : HSet LA ⊆ A := fun x hx => mem_of_tri hA ha1 ha2 ha3 hDa hx
  have hLB : HSet LB ⊆ B := fun x hx => mem_of_tri hB hb1 hb2 hb3 hDb hx
  refine contact hv (LA := LA) (LB := LB) ?_ ?_ hp hsmall ?_
  · intro q hq
    simp only [LA, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inl hna
    · exact Or.inr ((segRow_slack _ _ _ _).2 sa2)
    · exact Or.inr ((segRow_slack _ _ _ _).2 sa3)
  · intro q hq
    simp only [LB, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inl hnb
    · exact Or.inr ((segRow_slack _ _ _ _).2 sb2)
    · exact Or.inr ((segRow_slack _ _ _ _).2 sb3)
  · rw [hSet_shift, hSet_shift]
    refine hd.mono (interior_mono ?_) (interior_mono ?_)
    · intro x hx; exact hLA hx
    · intro x hx; exact hLB hx

end Hull.Cham
