import Cham.Slab

/-!
# A contact forces an inequality

Two pieces that meet along a common segment of the zero tiling stay on their sides of it after
small translations (`lem:settings`(a)). Near a point `p` of the segment, one piece is the half-plane
`n ⬝ᵥ x ≤ c` and the other the half-plane `n ⬝ᵥ x ≥ c'`: every other row has slack at `p`.
If the translates have disjoint interiors, then `c + n ⬝ᵥ ta ≤ c' + n ⬝ᵥ tb`.
-/

namespace Hull.Cham

open Set

noncomputable section

/-- Near `p`, the rows other than `(n, c)` hold. -/
theorem mem_hSet_near {L : RRep} {p n : P} {c r : ℝ}
    (hL : ∀ q ∈ L, (∃ μ : ℝ, 0 < μ ∧ q.1 = μ • n ∧ q.2 = μ * c) ∨
      q.1 ⬝ᵥ p + r * (|q.1 0| + |q.1 1|) ≤ q.2)
    {x : P} (hx : ‖x - p‖ < r) (hn : n ⬝ᵥ x < c) : x ∈ HSet L := by
  intro q hq
  rcases hL q hq with ⟨μ, hμ, e1, e2⟩ | hs
  · rw [e1, e2, smul_dotProduct, smul_eq_mul]
    exact (mul_lt_mul_of_pos_left hn hμ).le
  · have h1 := abs_dot_le q.1 (x - p)
    have h2 : (|q.1 0| + |q.1 1|) * ‖x - p‖ ≤ (|q.1 0| + |q.1 1|) * r :=
      mul_le_mul_of_nonneg_left hx.le (by positivity)
    rw [dotProduct_sub] at h1
    have := (abs_le.1 h1).2
    linarith

theorem continuous_dot (n : P) : Continuous fun x : P => n ⬝ᵥ x := by
  simp only [dot_two]; fun_prop

theorem isOpen_near (p n : P) (r c : ℝ) : IsOpen {x : P | ‖x - p‖ < r ∧ n ⬝ᵥ x < c} :=
  (isOpen_lt (by fun_prop : Continuous fun x : P => ‖x - p‖) continuous_const).inter
    (isOpen_lt (continuous_dot n) continuous_const)

/-- **Contact lemma.** -/
theorem contact {LA LB : RRep} {p n v : P} {c c' r : ℝ} (hv : n ⬝ᵥ v = 1)
    (hA : ∀ q ∈ LA, (∃ μ : ℝ, 0 < μ ∧ q.1 = μ • n ∧ q.2 = μ * c) ∨
      q.1 ⬝ᵥ p + r * (|q.1 0| + |q.1 1|) ≤ q.2)
    (hB : ∀ q ∈ LB, (∃ μ : ℝ, 0 < μ ∧ q.1 = μ • (-n) ∧ q.2 = μ * (-c')) ∨
      q.1 ⬝ᵥ p + r * (|q.1 0| + |q.1 1|) ≤ q.2)
    (hp : n ⬝ᵥ p = c) {ta tb : P}
    (hsmall : ‖ta - tb‖ + (|c - c'| + |n ⬝ᵥ ta| + |n ⬝ᵥ tb|) * ‖v‖ < r)
    (hd : Disjoint (interior (HSet (LA.shift ta))) (interior (HSet (LB.shift tb)))) :
    c + n ⬝ᵥ ta ≤ c' + n ⬝ᵥ tb := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  set δ := c + n ⬝ᵥ ta - (c' + n ⬝ᵥ tb) with hδ
  have hδ0 : 0 < δ := by linarith
  have hδle : δ ≤ |c - c'| + |n ⬝ᵥ ta| + |n ⬝ᵥ tb| := by
    have := le_abs_self (c - c')
    have := neg_abs_le (n ⬝ᵥ tb)
    have := le_abs_self (n ⬝ᵥ ta)
    linarith
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  set w : P := -(δ / 2) • v
  have hnw : n ⬝ᵥ w = -(δ / 2) := by
    simp only [w, dotProduct_smul, smul_eq_mul, hv, mul_one]
  have hw : ‖w‖ ≤ (|c - c'| + |n ⬝ᵥ ta| + |n ⬝ᵥ tb|) * ‖v‖ / 2 := by
    simp only [w, norm_smul, norm_neg, Real.norm_of_nonneg (by linarith : 0 ≤ δ / 2)]
    have := mul_le_mul_of_nonneg_right hδle hv0
    linarith
  have hab0 : 0 ≤ ‖ta - tb‖ := norm_nonneg _
  set y : P := p + ta + w
  have hya : y - ta ∈ interior (HSet LA) := by
    refine interior_maximal (fun x hx => mem_hSet_near hA hx.1 hx.2) (isOpen_near p n r c) ⟨?_, ?_⟩
    · rw [show y - ta - p = w by simp only [y]; abel]
      have : 0 ≤ (|c - c'| + |n ⬝ᵥ ta| + |n ⬝ᵥ tb|) * ‖v‖ := by positivity
      linarith
    · rw [show y - ta = p + w by simp only [y]; abel, dotProduct_add, hp, hnw]
      linarith
  have hyb : y - tb ∈ interior (HSet LB) := by
    refine interior_maximal (fun x hx => mem_hSet_near hB hx.1 hx.2) (isOpen_near p (-n) r (-c'))
      ⟨?_, ?_⟩
    · rw [show y - tb - p = (ta - tb) + w by simp only [y]; abel]
      have := norm_add_le (ta - tb) w
      have : 0 ≤ (|c - c'| + |n ⬝ᵥ ta| + |n ⬝ᵥ tb|) * ‖v‖ := by positivity
      linarith
    · rw [show y - tb = p + w + ta - tb by simp only [y]; abel, neg_dotProduct, dotProduct_sub,
        dotProduct_add, dotProduct_add, hp, hnw]
      linarith
  rw [Set.disjoint_left] at hd
  refine hd (a := y) ?_ ?_
  · rw [hSet_shift, Tmpl.interior_shift]; exact hya
  · rw [hSet_shift, Tmpl.interior_shift]; exact hyb

end

end Hull.Cham
