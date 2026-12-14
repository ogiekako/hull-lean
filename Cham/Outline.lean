import Cham.SlabW

/-!
# The outline of the hull (`eq:wall`)

A convex set containing the base `[-7, W + 7] × [-T, 0]` with its lower triangle, the two walls
moved by `(l, e_L)` and `(r, e_R)`, and an upper chain from the inner top corner of the left wall to
that of the right wall, has area at least

  `A + I + (H + 1)(r - l)/2 + (T/2)(max(-l, 0) + max(r, 0))`,

where `A` is the area of the nominal outline and `I` the integral of the chain above height `H`.
The lower polyline runs through the outer foot of a wall that moved outwards, the base corners and
the apex of the base; the upper one through the outer top corner of each wall and, for a wall that
moved inwards, the upper base corner.
-/

namespace Hull.Cham

open Set MeasureTheory

set_option linter.unusedSimpArgs false

noncomputable section

/-- A point of the plane lies in `S`. -/
def InS (S : Set P) (z : ℝ × ℝ) : Prop := (![z.1, z.2] : P) ∈ S

/-- The area of the nominal outline. -/
def outA (Wq Hq T : ℝ) : ℝ := (Wq + 14) * T + (Wq + 14) ^ 2 / 20 + 7 * (2 * Hq - 1) + Wq * Hq

/-- Half of the nominal outline outside `[0, W] × [0, H]`, on one side. -/
def outN (Wq Hq T : ℝ) : ℝ := 7 * (2 * Hq - 1) / 2 + (Wq / 2 + 7) * T + (Wq / 2 + 7) ^ 2 / 10

/-- The apex of the base. -/
def apx (Wq T : ℝ) : ℝ × ℝ := (Wq / 2, -T - (Wq / 2 + 7) / 5)

section

variable {S : Set P} {Wq Hq T l eL r eR : ℝ}

theorem left_part (hb1 : InS S (-7, 0)) (hb2 : InS S (-7, -T))
    (hw1 : InS S (-7 + l, eL)) (hw2 : InS S (-7 + l, Hq - 1 + eL))
    (hl : |l| ≤ 1) (heL : 0 ≤ eL) (hW : 4 ≤ Wq) (hH : 1 ≤ Hq) :
    ∃ p UL q LL, p.1 = q.1 ∧ Incr (p :: UL ++ [(l, Hq + eL)]) ∧ Incr (q :: LL ++ [apx Wq T]) ∧
      (∀ z ∈ p :: UL, InS S z) ∧ (∀ z ∈ q :: LL, InS S z) ∧
      outN Wq Hq T + Hq * l - l * (Hq + 1) / 2 + max (-l) 0 * T / 2 ≤
        trap (p :: UL ++ [(l, Hq + eL)]) - trap (q :: LL ++ [apx Wq T]) := by
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  rcases lt_trichotomy l 0 with h | h | h
  · refine ⟨(-7 + l, Hq - 1 + eL), [], (-7 + l, eL), [(-7, -T)], rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.cons_append, List.nil_append]
      exact List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _)
    · simp only [List.cons_append, List.nil_append, apx]
      exact List.IsChain.cons_cons (by simp only; linarith)
        (List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _))
    · simpa using hw2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hw1, hb2⟩
    · simp only [List.cons_append, List.nil_append, trap, apx, outN, max_eq_left (by linarith : (0:ℝ) ≤ -l)]
      have : 0 ≤ eL * (7 + l / 2) := mul_nonneg heL (by linarith)
      nlinarith
  · subst h
    refine ⟨(-7 + 0, Hq - 1 + eL), [], (-7, -T), [], by simp, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.cons_append, List.nil_append]
      exact List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _)
    · simp only [List.cons_append, List.nil_append, apx]
      exact List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _)
    · simpa using hw2
    · simpa using hb2
    · simp only [List.cons_append, List.nil_append, trap, apx, outN, neg_zero, max_self]
      nlinarith
  · refine ⟨(-7, 0), [(-7 + l, Hq - 1 + eL)], (-7, -T), [], rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.cons_append, List.nil_append]
      exact List.IsChain.cons_cons (by simp only; linarith)
        (List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _))
    · simp only [List.cons_append, List.nil_append, apx]
      exact List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hb1, hw2⟩
    · simpa using hb2
    · simp only [List.cons_append, List.nil_append, trap, apx, outN,
        max_eq_right (by linarith : -l ≤ 0)]
      have : 0 ≤ eL * (7 + l / 2) := mul_nonneg heL (by linarith)
      nlinarith

theorem right_part (hb3 : InS S (Wq + 7, -T)) (hb4 : InS S (Wq + 7, 0))
    (hv1 : InS S (Wq + 7 + r, eR)) (hv2 : InS S (Wq + 7 + r, Hq - 1 + eR))
    (hr : |r| ≤ 1) (heR : 0 ≤ eR) (hW : 4 ≤ Wq) (hH : 1 ≤ Hq) :
    ∃ UR LR, Incr ((Wq + r, Hq + eR) :: UR) ∧ Incr (apx Wq T :: LR) ∧
      lastX ((Wq + r, Hq + eR) :: UR) = lastX (apx Wq T :: LR) ∧
      (∀ z ∈ UR, InS S z) ∧ (∀ z ∈ LR, InS S z) ∧
      outN Wq Hq T - Hq * r + r * (Hq + 1) / 2 + max r 0 * T / 2 ≤
        trap ((Wq + r, Hq + eR) :: UR) - trap (apx Wq T :: LR) := by
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  rcases lt_trichotomy r 0 with h | h | h
  · refine ⟨[(Wq + 7 + r, Hq - 1 + eR), (Wq + 7, 0)], [(Wq + 7, -T)], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.IsChain.cons_cons (by simp only; linarith)
        (List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _))
    · simp only [apx]
      exact List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _)
    · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hv2, hb4⟩
    · simpa using hb3
    · simp only [trap, apx, outN, max_eq_right h.le]
      have : 0 ≤ eR * (7 - r / 2) := mul_nonneg heR (by linarith)
      nlinarith
  · subst h
    refine ⟨[(Wq + 7 + 0, Hq - 1 + eR)], [(Wq + 7, -T)], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _)
    · simp only [apx]
      exact List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _)
    · simp [lastX]
    · simpa using hv2
    · simpa using hb3
    · simp only [trap, apx, outN, max_self]
      nlinarith
  · refine ⟨[(Wq + 7 + r, Hq - 1 + eR)], [(Wq + 7, -T), (Wq + 7 + r, eR)], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _)
    · simp only [apx]
      exact List.IsChain.cons_cons (by simp only; linarith)
        (List.IsChain.cons_cons (by simp only; linarith) (List.IsChain.singleton _))
    · rfl
    · simpa using hv2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hb3, hv1⟩
    · simp only [trap, apx, outN, max_eq_left h.le]
      have : 0 ≤ eR * (7 - r / 2) := mul_nonneg heR (by linarith)
      nlinarith

/-- **The outline bound `eq:wall`.** -/
theorem outline (hS : Convex ℝ S) (hb1 : InS S (-7, 0)) (hb2 : InS S (-7, -T))
    (hap : InS S (apx Wq T)) (hb3 : InS S (Wq + 7, -T)) (hb4 : InS S (Wq + 7, 0))
    (hw1 : InS S (-7 + l, eL)) (hw2 : InS S (-7 + l, Hq - 1 + eL)) (hw3 : InS S (l, Hq + eL))
    (hv1 : InS S (Wq + 7 + r, eR)) (hv2 : InS S (Wq + 7 + r, Hq - 1 + eR))
    (hv3 : InS S (Wq + r, Hq + eR))
    (inner : List (ℝ × ℝ)) (hin : Incr ((l, Hq + eL) :: inner ++ [(Wq + r, Hq + eR)]))
    (hmi : ∀ z ∈ inner, InS S z)
    (hl : |l| ≤ 1) (hr : |r| ≤ 1) (heL : 0 ≤ eL) (heR : 0 ≤ eR) (hW : 4 ≤ Wq) (hH : 1 ≤ Hq) :
    ENNReal.ofReal (outA Wq Hq T +
        (trap ((l, Hq + eL) :: inner ++ [(Wq + r, Hq + eR)]) - Hq * (Wq + r - l)) +
        (Hq + 1) * (r - l) / 2 + T / 2 * (max (-l) 0 + max r 0)) ≤ volume S := by
  obtain ⟨p, UL, q, LL, hpq, hU1, hL1, hmU, hmL, hleft⟩ :=
    left_part hb1 hb2 hw1 hw2 hl heL hW hH
  obtain ⟨UR, LR, hU3, hL3, hlast, hmUR, hmLR, hright⟩ :=
    right_part hb3 hb4 hv1 hv2 hr heR hW hH
  set w3 : ℝ × ℝ := (l, Hq + eL)
  set v3 : ℝ × ℝ := (Wq + r, Hq + eR)
  have hU2 : Incr (w3 :: inner ++ v3 :: UR) := incr_split v3 UR (w3 :: inner) hin hU3
  have hU : Incr ((p :: UL) ++ w3 :: (inner ++ v3 :: UR)) := incr_split w3 _ (p :: UL) hU1 hU2
  have hL : Incr ((q :: LL) ++ apx Wq T :: LR) := incr_split _ LR (q :: LL) hL1 hL3
  have key := volume_ge_trap' hS p q (UL ++ w3 :: (inner ++ v3 :: UR)) (LL ++ apx Wq T :: LR)
    hU hL hpq
    (by
      have e1 : p :: (UL ++ w3 :: (inner ++ v3 :: UR)) = ((p :: UL) ++ w3 :: inner) ++ v3 :: UR := by
        simp
      rw [e1, lastX_split, hlast, show q :: (LL ++ apx Wq T :: LR) = (q :: LL) ++ apx Wq T :: LR
        from rfl, lastX_split])
    (by
      intro z hz
      rw [← List.cons_append, List.mem_append] at hz
      rcases hz with hz | hz
      · exact hmU z hz
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hw3
        rcases List.mem_append.1 hz with hz | hz
        · exact hmi z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hv3
        exact hmUR z hz)
    (by
      intro z hz
      rw [← List.cons_append, List.mem_append] at hz
      rcases hz with hz | hz
      · exact hmL z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hap
      exact hmLR z hz)
  have t1 : trap (p :: (UL ++ w3 :: (inner ++ v3 :: UR))) =
      trap (p :: UL ++ [w3]) + trap (w3 :: inner ++ [v3]) + trap (v3 :: UR) := by
    rw [show p :: (UL ++ w3 :: (inner ++ v3 :: UR)) = (p :: UL) ++ w3 :: (inner ++ v3 :: UR) from rfl,
      trap_split w3 _ (p :: UL), show w3 :: (inner ++ v3 :: UR) = (w3 :: inner) ++ v3 :: UR from rfl,
      trap_split v3 UR (w3 :: inner)]
    ring
  have t2 : trap (q :: (LL ++ apx Wq T :: LR)) = trap (q :: LL ++ [apx Wq T]) + trap (apx Wq T :: LR) := by
    rw [show q :: (LL ++ apx Wq T :: LR) = (q :: LL) ++ apx Wq T :: LR from rfl, trap_split]
  rw [t1, t2] at key
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
  unfold outA
  unfold outN at hleft hright
  nlinarith

end

end

end Hull.Cham
