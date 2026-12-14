import Cham.Tmpl

/-!
# The full cells tile the grid rectangle

A vertical line at abscissa `x` meets in each row `r` the cell `col r x`, the last one starting
at or before `x`. Its upper boundary at `x` is the lower boundary of the cell met in the next row:
either both are the seam height in the same column, or both are on the cut at the junction
between them. Hence the cells met by the line stack up from `0` to `H` (`cover_rect`). Cells in
one row are separated by vertical lines, and cells in different rows are vertically ordered on
every common vertical line (`disj_full`).
-/

namespace Hull.Cham

open Set Matrix

noncomputable section

namespace Tmpl

variable {τ : Tmpl} {β γ : ℝ}

/-- The column met in row `r` by the vertical line at `x`. -/
def col (τ : Tmpl) (r : ℕ) (x : ℝ) : ℕ := Nat.findGreatest (fun s => τ.X r s ≤ x) (τ.W - 1)

/-- The lower boundary of row `r` at `x`. -/
def low (τ : Tmpl) (r : ℕ) (x : ℝ) : ℝ :=
  if 1 ≤ r ∧ 1 ≤ τ.col r x then
    max (τ.Y r (τ.col r x)) (τ.lam r (τ.col r x) * (τ.X r (τ.col r x) - x) + τ.Y r (τ.col r x - 1))
  else τ.Y r (τ.col r x)

/-- The upper boundary of row `r` at `x`. -/
def up (τ : Tmpl) (r : ℕ) (x : ℝ) : ℝ :=
  if r + 1 < τ.H ∧ τ.col r x + 1 < τ.W then
    min (τ.Y (r + 1) (τ.col r x))
      (τ.lam (r + 1) (τ.col r x + 1) * (τ.X (r + 1) (τ.col r x + 1) - x) + τ.Y (r + 1) (τ.col r x))
  else τ.Y (r + 1) (τ.col r x)

theorem col_le (r : ℕ) (x : ℝ) : τ.col r x ≤ τ.W - 1 := Nat.findGreatest_le _

theorem lt_X_of_col_lt (r : ℕ) {x : ℝ} {s : ℕ} (hs : τ.col r x < s) (hsW : s ≤ τ.W - 1) :
    x < τ.X r s := by
  have := Nat.findGreatest_is_greatest (P := fun s => τ.X r s ≤ x) hs hsW
  exact not_le.1 this

theorem le_col (r : ℕ) {x : ℝ} {s : ℕ} (hs : s ≤ τ.W - 1) (hX : τ.X r s ≤ x) :
    s ≤ τ.col r x :=
  Nat.le_findGreatest (P := fun s => τ.X r s ≤ x) hs hX

theorem full_rect {s r : ℕ} {y : P} (hy : y ∈ HSet (τ.full s r)) :
    τ.X r s ≤ y 0 ∧ y 0 ≤ τ.X r (s + 1) ∧ τ.Y r s ≤ y 1 ∧ y 1 ≤ τ.Y (r + 1) s := by
  rw [mem_full] at hy
  exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩

namespace OK

variable (h : τ.OK β γ)
include h

theorem col_lt (r : ℕ) (x : ℝ) : τ.col r x < τ.W := by
  have := col_le (τ := τ) r x; have := h.W2; omega

theorem X_col_le (r : ℕ) {x : ℝ} (hx : 0 ≤ x) : τ.X r (τ.col r x) ≤ x :=
  Nat.findGreatest_spec (P := fun s => τ.X r s ≤ x) (Nat.zero_le _) (by rw [h.X0]; exact hx)

theorem le_X_col_succ (r : ℕ) {x : ℝ} (hxW : x ≤ τ.W) : x ≤ τ.X r (τ.col r x + 1) := by
  by_cases hc : τ.col r x + 1 ≤ τ.W - 1
  · exact (lt_X_of_col_lt r (Nat.lt_succ_self _) hc).le
  · have : τ.col r x + 1 = τ.W := by have := col_le (τ := τ) r x; have := h.W2; omega
    rw [this, h.XW]; exact hxW


theorem low_zero (x : ℝ) : τ.low 0 x = 0 := by
  simp [low, h.Y0]

theorem up_top (x : ℝ) : τ.up (τ.H - 1) x = τ.H := by
  have hH := h.H3
  have : τ.H - 1 + 1 = τ.H := by omega
  simp only [up, this, lt_self_iff_false, false_and, if_false, h.YH]

/-- **The rows fit together.** -/
theorem up_eq_low {r : ℕ} (hr : r + 1 < τ.H) {x : ℝ} (hx0 : 0 ≤ x) (hxW : x ≤ τ.W) :
    τ.up r x = τ.low (r + 1) x := by
  set s := τ.col r x with hsdef
  set s' := τ.col (r + 1) x with hs'def
  have hsW := h.col_lt r x
  have hs1 := h.X_col_le r hx0
  have hs2 := h.le_X_col_succ r hxW
  have hs'1 := h.X_col_le (r + 1) hx0
  have hs'2 := h.le_X_col_succ (r + 1) hxW
  have hβ := h.β_lt
  -- `s ≤ s'`
  have hss : s ≤ s' := le_col (r + 1) (col_le r x)
    ((h.X_succ_le r s hr hsW.le).trans hs1)
  -- `s' ≤ s + 1`
  have hss' : s' ≤ s + 1 := by
    by_contra hc
    push Not at hc
    have h1 := h.X_lt (r := r + 1) (s := s + 1) (s' := s') hc (h.col_lt (r + 1) x).le
    have h2 := abs_le.1 (h.nearX r (s + 1) (by omega))
    have h3 := abs_le.1 (h.nearX (r + 1) (s + 1) (by omega))
    linarith
  rcases (show s' = s ∨ s' = s + 1 by omega) with he | he
  · -- the same column: both boundaries are the seam height
    have hup : τ.up r x = τ.Y (r + 1) s := by
      simp only [up, ← hsdef]
      split_ifs with hc
      · apply min_eq_left
        have : x ≤ τ.X (r + 1) (s + 1) := by
          have := lt_X_of_col_lt (r + 1) (show s' < s + 1 by omega) (by omega)
          exact this.le
        have := h.lam_pos (r + 1) (s + 1) (by omega) hr (by omega) hc.2
        nlinarith
      · rfl
    have hlow : τ.low (r + 1) x = τ.Y (r + 1) s := by
      simp only [low, ← hs'def, he]
      split_ifs with hc
      · apply max_eq_left
        have hst := h.stagY (r + 1) s (by omega) hr hc.2 hsW
        simp only [Nat.add_sub_cancel] at hst
        have := h.lam_pos (r + 1) s (by omega) hr hc.2 hsW
        nlinarith
      · rfl
    rw [hup, hlow]
  · -- the next column: both boundaries are on the cut
    have hsW' : s + 1 < τ.W := by have := h.col_lt (r + 1) x; omega
    have hlam := h.lam_pos (r + 1) (s + 1) (by omega) hr (by omega) hsW'
    have hst := h.stagY (r + 1) (s + 1) (by omega) hr (by omega) hsW'
    simp only [Nat.add_sub_cancel] at hst
    have hx1 : τ.X (r + 1) (s + 1) ≤ x := by rw [← he]; exact hs'1
    have hup : τ.up r x =
        τ.lam (r + 1) (s + 1) * (τ.X (r + 1) (s + 1) - x) + τ.Y (r + 1) s := by
      simp only [up, ← hsdef, hr, hsW', and_self, if_true]
      apply min_eq_right
      nlinarith
    have hlow : τ.low (r + 1) x =
        τ.lam (r + 1) (s + 1) * (τ.X (r + 1) (s + 1) - x) + τ.Y (r + 1) s := by
      simp only [low, ← hs'def, he, Nat.add_sub_cancel]
      rw [if_pos ⟨by omega, by omega⟩]
      apply max_eq_right
      nlinarith
    rw [hup, hlow]

theorem mem_full_of_between {r : ℕ} {x y : ℝ} (hx0 : 0 ≤ x) (hxW : x ≤ τ.W)
    (hl : τ.low r x ≤ y) (hu : y ≤ τ.up r x) : (![x, y] : P) ∈ HSet (τ.full (τ.col r x) r) := by
  set s := τ.col r x with hsdef
  rw [mem_full]
  simp only [v0, v1]
  have hl1 : τ.Y r s ≤ y := by
    refine le_trans ?_ hl
    simp only [low, ← hsdef]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hu1 : y ≤ τ.Y (r + 1) s := by
    refine hu.trans ?_
    simp only [up, ← hsdef]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨h.X_col_le r hx0, h.le_X_col_succ r hxW, hl1, hu1, fun hr1 hs1 => ?_, fun hr1 hs1 => ?_⟩
  · have : τ.lam r s * (τ.X r s - x) + τ.Y r (s - 1) ≤ y := by
      refine le_trans ?_ hl
      simp only [low, ← hsdef, hr1, hs1, and_self, if_true]
      exact le_max_right _ _
    linarith
  · have : y ≤ τ.lam (r + 1) (s + 1) * (τ.X (r + 1) (s + 1) - x) + τ.Y (r + 1) s := by
      refine hu.trans ?_
      simp only [up, ← hsdef, hr1, hs1, and_self, if_true]
      exact min_le_right _ _
    linarith

/-- **The full cells cover the grid rectangle.** -/
theorem cover_rect {x y : ℝ} (hx0 : 0 ≤ x) (hxW : x ≤ τ.W) (hy0 : 0 ≤ y) (hyH : y ≤ τ.H) :
    ∃ s < τ.W, ∃ r < τ.H, (![x, y] : P) ∈ HSet (τ.full s r) := by
  have hH := h.H3
  set r := Nat.findGreatest (fun r => τ.low r x ≤ y) (τ.H - 1) with hrdef
  have hr : r ≤ τ.H - 1 := Nat.findGreatest_le _
  have hl : τ.low r x ≤ y :=
    Nat.findGreatest_spec (P := fun r => τ.low r x ≤ y) (Nat.zero_le _)
      (by rw [h.low_zero]; exact hy0)
  have hu : y ≤ τ.up r x := by
    by_cases hr1 : r + 1 ≤ τ.H - 1
    · have := Nat.findGreatest_is_greatest (P := fun r => τ.low r x ≤ y)
        (Nat.lt_succ_self r) hr1
      rw [h.up_eq_low (by omega) hx0 hxW]
      exact (not_le.1 this).le
    · have : r = τ.H - 1 := by omega
      rw [this, h.up_top]; exact hyH
  exact ⟨_, h.col_lt r x, r, by omega, h.mem_full_of_between hx0 hxW hl hu⟩

/-! ## Disjointness of the full cells -/

theorem full_sub_R {s r : ℕ} (hs : s < τ.W) (hr : r < τ.H) {y : P} (hy : y ∈ HSet (τ.full s r)) :
    0 ≤ y 0 ∧ y 0 ≤ τ.W ∧ 0 ≤ y 1 ∧ y 1 ≤ τ.H := by
  obtain ⟨h1, h2, h3, h4⟩ := full_rect hy
  exact ⟨(h.X_nonneg (by omega)).trans h1, h2.trans (h.X_leW (by omega)),
    (h.Y_nonneg (by omega)).trans h3, h4.trans (h.Y_leH (by omega))⟩

theorem disj_full_row {s s' r : ℕ} (hss : s < s') (hs' : s' < τ.W) :
    Disjoint (interior (HSet (τ.full s r))) (interior (HSet (τ.full s' r))) := by
  refine disj_of_sep (n := ![1, 0]) (c := τ.X r (s + 1)) (fun e => by simpa using congrFun e 0)
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [dot_vec]; have := (full_rect hy).2.1; linarith
  · rw [dot_vec]
    have := (full_rect hy).1
    have := h.X_le (r := r) (show s + 1 ≤ s' by omega) hs'.le
    linarith

theorem below_full {s s' r r' : ℕ} (hs : s < τ.W) (hs' : s' < τ.W) (hrr : r < r')
    (hr' : r' < τ.H) :
    ∀ p ∈ HSet (τ.full s r), ∀ q ∈ HSet (τ.full s' r'), p 0 = q 0 → p 1 ≤ q 1 := by
  intro p hp q hq he
  have hβ := h.β_lt
  obtain ⟨p1, p2, p3, p4⟩ := full_rect hp
  obtain ⟨q1, q2, q3, q4⟩ := full_rect hq
  by_cases hrr' : r + 2 ≤ r'
  · have a1 := abs_le.1 (h.nearY (r + 1) s (by omega))
    have a2 := abs_le.1 (h.nearY r' s' (by omega))
    have : ((r + 2 : ℕ) : ℝ) ≤ r' := by exact_mod_cast hrr'
    push_cast at this a1 a2
    linarith
  have hr1 : r' = r + 1 := by omega
  subst hr1
  rcases lt_trichotomy s' s with hlt | rfl | hgt
  · -- the upper cell is to the left
    exfalso
    have hst := h.stag (r + 1) s (by omega) hr' (by omega) hs
    simp only [Nat.add_sub_cancel] at hst
    have := h.X_le (r := r + 1) (show s' + 1 ≤ s by omega) hs.le
    linarith
  · linarith
  · rcases (show s' = s + 1 ∨ s + 2 ≤ s' by omega) with rfl | hgt'
    · -- the diagonal pair shares the cut
      rw [mem_full] at hp hq
      have a1 := hp.2.2.2.2.2 hr' hs'
      have a2 := hq.2.2.2.2.1 (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at a2
      rw [he] at a1
      linarith
    · exfalso
      have a1 := abs_le.1 (h.nearX r (s + 1) (by omega))
      have a2 := abs_le.1 (h.nearX (r + 1) s' (by omega))
      have : ((s + 2 : ℕ) : ℝ) ≤ s' := by exact_mod_cast hgt'
      push_cast at this a1 a2
      linarith

theorem disj_full {s r s' r' : ℕ} (hs : s < τ.W) (hr : r < τ.H) (hs' : s' < τ.W)
    (hr' : r' < τ.H) (hne : (s, r) ≠ (s', r')) :
    Disjoint (interior (HSet (τ.full s r))) (interior (HSet (τ.full s' r'))) := by
  rcases lt_trichotomy r r' with hlt | rfl | hgt
  · exact disj_of_below (h.below_full hs hs' hlt hr')
  · have : s ≠ s' := fun e => hne (by rw [e])
    rcases lt_or_gt_of_ne this with hlt | hgt
    · exact h.disj_full_row hlt hs'
    · exact (h.disj_full_row hgt hs).symm
  · exact (disj_of_below (h.below_full hs' hs hgt hr)).symm

end OK

end Tmpl

end

end Hull.Cham
