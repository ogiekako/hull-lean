import Cham.TmplTile

/-!
# The grid of the perimeter template

The grid of `sec:alsgrid` is the grid of the area reduction (`Cham.Tmpl`: staggered seams,
junction cuts, side anchors) without top triangles. `GridOK` collects only the conditions on the
seams that the covering argument of `Cham.TmplTile` uses (the area conditions `Tmpl.OK` include
the subset property of exponentially separated seams, which the perimeter grid does not have).
The proofs are those of `Cham.Tmpl` and `Cham.TmplTile`, restated for `GridOK`.
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

/-- The conditions on the seams of the grid. -/
structure GridOK (τ : Tmpl) (β : ℝ) : Prop where
  W2 : 2 ≤ τ.W
  H3 : 3 ≤ τ.H
  X0 : ∀ r, τ.X r 0 = 0
  XW : ∀ r, τ.X r τ.W = τ.W
  Y0 : ∀ s, τ.Y 0 s = 0
  YH : ∀ s, τ.Y τ.H s = τ.H
  nearX : ∀ r s, s ≤ τ.W → |τ.X r s - s| ≤ β
  nearY : ∀ r s, r ≤ τ.H → |τ.Y r s - r| ≤ β
  β0 : 0 ≤ β
  β_lt : β < 1 / 100
  stag : ∀ r s, 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W → 0 < τ.X (r - 1) s - τ.X r s
  stagY : ∀ r s, 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W →
    τ.Y r (s - 1) - τ.Y r s = τ.lam r s * (τ.X (r - 1) s - τ.X r s)
  lam_pos : ∀ r s, 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W → 0 < τ.lam r s

namespace GridOK

variable {τ : Tmpl} {β : ℝ}

open Tmpl

variable (h : GridOK τ β)
include h



theorem X_lt {r s s' : ℕ} (hss : s < s') (hs' : s' ≤ τ.W) : τ.X r s + 1 - 3 * β ≤ τ.X r s' := by
  have h1 := abs_le.1 (h.nearX r s (by omega))
  have h2 := abs_le.1 (h.nearX r s' hs')
  have : (s : ℝ) + 1 ≤ s' := by exact_mod_cast hss
  linarith [h.β0]

theorem X_le {r s s' : ℕ} (hss : s ≤ s') (hs' : s' ≤ τ.W) : τ.X r s ≤ τ.X r s' := by
  rcases hss.lt_or_eq with hss | rfl
  · linarith [h.X_lt (r := r) hss hs', h.β_lt]
  · exact le_rfl

theorem Y_lt {r r' s : ℕ} (hrr : r < r') (hr' : r' ≤ τ.H) : τ.Y r s + 1 - 3 * β ≤ τ.Y r' s := by
  have h1 := abs_le.1 (h.nearY r s (by omega))
  have h2 := abs_le.1 (h.nearY r' s hr')
  have : (r : ℝ) + 1 ≤ r' := by exact_mod_cast hrr
  linarith [h.β0]

theorem Y_le {r r' s : ℕ} (hrr : r ≤ r') (hr' : r' ≤ τ.H) : τ.Y r s ≤ τ.Y r' s := by
  rcases hrr.lt_or_eq with hrr | rfl
  · linarith [h.Y_lt (s := s) hrr hr', h.β_lt]
  · exact le_rfl

theorem X_nonneg {r s : ℕ} (hs : s ≤ τ.W) : 0 ≤ τ.X r s := by
  rw [← h.X0 r]; exact h.X_le (Nat.zero_le _) hs

theorem X_leW {r s : ℕ} (hs : s ≤ τ.W) : τ.X r s ≤ τ.W := by
  rw [← h.XW r]; exact h.X_le hs le_rfl

theorem Y_nonneg {r s : ℕ} (hr : r ≤ τ.H) : 0 ≤ τ.Y r s := by
  rw [← h.Y0 s]; exact h.Y_le (Nat.zero_le _) hr

theorem Y_leH {r s : ℕ} (hr : r ≤ τ.H) : τ.Y r s ≤ τ.H := by
  rw [← h.YH s]; exact h.Y_le hr le_rfl

/-- Consecutive rows: the seam of the upper row is to the left. -/
theorem X_succ_le (r s : ℕ) (hr : r + 1 < τ.H) (hs : s ≤ τ.W) : τ.X (r + 1) s ≤ τ.X r s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [h.X0, h.X0]
  rcases hs.lt_or_eq with hs | rfl
  · have := h.stag (r + 1) s (by omega) hr hs0 hs
    simp only [Nat.add_sub_cancel] at this
    linarith
  · rw [h.XW, h.XW]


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


end GridOK

end

end Hull.Per
