import Per.RigScan
import Per.Grid

/-!
# The full cells of the perimeter grid are nearly unit boxes

Under `GridOK τ β` with `β ≤ 1/200`, the full cells `τ.full s r` with their boxes `τ.lo`, `τ.hi`
satisfy `Boxy` with band `2 β` (`GridOK.boxy`): a line at least `2 β` inside the band of a cell
avoids its corner cuts, since the seams are within `β` of the integers. The template cells of a row
(column) end where the next begins (`GridOK.line`).
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

namespace GridOK

variable {τ : Tmpl} {β : ℝ} (h : GridOK τ β)
include h

omit h in
theorem lo0 (k : Cell τ.D) : τ.lo k 0 = τ.X (k 1) (k 0) := rfl
omit h in
theorem lo1 (k : Cell τ.D) : τ.lo k 1 = τ.Y (k 1) (k 0) := rfl
omit h in
theorem hi0 (k : Cell τ.D) : τ.hi k 0 = τ.X (k 1) ((k 0 : ℕ) + 1) := rfl
omit h in
theorem hi1 (k : Cell τ.D) : τ.hi k 1 = τ.Y ((k 1 : ℕ) + 1) (k 0) := rfl

omit h in
theorem cell_lt' (k : Cell τ.D) : (k 0 : ℕ) < τ.W ∧ (k 1 : ℕ) < τ.H := ⟨(k 0).isLt, (k 1).isLt⟩

theorem band2 (k : Cell τ.D) (c : Fin 2) (x : P) (h1 : τ.lo k c ≤ x c) (h2 : x c ≤ τ.hi k c)
    (h3 : τ.lo k c.rev + 2 * β ≤ x c.rev) (h4 : x c.rev ≤ τ.hi k c.rev - 2 * β) :
    x ∈ HSet (τ.full (k 0) (k 1)) := by
  obtain ⟨hs, hr⟩ := cell_lt' k
  rw [Tmpl.mem_full]
  have hβ := h.β0
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, show (0 : Fin 2).rev = 1 from rfl, lo0, lo1,
      hi0, hi1] at h1 h2 h3 h4
    have y1 := abs_le.1 (h.nearY (k 1) (k 0) hr.le)
    have y2 := abs_le.1 (h.nearY ((k 1 : ℕ) + 1) (k 0) hr)
    push_cast at y2
    refine ⟨h1, h2, by linarith, by linarith, fun hr1 hs1 => ?_, fun hr1 hs1 => ?_⟩
    · have hl := h.lam_pos _ _ hr1 hr hs1 hs
      have y3 := abs_le.1 (h.nearY (k 1) ((k 0 : ℕ) - 1) hr.le)
      have := mul_le_mul_of_nonneg_left h1 hl.le
      linarith
    · have hl := h.lam_pos _ _ (by omega) hr1 (by omega) hs1
      have hst := h.stagY _ _ (by omega) hr1 (by omega) hs1
      simp only [Nat.add_sub_cancel] at hst
      have y3 := abs_le.1 (h.nearY ((k 1 : ℕ) + 1) ((k 0 : ℕ) + 1) hr)
      push_cast at y3
      have := mul_le_mul_of_nonneg_left h2 hl.le
      linarith
  · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 2).rev = 0 from rfl, lo0, lo1,
      hi0, hi1] at h1 h2 h3 h4
    have x1 := abs_le.1 (h.nearX (k 1) (k 0) hs.le)
    have x2 := abs_le.1 (h.nearX (k 1) ((k 0 : ℕ) + 1) hs)
    push_cast at x2
    refine ⟨by linarith, by linarith, h1, h2, fun hr1 hs1 => ?_, fun hr1 hs1 => ?_⟩
    · have hl := h.lam_pos _ _ hr1 hr hs1 hs
      have hst := h.stagY _ _ hr1 hr hs1 hs
      have x3 := abs_le.1 (h.nearX ((k 1 : ℕ) - 1) (k 0) hs.le)
      have := mul_le_mul_of_nonneg_left (show τ.X ((k 1 : ℕ) - 1) (k 0) ≤ x 0 by linarith) hl.le
      linarith
    · have hl := h.lam_pos _ _ (by omega) hr1 (by omega) hs1
      have x3 := abs_le.1 (h.nearX ((k 1 : ℕ) + 1) ((k 0 : ℕ) + 1) hs)
      push_cast at x3
      have := mul_le_mul_of_nonneg_left (show x 0 ≤ τ.X ((k 1 : ℕ) + 1) ((k 0 : ℕ) + 1) by
        linarith) hl.le
      linarith

/-- **The full cells are nearly unit boxes.** -/
theorem boxy (hβ : β ≤ 1 / 200) :
    Boxy τ.D τ.lo τ.hi β (2 * β) (fun k => HSet (τ.full (k 0) (k 1))) where
  near_lo := fun k c => by
    obtain ⟨hs, hr⟩ := cell_lt' k
    fin_cases c
    · exact h.nearX _ _ hs.le
    · exact h.nearY _ _ hr.le
  near_hi := fun k c => by
    obtain ⟨hs, hr⟩ := cell_lt' k
    fin_cases c
    · have := h.nearX (k 1) ((k 0 : ℕ) + 1) hs
      push_cast at this
      exact this
    · have := h.nearY ((k 1 : ℕ) + 1) (k 0) hr
      push_cast at this
      exact this
  band := fun k c x h1 h2 h3 h4 => h.band2 k c x h1 h2 h3 h4
  box := fun k x hx => by
    rw [Tmpl.mem_full] at hx
    intro c
    fin_cases c
    · exact ⟨hx.1, hx.2.1⟩
    · exact ⟨hx.2.2.1, hx.2.2.2.1⟩
  meas := fun k => (isClosed_hSet _).measurableSet
  β0 := h.β0
  γ0 := by have := h.β0; linarith
  β1 := by linarith
  γ1 := by linarith

theorem sum_row (k : Cell τ.D) :
    ∑ k' ∈ Finset.univ.filter (fun k' : Cell τ.D => k' 1 = k 1 ∧ k' 0 < k 0),
      (τ.X (k' 1) ((k' 0 : ℕ) + 1) - τ.X (k' 1) (k' 0)) = τ.X (k 1) (k 0) := by
  rw [Finset.sum_nbij (fun k' : Cell τ.D => (k' 0 : ℕ)) (t := Finset.range (k 0))
    (g := fun s => τ.X (k 1) (s + 1) - τ.X (k 1) s)]
  · rw [Finset.sum_range_sub (fun s => τ.X (k 1) s), h.X0, sub_zero]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_range.2 ha.2
  · intro a ha b hb e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at ha hb
    exact cell_ext 0 (Fin.ext e) (by rw [show (0 : Fin 2).rev = 1 from rfl, ha.1, hb.1])
  · intro s hs
    have hs' := Finset.mem_range.1 hs
    refine ⟨mk2 (D := τ.D) ⟨s, by have := (k 0).isLt; omega⟩ (k 1), ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq]
    exact ⟨rfl, Fin.mk_lt_mk.2 hs'⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [ha.1]

theorem sum_col (k : Cell τ.D) :
    ∑ k' ∈ Finset.univ.filter (fun k' : Cell τ.D => k' 0 = k 0 ∧ k' 1 < k 1),
      (τ.Y ((k' 1 : ℕ) + 1) (k' 0) - τ.Y (k' 1) (k' 0)) = τ.Y (k 1) (k 0) := by
  rw [Finset.sum_nbij (fun k' : Cell τ.D => (k' 1 : ℕ)) (t := Finset.range (k 1))
    (g := fun r => τ.Y (r + 1) (k 0) - τ.Y r (k 0))]
  · rw [Finset.sum_range_sub (fun r => τ.Y r (k 0)), h.Y0, sub_zero]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_range.2 ha.2
  · intro a ha b hb e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at ha hb
    exact cell_ext 1 (Fin.ext e) (by rw [show (1 : Fin 2).rev = 0 from rfl, ha.1, hb.1])
  · intro r hr
    have hr' := Finset.mem_range.1 hr
    refine ⟨mk2 (D := τ.D) (k 0) ⟨r, by have := (k 1).isLt; omega⟩, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq]
    exact ⟨rfl, Fin.mk_lt_mk.2 hr'⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [ha.1]

/-- **The template cells of a row end where the next begins.** -/
theorem line (k : Cell τ.D) (c : Fin 2) :
    τ.lo k c = ∑ k' ∈ Finset.univ.filter
      (fun k' : Cell τ.D => k' c.rev = k c.rev ∧ k' c < k c), (τ.hi k' c - τ.lo k' c) := by
  fin_cases c
  · exact (h.sum_row k).symm
  · exact (h.sum_col k).symm

end GridOK

end

end Hull.Per
