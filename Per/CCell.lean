import Per.PCell
import Cham.Place

/-!
# Half-planes of the cells of the perimeter grid (completeness)

The points of a good cell `g : PCellG` of the perimeter grid satisfy the rows of its sides, its
corner cuts, its roof and its slanted top (`PCellG.natRows`). This file states them as the
inequalities used to separate placed cells (the perimeter analogue of `Cham.Lay.CellG'`):

* `box`: `xL ≤ x ≤ xR` and `yB ≤ y`;
* `top_le`: `y ≤ yT` without a roof, `y ≤` the tip height under a roof (`top_roof`);
* `sw_line`, `se_line`, `ne_line`, `nw_line`: the corner cuts as half-planes;
* `slant_true_line`, `slant_false_line`: the slanted tops as half-planes.
-/

namespace Hull.Per

open Hull.Cham Hull.Cham.Lay Set Matrix

namespace PCellG'

open PCellG

variable {g : PCellG} (h : g.Good) {q : P} (hq : q ∈ (PCellG.toVL h).set)
include hq

theorem row_le {x : P × ℝ} (hx : x ∈ g.natRows) : x.1 ⬝ᵥ q ≤ x.2 := by
  rw [← PCellG.hSet_toVL h] at hq; exact hq x hx

theorem box : (g.xL : ℝ) ≤ q 0 ∧ q 0 ≤ g.xR ∧ (g.yB : ℝ) ≤ q 1 := by
  have h1 := row_le h hq (x := (![0, -1], -(g.yB : ℝ))) (by unfold natRows; simp)
  have h2 := row_le h hq (x := (![1, 0], (g.xR : ℝ))) (by unfold natRows; simp)
  have h3 := row_le h hq (x := (![-1, 0], -(g.xL : ℝ))) (by unfold natRows; simp)
  simp only [dot_two, cons_val_zero, cons_val_one] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem top_flat (hr : g.roof = none) (hs : g.slant = none) : q 1 ≤ g.yT := by
  have h1 := row_le h hq (x := (![0, 1], (g.yT : ℝ))) (by unfold natRows; rw [hr, hs]; simp)
  simp only [dot_two, cons_val_zero, cons_val_one] at h1
  linarith

theorem top_roof {t : ℚ × ℚ} (hr : g.roof = some t) : q 1 ≤ t.2 := by
  obtain ⟨-, -, hx1, hx2, hy⟩ := h.roof t hr
  have h1 := row_le h hq (x := segRow (qp (g.xR, g.yT)) (qp t)) (by unfold natRows; rw [hr]; simp)
  have h2 := row_le h hq (x := segRow (qp t) (qp (g.xL, g.yT))) (by unfold natRows; rw [hr]; simp)
  rw [segRow_le_iff] at h1 h2
  simp only [qp0, qp1] at h1 h2
  obtain ⟨b1, b2, -⟩ := box h hq
  have hx1' : (g.xL : ℝ) < t.1 := by exact_mod_cast hx1
  have hx2' : (t.1 : ℝ) < g.xR := by exact_mod_cast hx2
  have hy' : (g.yT : ℝ) < t.2 := by exact_mod_cast hy
  by_contra hc
  rw [not_le] at hc
  rcases le_total (q 0) t.1 with hq0 | hq0
  · nlinarith
  · nlinarith

/-- The slanted top going down to the left: below the line from `(xR, yT)` to `(xL, y)`. -/
theorem slant_true_le {y : ℚ} (hs : g.slant = some (true, y)) :
    0 ≤ ((g.xL : ℝ) - g.xR) * (q 1 - g.yT) - ((y : ℝ) - g.yT) * (q 0 - g.xR) := by
  have hr : g.roof = none := by
    rcases hr : g.roof with _ | t
    · rfl
    · exact absurd (h.slant_of_roof hr) (by rw [hs]; exact Option.some_ne_none _)
  have h1 := row_le h hq (x := segRow (qp (g.xR, g.yT)) (qp (g.xL, y)))
    (by unfold natRows; rw [hr, hs]; simp)
  rw [segRow_le_iff] at h1
  simp only [qp0, qp1] at h1
  linarith

/-- The slanted top going up to the left: below the line from `(xR, y)` to `(xL, yT)`. -/
theorem slant_false_le {y : ℚ} (hs : g.slant = some (false, y)) :
    0 ≤ ((g.xL : ℝ) - g.xR) * (q 1 - y) - ((g.yT : ℝ) - y) * (q 0 - g.xR) := by
  have hr : g.roof = none := by
    rcases hr : g.roof with _ | t
    · rfl
    · exact absurd (h.slant_of_roof hr) (by rw [hs]; exact Option.some_ne_none _)
  have h1 := row_le h hq (x := segRow (qp (g.xR, y)) (qp (g.xL, g.yT)))
    (by unfold natRows; rw [hr, hs]; simp)
  rw [segRow_le_iff] at h1
  simp only [qp0, qp1] at h1
  linarith

/-- Under a slanted top the cell lies below `yT`. -/
theorem top_slant {b : Bool} {y : ℚ} (hs : g.slant = some (b, y)) : q 1 ≤ g.yT := by
  obtain ⟨-, -, -, hy⟩ := h.slant b y hs
  have hy' : (y : ℝ) < g.yT := by exact_mod_cast hy
  obtain ⟨bb1, bb2, -⟩ := box h hq
  have hxLR : (g.xL : ℝ) < g.xR := by
    have hb := h.bot
    have hsw := h.sw
    have hse := h.se
    unfold b0 b1 at hb
    rcases e1 : g.sw with _ | c1 <;> rcases e2 : g.se with _ | c2 <;>
      simp only [e1, e2, Option.map_none, Option.map_some, Option.getD_none,
        Option.getD_some] at hb
    · exact_mod_cast hb
    · have := (hse c2 e2).1; exact_mod_cast hb.trans this
    · have := (hsw c1 e1).1; exact_mod_cast this.trans hb
    · have := (hsw c1 e1).1; have := (hse c2 e2).1; exact_mod_cast (by linarith : g.xL < g.xR)
  rcases b
  · have := slant_false_le h hq hs
    by_contra hc
    rw [not_le] at hc
    nlinarith
  · have := slant_true_le h hq hs
    by_contra hc
    rw [not_le] at hc
    nlinarith

/-- **The upper bound of a cell**: its top, or the tip of its roof. -/
theorem top_le : q 1 ≤ (g.roof.map Prod.snd).getD g.yT := by
  rcases hr : g.roof with _ | t
  · simp only [Option.map_none, Option.getD_none]
    rcases hs : g.slant with _ | ⟨b, y⟩
    · exact top_flat h hq hr hs
    · exact top_slant h hq hs
  · exact top_roof h hq hr

theorem sw_le {c : ℚ × ℚ} (hc : g.sw = some c) :
    0 ≤ ((c.1 : ℝ) - g.xL) * (q 1 - c.2) + ((c.2 : ℝ) - g.yB) * (q 0 - g.xL) := by
  have h1 := row_le h hq (x := segRow (qp (g.xL, c.2)) (qp (c.1, g.yB)))
    (by unfold natRows; rw [hc]; simp)
  rw [segRow_le_iff] at h1
  simp only [qp0, qp1] at h1
  linarith

theorem se_le {c : ℚ × ℚ} (hc : g.se = some c) :
    0 ≤ ((g.xR : ℝ) - c.1) * (q 1 - g.yB) - ((c.2 : ℝ) - g.yB) * (q 0 - c.1) := by
  have h1 := row_le h hq (x := segRow (qp (c.1, g.yB)) (qp (g.xR, c.2)))
    (by unfold natRows; rw [hc]; simp)
  rw [segRow_le_iff] at h1
  simp only [qp0, qp1] at h1
  linarith

theorem ne_le (hr : g.roof = none) (hs : g.slant = none) {c : ℚ × ℚ} (hc : g.ne = some c) :
    0 ≤ ((c.2 : ℝ) - g.xR) * (q 1 - c.1) - ((g.yT : ℝ) - c.1) * (q 0 - g.xR) := by
  have h1 := row_le h hq (x := segRow (qp (g.xR, c.1)) (qp (c.2, g.yT)))
    (by unfold natRows; rw [hr, hs, hc]; simp)
  rw [segRow_le_iff] at h1
  simp only [qp0, qp1] at h1
  linarith

theorem nw_le (hr : g.roof = none) (hs : g.slant = none) {c : ℚ × ℚ} (hc : g.nw = some c) :
    0 ≤ ((g.xL : ℝ) - c.1) * (q 1 - g.yT) - ((c.2 : ℝ) - g.yT) * (q 0 - c.1) := by
  have h1 := row_le h hq (x := segRow (qp (c.1, g.yT)) (qp (g.xL, c.2)))
    (by unfold natRows; rw [hr, hs, hc]; simp)
  rw [segRow_le_iff] at h1
  simp only [qp0, qp1] at h1
  linarith

/-- The cut at the upper right as a half-plane. -/
theorem ne_line (hr : g.roof = none) (hs : g.slant = none) {c : ℚ × ℚ} (hc : g.ne = some c)
    {L A : ℝ} (hA : 0 < A) (e1 : (c.2 : ℝ) - g.xR = -A) (e2 : (g.yT : ℝ) - c.1 = L * A) :
    L * q 0 + q 1 ≤ c.1 + L * g.xR := by
  have h1 := ne_le h hq hr hs hc
  rw [e1, e2] at h1
  have := neg_of hA (show 0 ≤ -A * (q 1 - c.1 + L * (q 0 - g.xR)) by linarith)
  linarith

/-- The cut at the upper left as a half-plane. -/
theorem nw_line (hr : g.roof = none) (hs : g.slant = none) {c : ℚ × ℚ} (hc : g.nw = some c)
    {M A : ℝ} (hA : 0 < A) (e1 : (g.xL : ℝ) - c.1 = -A) (e2 : (c.2 : ℝ) - g.yT = -(M * A)) :
    q 1 - M * q 0 ≤ g.yT - M * c.1 := by
  have h1 := nw_le h hq hr hs hc
  rw [e1, e2] at h1
  have := neg_of hA (show 0 ≤ -A * (q 1 - g.yT - M * (q 0 - c.1)) by linarith)
  linarith

/-- The cut at the lower left as a half-plane. -/
theorem sw_line {c : ℚ × ℚ} (hc : g.sw = some c) {L A : ℝ} (hA : 0 < A)
    (e1 : (c.1 : ℝ) - g.xL = A) (e2 : (c.2 : ℝ) - g.yB = L * A) :
    c.2 + L * g.xL ≤ L * q 0 + q 1 := by
  have h1 := sw_le h hq hc
  rw [e1, e2] at h1
  have := pos_of hA (show 0 ≤ A * (q 1 - c.2 + L * (q 0 - g.xL)) by linarith)
  linarith

/-- The cut at the lower right as a half-plane. -/
theorem se_line {c : ℚ × ℚ} (hc : g.se = some c) {M A : ℝ} (hA : 0 < A)
    (e1 : (g.xR : ℝ) - c.1 = A) (e2 : (c.2 : ℝ) - g.yB = M * A) :
    g.yB - M * c.1 ≤ q 1 - M * q 0 := by
  have h1 := se_le h hq hc
  rw [e1, e2] at h1
  have := pos_of hA (show 0 ≤ A * (q 1 - g.yB - M * (q 0 - c.1)) by linarith)
  linarith

/-- The slanted top going down to the left, of slope `M > 0`, as a half-plane. -/
theorem slant_true_line {y : ℚ} (hs : g.slant = some (true, y)) {M A : ℝ} (hA : 0 < A)
    (e1 : (g.xR : ℝ) - g.xL = A) (e2 : (g.yT : ℝ) - y = M * A) :
    q 1 - M * q 0 ≤ g.yT - M * g.xR := by
  have h1 := slant_true_le h hq hs
  have e1' : (g.xL : ℝ) - g.xR = -A := by linarith
  have e2' : (y : ℝ) - g.yT = -(M * A) := by linarith
  rw [e1', e2'] at h1
  have := neg_of hA (show 0 ≤ -A * (q 1 - g.yT - M * (q 0 - g.xR)) by linarith)
  linarith

/-- The slanted top going up to the left, of slope `-M < 0`, as a half-plane. -/
theorem slant_false_line {y : ℚ} (hs : g.slant = some (false, y)) {M A : ℝ} (hA : 0 < A)
    (e1 : (g.xR : ℝ) - g.xL = A) (e2 : (g.yT : ℝ) - y = M * A) :
    q 1 + M * q 0 ≤ g.yT + M * g.xL := by
  have h1 := slant_false_le h hq hs
  have e1' : (g.xL : ℝ) - g.xR = -A := by linarith
  have e2' : (g.yT : ℝ) - y = M * A := e2
  rw [e1', e2'] at h1
  have := neg_of hA (show 0 ≤ -A * (q 1 - y + M * (q 0 - g.xR)) by linarith)
  have : (y : ℝ) = g.yT - M * A := by linarith
  have : M * (g.xR : ℝ) - M * A = M * g.xL := by rw [← e1]; ring
  linarith

end PCellG'

end Hull.Per
