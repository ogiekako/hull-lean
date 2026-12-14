import Per.LayOK
import Per.Pocket
import Per.Shrink

/-!
# The template facts of the frame lock

The soundness theorem `Sys.sound` (Per/Sound.lean) takes four facts about the template pieces
`L.pt.L0 j` of the layout `L = (sys C k σ αη).play P` and the bottom pocket `pkBot w N` as
hypotheses. They are proved here, with the explicit radius `r₀ P = min pl δa / 20`.

* `margin_of_sq`, `mem_of_margin`: a margin `r` at `c` is the same as the closed square of radius
  `r` about `c` lying in the piece; so a margin gives the area `4 r²` (`volume_ge_of_margin`).
* `PT.L0_nz`: every row of every template piece has a nonzero normal (one coordinate is `± 1`
  or `12`).
* `PT.cen`, `PT.margin`: a center for every piece. A cell `(s, t)` is centered at
  `(s + 1/2, t + 1/2)`, far from its corner cuts, anchor cuts, plug slots and cut notches; a plug at
  distance `pl / 16` from its corner; an anchor at `a / 15` from its vertical side; a cut triangle
  halfway down from the apex; the fillers near their right-angled corners. The radius may be any
  `r ≤ gm / 4`, `16 r ≤ pl`, `20 r ≤ a` (every anchor slope `a`), provided the plug slopes are
  at most `4`.
* `cB`, `margin_pkBot`, `volume_pkBot_le`: the bottom pocket lies in a box of area `289 N² / 60`
  and has a margin `r ≤ 1` at `(1, N - 10 w + 1)`.
* `hvol_of`: the volume comparison of the lock from `3 s VB < (1 - s)² 4 r²`.
* `Sys.tmpl_facts`: the four hypotheses of `Sys.sound` for the layout of a core instance, under
  `SysPar` only.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix

noncomputable section

/-! ## Margins and squares -/

/-- **A square gives a margin.** If the closed square of radius `r` about `c` lies in `HSet L`,
then `L` has the margin `r` at `c`. -/
theorem margin_of_sq {L : RRep} {c : P} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y : P, |y 0 - c 0| ≤ r → |y 1 - c 1| ≤ r → y ∈ HSet L) : Margin L c r := by
  intro q hq
  set a : ℝ := if 0 ≤ q.1 0 then r else -r with ha
  set b : ℝ := if 0 ≤ q.1 1 then r else -r with hb
  have ha' : |a| ≤ r := by rw [ha]; split_ifs <;> simp [abs_of_nonneg hr]
  have hb' : |b| ≤ r := by rw [hb]; split_ifs <;> simp [abs_of_nonneg hr]
  have ea : q.1 0 * a = r * |q.1 0| := by
    rw [ha]; split_ifs with h0
    · rw [abs_of_nonneg h0]; ring
    · rw [abs_of_neg (not_le.1 h0)]; ring
  have eb : q.1 1 * b = r * |q.1 1| := by
    rw [hb]; split_ifs with h0
    · rw [abs_of_nonneg h0]; ring
    · rw [abs_of_neg (not_le.1 h0)]; ring
  have hy := h (c + ![a, b]) (by simpa using ha') (by simpa using hb') q hq
  have e : q.1 ⬝ᵥ (c + ![a, b]) = q.1 ⬝ᵥ c + (q.1 0 * a + q.1 1 * b) := by
    rw [dotProduct_add]
    congr 1
    simp [dotProduct, Fin.sum_univ_two]
  rw [e, ea, eb] at hy
  unfold wt
  linarith

/-- **A margin gives a square.** -/
theorem mem_of_margin {L : RRep} {c : P} {r : ℝ} (hm : Margin L c r) {y : P}
    (h0 : |y 0 - c 0| ≤ r) (h1 : |y 1 - c 1| ≤ r) : y ∈ HSet L := by
  intro q hq
  have hq' := hm q hq
  have e : q.1 ⬝ᵥ y = q.1 ⬝ᵥ c + (q.1 0 * (y 0 - c 0) + q.1 1 * (y 1 - c 1)) := by
    simp only [dotProduct, Fin.sum_univ_two]; ring
  have e0 : q.1 0 * (y 0 - c 0) ≤ |q.1 0| * r :=
    calc q.1 0 * (y 0 - c 0) ≤ |q.1 0 * (y 0 - c 0)| := le_abs_self _
      _ = |q.1 0| * |y 0 - c 0| := abs_mul _ _
      _ ≤ |q.1 0| * r := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
  have e1 : q.1 1 * (y 1 - c 1) ≤ |q.1 1| * r :=
    calc q.1 1 * (y 1 - c 1) ≤ |q.1 1 * (y 1 - c 1)| := le_abs_self _
      _ = |q.1 1| * |y 1 - c 1| := abs_mul _ _
      _ ≤ |q.1 1| * r := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  unfold wt at hq'
  rw [e]
  linarith

/-- A margin stays a margin for a smaller radius. -/
theorem Margin.mono {L : RRep} {c : P} {r r' : ℝ} (hm : Margin L c r) (h : r' ≤ r) :
    Margin L c r' := by
  intro q hq
  have := hm q hq
  have := mul_le_mul_of_nonneg_right h (wt_nonneg q.1)
  linarith

/-- The closed square of radius `r` about `c`. -/
def sqr (c : P) (r : ℝ) : Set P := Icc (fun i => c i - r) (fun i => c i + r)

theorem volume_sqr (c : P) {r : ℝ} (hr : 0 ≤ r) : volume (sqr c r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [sqr, Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- **A margin gives area.** -/
theorem volume_ge_of_margin {L : RRep} {c : P} {r : ℝ} (hm : Margin L c r) (hr : 0 ≤ r) :
    ENNReal.ofReal (4 * r ^ 2) ≤ volume (HSet L) := by
  rw [← volume_sqr c hr]
  refine measure_mono fun y hy => mem_of_margin hm ?_ ?_
  · obtain ⟨h1, h2⟩ := hy
    have a := h1 0; have b := h2 0
    simp only at a b
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hy
    have a := h1 1; have b := h2 1
    simp only at a b
    rw [abs_le]; constructor <;> linarith

/-! ## Nonzero normals -/

theorem vec_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : (![a, b] : P) ≠ 0 := by
  intro e
  rcases h with h | h
  · exact h (by simpa using congrFun e 0)
  · exact h (by simpa using congrFun e 1)

namespace PT

variable (π : PT)

/-- **Every row of every template piece has a nonzero normal.** -/
theorem L0_nz : ∀ j, ∀ q ∈ π.L0 j, q.1 ≠ 0 := by
  intro j q hq
  cases j with
  | fLow =>
    simp only [L0, fLow, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact vec_ne_zero (by norm_num)
  | fRight =>
    simp only [L0, fRight, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact vec_ne_zero (by norm_num)
  | cell k =>
    simp only [L0, cell, Tmpl.cell, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · simp only [Tmpl.full, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_ite_nil_right] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        exact vec_ne_zero (by norm_num)
    · rcases Tmpl.mem_extra_iff.1 hq with
        ⟨i, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ | ⟨j, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ <;>
        exact vec_ne_zero (by norm_num)
    · rcases mem_extraP_iff.1 hq with
        ⟨b, e, -, -, rfl⟩ | ⟨c, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ <;>
        exact vec_ne_zero (by norm_num)
  | ancL i =>
    simp only [L0, Tmpl.ancL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact vec_ne_zero (by norm_num)
  | ancR i =>
    simp only [L0, Tmpl.ancR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact vec_ne_zero (by norm_num)
  | plug b e =>
    simp only [L0, plug, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact vec_ne_zero (by norm_num)
  | triL c =>
    simp only [L0, triL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact vec_ne_zero (by norm_num)
  | triR c =>
    simp only [L0, triR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact vec_ne_zero (by norm_num)

/-! ## Centers -/

/-- The centers of the template pieces. -/
def cen : PPc π → P
  | .fLow => ![1, -1]
  | .fRight => ![π.N + 1 / 4, π.N - 1]
  | .cell k => ![((k 0 : ℕ) : ℝ) + 1 / 2, ((k 1 : ℕ) : ℝ) + 1 / 2]
  | .ancL i => ![π.g.aL i / 15, π.g.Y (π.g.ar i) 0]
  | .ancR i => ![(π.g.W : ℝ) - π.g.aR i / 15, π.g.Y (π.g.ar i) (π.g.W - 1)]
  | .plug b e => ![π.px b e - π.pl / 16, π.pl / 16]
  | .triL c => ![π.XT (π.cc c - 1), π.H - π.dL c / 2]
  | .triR c => ![π.XT (π.cc c + 1), π.H - π.dR c / 2]

variable {π} {β gm δ M δ' r : ℝ}

/-! ## The margins piece by piece -/

theorem margin_fLow (hC : π.CoverOK β) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) :
    Margin π.fLow ![1, -1] r := by
  refine margin_of_sq hr0 fun y h0 h1 => ?_
  simp only [v0, v1] at h0 h1
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  have hW : (3 : ℝ) ≤ π.N := by
    unfold N; exact_mod_cast (show 3 ≤ π.g.W from hC.sq ▸ hC.grid.H3)
  rw [mem_fLow]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem margin_fRight (hC : π.CoverOK β) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) :
    Margin π.fRight ![π.N + 1 / 4, π.N - 1] r := by
  refine margin_of_sq hr0 fun y h0 h1 => ?_
  simp only [v0, v1] at h0 h1
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  have hW : (3 : ℝ) ≤ π.N := by
    unfold N; exact_mod_cast (show 3 ≤ π.g.W from hC.sq ▸ hC.grid.H3)
  rw [mem_fRight]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem margin_plug {b : Fin π.nB} {e : Fin 2} (hsg0 : 0 ≤ π.sg b) (hsg4 : π.sg b ≤ 4)
    (hr0 : 0 ≤ r) (hr : 16 * r ≤ π.pl) :
    Margin (π.plug b e) ![π.px b e - π.pl / 16, π.pl / 16] r := by
  refine margin_of_sq hr0 fun y h0 h1 => ?_
  simp only [v0, v1] at h0 h1
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  have hpl : 0 ≤ π.pl := by linarith
  have e1 : π.sg b * (-(π.pl / 8)) ≤ π.sg b * (y 0 - π.px b e) :=
    mul_le_mul_of_nonneg_left (by linarith) hsg0
  have e2 : 4 * (-(π.pl / 8)) ≤ π.sg b * (-(π.pl / 8)) := by nlinarith
  rw [mem_plug]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem margin_ancL (hA : π.AncOK M δ') (i : Fin π.g.nA) (hr0 : 0 ≤ r)
    (hr : 20 * r ≤ π.g.aL i) :
    Margin (π.g.ancL i) ![π.g.aL i / 15, π.g.Y (π.g.ar i) 0] r := by
  obtain ⟨-, -, a5⟩ := hA.aL i
  have ha : 0 ≤ π.g.aL i := by linarith
  refine margin_of_sq hr0 fun y h0 h1 => ?_
  simp only [v0, v1] at h0 h1
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  have e1 : π.g.aL i * (-(y 1 - π.g.Y (π.g.ar i) 0)) ≤ π.g.aL i * r :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have e2 : π.g.aL i * (y 1 - π.g.Y (π.g.ar i) 0) ≤ π.g.aL i * r :=
    mul_le_mul_of_nonneg_left b1 ha
  have e3 : π.g.aL i * r ≤ 1 / 5 * r := mul_le_mul_of_nonneg_right a5 hr0
  rw [Tmpl.mem_ancL]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem margin_ancR (hA : π.AncOK M δ') (i : Fin π.g.nA) (hr0 : 0 ≤ r)
    (hr : 20 * r ≤ π.g.aR i) :
    Margin (π.g.ancR i) ![(π.g.W : ℝ) - π.g.aR i / 15, π.g.Y (π.g.ar i) (π.g.W - 1)] r := by
  obtain ⟨-, -, a5⟩ := hA.aR i
  have ha : 0 ≤ π.g.aR i := by linarith
  refine margin_of_sq hr0 fun y h0 h1 => ?_
  simp only [v0, v1] at h0 h1
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  have e1 : π.g.aR i * (-(y 1 - π.g.Y (π.g.ar i) (π.g.W - 1))) ≤ π.g.aR i * r :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have e2 : π.g.aR i * (y 1 - π.g.Y (π.g.ar i) (π.g.W - 1)) ≤ π.g.aR i * r :=
    mul_le_mul_of_nonneg_left b1 ha
  have e3 : π.g.aR i * r ≤ 1 / 5 * r := mul_le_mul_of_nonneg_right a5 hr0
  rw [Tmpl.mem_ancR]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The depth of the left triangle of a cut. -/
theorem dL_bnd (hG : GridOK π.g β) (hK : π.CutOK gm δ) (c : Fin π.nC) :
    gm * (1 - 2 * β) ≤ π.dL c ∧ π.dL c ≤ 1 / 8 * (1 + 2 * β) := by
  have hgap := π.XT_gap hG (s := π.cc c) (by have := hK.cc2 c; omega)
    (by have := hK.ccW c; omega)
  obtain ⟨g0, g1⟩ := hK.gL c
  have hβ := hG.β_lt
  have hgm : 0 ≤ gm := hK.δ0.le.trans hK.δg
  unfold dL
  exact ⟨mul_le_mul g0 hgap.1 (by linarith) (by linarith),
    mul_le_mul g1 hgap.2 (by linarith) (by norm_num)⟩

/-- The depth of the right triangle of a cut. -/
theorem dR_bnd (hG : GridOK π.g β) (hK : π.CutOK gm δ) (c : Fin π.nC) :
    gm * (1 - 2 * β) ≤ π.dR c ∧ π.dR c ≤ 1 / 8 * (1 + 2 * β) := by
  have hgap := π.XT_gap hG (s := π.cc c + 1) (by omega) (by have := hK.ccW c; omega)
  simp only [Nat.add_sub_cancel] at hgap
  obtain ⟨g0, g1⟩ := hK.gR c
  have hβ := hG.β_lt
  have hgm : 0 ≤ gm := hK.δ0.le.trans hK.δg
  unfold dR
  exact ⟨mul_le_mul g0 hgap.1 (by linarith) (by linarith),
    mul_le_mul g1 hgap.2 (by linarith) (by norm_num)⟩

theorem margin_triL (hG : GridOK π.g β) (hK : π.CutOK gm δ) (c : Fin π.nC) (hr0 : 0 ≤ r)
    (hr : 4 * r ≤ gm) : Margin (π.triL c) ![π.XT (π.cc c - 1), π.H - π.dL c / 2] r := by
  obtain ⟨d0, -⟩ := dL_bnd hG hK c
  have hβ := hG.β_lt
  have hgm : 0 ≤ gm := hK.δ0.le.trans hK.δg
  have hgb : gm * β ≤ gm * (1 / 100) := mul_le_mul_of_nonneg_left hβ.le hgm
  obtain ⟨g0, g1⟩ := hK.gL c
  obtain ⟨f0, f1⟩ := hK.fL c
  refine margin_of_sq hr0 fun y h0 h1 => ?_
  simp only [v0, v1] at h0 h1
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  have e1 : π.gL c * (y 0 - π.XT (π.cc c - 1)) ≤ π.gL c * r :=
    mul_le_mul_of_nonneg_left a1 (by linarith)
  have e2 : π.gL c * r ≤ 1 / 8 * r := mul_le_mul_of_nonneg_right g1 hr0
  have e3 : π.fL c * (-(y 0 - π.XT (π.cc c - 1))) ≤ π.fL c * r :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e4 : π.fL c * r ≤ 1 / 2 * r := mul_le_mul_of_nonneg_right f1 hr0
  rw [mem_triL]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem margin_triR (hG : GridOK π.g β) (hK : π.CutOK gm δ) (c : Fin π.nC) (hr0 : 0 ≤ r)
    (hr : 4 * r ≤ gm) : Margin (π.triR c) ![π.XT (π.cc c + 1), π.H - π.dR c / 2] r := by
  obtain ⟨d0, -⟩ := dR_bnd hG hK c
  have hβ := hG.β_lt
  have hgm : 0 ≤ gm := hK.δ0.le.trans hK.δg
  have hgb : gm * β ≤ gm * (1 / 100) := mul_le_mul_of_nonneg_left hβ.le hgm
  obtain ⟨g0, g1⟩ := hK.gR c
  obtain ⟨f0, f1⟩ := hK.fR c
  refine margin_of_sq hr0 fun y h0 h1 => ?_
  simp only [v0, v1] at h0 h1
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  have e1 : π.gR c * (-(y 0 - π.XT (π.cc c + 1))) ≤ π.gR c * r :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e2 : π.gR c * r ≤ 1 / 8 * r := mul_le_mul_of_nonneg_right g1 hr0
  have e3 : π.fR c * (y 0 - π.XT (π.cc c + 1)) ≤ π.fR c * r :=
    mul_le_mul_of_nonneg_left a1 (by linarith)
  have e4 : π.fR c * r ≤ 1 / 2 * r := mul_le_mul_of_nonneg_right f1 hr0
  rw [mem_triR]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The margin of a cell** at the center of its square: the corner cuts, the anchor cuts, the
plug slots (bottom row) and the cut notches (top row) all stay away from the center. -/
theorem margin_cell (hC : π.CoverOK β) (hK : π.CutOK gm δ) (hA : π.AncOK M δ')
    (hsg : ∀ b, 0 ≤ π.sg b) (hpl : π.pl ≤ 1 / 10) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    {s t : ℕ} (hsW : s < π.g.W) (htH : t < π.g.H) :
    Margin (π.cell s t) ![(s : ℝ) + 1 / 2, (t : ℝ) + 1 / 2] r := by
  have hG := hC.grid
  have hβ := hG.β_lt
  have hβ0 := hG.β0
  refine margin_of_sq hr0 fun y h0 h1 => ?_
  simp only [v0, v1] at h0 h1
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  have xs := abs_le.1 (hG.nearX t s hsW.le)
  have xs1 := abs_le.1 (hG.nearX t (s + 1) hsW)
  have yt := abs_le.1 (hG.nearY t s htH.le)
  have yt1 := abs_le.1 (hG.nearY (t + 1) s htH)
  push_cast at xs1 yt1
  rw [mem_cell, Tmpl.mem_cell, Tmpl.mem_full]
  refine ⟨⟨⟨by linarith, by linarith, by linarith, by linarith, fun h1 h2 => ?_, fun h1 h2 => ?_⟩,
    ?_⟩, ?_⟩
  · -- the lower left corner cut
    have hl := hG.lam_pos t s h1 htH h2 hsW
    have yb := abs_le.1 (hG.nearY t (s - 1) htH.le)
    have : π.g.lam t s * π.g.X t s ≤ π.g.lam t s * y 0 :=
      mul_le_mul_of_nonneg_left (by linarith) hl.le
    linarith
  · -- the upper right corner cut
    have hl := hG.lam_pos (t + 1) (s + 1) (by omega) h1 (by omega) h2
    have xb := abs_le.1 (hG.nearX (t + 1) (s + 1) hsW)
    push_cast at xb
    have : π.g.lam (t + 1) (s + 1) * y 0 ≤ π.g.lam (t + 1) (s + 1) * π.g.X (t + 1) (s + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hl.le
    linarith
  · -- the anchor cuts (there are no top triangles)
    intro q hq
    rcases Tmpl.mem_extra_iff.1 hq with
      ⟨i, ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩⟩ | ⟨j, -⟩
    · have ha := (hC.aL_pos i).le
      have ya := abs_le.1 (hG.nearY (π.g.ar i) 0 (by have := hA.arH i; omega))
      rw [e2] at ya; push_cast at ya
      have hs0 : (s : ℝ) = 0 := by rw [e1]; simp
      have : π.g.aL i * (y 1 - π.g.Y (t + 1) 0 + 1 / 5) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
      simp only [Tmpl.cutLlo, dot_vec, e2]
      linarith
    · have ha := (hC.aL_pos i).le
      have ya := abs_le.1 (hG.nearY (π.g.ar i) 0 (by have := hA.arH i; omega))
      rw [e2] at ya
      have hs0 : (s : ℝ) = 0 := by rw [e1]; simp
      have : π.g.aL i * (π.g.Y t 0 + 1 / 5 - y 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
      simp only [Tmpl.cutLup, dot_vec, e2]
      linarith
    · have ha := (hC.aR_pos i).le
      have ya := abs_le.1 (hG.nearY (π.g.ar i) (π.g.W - 1) (by have := hA.arH i; omega))
      rw [e2] at ya; push_cast at ya
      have hs0 : (s : ℝ) + 1 = π.g.W := by exact_mod_cast e1
      have : π.g.aR i * (y 1 - π.g.Y (t + 1) (π.g.W - 1) + 1 / 5) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
      simp only [Tmpl.cutRlo, dot_vec, e2]
      linarith
    · have ha := (hC.aR_pos i).le
      have ya := abs_le.1 (hG.nearY (π.g.ar i) (π.g.W - 1) (by have := hA.arH i; omega))
      rw [e2] at ya
      have hs0 : (s : ℝ) + 1 = π.g.W := by exact_mod_cast e1
      have : π.g.aR i * (π.g.Y t (π.g.W - 1) + 1 / 5 - y 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
      simp only [Tmpl.cutRup, dot_vec, e2]
      linarith
    · have h0 : π.g.nT = 0 := hC.nT
      have := j.isLt
      omega
  · -- the plug slots and the cut notches
    intro q hq
    rcases mem_extraP_iff.1 hq with
      ⟨b, e, e1, e2, rfl⟩ | ⟨c, ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩⟩
    · -- a plug slot in the bottom row
      have ht0 : (t : ℝ) = 0 := by rw [e1]; simp
      have xp := abs_le.1 (hG.nearX 0 (s + 1) hsW)
      push_cast at xp
      have : π.sg b * (y 0 - π.g.X 0 (s + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hsg b) (by linarith)
      simp only [slot, px, dot_vec, e2]
      linarith
    · -- the outer side of a left triangle
      have hH : π.H = (t : ℝ) + 1 := by unfold H; rw [← e1]; push_cast; ring
      obtain ⟨-, d1⟩ := dL_bnd hG hK c
      have xp := abs_le.1 (hG.nearX (π.g.H - 1) (s + 1) hsW)
      push_cast at xp
      have : π.fL c * (y 0 - π.XT (s + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hC.fL_pos c) (by unfold XT; linarith)
      simp only [cutLo, dot_vec, show π.cc c - 1 = s + 1 by omega]
      linarith
    · -- the inner side of a left triangle
      have hH : π.H = (t : ℝ) + 1 := by unfold H; rw [← e1]; push_cast; ring
      obtain ⟨-, d1⟩ := dL_bnd hG hK c
      have xp := abs_le.1 (hG.nearX (π.g.H - 1) s hsW.le)
      have : π.gL c * (π.XT s - y 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hC.gL_pos c) (by unfold XT; linarith)
      simp only [cutLi, dot_vec, show π.cc c - 1 = s by omega]
      linarith
    · -- the inner side of a right triangle
      have hH : π.H = (t : ℝ) + 1 := by unfold H; rw [← e1]; push_cast; ring
      obtain ⟨-, d1⟩ := dR_bnd hG hK c
      have xp := abs_le.1 (hG.nearX (π.g.H - 1) (s + 1) hsW)
      push_cast at xp
      have : π.gR c * (y 0 - π.XT (s + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hC.gR_pos c) (by unfold XT; linarith)
      simp only [cutRi, dot_vec, e2]
      linarith
    · -- the outer side of a right triangle
      have hH : π.H = (t : ℝ) + 1 := by unfold H; rw [← e1]; push_cast; ring
      obtain ⟨-, d1⟩ := dR_bnd hG hK c
      have xp := abs_le.1 (hG.nearX (π.g.H - 1) s hsW.le)
      have : π.fR c * (π.XT s - y 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hC.fR_pos c) (by unfold XT; linarith)
      simp only [cutRo, dot_vec, e2]
      linarith

/-- **Every template piece has the margin `r` at its center**, if the plug slopes are at most `4`
and `r ≤ gm / 4`, `16 r ≤ pl`, `20 r ≤ a` for every anchor slope `a`. -/
theorem margin (hC : π.CoverOK β) (hK : π.CutOK gm δ) (hA : π.AncOK M δ')
    (hsg0 : ∀ b, 0 ≤ π.sg b) (hsg4 : ∀ b, π.sg b ≤ 4) (hpl : π.pl ≤ 1 / 10) (hr0 : 0 ≤ r)
    (hrg : 4 * r ≤ gm) (hrp : 16 * r ≤ π.pl) (hraL : ∀ i, 20 * r ≤ π.g.aL i)
    (hraR : ∀ i, 20 * r ≤ π.g.aR i) (j : PPc π) : Margin (π.L0 j) (π.cen j) r := by
  have hr : r ≤ 1 / 160 := by linarith
  cases j with
  | fLow => exact margin_fLow hC hr0 (by linarith)
  | fRight => exact margin_fRight hC hr0 (by linarith)
  | cell k => exact margin_cell hC hK hA hsg0 hpl hr0 (by linarith) (k 0).isLt (k 1).isLt
  | ancL i => exact margin_ancL hA i hr0 (hraL i)
  | ancR i => exact margin_ancR hA i hr0 (hraR i)
  | plug b e => exact margin_plug (hsg0 b) (hsg4 b) hr0 hrp
  | triL c => exact margin_triL hC.grid hK c hr0 hrg
  | triR c => exact margin_triR hC.grid hK c hr0 hrg

/-- **The area of a template piece** is at least `4 r²`. -/
theorem volume_L0_ge (hC : π.CoverOK β) (hK : π.CutOK gm δ) (hA : π.AncOK M δ')
    (hsg0 : ∀ b, 0 ≤ π.sg b) (hsg4 : ∀ b, π.sg b ≤ 4) (hpl : π.pl ≤ 1 / 10) (hr0 : 0 ≤ r)
    (hrg : 4 * r ≤ gm) (hrp : 16 * r ≤ π.pl) (hraL : ∀ i, 20 * r ≤ π.g.aL i)
    (hraR : ∀ i, 20 * r ≤ π.g.aR i) (j : PPc π) :
    ENNReal.ofReal (4 * r ^ 2) ≤ volume (HSet (π.L0 j)) :=
  volume_ge_of_margin (margin hC hK hA hsg0 hsg4 hpl hr0 hrg hrp hraL hraR j) hr0

end PT

/-! ## The bottom pocket -/

/-- The center of the bottom pocket. -/
def cB (w N : ℝ) : P := ![1, N - 10 * w + 1]

/-- **The margin of the bottom pocket.** -/
theorem margin_pkBot {w N r : ℝ} (hN : 2 ≤ N) (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    Margin (pkBot w N) (cB w N) r := by
  refine margin_of_sq hr0 fun y h0 h1 => ?_
  simp only [cB, v0, v1] at h0 h1
  obtain ⟨a0, a1⟩ := abs_le.1 h0
  obtain ⟨b0, b1⟩ := abs_le.1 h1
  rw [mem_pkBot]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The bottom pocket lies in a box. -/
theorem pkBot_sub_box {w N : ℝ} :
    HSet (pkBot w N) ⊆ Icc ![0, N - 10 * w] ![17 * N / 12, N - 10 * w + 17 * N / 5] := by
  intro y hy
  obtain ⟨h0, h1, h2⟩ := mem_pkBot.1 hy
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    linarith

/-- **The area of the bottom pocket** is at most `289 N² / 60`. -/
theorem volume_pkBot_le {w N : ℝ} (hN : 0 ≤ N) :
    volume (HSet (pkBot w N)) ≤ ENNReal.ofReal (289 * N ^ 2 / 60) := by
  refine (measure_mono pkBot_sub_box).trans (le_of_eq ?_)
  rw [Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- **The volume comparison of the lock** from a comparison of reals. -/
theorem hvol_of {X : Set P} {w N VB r s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hr : 0 < r)
    (hV : volume (HSet (pkBot w N)) ≤ ENNReal.ofReal VB)
    (hX : ENNReal.ofReal (4 * r ^ 2) ≤ volume X)
    (h : 3 * s * VB < (1 - s) ^ 2 * (4 * r ^ 2)) :
    ENNReal.ofReal (3 * s) * volume (HSet (pkBot w N)) <
      ENNReal.ofReal ((1 - s) ^ 2) * volume X := by
  have hpos : 0 < (1 - s) ^ 2 * (4 * r ^ 2) := mul_pos (pow_pos (by linarith) 2) (by positivity)
  calc ENNReal.ofReal (3 * s) * volume (HSet (pkBot w N))
      ≤ ENNReal.ofReal (3 * s) * ENNReal.ofReal VB := by gcongr
    _ = ENNReal.ofReal (3 * s * VB) := (ENNReal.ofReal_mul (by positivity)).symm
    _ < ENNReal.ofReal ((1 - s) ^ 2 * (4 * r ^ 2)) := (ENNReal.ofReal_lt_ofReal_iff hpos).2 h
    _ = ENNReal.ofReal ((1 - s) ^ 2) * ENNReal.ofReal (4 * r ^ 2) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal ((1 - s) ^ 2) * volume X := by gcongr

/-! ## The layout of a core instance -/

namespace Sys

open Hull.Core Hull.Core.Expand

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {Pa : LPar}

/-- **The radius of the margins** of the template pieces. -/
def r₀ (Pa : LPar) : ℚ := min Pa.pl Pa.δa / 20

theorem r₀_pos (h : SysPar C k σ αη Pa) : 0 < r₀ Pa := by
  unfold r₀; have := lt_min h.pl0 h.δa0; positivity

theorem r₀_le_pl (Pa : LPar) : 20 * r₀ Pa ≤ Pa.pl := by
  unfold r₀; linarith [min_le_left Pa.pl Pa.δa]

theorem r₀_le_δa (Pa : LPar) : 20 * r₀ Pa ≤ Pa.δa := by
  unfold r₀; linarith [min_le_right Pa.pl Pa.δa]

/-- The plug slopes of the layout are in `[3, 4]`. -/
theorem play_sg (b : Fin ((sys C k σ αη).play Pa).nB) :
    3 ≤ ((sys C k σ αη).play Pa).sg b ∧ ((sys C k σ αη).play Pa).sg b ≤ 4 := by
  have hb : ((b : ℕ) : ℚ) + 1 ≤ nB C := by
    have : (b : ℕ) < nB C := b.2
    exact_mod_cast this
  show 3 ≤ 3 + ((b : ℕ) : ℚ) / (nB C + 1) ∧ 3 + ((b : ℕ) : ℚ) / (nB C + 1) ≤ 4
  have h1 : ((b : ℕ) : ℚ) / (nB C + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h0 : 0 ≤ ((b : ℕ) : ℚ) / (nB C + 1) := by positivity
  constructor <;> linarith

/-- The anchor slopes of the layout are at least `δa`. -/
theorem play_aL (h : SysPar C k σ αη Pa) (i : Fin ((sys C k σ αη).play Pa).nA) :
    Pa.δa ≤ ((sys C k σ αη).play Pa).aL i := by
  show Pa.δa ≤ Pa.δa * (1 + ((i : ℕ) : ℚ))
  have : (0 : ℚ) ≤ (i : ℕ) := Nat.cast_nonneg _
  nlinarith [h.δa0]

theorem play_aR (h : SysPar C k σ αη Pa) (i : Fin ((sys C k σ αη).play Pa).nA) :
    Pa.δa ≤ ((sys C k σ αη).play Pa).aR i := by
  show Pa.δa ≤ Pa.δa * (1 + (nSig C k : ℚ) + ((i : ℕ) : ℚ))
  have : (0 : ℚ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have : (0 : ℚ) ≤ nSig C k := Nat.cast_nonneg _
  nlinarith [h.δa0]

/-- **1. Every row of every template piece has a nonzero normal.** -/
theorem tmpl_nz (j : PPc ((sys C k σ αη).play Pa).pt) :
    ∀ q ∈ ((sys C k σ αη).play Pa).pt.L0 j, q.1 ≠ 0 :=
  PT.L0_nz _ j

/-- **2. Every template piece has the margin `r₀` at its center.** -/
theorem tmpl_margin (h : SysPar C k σ αη Pa) (j : PPc ((sys C k σ αη).play Pa).pt) :
    Margin (((sys C k σ αη).play Pa).pt.L0 j) (((sys C k σ αη).play Pa).pt.cen j) (r₀ Pa) := by
  have hok := h.ok
  have hr := r₀_pos h
  have hpl := r₀_le_pl Pa
  have hδa := r₀_le_δa Pa
  have hpl1 := h.pl1
  have hsg := fun b => play_sg (C := C) (k := k) (σ := σ) (αη := αη) (Pa := Pa) b
  refine PT.margin hok.coverOK hok.cutOK hok.ancOK (fun b => ?_) (fun b => ?_) ?_ ?_ ?_ ?_
    (fun i => ?_) (fun i => ?_) j
  · rw [PLay.pt_sg]
    have := PLay.qle (show (0 : ℚ) ≤ _ from le_trans (by norm_num) (hsg b).1)
    exact_mod_cast this
  · rw [PLay.pt_sg]
    have := PLay.qle (hsg b).2
    push_cast at this
    exact this
  · rw [PLay.pt_pl]
    have := PLay.qle h.pl1
    push_cast at this
    exact this
  · exact_mod_cast hr.le
  · have := PLay.qle (show 4 * r₀ Pa ≤ 9 / 100 by linarith)
    push_cast at this ⊢
    exact this
  · rw [PLay.pt_pl]
    have := PLay.qle (show 16 * r₀ Pa ≤ Pa.pl by linarith)
    push_cast at this
    exact this
  · rw [PLay.pt_aL]
    have := PLay.qle ((show 20 * r₀ Pa ≤ Pa.δa from hδa).trans (play_aL h i))
    push_cast at this
    exact this
  · rw [PLay.pt_aR]
    have := PLay.qle ((show 20 * r₀ Pa ≤ Pa.δa from hδa).trans (play_aR h i))
    push_cast at this
    exact this

/-- **4. The area of a template piece** is at least `4 r₀²`. -/
theorem tmpl_volume_ge (h : SysPar C k σ αη Pa) (j : PPc ((sys C k σ αη).play Pa).pt) :
    ENNReal.ofReal (4 * (r₀ Pa : ℝ) ^ 2) ≤
      volume (HSet (((sys C k σ αη).play Pa).pt.L0 j)) :=
  volume_ge_of_margin (tmpl_margin h j) (by exact_mod_cast (r₀_pos h).le)

theorem N_ge_six (Pa : LPar) : (6 : ℝ) ≤ Pa.N := by
  have : 6 ≤ Pa.N := by unfold LPar.N; omega
  exact_mod_cast this

/-- **3. The bottom pocket has the margin `r₀` at `cB`.** -/
theorem pkBot_margin (h : SysPar C k σ αη Pa) (w : ℝ) :
    Margin (pkBot w Pa.N) (cB w Pa.N) (r₀ Pa) := by
  have hr := r₀_pos h
  have hpl := r₀_le_pl Pa
  have hpl1 := h.pl1
  refine margin_pkBot (by linarith [N_ge_six Pa]) (by exact_mod_cast hr.le) ?_
  have := PLay.qle (show r₀ Pa ≤ 1 by linarith)
  push_cast at this
  exact this

/-- **4. The volume comparison of the lock**, from
`3 s (289 N² / 60) < (1 - s)² (4 r₀²)`. -/
theorem tmpl_hvol (h : SysPar C k σ αη Pa) (w : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hsr : 3 * s * (289 * (Pa.N : ℝ) ^ 2 / 60) < (1 - s) ^ 2 * (4 * (r₀ Pa : ℝ) ^ 2))
    (j : PPc ((sys C k σ αη).play Pa).pt) :
    ENNReal.ofReal (3 * s) * volume (HSet (pkBot w Pa.N)) <
      ENNReal.ofReal ((1 - s) ^ 2) * volume (HSet (((sys C k σ αη).play Pa).pt.L0 j)) :=
  hvol_of hs0 hs1 (by exact_mod_cast r₀_pos h) (volume_pkBot_le (by linarith [N_ge_six Pa]))
    (tmpl_volume_ge h j) hsr

/-- **The template facts of `Sys.sound`**: the hypotheses `hnz`, `hm`, `hmB` and `hvol` with the
centers `L.pt.cen`, `cB w N` and any radius `r ≤ r₀`. -/
theorem tmpl_facts (h : SysPar C k σ αη Pa) (w : ℚ) {r s : ℝ} (hr : r ≤ r₀ Pa) (hs0 : 0 ≤ s)
    (hs1 : s < 1)
    (hsr : 3 * s * (289 * (Pa.N : ℝ) ^ 2 / 60) < (1 - s) ^ 2 * (4 * (r₀ Pa : ℝ) ^ 2)) :
    (∀ j, ∀ q ∈ ((sys C k σ αη).play Pa).pt.L0 j, q.1 ≠ 0) ∧
    (∀ j, Margin (((sys C k σ αη).play Pa).pt.L0 j) (((sys C k σ αη).play Pa).pt.cen j) r) ∧
    Margin (pkBot w Pa.N) (cB w Pa.N) r ∧
    (∀ j, ENNReal.ofReal (3 * s) * MeasureTheory.volume (HSet (pkBot w Pa.N)) <
      ENNReal.ofReal ((1 - s) ^ 2) *
        MeasureTheory.volume (HSet (((sys C k σ αη).play Pa).pt.L0 j))) :=
  ⟨tmpl_nz, fun j => (tmpl_margin h j).mono hr, (pkBot_margin h w).mono hr,
    tmpl_hvol h w hs0 hs1 hsr⟩

end Sys

end

end Hull.Per
