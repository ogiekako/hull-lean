import Per.PLayOK
import Per.PCell
import Per.Shrink
import Cham.CellT

/-!
# The grid cells of the perimeter output

The cell `(s, r)` of the output of a rational layout `L : PLay` is a `PCellG` (`PLay.ocell`): a box
with corner cuts, a roof or a slanted top, in the local coordinates of the upper pocket
(`Per/PT.lean`). The flag `out` switches the output modifications on; with `out = false` the cell
is the template cell `L.pt.cell s r`:

* the clearance `p` (`opc`) recesses the undesignated diagonals (`odel`) and the sides of the
  paired rows facing the posts, sliding the anchor cuts along their lines;
* the floors `flo` (`ofl`) move the bottom of the first row, the raises `sh` (`osh`) move the
  slot lines inwards;
* the tips `tip` put roofs on the top row.

The cut corners are found by the lookups `oAnc`, `oSlot`, `oCut`, `oCut1` (at most one match under
the conditions `PLay.OK`, `PLay.OutOK`). The main results:

* `ocell_good`: every cell is a good `PCellG`, for both values of `out`;
* `close_cell`: the template cell is `Close` to the output cell with margin `p + fm`, where `fm`
  bounds the floors and the raises (every row of the output is a row of the template moved inwards
  by at most `p + fm` times its `ℓ¹` norm, up to a positive factor, or contains the template).
  Both this and the inclusion `tcell_sub` (template cell ⊆ cell with `out = false`) are instances
  of `close_gen`, whose margin `oδ` is `p + fm` for `out = true` and `0` for `out = false`;
* `hSet_tcell`: with `out = false` the rows of the cell cut out the template cell (`tcell_sub` and
  the converse `natRows_sub`: every template row is a positive multiple of a row of the cell, or
  holds on it).

The formulas agree with the template rows (`Tmpl.BL`, `Tmpl.TR`, the anchor cuts, `PT.slot`,
`PT.cutLo`, …); the anchor corners on the right use `Yq r s` with `s = N - 1`.
-/

namespace Hull.Per

open Hull.Cham Set Matrix

/-! ## Generic facts on rows -/

namespace OCell

/-- A row with rational data. -/
noncomputable def qrow (n0 n1 c : ℚ) : P × ℝ := (![(n0 : ℝ), (n1 : ℝ)], (c : ℝ))

/-- A segment row is a positive multiple of a row with rational data. -/
theorem simQ (a b : ℚ × ℚ) (n0 n1 c μ : ℚ) (hμ : 0 < μ) (h0 : b.2 - a.2 = μ * n0)
    (h1 : a.1 - b.1 = μ * n1) (hc : n0 * a.1 + n1 * a.2 = c) :
    Sim (segRow (qp a) (qp b)) (qrow n0 n1 c) :=
  sim_seg a b n0 n1 c μ (by exact_mod_cast hμ) (by exact_mod_cast h0) (by exact_mod_cast h1)
    (by exact_mod_cast hc)

theorem wt_qrow (n0 n1 c : ℚ) : wt (qrow n0 n1 c).1 = |(n0 : ℝ)| + |(n1 : ℝ)| := rfl

/-- **The row criterion for `Close` up to positive factors.** -/
theorem close_of_sim {A B : RRep} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ q' ∈ B, (∃ q ∈ A, ∃ c : ℝ, Sim q' (q.1, c) ∧ q.2 - δ * wt q.1 ≤ c) ∨
      ∀ y ∈ HSet A, q'.1 ⬝ᵥ y ≤ q'.2) : Close A B δ := by
  intro x hx q' hq'
  rcases h q' hq' with ⟨q, hq, c, hs, hc⟩ | hc
  · have := hx _ (mem_erode.2 ⟨q, hq, rfl⟩)
    simp only at this
    exact (hs.iff x).2 (by simp only; linarith)
  · exact holds_of_contains hδ hc hx

/-- A row of `B` similar to a row of `A` moved inwards by at most `δ` times its weight. -/
theorem row_in {A : RRep} {δ : ℝ} {q' : P × ℝ} {n0 n1 c e : ℚ} (hq : qrow n0 n1 c ∈ A)
    (hs : Sim q' (qrow n0 n1 (c - e))) (he : (e : ℝ) ≤ δ * (|(n0 : ℝ)| + |(n1 : ℝ)|)) :
    ∃ q ∈ A, ∃ c' : ℝ, Sim q' (q.1, c') ∧ q.2 - δ * wt q.1 ≤ c' := by
  refine ⟨_, hq, ((c - e : ℚ) : ℝ), hs, ?_⟩
  rw [wt_qrow]
  simp only [qrow]
  push_cast
  linarith

/-- A row of `B` similar to a row of `A`. -/
theorem row_eq {A : RRep} {δ : ℝ} (hδ : 0 ≤ δ) {q' : P × ℝ} {n0 n1 c : ℚ}
    (hq : qrow n0 n1 c ∈ A) (hs : Sim q' (qrow n0 n1 c)) :
    ∃ q ∈ A, ∃ c' : ℝ, Sim q' (q.1, c') ∧ q.2 - δ * wt q.1 ≤ c' :=
  row_in (e := 0) hq (by rw [sub_zero]; exact hs)
    (by push_cast; exact mul_nonneg hδ (by positivity))

/-- The weight bound for a row with a unit coefficient. -/
theorem wt_ge0 {n0 n1 : ℚ} (h : |n0| = 1) : (1 : ℝ) ≤ |(n0 : ℝ)| + |(n1 : ℝ)| := by
  have : |(n0 : ℝ)| = 1 := by exact_mod_cast h
  rw [this]; linarith [abs_nonneg (n1 : ℝ)]

theorem wt_ge1 {n0 n1 : ℚ} (h : |n1| = 1) : (1 : ℝ) ≤ |(n0 : ℝ)| + |(n1 : ℝ)| := by
  have : |(n1 : ℝ)| = 1 := by exact_mod_cast h
  rw [this]; linarith [abs_nonneg (n0 : ℝ)]

/-- A shift bounded by `δ` is bounded by `δ` times a weight at least `1`. -/
theorem shift_le {e : ℚ} {δ w : ℝ} (he : (e : ℝ) ≤ δ) (hδ : 0 ≤ δ) (hw : 1 ≤ w) :
    (e : ℝ) ≤ δ * w := by nlinarith

/-- The template is cut out by rows whose positive multiples (or consequences) are rows of the
cell. -/
theorem hSet_sub {A B : RRep}
    (h : ∀ q ∈ A, (∃ q' ∈ B, Sim q q') ∨ ∀ y ∈ HSet B, q.1 ⬝ᵥ y ≤ q.2) : HSet B ⊆ HSet A := by
  intro y hy q hq
  rcases h q hq with ⟨q', hq', hs⟩ | hc
  · exact (hs.iff y).2 (hy q' hq')
  · exact hc y hy

/-- `Close` with margin `0` is inclusion. -/
theorem sub_of_close {A B : RRep} (h : Close A B 0) : HSet A ⊆ HSet B := by
  intro x hx
  apply h
  intro q' hq'
  obtain ⟨q, hq, rfl⟩ := mem_erode.1 hq'
  have := hx q hq
  simp only [zero_mul, sub_zero]
  exact this

/-! ## Similar rows -/

/-- A row of the cell similar to a row of the template moved inwards by at most `δ` times its
weight. -/
def RowIn (A : RRep) (δ : ℝ) (q' : P × ℝ) : Prop :=
  ∃ q ∈ A, ∃ c : ℝ, Sim q' (q.1, c) ∧ q.2 - δ * wt q.1 ≤ c

theorem sim_swJ {X0 X1 Y0 Y1 lam l d : ℚ} (hl : 0 < l) (hlam : 0 < lam) (hd : 0 ≤ d)
    (hx : X1 - X0 = l) (hy : Y1 - Y0 = lam * l) :
    Sim (segRow (qp (X0, Y1 + d)) (qp (X1 + d / lam, Y0)))
      (qrow (-lam) (-1) (-(lam * X0 + Y1) - d)) := by
  have e : d / lam * lam = d := div_mul_cancel₀ d hlam.ne'
  refine simQ _ _ _ _ _ (l + d / lam) (by positivity) ?_ ?_ ?_ <;> dsimp only
  · linear_combination (-1 : ℚ) * hy + e
  · linear_combination (-1 : ℚ) * hx
  · ring

theorem sim_neJ {Xa Xb Ya Yb lam l d : ℚ} (hl : 0 < l) (hlam : 0 < lam) (hd : 0 ≤ d)
    (hx : Xa - Xb = l) (hy : Ya - Yb = lam * l) :
    Sim (segRow (qp (Xa, Yb - d)) (qp (Xb - d / lam, Ya))) (qrow lam 1 (lam * Xb + Ya - d)) := by
  have e : d / lam * lam = d := div_mul_cancel₀ d hlam.ne'
  refine simQ _ _ _ _ _ (l + d / lam) (by positivity) ?_ ?_ ?_ <;> dsimp only
  · linear_combination hy - e
  · linear_combination hx
  · linear_combination lam * hx - hy

theorem sim_swA {a x Y : ℚ} (ha : 0 < a) (hx : x < a / 5) :
    Sim (segRow (qp (x, Y + 1 / 5 - x / a)) (qp (a / 5, Y))) (qrow (-1) (-a) (-(a * (Y + 1 / 5)))) := by
  have e : x / a * a = x := div_mul_cancel₀ x ha.ne'
  have hμ : 0 < 1 / 5 - x / a := by
    have : x / a < 1 / 5 := by rw [div_lt_iff₀ ha]; linarith
    linarith
  refine simQ _ _ _ _ _ (1 / 5 - x / a) hμ ?_ ?_ ?_ <;> dsimp only
  · ring
  · linear_combination (-1 : ℚ) * e
  · linear_combination e

theorem sim_nwA {a x Y : ℚ} (ha : 0 < a) (hx : x < a / 5) :
    Sim (segRow (qp (a / 5, Y)) (qp (x, Y - 1 / 5 + x / a))) (qrow (-1) a (a * (Y - 1 / 5))) := by
  have e : x / a * a = x := div_mul_cancel₀ x ha.ne'
  have hμ : 0 < 1 / 5 - x / a := by
    have : x / a < 1 / 5 := by rw [div_lt_iff₀ ha]; linarith
    linarith
  refine simQ _ _ _ _ _ (1 / 5 - x / a) hμ ?_ ?_ ?_ <;> dsimp only
  · ring
  · linear_combination e
  · ring

theorem sim_seA {a x Y W : ℚ} (ha : 0 < a) (hx : x < a / 5) :
    Sim (segRow (qp (W - a / 5, Y)) (qp (W - x, Y + 1 / 5 - x / a)))
      (qrow 1 (-a) (W - a * (Y + 1 / 5))) := by
  have e : x / a * a = x := div_mul_cancel₀ x ha.ne'
  have hμ : 0 < 1 / 5 - x / a := by
    have : x / a < 1 / 5 := by rw [div_lt_iff₀ ha]; linarith
    linarith
  refine simQ _ _ _ _ _ (1 / 5 - x / a) hμ ?_ ?_ ?_ <;> dsimp only
  · ring
  · linear_combination (-1 : ℚ) * e
  · ring

theorem sim_neA {a x Y W : ℚ} (ha : 0 < a) (hx : x < a / 5) :
    Sim (segRow (qp (W - x, Y - 1 / 5 + x / a)) (qp (W - a / 5, Y)))
      (qrow 1 a (W + a * (Y - 1 / 5))) := by
  have e : x / a * a = x := div_mul_cancel₀ x ha.ne'
  have hμ : 0 < 1 / 5 - x / a := by
    have : x / a < 1 / 5 := by rw [div_lt_iff₀ ha]; linarith
    linarith
  refine simQ _ _ _ _ _ (1 / 5 - x / a) hμ ?_ ?_ ?_ <;> dsimp only
  · ring
  · linear_combination e
  · linear_combination e

theorem sim_slot {g px pl o f : ℚ} (hg : 0 < g) (hk : 0 < pl + o + f) :
    Sim (segRow (qp (px - (pl + o + f) / g, -f)) (qp (px, pl + o)))
      (qrow g (-1) (g * px - pl - o)) := by
  have e : (pl + o + f) / g * g = pl + o + f := div_mul_cancel₀ _ hg.ne'
  refine simQ _ _ _ _ _ ((pl + o + f) / g) (div_pos hk hg) ?_ ?_ ?_ <;> dsimp only
  · linear_combination (-1 : ℚ) * e
  · ring
  · linear_combination (-1 : ℚ) * e

theorem sim_neC {X W d f : ℚ} (hd : 0 < d) (hf : 0 < f) :
    Sim (segRow (qp (X, W - d)) (qp (X - d / f, W))) (qrow f 1 (W - d + f * X)) := by
  have e : d / f * f = d := div_mul_cancel₀ d hf.ne'
  refine simQ _ _ _ _ _ (d / f) (div_pos hd hf) ?_ ?_ ?_ <;> dsimp only
  · linear_combination (-1 : ℚ) * e
  · ring
  · ring

theorem sim_nwC {X W d f : ℚ} (hd : 0 < d) (hf : 0 < f) :
    Sim (segRow (qp (X + d / f, W)) (qp (X, W - d))) (qrow (-f) 1 (W - d - f * X)) := by
  have e : d / f * f = d := div_mul_cancel₀ d hf.ne'
  refine simQ _ _ _ _ _ (d / f) (div_pos hd hf) ?_ ?_ ?_ <;> dsimp only
  · linear_combination e
  · ring
  · linear_combination (-1 : ℚ) * e

theorem sim_slT {X0 X1 W g d : ℚ} (hX : X0 < X1) (hd : d = g * (X1 - X0)) :
    Sim (segRow (qp (X1, W)) (qp (X0, W - d))) (qrow (-g) 1 (W - d - g * X0)) := by
  refine simQ _ _ _ _ _ (X1 - X0) (by linarith) ?_ ?_ ?_ <;> dsimp only
  · linear_combination (-1 : ℚ) * hd
  · ring
  · linear_combination hd

theorem sim_slF {X1 X2 W g d : ℚ} (hX : X1 < X2) (hd : d = g * (X2 - X1)) :
    Sim (segRow (qp (X2, W - d)) (qp (X1, W))) (qrow g 1 (W - d + g * X2)) := by
  refine simQ _ _ _ _ _ (X2 - X1) (by linarith) ?_ ?_ ?_ <;> dsimp only
  · linear_combination hd
  · ring
  · ring

/-- A segment row in coordinates. -/
theorem seg_iff (a b : ℚ × ℚ) (y : P) : (segRow (qp a) (qp b)).1 ⬝ᵥ y ≤ (segRow (qp a) (qp b)).2 ↔
    ((b.2 : ℝ) - a.2) * (y 0 - a.1) - ((b.1 : ℝ) - a.1) * (y 1 - a.2) ≤ 0 := by
  simp only [segRow, dot_two, qp, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

end OCell

open OCell

namespace PCellG

/-- The rows of a cell, by kind. -/

theorem mem_natRowsO {g : PCellG} {q : P × ℝ} (hq : q ∈ g.natRows) :
    q = (![0, -1], -(g.yB : ℝ)) ∨ q = (![1, 0], (g.xR : ℝ)) ∨ q = (![-1, 0], -(g.xL : ℝ)) ∨
    (g.roof = none ∧ g.slant = none ∧ q = (![0, 1], (g.yT : ℝ))) ∨
    (∃ c, g.sw = some c ∧ q = segRow (qp (g.xL, c.2)) (qp (c.1, g.yB))) ∨
    (∃ c, g.se = some c ∧ q = segRow (qp (c.1, g.yB)) (qp (g.xR, c.2))) ∨
    (g.roof = none ∧ g.slant = none ∧
      ∃ c, g.ne = some c ∧ q = segRow (qp (g.xR, c.1)) (qp (c.2, g.yT))) ∨
    (g.roof = none ∧ g.slant = none ∧
      ∃ c, g.nw = some c ∧ q = segRow (qp (c.1, g.yT)) (qp (g.xL, c.2))) ∨
    (∃ t, g.roof = some t ∧
      (q = segRow (qp (g.xR, g.yT)) (qp t) ∨ q = segRow (qp t) (qp (g.xL, g.yT)))) ∨
    (g.roof = none ∧ ∃ y, g.slant = some (true, y) ∧ q = segRow (qp (g.xR, g.yT)) (qp (g.xL, y))) ∨
    (g.roof = none ∧ ∃ y, g.slant = some (false, y) ∧
      q = segRow (qp (g.xR, y)) (qp (g.xL, g.yT))) := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩ := g
  rcases roof with _ | t
  · rcases slant with _ | ⟨_ | _, y⟩
    · simp only [natRows, List.mem_append, List.mem_cons, Option.mem_toList,
        Option.map_eq_some_iff, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨c, hc, rfl⟩ | rfl | ⟨c, hc, rfl⟩ | rfl | (⟨c, hc, rfl⟩ | rfl | ⟨c, hc, rfl⟩) | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩)))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, c, hc, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, c, hc, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · simp only [natRows, List.mem_append, List.mem_cons, Option.mem_toList,
        Option.map_eq_some_iff, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨c, hc, rfl⟩ | rfl | ⟨c, hc, rfl⟩ | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩)))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, y, rfl, rfl⟩)))))))))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · simp only [natRows, List.mem_append, List.mem_cons, Option.mem_toList,
        Option.map_eq_some_iff, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨c, hc, rfl⟩ | rfl | ⟨c, hc, rfl⟩ | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩)))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, y, rfl, rfl⟩)))))))))
      · exact Or.inr (Or.inr (Or.inl rfl))
  · simp only [natRows, List.mem_append, List.mem_cons, Option.mem_toList,
      Option.map_eq_some_iff, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨c, hc, rfl⟩ | rfl | ⟨c, hc, rfl⟩ | rfl | (rfl | rfl) | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩)))))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl, Or.inl rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl, Or.inr rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inl rfl))

theorem mem_leftO (g : PCellG) : (![-1, 0], -(g.xL : ℝ)) ∈ g.natRows := by simp [natRows]
theorem mem_rightO (g : PCellG) : (![1, 0], (g.xR : ℝ)) ∈ g.natRows := by simp [natRows]
theorem mem_botO (g : PCellG) : (![0, -1], -(g.yB : ℝ)) ∈ g.natRows := by simp [natRows]
theorem mem_topO {g : PCellG} (hr : g.roof = none) (hs : g.slant = none) :
    (![0, 1], (g.yT : ℝ)) ∈ g.natRows := by simp [natRows, hr, hs]
theorem mem_swO {g : PCellG} {c : ℚ × ℚ} (h : g.sw = some c) :
    segRow (qp (g.xL, c.2)) (qp (c.1, g.yB)) ∈ g.natRows := by simp [natRows, h]
theorem mem_seO {g : PCellG} {c : ℚ × ℚ} (h : g.se = some c) :
    segRow (qp (c.1, g.yB)) (qp (g.xR, c.2)) ∈ g.natRows := by simp [natRows, h]
theorem mem_neO {g : PCellG} (hr : g.roof = none) (hs : g.slant = none) {c : ℚ × ℚ}
    (h : g.ne = some c) : segRow (qp (g.xR, c.1)) (qp (c.2, g.yT)) ∈ g.natRows := by
  simp [natRows, h, hr, hs]
theorem mem_nwO {g : PCellG} (hr : g.roof = none) (hs : g.slant = none) {c : ℚ × ℚ}
    (h : g.nw = some c) : segRow (qp (c.1, g.yT)) (qp (g.xL, c.2)) ∈ g.natRows := by
  simp [natRows, h, hr, hs]
theorem mem_slTO {g : PCellG} (hr : g.roof = none) {y : ℚ} (h : g.slant = some (true, y)) :
    segRow (qp (g.xR, g.yT)) (qp (g.xL, y)) ∈ g.natRows := by simp [natRows, h, hr]
theorem mem_slFO {g : PCellG} (hr : g.roof = none) {y : ℚ} (h : g.slant = some (false, y)) :
    segRow (qp (g.xR, y)) (qp (g.xL, g.yT)) ∈ g.natRows := by simp [natRows, h, hr]

end PCellG

namespace PLay

variable (L : PLay)

/-! ## Lookups and switches -/

/-- The anchor at the row seam `r`, if any. -/
def oAnc (r : ℕ) : Option (Fin L.nA) := (List.finRange L.nA).find? (fun i => L.ar i = r)

/-- The slot in the column `s`, if any. -/
def oSlot (s : ℕ) : Option (Fin L.nB × Fin 2) :=
  (List.finRange L.nB ×ˢ List.finRange 2).find? (fun be => L.sc be.1 be.2 = s)

/-- The cut with central seam `k`, if any. -/
def oCut (k : ℕ) : Option (Fin L.nC) := (List.finRange L.nC).find? (fun c => L.cc c = k)

/-- The cut with central seam `s - 1` (for `s ≥ 1`), if any. -/
def oCut1 (s : ℕ) : Option (Fin L.nC) := (List.finRange L.nC).find? (fun c => L.cc c + 1 = s)

/-- The clearance, switched on by `out`. -/
def opc (out : Bool) : ℚ := if out then L.p else 0

/-- The floor of column `s`, switched on by `out`. -/
def ofl (out : Bool) (s : ℕ) : ℚ := if out then L.flo s else 0

/-- The raise of the slot line `(b, e)`, switched on by `out`. -/
def osh (out : Bool) (b : Fin L.nB) (e : Fin 2) : ℚ := if out then L.sh b e else 0

/-- The recess of the diagonal at the junction `(r, s)`: undesignated diagonals are recessed. -/
def odel (out : Bool) (r s : ℕ) : ℚ := if L.des r s then 0 else L.opc out

/-- The depths of the two triangles of a cut (as `PT.dL`, `PT.dR`). -/
def odL (c : Fin L.nC) : ℚ := L.gL c * (L.XTq (L.cc c) - L.XTq (L.cc c - 1))
def odR (c : Fin L.nC) : ℚ := L.gR c * (L.XTq (L.cc c + 1) - L.XTq (L.cc c))

/-- **The cell `(s, r)` of the output**; `out = false` gives the template cell. -/
def ocell (out : Bool) (s r : ℕ) : PCellG where
  xL := if L.paired r ∧ s = 0 then L.opc out else L.Xq r s
  xR := if L.paired r ∧ s + 1 = L.N then L.N - L.opc out else L.Xq r (s + 1)
  yB := if r = 0 then -L.ofl out s else L.Yq r s
  yT := L.Yq (r + 1) s
  sw := if 1 ≤ r ∧ 1 ≤ s then
      some (L.Xq (r - 1) s + L.odel out r s / L.lam r s, L.Yq r (s - 1) + L.odel out r s)
    else if s = 0 then
      (L.oAnc r).map fun i => (L.aL i / 5, L.Yq r 0 + 1 / 5 - L.opc out / L.aL i)
    else none
  se := if s + 1 = L.N then
      (L.oAnc r).map fun i => (L.N - L.aR i / 5, L.Yq r s + 1 / 5 - L.opc out / L.aR i)
    else if r = 0 then
      (L.oSlot s).map fun be =>
        (L.Xq 0 (s + 1) - (L.pl + L.osh out be.1 be.2 + L.ofl out s) / L.sg be.1,
          L.pl + L.osh out be.1 be.2)
    else none
  ne := if r + 1 < L.N ∧ s + 1 < L.N then
      some (L.Yq (r + 1) (s + 1) - L.odel out (r + 1) (s + 1),
        L.Xq (r + 1) (s + 1) - L.odel out (r + 1) (s + 1) / L.lam (r + 1) (s + 1))
    else if s + 1 = L.N then
      (L.oAnc (r + 1)).map fun i => (L.Yq (r + 1) s - 1 / 5 + L.opc out / L.aR i, L.N - L.aR i / 5)
    else if r + 1 = L.N then
      (L.oCut (s + 2)).map fun c => (L.N - L.odL c, L.XTq (L.cc c - 1) - L.odL c / L.fL c)
    else none
  nw := if s = 0 then
      (L.oAnc (r + 1)).map fun i => (L.aL i / 5, L.Yq (r + 1) 0 - 1 / 5 + L.opc out / L.aL i)
    else if r + 1 = L.N then
      (L.oCut1 s).map fun c => (L.XTq (L.cc c + 1) + L.odR c / L.fR c, L.N - L.odR c)
    else none
  roof := if out = true ∧ r + 1 = L.N then L.tip s else none
  slant := if r + 1 = L.N then
      match L.oCut (s + 1) with
      | some c => some (true, L.N - L.odL c)
      | none => (L.oCut s).map fun c => (false, L.N - L.odR c)
    else none

/-- **The conditions on the output modifications**, besides `PLay.OK`: the clearance `p` is small
against the least run `wm` and the anchor slopes; the floors and the raises are at most `fm`,
a quarter of the plug leg; the slots are in distinct columns before the last; a tip lies over
the inside of its top cell, above the rim, and not over the four columns of a cut; the top row is
not paired, and the anchors sit between two paired rows. -/
structure OutOK (wm fm : ℚ) : Prop where
  p0 : 0 ≤ L.p
  pw : L.p ≤ wm / 100
  pA : ∀ i, L.p ≤ wm * L.aL i / 100 ∧ L.p ≤ wm * L.aR i / 100
  flo : ∀ s, |L.flo s| ≤ fm
  sh : ∀ b e, 0 ≤ L.sh b e ∧ L.sh b e ≤ fm
  fm : 4 * fm ≤ L.pl
  scN : ∀ b e, L.sc b e + 1 < L.N
  scI : ∀ b e b' e', L.sc b e = L.sc b' e' → b = b' ∧ e = e'
  tipX : ∀ s t, L.tip s = some t → L.XTq s < t.1 ∧ t.1 < L.XTq (s + 1) ∧ (L.N : ℚ) < t.2
  tipC : ∀ s t c, L.tip s = some t →
    s + 2 ≠ L.cc c ∧ s + 1 ≠ L.cc c ∧ s ≠ L.cc c ∧ s ≠ L.cc c + 1
  pairedN : ∀ r, L.paired r = true → r + 1 < L.N
  ancP : ∀ i, L.paired (L.ar i - 1) = true ∧ L.paired (L.ar i) = true

/-! ## The lookups -/

variable {L}

theorem oAnc_spec {r : ℕ} {i : Fin L.nA} (h : L.oAnc r = some i) : L.ar i = r := by
  simpa using List.find?_some h

theorem oAnc_none {r : ℕ} (h : L.oAnc r = none) (i : Fin L.nA) : L.ar i ≠ r := by
  simpa using List.find?_eq_none.1 h i (List.mem_finRange i)

theorem oSlot_spec {s : ℕ} {be : Fin L.nB × Fin 2} (h : L.oSlot s = some be) :
    L.sc be.1 be.2 = s := by
  simpa using List.find?_some h

theorem oSlot_none {s : ℕ} (h : L.oSlot s = none) (b : Fin L.nB) (e : Fin 2) : L.sc b e ≠ s := by
  simpa using List.find?_eq_none.1 h (b, e)
    (List.mem_product.2 ⟨List.mem_finRange b, List.mem_finRange e⟩)

theorem oCut_spec {k : ℕ} {c : Fin L.nC} (h : L.oCut k = some c) : L.cc c = k := by
  simpa using List.find?_some h

theorem oCut_none {k : ℕ} (h : L.oCut k = none) (c : Fin L.nC) : L.cc c ≠ k := by
  simpa using List.find?_eq_none.1 h c (List.mem_finRange c)

theorem oCut1_spec {s : ℕ} {c : Fin L.nC} (h : L.oCut1 s = some c) : L.cc c + 1 = s := by
  simpa using List.find?_some h

theorem oCut1_none {s : ℕ} (h : L.oCut1 s = none) (c : Fin L.nC) : L.cc c + 1 ≠ s := by
  simpa using List.find?_eq_none.1 h c (List.mem_finRange c)

/-! ## Elementary consequences of `PLay.OK` in `ℚ` -/

@[simp] theorem Xq_zero (r : ℕ) : L.Xq r 0 = 0 := by simp [Xq]

theorem Xq_N (r : ℕ) : L.Xq r L.N = L.N := by
  unfold Xq; split_ifs with h1 h2
  · rw [h1]; simp
  · rfl
  · exact absurd le_rfl h2

namespace OK

variable {η ρ M gm δ wm κ : ℚ} (h : L.OK η ρ M gm δ wm κ)
include h

theorem nearXq (r : ℕ) {s : ℕ} (hs : s ≤ L.N) :
    L.Xq r s ≤ s + 1 / 100 ∧ (s : ℚ) - 1 / 100 ≤ L.Xq r s := by
  have h1 := h.gridPar.nearX r (s := s) hs
  rw [X_cast, β_cast] at h1
  have h2 : |L.Xq r s - s| ≤ (L.N : ℚ) * (η + ρ + M * ρ) := by exact_mod_cast h1
  have h3 := abs_le.1 h2
  have := h.smallQ
  constructor <;> linarith

theorem nearYq (s : ℕ) {r : ℕ} (hr : r ≤ L.N) :
    L.Yq r s ≤ r + 1 / 100 ∧ (r : ℚ) - 1 / 100 ≤ L.Yq r s := by
  have h1 := h.gridPar.nearY s (r := r) hr
  rw [Y_cast, β_cast] at h1
  have h2 : |L.Yq r s - r| ≤ (L.N : ℚ) * (η + ρ + M * ρ) := by exact_mod_cast h1
  have h3 := abs_le.1 h2
  have := h.smallQ
  constructor <;> linarith

theorem Yq_N (s : ℕ) : L.Yq L.N s = L.N := by
  have := h.N6
  unfold Yq; rw [if_neg (by omega), if_pos le_rfl]

omit h in
theorem runX {r s : ℕ} (h1 : 1 ≤ r) (h2 : r < L.N) (h3 : 1 ≤ s) (h4 : s < L.N) :
    L.Xq (r - 1) s - L.Xq r s = L.l r s := by
  have e := L.grid.X_run h1 h2 h3 h4
  rw [X_cast, X_cast] at e
  have e' : L.grid.l r s = (L.l r s : ℝ) := rfl
  rw [e'] at e
  exact_mod_cast e

omit h in
theorem runY {r s : ℕ} (h1 : 1 ≤ r) (h2 : r < L.N) (h3 : 1 ≤ s) (h4 : s < L.N) :
    L.Yq r (s - 1) - L.Yq r s = L.lam r s * L.l r s := by
  have e := L.grid.Y_run h1 h2 h3 h4
  rw [Y_cast, Y_cast] at e
  have e' : L.grid.l r s = (L.l r s : ℝ) := rfl
  have e'' : L.grid.lam r s = (L.lam r s : ℝ) := rfl
  rw [e', e''] at e
  exact_mod_cast e

/-- The run and the slope of an interior junction. -/
theorem jn {r s : ℕ} (h1 : 1 ≤ r) (h2 : r < L.N) (h3 : 1 ≤ s) (h4 : s < L.N) :
    0 < L.l r s ∧ L.l r s ≤ 1 / 100 ∧ 1 ≤ L.lam r s := by
  obtain ⟨l1, l2⟩ := h.l r s ⟨h1, h2, h3, h4⟩
  obtain ⟨m1, -⟩ := h.lam r s ⟨h1, h2, h3, h4⟩
  have hN : (6 : ℚ) ≤ L.N := by exact_mod_cast h.N6
  have := h.smallQ
  have := h.η0; have := h.ρ0; have := h.M0
  have hρ : ρ ≤ 1 / 100 := by
    have : (L.N : ℚ) * ρ ≤ L.N * (η + ρ + M * ρ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  exact ⟨h.wm0.trans_le l1, l2.trans hρ, m1⟩

/-- The gap between consecutive seams of a row. -/
theorem gapX (r : ℕ) {s : ℕ} (hs : s + 1 ≤ L.N) :
    98 / 100 ≤ L.Xq r (s + 1) - L.Xq r s ∧ L.Xq r (s + 1) - L.Xq r s ≤ 102 / 100 := by
  have a := h.nearXq r (s := s) (by omega)
  have b := h.nearXq r (s := s + 1) hs
  push_cast at b
  constructor <;> linarith

theorem ar_inj {i i' : Fin L.nA} (e : L.ar i = L.ar i') : i = i' := by
  by_contra hne
  rcases h.sepa i i' hne with h1 | h1 <;> omega

theorem cc_inj {c c' : Fin L.nC} (e : L.cc c = L.cc c') : c = c' := by
  by_contra hne
  rcases h.sepc c c' hne with h1 | h1 <;> omega

theorem oAnc_eq (i : Fin L.nA) : L.oAnc (L.ar i) = some i := by
  rcases e : L.oAnc (L.ar i) with _ | j
  · exact absurd rfl (oAnc_none e i)
  · rw [h.ar_inj (oAnc_spec e)]

theorem oCut_eq (c : Fin L.nC) : L.oCut (L.cc c) = some c := by
  rcases e : L.oCut (L.cc c) with _ | j
  · exact absurd rfl (oCut_none e c)
  · rw [h.cc_inj (oCut_spec e)]

theorem oCut1_eq (c : Fin L.nC) : L.oCut1 (L.cc c + 1) = some c := by
  rcases e : L.oCut1 (L.cc c + 1) with _ | j
  · exact absurd rfl (oCut1_none e c)
  · rw [h.cc_inj (c := j) (c' := c) (by have := oCut1_spec e; omega)]

end OK

theorem OutOK.oSlot_eq {wm fm : ℚ} (ho : L.OutOK wm fm) (b : Fin L.nB) (e : Fin 2) :
    L.oSlot (L.sc b e) = some (b, e) := by
  rcases h : L.oSlot (L.sc b e) with _ | ⟨b', e'⟩
  · exact absurd rfl (oSlot_none h b e)
  · obtain ⟨h1, h2⟩ := ho.scI _ _ _ _ (oSlot_spec h)
    simp only at h1 h2
    rw [h1, h2]

/-! ## The sizes of the modifications -/

section Sizes

variable {η ρ M gm δ wm κ fm : ℚ} {out : Bool}

theorem opc_bd (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) :
    0 ≤ L.opc out ∧ L.opc out ≤ 1 / 500 := by
  have := ho.pw; have := h.wm5; have := ho.p0
  unfold opc; split_ifs <;> constructor <;> linarith

theorem opc_le (ho : L.OutOK wm fm) : L.opc out ≤ L.p := by
  unfold opc; split_ifs
  · exact le_rfl
  · exact ho.p0

theorem fm0 (ho : L.OutOK wm fm) : 0 ≤ fm := (abs_nonneg _).trans (ho.flo 0)

theorem ofl_bd (ho : L.OutOK wm fm) (s : ℕ) : |L.ofl out s| ≤ fm := by
  unfold ofl; split_ifs
  · exact ho.flo s
  · rw [abs_zero]; exact fm0 ho

theorem osh_bd (ho : L.OutOK wm fm) (b : Fin L.nB) (e : Fin 2) :
    0 ≤ L.osh out b e ∧ L.osh out b e ≤ fm := by
  unfold osh; split_ifs
  · exact ho.sh b e
  · exact ⟨le_rfl, fm0 ho⟩

theorem odel_bd (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (r s : ℕ) :
    0 ≤ L.odel out r s ∧ L.odel out r s ≤ L.opc out := by
  have := opc_bd h ho (out := out)
  unfold odel; split_ifs <;> constructor <;> linarith

theorem odel_div (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) {r s : ℕ} (h1 : 1 ≤ r)
    (h2 : r < L.N) (h3 : 1 ≤ s) (h4 : s < L.N) :
    0 ≤ L.odel out r s / L.lam r s ∧ L.odel out r s / L.lam r s ≤ L.opc out := by
  obtain ⟨-, -, l1⟩ := h.jn h1 h2 h3 h4
  obtain ⟨d0, d1⟩ := odel_bd h ho (out := out) r s
  have hl : 0 < L.lam r s := by linarith
  refine ⟨div_nonneg d0 hl.le, ?_⟩
  rw [div_le_iff₀ hl]; nlinarith [(opc_bd h ho (out := out)).1]

/-- The left anchor cuts are much wider than the clearance. -/
theorem ancL_bd (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (i : Fin L.nA) :
    0 < L.aL i ∧ L.aL i ≤ 1 / 5 ∧ 0 ≤ L.opc out / L.aL i ∧ L.opc out / L.aL i ≤ 1 / 500 ∧
      L.opc out < L.aL i / 5 := by
  obtain ⟨a1, -, a3⟩ := h.aL i
  have ha : 0 < L.aL i := h.δ0.trans_le a1
  have hp := (ho.pA i).1
  have hc := opc_le (out := out) ho
  have hc0 := (opc_bd h ho (out := out)).1
  have := h.wm5
  have hw := h.wm0
  refine ⟨ha, a3, div_nonneg hc0 ha.le, ?_, ?_⟩
  · rw [div_le_iff₀ ha]; nlinarith
  · nlinarith

theorem ancR_bd (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (i : Fin L.nA) :
    0 < L.aR i ∧ L.aR i ≤ 1 / 5 ∧ 0 ≤ L.opc out / L.aR i ∧ L.opc out / L.aR i ≤ 1 / 500 ∧
      L.opc out < L.aR i / 5 := by
  obtain ⟨a1, -, a3⟩ := h.aR i
  have ha : 0 < L.aR i := h.δ0.trans_le a1
  have hp := (ho.pA i).2
  have hc := opc_le (out := out) ho
  have hc0 := (opc_bd h ho (out := out)).1
  have := h.wm5
  have hw := h.wm0
  refine ⟨ha, a3, div_nonneg hc0 ha.le, ?_, ?_⟩
  · rw [div_le_iff₀ ha]; nlinarith
  · nlinarith

/-- The depth of the left triangle of a cut and its ratio to the outer slope. -/
theorem cutL_bd (h : L.OK η ρ M gm δ wm κ) (c : Fin L.nC) :
    0 < L.odL c ∧ L.odL c ≤ 1 / 7 ∧ 0 < L.odL c / L.fL c ∧ L.odL c / L.fL c ≤ 51 / 100 := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hg := h.gapX (L.N - 1) (s := L.cc c - 1) (by omega)
  rw [show L.cc c - 1 + 1 = L.cc c by omega] at hg
  obtain ⟨g1, g2⟩ := h.gL c
  obtain ⟨f1, f2⟩ := h.fL c
  have hgm := h.gm0
  have hd : 0 < L.odL c := by
    unfold odL XTq; exact mul_pos (by linarith) (by linarith)
  have hd2 : L.odL c ≤ 1 / 7 := by
    unfold odL XTq; nlinarith
  have hf : 0 < L.fL c := by linarith
  refine ⟨hd, hd2, div_pos hd hf, ?_⟩
  rw [div_le_iff₀ hf]
  have : L.odL c ≤ 1 / 8 * (102 / 100) := by unfold odL XTq; nlinarith
  nlinarith

theorem cutR_bd (h : L.OK η ρ M gm δ wm κ) (c : Fin L.nC) :
    0 < L.odR c ∧ L.odR c ≤ 1 / 7 ∧ 0 < L.odR c / L.fR c ∧ L.odR c / L.fR c ≤ 51 / 100 := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hg := h.gapX (L.N - 1) (s := L.cc c) (by omega)
  obtain ⟨g1, g2⟩ := h.gR c
  obtain ⟨f1, f2⟩ := h.fR c
  have hgm := h.gm0
  have hd : 0 < L.odR c := by
    unfold odR XTq; exact mul_pos (by linarith) (by linarith)
  have hd2 : L.odR c ≤ 1 / 7 := by
    unfold odR XTq; nlinarith
  have hf : 0 < L.fR c := by linarith
  refine ⟨hd, hd2, div_pos hd hf, ?_⟩
  rw [div_le_iff₀ hf]
  have : L.odR c ≤ 1 / 8 * (102 / 100) := by unfold odR XTq; nlinarith
  nlinarith

/-- The slot line meets the bottom of its cell left of the right side, by at most `1 / 20`. -/
theorem slot_bd (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (b : Fin L.nB) (e : Fin 2)
    (s : ℕ) :
    0 < L.pl + L.osh out b e + L.ofl out s ∧ L.pl + L.osh out b e ≤ 1 / 8 ∧
      0 < (L.pl + L.osh out b e + L.ofl out s) / L.sg b ∧
      (L.pl + L.osh out b e + L.ofl out s) / L.sg b ≤ 1 / 20 ∧ -L.ofl out s < L.pl := by
  have hf := abs_le.1 (ofl_bd (out := out) ho s)
  obtain ⟨s0, s1⟩ := osh_bd (out := out) ho b e
  have h4 := ho.fm
  have hp0 := h.pl0
  have hp1 := h.pl1
  have hfm := fm0 ho
  obtain ⟨g1, -⟩ := h.sg b
  have hg : 0 < L.sg b := by linarith
  have hpos : 0 < L.pl + L.osh out b e + L.ofl out s := by linarith
  refine ⟨hpos, by linarith, div_pos hpos hg, ?_, by linarith⟩
  rw [div_le_iff₀ hg]; nlinarith

end Sizes

/-! ## The fields of a cell -/

section Fields

variable {out : Bool} {s r : ℕ}

theorem ocell_xL : (L.ocell out s r).xL =
    if L.paired r ∧ s = 0 then L.opc out else L.Xq r s := rfl
theorem ocell_xR : (L.ocell out s r).xR =
    if L.paired r ∧ s + 1 = L.N then L.N - L.opc out else L.Xq r (s + 1) := rfl
theorem ocell_yB : (L.ocell out s r).yB = if r = 0 then -L.ofl out s else L.Yq r s := rfl
theorem ocell_yT : (L.ocell out s r).yT = L.Yq (r + 1) s := rfl

theorem xL_of (h : ¬(L.paired r = true ∧ s = 0)) : (L.ocell out s r).xL = L.Xq r s := by
  rw [ocell_xL, if_neg h]

theorem xL_pc (h : L.paired r = true ∧ s = 0) : (L.ocell out s r).xL = L.opc out := by
  rw [ocell_xL, if_pos h]

theorem xR_of (h : ¬(L.paired r = true ∧ s + 1 = L.N)) :
    (L.ocell out s r).xR = L.Xq r (s + 1) := by
  rw [ocell_xR, if_neg h]

theorem xR_pc (h : L.paired r = true ∧ s + 1 = L.N) : (L.ocell out s r).xR = L.N - L.opc out := by
  rw [ocell_xR, if_pos h]

theorem yB_of (h : r ≠ 0) : (L.ocell out s r).yB = L.Yq r s := by
  rw [ocell_yB, if_neg h]

theorem yB_fl (h : r = 0) : (L.ocell out s r).yB = -L.ofl out s := by
  rw [ocell_yB, if_pos h]

theorem osw : (L.ocell out s r).sw = none ∨
    (1 ≤ r ∧ 1 ≤ s ∧ (L.ocell out s r).sw =
      some (L.Xq (r - 1) s + L.odel out r s / L.lam r s, L.Yq r (s - 1) + L.odel out r s)) ∨
    (∃ i, s = 0 ∧ L.ar i = r ∧ (L.ocell out s r).sw =
      some (L.aL i / 5, L.Yq r 0 + 1 / 5 - L.opc out / L.aL i)) := by
  show (if 1 ≤ r ∧ 1 ≤ s then _ else if s = 0 then _ else none) = none ∨ _
  split_ifs with h1 h2
  · exact Or.inr (Or.inl ⟨h1.1, h1.2, by simp only [ocell, if_pos h1]⟩)
  · rcases ha : L.oAnc r with _ | i
    · left; simp
    · exact Or.inr (Or.inr ⟨i, h2, oAnc_spec ha, by
        simp only [ocell, if_neg h1, if_pos h2, ha, Option.map_some]⟩)
  · exact Or.inl rfl

theorem ose : (L.ocell out s r).se = none ∨
    (∃ i, s + 1 = L.N ∧ L.ar i = r ∧ (L.ocell out s r).se =
      some (L.N - L.aR i / 5, L.Yq r s + 1 / 5 - L.opc out / L.aR i)) ∨
    (∃ b e, s + 1 ≠ L.N ∧ r = 0 ∧ L.sc b e = s ∧ (L.ocell out s r).se =
      some (L.Xq 0 (s + 1) - (L.pl + L.osh out b e + L.ofl out s) / L.sg b,
        L.pl + L.osh out b e)) := by
  show (if s + 1 = L.N then _ else if r = 0 then _ else none) = none ∨ _
  split_ifs with h1 h2
  · rcases ha : L.oAnc r with _ | i
    · left; simp
    · exact Or.inr (Or.inl ⟨i, h1, oAnc_spec ha, by
        simp only [ocell, if_pos h1, ha, Option.map_some]⟩)
  · rcases ha : L.oSlot s with _ | ⟨b, e⟩
    · left; simp
    · exact Or.inr (Or.inr ⟨b, e, h1, h2, oSlot_spec ha, by
        simp only [ocell, if_neg h1, if_pos h2, ha, Option.map_some]⟩)
  · exact Or.inl rfl

theorem one : (L.ocell out s r).ne = none ∨
    (r + 1 < L.N ∧ s + 1 < L.N ∧ (L.ocell out s r).ne =
      some (L.Yq (r + 1) (s + 1) - L.odel out (r + 1) (s + 1),
        L.Xq (r + 1) (s + 1) - L.odel out (r + 1) (s + 1) / L.lam (r + 1) (s + 1))) ∨
    (∃ i, s + 1 = L.N ∧ L.ar i = r + 1 ∧ (L.ocell out s r).ne =
      some (L.Yq (r + 1) s - 1 / 5 + L.opc out / L.aR i, L.N - L.aR i / 5)) ∨
    (∃ c, s + 1 ≠ L.N ∧ r + 1 = L.N ∧ L.cc c = s + 2 ∧ (L.ocell out s r).ne =
      some (L.N - L.odL c, L.XTq (L.cc c - 1) - L.odL c / L.fL c)) := by
  show (if r + 1 < L.N ∧ s + 1 < L.N then _ else if s + 1 = L.N then _ else
    if r + 1 = L.N then _ else none) = none ∨ _
  split_ifs with h1 h2 h3
  · exact Or.inr (Or.inl ⟨h1.1, h1.2, by simp only [ocell, if_pos h1]⟩)
  · rcases ha : L.oAnc (r + 1) with _ | i
    · left; simp
    · exact Or.inr (Or.inr (Or.inl ⟨i, h2, oAnc_spec ha, by
        simp only [ocell, if_neg h1, if_pos h2, ha, Option.map_some]⟩))
  · rcases ha : L.oCut (s + 2) with _ | c
    · left; simp
    · exact Or.inr (Or.inr (Or.inr ⟨c, h2, h3, oCut_spec ha, by
        simp only [ocell, if_neg h1, if_neg h2, if_pos h3, ha, Option.map_some]⟩))
  · exact Or.inl rfl

theorem onw : (L.ocell out s r).nw = none ∨
    (∃ i, s = 0 ∧ L.ar i = r + 1 ∧ (L.ocell out s r).nw =
      some (L.aL i / 5, L.Yq (r + 1) 0 - 1 / 5 + L.opc out / L.aL i)) ∨
    (∃ c, s ≠ 0 ∧ r + 1 = L.N ∧ L.cc c + 1 = s ∧ (L.ocell out s r).nw =
      some (L.XTq (L.cc c + 1) + L.odR c / L.fR c, L.N - L.odR c)) := by
  show (if s = 0 then _ else if r + 1 = L.N then _ else none) = none ∨ _
  split_ifs with h1 h2
  · rcases ha : L.oAnc (r + 1) with _ | i
    · left; simp
    · exact Or.inr (Or.inl ⟨i, h1, oAnc_spec ha, by
        simp only [ocell, if_pos h1, ha, Option.map_some]⟩)
  · rcases ha : L.oCut1 s with _ | c
    · left; simp
    · exact Or.inr (Or.inr ⟨c, h1, h2, oCut1_spec ha, by
        simp only [ocell, if_neg h1, if_pos h2, ha, Option.map_some]⟩)
  · exact Or.inl rfl

theorem oslant : (L.ocell out s r).slant = none ∨
    (∃ c, r + 1 = L.N ∧ L.cc c = s + 1 ∧ (L.ocell out s r).slant = some (true, L.N - L.odL c)) ∨
    (∃ c, r + 1 = L.N ∧ L.cc c = s ∧ (L.ocell out s r).slant = some (false, L.N - L.odR c)) := by
  show (if r + 1 = L.N then _ else none) = none ∨ _
  split_ifs with h1
  · rcases ha : L.oCut (s + 1) with _ | c
    · rcases hb : L.oCut s with _ | c
      · left; simp
      · exact Or.inr (Or.inr ⟨c, h1, oCut_spec hb, by
          simp only [ocell, if_pos h1, ha, hb, Option.map_some]⟩)
    · exact Or.inr (Or.inl ⟨c, h1, oCut_spec ha, by simp only [ocell, if_pos h1, ha]⟩)
  · exact Or.inl rfl

theorem oroof : (L.ocell out s r).roof = none ∨
    (∃ t, out = true ∧ r + 1 = L.N ∧ L.tip s = some t ∧ (L.ocell out s r).roof = some t) := by
  show (if out = true ∧ r + 1 = L.N then _ else none) = none ∨ _
  split_ifs with h1
  · rcases ht : L.tip s with _ | t
    · left; rfl
    · exact Or.inr ⟨t, h1.1, h1.2, rfl, by simp only [ocell, if_pos h1, ht]⟩
  · exact Or.inl rfl

theorem roof_false : (L.ocell false s r).roof = none := by
  simp [ocell]

end Fields

/-! ## The cells are good -/

section Good

variable {η ρ M gm δ wm κ fm : ℚ} {out : Bool} {s r : ℕ}

/-- Two cuts whose central seams are at most three apart are the same. -/
theorem OK.cc_near (h : L.OK η ρ M gm δ wm κ) {c c' : Fin L.nC} (h1 : L.cc c ≤ L.cc c' + 3)
    (h2 : L.cc c' ≤ L.cc c + 3) : c = c' := by
  by_contra hne
  rcases h.sepc c c' hne with e | e <;> omega

theorem not_paired_top (ho : L.OutOK wm fm) (h1 : r + 1 = L.N) : ¬(L.paired r = true) :=
  fun hp => by have := ho.pairedN r hp; omega

theorem oxL (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) :
    (s : ℚ) - 1 / 100 ≤ (L.ocell out s r).xL ∧ (L.ocell out s r).xL ≤ s + 1 / 100 := by
  have hp := opc_bd h ho (out := out)
  rw [ocell_xL]
  split_ifs with hc
  · rw [hc.2]; push_cast; constructor <;> linarith
  · exact ⟨(h.nearXq r hs.le).2, (h.nearXq r hs.le).1⟩

theorem oxR (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) :
    (s : ℚ) + 1 - 1 / 100 ≤ (L.ocell out s r).xR ∧ (L.ocell out s r).xR ≤ s + 1 + 1 / 100 := by
  have hp := opc_bd h ho (out := out)
  rw [ocell_xR]
  split_ifs with hc
  · have e : (L.N : ℚ) = s + 1 := by rw [← hc.2]; push_cast; ring
    rw [e]; constructor <;> linarith
  · have := h.nearXq r (s := s + 1) (by omega)
    push_cast at this
    exact ⟨this.2, this.1⟩

theorem oyB (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hr : r < L.N) :
    (r : ℚ) - 1 / 20 ≤ (L.ocell out s r).yB ∧ (L.ocell out s r).yB ≤ r + 1 / 20 := by
  have hf := abs_le.1 (ofl_bd (out := out) ho s)
  have h4 := ho.fm
  have := h.pl1
  rw [ocell_yB]
  split_ifs with hc
  · rw [hc]; push_cast; constructor <;> linarith
  · exact ⟨by linarith [(h.nearYq s hr.le).2], by linarith [(h.nearYq s hr.le).1]⟩

theorem oyT (h : L.OK η ρ M gm δ wm κ) (hr : r < L.N) :
    (r : ℚ) + 1 - 1 / 100 ≤ (L.ocell out s r).yT ∧ (L.ocell out s r).yT ≤ r + 1 + 1 / 100 := by
  rw [ocell_yT]
  have := h.nearYq s (r := r + 1) (by omega)
  push_cast at this
  exact ⟨this.2, this.1⟩

/-! ### The corner cuts -/

theorem good_sw (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) (hr : r < L.N) :
    ∀ c, (L.ocell out s r).sw = some c →
      (L.ocell out s r).xL < c.1 ∧ (L.ocell out s r).yB < c.2 := by
  intro c hc
  rcases L.osw (out := out) (s := s) (r := r) with hE | ⟨h1, h2, hE⟩ | ⟨i, h0, hi, hE⟩ <;>
    rw [hE] at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  · rw [xL_of (fun hc => absurd hc.2 (by omega)), yB_of (by omega)]
    have hx := OK.runX h1 hr h2 hs
    have hy := OK.runY h1 hr h2 hs
    obtain ⟨l0, -, m1⟩ := h.jn h1 hr h2 hs
    obtain ⟨d0, -⟩ := odel_div h ho (out := out) h1 hr h2 hs
    obtain ⟨e0, -⟩ := odel_bd h ho (out := out) r s
    have := mul_pos (by linarith : (0 : ℚ) < L.lam r s) l0
    constructor <;> dsimp only <;> linarith
  · have hp := (ho.ancP i).2
    rw [hi] at hp
    have h3 := h.ar3 i
    rw [xL_pc ⟨hp, h0⟩, yB_of (by omega)]
    subst h0
    obtain ⟨-, -, -, a4, a5⟩ := ancL_bd h ho (out := out) i
    constructor <;> dsimp only <;> linarith

theorem good_se (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) :
    ∀ c, (L.ocell out s r).se = some c →
      c.1 < (L.ocell out s r).xR ∧ (L.ocell out s r).yB < c.2 := by
  intro c hc
  rcases L.ose (out := out) (s := s) (r := r) with hE | ⟨i, h1, hi, hE⟩ |
    ⟨b, e, h1, h0, hb, hE⟩ <;>
    rw [hE] at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  · have hp := (ho.ancP i).2
    rw [hi] at hp
    have h3 := h.ar3 i
    rw [xR_pc ⟨hp, h1⟩, yB_of (by omega)]
    obtain ⟨-, -, -, a4, a5⟩ := ancR_bd h ho (out := out) i
    constructor <;> dsimp only <;> linarith
  · rw [xR_of (fun hc => h1 hc.2), yB_fl h0, h0]
    obtain ⟨-, -, d0, -, d1⟩ := slot_bd h ho (out := out) b e s
    have := (osh_bd (out := out) ho b e).1
    constructor <;> dsimp only <;> linarith

theorem good_ne (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) :
    ∀ c, (L.ocell out s r).ne = some c →
      c.1 < (L.ocell out s r).yT ∧ c.2 < (L.ocell out s r).xR := by
  intro c hc
  rcases L.one (out := out) (s := s) (r := r) with hE | ⟨h1, h2, hE⟩ | ⟨i, h1, hi, hE⟩ |
    ⟨c', h1, h2, hc', hE⟩ <;>
    rw [hE] at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  · rw [ocell_yT, xR_of (fun hc => absurd hc.2 (by omega))]
    have hx := OK.runX (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    have hy := OK.runY (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    simp only [Nat.add_sub_cancel] at hx hy
    obtain ⟨l0, -, m1⟩ := h.jn (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    obtain ⟨d0, -⟩ := odel_div h ho (out := out) (r := r + 1) (s := s + 1) (by omega) h1
      (by omega) h2
    obtain ⟨e0, -⟩ := odel_bd h ho (out := out) (r + 1) (s + 1)
    have := mul_pos (by linarith : (0 : ℚ) < L.lam (r + 1) (s + 1)) l0
    constructor <;> dsimp only <;> linarith
  · have hp := (ho.ancP i).1
    rw [hi, Nat.add_sub_cancel] at hp
    rw [ocell_yT, xR_pc ⟨hp, h1⟩]
    obtain ⟨-, -, -, a4, a5⟩ := ancR_bd h ho (out := out) i
    constructor <;> dsimp only <;> linarith
  · obtain ⟨d0, -, q0, -⟩ := cutL_bd h c'
    have hr' : r = L.N - 1 := by omega
    have e1 : L.cc c' - 1 = s + 1 := by omega
    rw [ocell_yT, xR_of (fun hc => h1 hc.2), h2, h.Yq_N]
    dsimp only
    rw [e1, XTq, ← hr']
    constructor <;> linarith

theorem good_nw (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) :
    ∀ c, (L.ocell out s r).nw = some c →
      (L.ocell out s r).xL < c.1 ∧ c.2 < (L.ocell out s r).yT := by
  intro c hc
  rcases L.onw (out := out) (s := s) (r := r) with hE | ⟨i, h0, hi, hE⟩ |
    ⟨c', h0, h2, hc', hE⟩ <;>
    rw [hE] at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  · have hp := (ho.ancP i).1
    rw [hi, Nat.add_sub_cancel] at hp
    rw [xL_pc ⟨hp, h0⟩, ocell_yT, h0]
    obtain ⟨-, -, -, a4, a5⟩ := ancL_bd h ho (out := out) i
    constructor <;> dsimp only <;> linarith
  · obtain ⟨d0, -, q0, -⟩ := cutR_bd h c'
    have hr' : r = L.N - 1 := by omega
    rw [xL_of (fun hc => h0 hc.2), ocell_yT, h2, h.Yq_N]
    dsimp only
    rw [hc', XTq, ← hr']
    constructor <;> linarith

/-! ### The sides -/

theorem ob0 (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) (hr : r < L.N) :
    (L.ocell out s r).b0 ≤ s + 1 / 10 := by
  unfold PCellG.b0
  rcases L.osw (out := out) (s := s) (r := r) with hE | ⟨h1, h2, hE⟩ | ⟨i, h0, hi, hE⟩ <;>
    rw [hE] <;> simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
  · linarith [(oxL h ho hs (out := out) (r := r)).2]
  · have := (h.nearXq (r - 1) hs.le).1
    obtain ⟨-, d1⟩ := odel_div h ho (out := out) h1 hr h2 hs
    have := (opc_bd h ho (out := out)).2
    linarith
  · obtain ⟨-, a2, -⟩ := ancL_bd h ho (out := out) i
    have : (0 : ℚ) ≤ s := by positivity
    linarith

theorem ob1 (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) :
    (s : ℚ) + 9 / 10 ≤ (L.ocell out s r).b1 := by
  unfold PCellG.b1
  rcases L.ose (out := out) (s := s) (r := r) with hE | ⟨i, h1, hi, hE⟩ |
    ⟨b, e, h1, h0, hb, hE⟩ <;>
    rw [hE] <;> simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
  · linarith [(oxR h ho hs (out := out) (r := r)).1]
  · obtain ⟨-, a2, -⟩ := ancR_bd h ho (out := out) i
    have e : (L.N : ℚ) = s + 1 := by rw [← h1]; push_cast; ring
    rw [e]; linarith
  · obtain ⟨-, -, -, d1, -⟩ := slot_bd h ho (out := out) b e s
    have := h.nearXq 0 (s := s + 1) (by omega)
    push_cast at this
    linarith [this.2]

theorem or0 (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hr : r < L.N) :
    (L.ocell out s r).r0 ≤ r + 3 / 10 := by
  unfold PCellG.r0
  rcases L.ose (out := out) (s := s) (r := r) with hE | ⟨i, h1, hi, hE⟩ |
    ⟨b, e, h1, h0, hb, hE⟩ <;>
    rw [hE] <;> simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
  · linarith [(oyB h ho hr (out := out) (s := s)).2]
  · obtain ⟨-, -, a3, -⟩ := ancR_bd h ho (out := out) i
    have := (h.nearYq s hr.le).1
    linarith
  · obtain ⟨-, d1, -⟩ := slot_bd h ho (out := out) b e s
    rw [h0]; push_cast; linarith

theorem ne_r1 (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hr : r < L.N) :
    (r : ℚ) + 7 / 10 ≤ ((L.ocell out s r).ne.map Prod.fst).getD (L.ocell out s r).yT := by
  rcases L.one (out := out) (s := s) (r := r) with hE | ⟨h1, h2, hE⟩ | ⟨i, h1, hi, hE⟩ |
    ⟨c, h1, h2, hc, hE⟩ <;>
    rw [hE] <;> simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
  · linarith [(oyT h hr (out := out) (s := s)).1]
  · have := h.nearYq (s + 1) (r := r + 1) (by omega)
    push_cast at this
    obtain ⟨-, d1⟩ := odel_bd h ho (out := out) (r + 1) (s + 1)
    have hp := (opc_bd h ho (out := out)).2
    linarith [this.2]
  · have := h.nearYq s (r := r + 1) (by omega)
    push_cast at this
    obtain ⟨-, -, a3, -⟩ := ancR_bd h ho (out := out) i
    linarith [this.2]
  · obtain ⟨-, d1, -⟩ := cutL_bd h c
    have e : (L.N : ℚ) = r + 1 := by rw [← h2]; push_cast; ring
    rw [e]; linarith

theorem or1 (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hr : r < L.N) :
    (r : ℚ) + 7 / 10 ≤ (L.ocell out s r).r1 := by
  unfold PCellG.r1
  rcases L.oslant (out := out) (s := s) (r := r) with hS | ⟨c, h1, hc, hS⟩ | ⟨c, h1, hc, hS⟩ <;>
    rw [hS] <;> dsimp only
  · exact ne_r1 h ho hr
  · exact ne_r1 h ho hr
  · obtain ⟨-, d1, -⟩ := cutR_bd h c
    have e : (L.N : ℚ) = r + 1 := by rw [← h1]; push_cast; ring
    rw [e]; linarith

theorem ol1 (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hr : r < L.N) :
    (L.ocell out s r).l1 ≤ r + 3 / 10 := by
  unfold PCellG.l1
  rcases L.osw (out := out) (s := s) (r := r) with hE | ⟨h1, h2, hE⟩ | ⟨i, h0, hi, hE⟩ <;>
    rw [hE] <;> simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
  · linarith [(oyB h ho hr (out := out) (s := s)).2]
  · have := (h.nearYq (s - 1) hr.le).1
    obtain ⟨-, d1⟩ := odel_bd h ho (out := out) r s
    have := (opc_bd h ho (out := out)).2
    linarith
  · obtain ⟨-, -, a3, -⟩ := ancL_bd h ho (out := out) i
    have := (h.nearYq 0 hr.le).1
    linarith

theorem nw_l0 (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hr : r < L.N) :
    (r : ℚ) + 7 / 10 ≤ ((L.ocell out s r).nw.map Prod.snd).getD (L.ocell out s r).yT := by
  rcases L.onw (out := out) (s := s) (r := r) with hE | ⟨i, h0, hi, hE⟩ |
    ⟨c, h0, h2, hc, hE⟩ <;>
    rw [hE] <;> simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
  · linarith [(oyT h hr (out := out) (s := s)).1]
  · have := h.nearYq 0 (r := r + 1) (by have := h.arN i; omega)
    push_cast at this
    obtain ⟨-, -, a3, -⟩ := ancL_bd h ho (out := out) i
    linarith [this.2]
  · obtain ⟨-, d1, -⟩ := cutR_bd h c
    have e : (L.N : ℚ) = r + 1 := by rw [← h2]; push_cast; ring
    rw [e]; linarith

theorem ol0 (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hr : r < L.N) :
    (r : ℚ) + 7 / 10 ≤ (L.ocell out s r).l0 := by
  unfold PCellG.l0
  rcases L.oslant (out := out) (s := s) (r := r) with hS | ⟨c, h1, hc, hS⟩ | ⟨c, h1, hc, hS⟩ <;>
    rw [hS] <;> dsimp only
  · exact nw_l0 h ho hr
  · obtain ⟨-, d1, -⟩ := cutL_bd h c
    have e : (L.N : ℚ) = r + 1 := by rw [← h1]; push_cast; ring
    rw [e]; linarith
  · exact nw_l0 h ho hr

theorem ot0 (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) :
    (s : ℚ) + 9 / 10 ≤ (L.ocell out s r).t0 ∨
      (∃ c, L.cc c = s + 2 ∧ (s : ℚ) + 45 / 100 ≤ (L.ocell out s r).t0) := by
  unfold PCellG.t0
  rcases L.one (out := out) (s := s) (r := r) with hE | ⟨h1, h2, hE⟩ | ⟨i, h1, hi, hE⟩ |
    ⟨c, h1, h2, hc, hE⟩ <;>
    rw [hE] <;> simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
  · left; linarith [(oxR h ho hs (out := out) (r := r)).1]
  · left
    have := h.nearXq (r + 1) (s := s + 1) (by omega)
    push_cast at this
    obtain ⟨-, d1⟩ := odel_div h ho (out := out) (r := r + 1) (s := s + 1) (by omega) h1
      (by omega) h2
    have hp := (opc_bd h ho (out := out)).2
    linarith [this.2]
  · left
    obtain ⟨-, a2, -⟩ := ancR_bd h ho (out := out) i
    have e : (L.N : ℚ) = s + 1 := by rw [← h1]; push_cast; ring
    rw [e]; linarith
  · right
    refine ⟨c, hc, ?_⟩
    obtain ⟨-, -, -, q1⟩ := cutL_bd h c
    have e1 : L.cc c - 1 = s + 1 := by omega
    rw [e1, XTq]
    have := h.nearXq (L.N - 1) (s := s + 1) (by omega)
    push_cast at this
    linarith [this.2]

theorem ot1 (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) :
    (L.ocell out s r).t1 ≤ s + 1 / 10 ∨
      (∃ c, L.cc c + 1 = s ∧ (L.ocell out s r).t1 ≤ s + 55 / 100) := by
  unfold PCellG.t1
  rcases L.onw (out := out) (s := s) (r := r) with hE | ⟨i, h0, hi, hE⟩ |
    ⟨c, h0, h2, hc, hE⟩ <;>
    rw [hE] <;> simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
  · left; linarith [(oxL h ho hs (out := out) (r := r)).2]
  · left
    obtain ⟨-, a2, -⟩ := ancL_bd h ho (out := out) i
    have : (0 : ℚ) ≤ s := by positivity
    linarith
  · right
    refine ⟨c, hc, ?_⟩
    obtain ⟨-, -, -, q1⟩ := cutR_bd h c
    rw [hc, XTq]
    have := h.nearXq (L.N - 1) (s := s) hs.le
    linarith [this.1]

theorem good_top (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) :
    (L.ocell out s r).t1 < (L.ocell out s r).t0 := by
  rcases ot0 h ho hs (out := out) (r := r) with a | ⟨c, hc, a⟩ <;>
    rcases ot1 h ho hs (out := out) (r := r) with b | ⟨c', hc', b⟩
  · linarith
  · linarith
  · linarith
  · have := h.cc_near (c := c) (c' := c') (by omega) (by omega)
    subst this
    omega

/-! ### Roof and slant -/

theorem good_roof (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) :
    ∀ t, (L.ocell out s r).roof = some t →
      (L.ocell out s r).ne = none ∧ (L.ocell out s r).nw = none ∧
      (L.ocell out s r).xL < t.1 ∧ t.1 < (L.ocell out s r).xR ∧ (L.ocell out s r).yT < t.2 := by
  intro t ht
  rcases L.oroof (out := out) (s := s) (r := r) with hR | ⟨t', -, h1, htip, hR⟩ <;> rw [hR] at ht
  · cases ht
  cases ht
  obtain ⟨c1, c2, c3⟩ := ho.tipX s t htip
  have hC := fun c => ho.tipC s t c htip
  have hnp := not_paired_top ho h1
  have hr' : r = L.N - 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases L.one (out := out) (s := s) (r := r) with hE | ⟨h2, -, -⟩ | ⟨i, -, hi, -⟩ |
      ⟨c, -, -, hc, -⟩
    · exact hE
    · omega
    · have := h.arN i; omega
    · exact absurd hc.symm (hC c).1
  · rcases L.onw (out := out) (s := s) (r := r) with hE | ⟨i, -, hi, -⟩ | ⟨c, -, -, hc, -⟩
    · exact hE
    · have := h.arN i; omega
    · exact absurd hc.symm (hC c).2.2.2
  · rw [xL_of (fun hc => hnp hc.1), hr']; exact c1
  · rw [xR_of (fun hc => hnp hc.1), hr']; exact c2
  · rw [ocell_yT, h1, h.Yq_N]; exact c3

theorem good_slant (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) :
    ∀ b y, (L.ocell out s r).slant = some (b, y) →
      (L.ocell out s r).ne = none ∧ (L.ocell out s r).nw = none ∧ (L.ocell out s r).roof = none ∧
        y < (L.ocell out s r).yT := by
  intro b y hb
  have hc4 := h.cc4
  rcases L.oslant (out := out) (s := s) (r := r) with hS | ⟨c, h1, hc, hS⟩ | ⟨c, h1, hc, hS⟩ <;>
    rw [hS] at hb
  · cases hb
  · simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨d0, -⟩ := cutL_bd h c
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases L.one (out := out) (s := s) (r := r) with hE | ⟨h2, -, -⟩ | ⟨i, -, hi, -⟩ |
        ⟨c', -, -, hc', -⟩
      · exact hE
      · omega
      · have := h.arN i; omega
      · have := h.cc_near (c := c) (c' := c') (by omega) (by omega)
        subst this; omega
    · rcases L.onw (out := out) (s := s) (r := r) with hE | ⟨i, h0, -, -⟩ | ⟨c', -, -, hc', -⟩
      · exact hE
      · have := hc4 c; omega
      · have := h.cc_near (c := c) (c' := c') (by omega) (by omega)
        subst this; omega
    · rcases L.oroof (out := out) (s := s) (r := r) with hR | ⟨t, -, -, htip, -⟩
      · exact hR
      · exact absurd hc.symm (ho.tipC s t c htip).2.1
    · rw [ocell_yT, h1, h.Yq_N]; linarith
  · simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨d0, -⟩ := cutR_bd h c
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases L.one (out := out) (s := s) (r := r) with hE | ⟨h2, -, -⟩ | ⟨i, -, hi, -⟩ |
        ⟨c', -, -, hc', -⟩
      · exact hE
      · omega
      · have := h.arN i; omega
      · have := h.cc_near (c := c) (c' := c') (by omega) (by omega)
        subst this; omega
    · rcases L.onw (out := out) (s := s) (r := r) with hE | ⟨i, h0, -, -⟩ | ⟨c', -, -, hc', -⟩
      · exact hE
      · have := hc4 c; omega
      · have := h.cc_near (c := c) (c' := c') (by omega) (by omega)
        subst this; omega
    · rcases L.oroof (out := out) (s := s) (r := r) with hR | ⟨t, -, -, htip, -⟩
      · exact hR
      · exact absurd hc.symm (ho.tipC s t c htip).2.2.1
    · rw [ocell_yT, h1, h.Yq_N]; linarith

/-- **Every cell of the output (and of the template) is a good cell.** -/
theorem ocell_good (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N)
    (hr : r < L.N) : (L.ocell out s r).Good where
  sw := good_sw h ho hs hr
  se := good_se h ho
  ne := good_ne h ho
  nw := good_nw h ho
  bot := by linarith [ob0 h ho hs hr (out := out), ob1 h ho hs (out := out) (r := r)]
  right := by linarith [or0 h ho hr (out := out) (s := s), or1 h ho hr (out := out) (s := s)]
  top := good_top h ho hs
  left := by linarith [ol1 h ho hr (out := out) (s := s), ol0 h ho hr (out := out) (s := s)]
  roof := good_roof h ho
  slant := good_slant h ho

end Good

/-! ## The template rows -/

section Rows

variable {η ρ M gm δ wm κ fm : ℚ} {out : Bool} {s r : ℕ}

@[simp] theorem Yq_zero (s : ℕ) : L.Yq 0 s = 0 := by simp [Yq]

theorem Yq_N0 (s : ℕ) : L.Yq L.N s = L.N := by
  unfold Yq; split_ifs with h1 h2
  · rw [h1]; simp
  · rfl
  · exact absurd le_rfl h2

theorem tX (r s : ℕ) : L.pt.g.X r s = (L.Xq r s : ℝ) := L.X_cast r s
theorem tY (r s : ℕ) : L.pt.g.Y r s = (L.Yq r s : ℝ) := L.Y_cast r s

theorem tdL (c : Fin L.nC) : L.pt.dL c = (L.odL c : ℝ) := by
  unfold PT.dL odL
  rw [XT_cast, XT_cast, pt_gL, pt_cc]
  push_cast; ring

theorem tdR (c : Fin L.nC) : L.pt.dR c = (L.odR c : ℝ) := by
  unfold PT.dR odR
  rw [XT_cast, XT_cast, pt_gR, pt_cc]
  push_cast; ring

theorem tBL : L.pt.g.BL s r =
    qrow (-L.lam r s) (-1) (-(L.lam r s * L.Xq r s + L.Yq r (s - 1))) := by
  simp only [Tmpl.BL, qrow, pt_lam, tX, tY]; push_cast; rfl

theorem tTR : L.pt.g.TR s r = qrow (L.lam (r + 1) (s + 1)) 1
    (L.lam (r + 1) (s + 1) * L.Xq (r + 1) (s + 1) + L.Yq (r + 1) s) := by
  simp only [Tmpl.TR, qrow, pt_lam, tX, tY]; push_cast; rfl

theorem tLlo (i : Fin L.nA) :
    L.pt.g.cutLlo i = qrow (-1) (L.aL i) (L.aL i * (L.Yq (L.ar i) 0 - 1 / 5)) := by
  simp only [Tmpl.cutLlo, qrow, pt_aL, pt_ar, tY]; push_cast; rfl

theorem tLup (i : Fin L.nA) :
    L.pt.g.cutLup i = qrow (-1) (-L.aL i) (-(L.aL i * (L.Yq (L.ar i) 0 + 1 / 5))) := by
  simp only [Tmpl.cutLup, qrow, pt_aL, pt_ar, tY]; push_cast; rfl

theorem tRlo (i : Fin L.nA) (hs : s + 1 = L.N) :
    L.pt.g.cutRlo i = qrow 1 (L.aR i) (L.N + L.aR i * (L.Yq (L.ar i) s - 1 / 5)) := by
  have e : L.N - 1 = s := by omega
  simp only [Tmpl.cutRlo, qrow, pt_aR, pt_ar, pt_W, tY, e]; push_cast; rfl

theorem tRup (i : Fin L.nA) (hs : s + 1 = L.N) :
    L.pt.g.cutRup i = qrow 1 (-L.aR i) (L.N - L.aR i * (L.Yq (L.ar i) s + 1 / 5)) := by
  have e : L.N - 1 = s := by omega
  simp only [Tmpl.cutRup, qrow, pt_aR, pt_ar, pt_W, tY, e]; push_cast; rfl

theorem tslot (b : Fin L.nB) (e : Fin 2) :
    L.pt.slot b e = qrow (L.sg b) (-1) (L.sg b * L.Xq 0 (L.sc b e + 1) - L.pl) := by
  simp only [PT.slot, PT.px, qrow, pt_sg, pt_pl, pt_sc, tX]; push_cast; rfl

theorem tLo (c : Fin L.nC) :
    L.pt.cutLo c = qrow (L.fL c) 1 (L.N - L.odL c + L.fL c * L.XTq (L.cc c - 1)) := by
  simp only [PT.cutLo, PT.H, qrow, pt_fL, pt_cc, pt_H, tdL, XT_cast]; push_cast; rfl

theorem tLi (c : Fin L.nC) :
    L.pt.cutLi c = qrow (-L.gL c) 1 (L.N - L.odL c - L.gL c * L.XTq (L.cc c - 1)) := by
  simp only [PT.cutLi, PT.H, qrow, pt_gL, pt_cc, pt_H, tdL, XT_cast]; push_cast; rfl

theorem tRi (c : Fin L.nC) :
    L.pt.cutRi c = qrow (L.gR c) 1 (L.N - L.odR c + L.gR c * L.XTq (L.cc c + 1)) := by
  simp only [PT.cutRi, PT.H, qrow, pt_gR, pt_cc, pt_H, tdR, XT_cast]; push_cast; rfl

theorem tRo (c : Fin L.nC) :
    L.pt.cutRo c = qrow (-L.fR c) 1 (L.N - L.odR c - L.fR c * L.XTq (L.cc c + 1)) := by
  simp only [PT.cutRo, PT.H, qrow, pt_fR, pt_cc, pt_H, tdR, XT_cast]; push_cast; rfl

theorem tmem_full {q : P × ℝ} (hq : q ∈ L.pt.g.full s r) : q ∈ L.pt.cell s r :=
  List.mem_append_left _ (List.mem_append_left _ hq)

theorem tmem_extra {q : P × ℝ} (hq : q ∈ L.pt.g.extra s r) : q ∈ L.pt.cell s r :=
  List.mem_append_left _ (List.mem_append_right _ hq)

theorem tmem_extraP {q : P × ℝ} (hq : q ∈ L.pt.extraP s r) : q ∈ L.pt.cell s r :=
  List.mem_append_right _ hq

/-- The points of a template cell lie in its box. -/
theorem tbox {y : P} (hy : y ∈ HSet (L.pt.cell s r)) :
    (L.Xq r s : ℝ) ≤ y 0 ∧ y 0 ≤ L.Xq r (s + 1) ∧ y 1 ≤ L.Yq (r + 1) s := by
  have h1 := (Tmpl.mem_cell.1 (PT.mem_cell.1 hy).1).1
  obtain ⟨a, b, -, d, -, -⟩ := Tmpl.mem_full.1 h1
  rw [tX] at a b
  rw [tY] at d
  exact ⟨a, b, d⟩

end Rows

/-! ## The corners in terms of the lookups -/

section Values

variable {η ρ M gm δ wm κ fm : ℚ} {out : Bool} {s r : ℕ}

theorem sw_jn (h1 : 1 ≤ r) (h2 : 1 ≤ s) : (L.ocell out s r).sw =
    some (L.Xq (r - 1) s + L.odel out r s / L.lam r s, L.Yq r (s - 1) + L.odel out r s) := by
  simp only [ocell, if_pos (And.intro h1 h2)]

theorem sw_anc (h : L.OK η ρ M gm δ wm κ) (i : Fin L.nA) (hi : L.ar i = r) :
    (L.ocell out 0 r).sw = some (L.aL i / 5, L.Yq r 0 + 1 / 5 - L.opc out / L.aL i) := by
  subst hi
  simp only [ocell, h.oAnc_eq i, Option.map_some]
  rw [if_neg (by omega), if_pos trivial]

theorem se_anc (h : L.OK η ρ M gm δ wm κ) (i : Fin L.nA) (hi : L.ar i = r) (hs : s + 1 = L.N) :
    (L.ocell out s r).se =
      some (L.N - L.aR i / 5, L.Yq r s + 1 / 5 - L.opc out / L.aR i) := by
  subst hi
  simp only [ocell, h.oAnc_eq i, Option.map_some, if_pos hs]

theorem se_slot (ho : L.OutOK wm fm) (b : Fin L.nB) (e : Fin 2) :
    (L.ocell out (L.sc b e) 0).se =
      some (L.Xq 0 (L.sc b e + 1) - (L.pl + L.osh out b e + L.ofl out (L.sc b e)) / L.sg b,
        L.pl + L.osh out b e) := by
  have := ho.scN b e
  simp only [ocell, ho.oSlot_eq b e, Option.map_some]
  rw [if_neg (by omega), if_pos trivial]

theorem ne_jn (h1 : r + 1 < L.N) (h2 : s + 1 < L.N) : (L.ocell out s r).ne =
    some (L.Yq (r + 1) (s + 1) - L.odel out (r + 1) (s + 1),
      L.Xq (r + 1) (s + 1) - L.odel out (r + 1) (s + 1) / L.lam (r + 1) (s + 1)) := by
  simp only [ocell, if_pos (And.intro h1 h2)]

theorem ne_anc (h : L.OK η ρ M gm δ wm κ) (i : Fin L.nA) (hi : L.ar i = r + 1)
    (hs : s + 1 = L.N) : (L.ocell out s r).ne =
      some (L.Yq (r + 1) s - 1 / 5 + L.opc out / L.aR i, L.N - L.aR i / 5) := by
  simp only [ocell, ← hi, h.oAnc_eq i, Option.map_some]
  rw [if_neg (by omega), if_pos hs]

theorem ne_cut (h : L.OK η ρ M gm δ wm κ) (c : Fin L.nC) (h1 : r + 1 = L.N)
    (hc : L.cc c = s + 2) : (L.ocell out s r).ne =
      some (L.N - L.odL c, L.XTq (L.cc c - 1) - L.odL c / L.fL c) := by
  have := h.ccN c
  have e : L.oCut (s + 2) = some c := by rw [← hc]; exact h.oCut_eq c
  simp only [ocell, e, Option.map_some]
  rw [if_neg (by omega), if_neg (by omega), if_pos h1]

theorem nw_anc (h : L.OK η ρ M gm δ wm κ) (i : Fin L.nA) (hi : L.ar i = r + 1) :
    (L.ocell out 0 r).nw = some (L.aL i / 5, L.Yq (r + 1) 0 - 1 / 5 + L.opc out / L.aL i) := by
  simp only [ocell, ← hi, h.oAnc_eq i, Option.map_some]
  rw [if_pos trivial]

theorem nw_cut (h : L.OK η ρ M gm δ wm κ) (c : Fin L.nC) (h1 : r + 1 = L.N)
    (hc : L.cc c + 1 = s) : (L.ocell out s r).nw =
      some (L.XTq (L.cc c + 1) + L.odR c / L.fR c, L.N - L.odR c) := by
  have e : L.oCut1 s = some c := by rw [← hc]; exact h.oCut1_eq c
  simp only [ocell, e, Option.map_some]
  rw [if_neg (by omega), if_pos h1]

theorem sl_true (h : L.OK η ρ M gm δ wm κ) (c : Fin L.nC) (h1 : r + 1 = L.N)
    (hc : L.cc c = s + 1) : (L.ocell out s r).slant = some (true, L.N - L.odL c) := by
  have e : L.oCut (s + 1) = some c := by rw [← hc]; exact h.oCut_eq c
  simp only [ocell, e, if_pos h1]

theorem sl_false (h : L.OK η ρ M gm δ wm κ) (c : Fin L.nC) (h1 : r + 1 = L.N)
    (hc : L.cc c = s) : (L.ocell out s r).slant = some (false, L.N - L.odR c) := by
  have e : L.oCut s = some c := by rw [← hc]; exact h.oCut_eq c
  have e' : L.oCut (s + 1) = none := by
    rcases e'' : L.oCut (s + 1) with _ | c'
    · rfl
    · have := oCut_spec e''
      have := h.cc_near (c := c) (c' := c') (by omega) (by omega)
      subst this; omega
  simp only [ocell, e, e', if_pos h1, Option.map_some]

theorem slant_none (h1 : r + 1 ≠ L.N) : (L.ocell out s r).slant = none := by
  simp only [ocell, if_neg h1]

theorem xL_false : (L.ocell false s r).xL = L.Xq r s := by
  rw [ocell_xL]; split_ifs with hc
  · rw [hc.2, Xq_zero]; rfl
  · rfl

theorem xR_false : (L.ocell false s r).xR = L.Xq r (s + 1) := by
  rw [ocell_xR]; split_ifs with hc
  · rw [hc.2, Xq_N]; simp [opc]
  · rfl

theorem yB_false : (L.ocell false s r).yB = L.Yq r s := by
  rw [ocell_yB]; split_ifs with hc
  · rw [hc, Yq_zero]; simp [ofl]
  · rfl

theorem odel_false (r s : ℕ) : L.odel false r s = 0 := by simp [odel, opc]

end Values

/-! ## The output cells are close to the template cells -/

section Close

variable {η ρ M gm δ wm κ fm : ℚ} {out : Bool} {s r : ℕ}

/-- The margin: `p + fm` for the output, `0` for the template. -/
def oδ (fm : ℚ) (out : Bool) : ℚ := if out then L.p + fm else 0

theorem oδ_bd (ho : L.OutOK wm fm) : 0 ≤ L.oδ fm out ∧ L.opc out ≤ L.oδ fm out ∧
    (∀ s, -L.ofl out s ≤ L.oδ fm out) ∧ (∀ b e, L.osh out b e ≤ L.oδ fm out) := by
  have := fm0 ho
  have := ho.p0
  cases out
  · simp [oδ, opc, ofl, osh]
  · simp only [oδ, opc, ofl, osh, if_true]
    refine ⟨by linarith, by linarith, fun s => ?_, fun b e => ?_⟩
    · have := neg_abs_le (L.flo s); have := ho.flo s; linarith
    · have := (ho.sh b e).2; linarith

theorem cl_bot (ho : L.OutOK wm fm) :
    RowIn (L.pt.cell s r) (L.oδ fm out) (![0, -1], -((L.ocell out s r).yB : ℝ)) := by
  refine ⟨(![0, -1], -L.pt.g.Y r s), tmem_full (by simp [Tmpl.full]), _, Sim.refl _, ?_⟩
  obtain ⟨d0, -, d2, -⟩ := oδ_bd (out := out) ho
  have key : (L.ocell out s r).yB ≤ L.Yq r s + L.oδ fm out := by
    rw [ocell_yB]; split_ifs with hr
    · subst hr; rw [Yq_zero]; linarith [d2 s]
    · linarith
  have key' : ((L.ocell out s r).yB : ℝ) ≤ (L.Yq r s : ℝ) + (L.oδ fm out : ℝ) := by
    exact_mod_cast key
  simp only [wt, tY, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, abs_neg, abs_one]
  linarith

theorem cl_right (ho : L.OutOK wm fm) :
    RowIn (L.pt.cell s r) (L.oδ fm out) (![1, 0], ((L.ocell out s r).xR : ℝ)) := by
  refine ⟨(![1, 0], L.pt.g.X r (s + 1)), tmem_full (by simp [Tmpl.full]), _, Sim.refl _, ?_⟩
  obtain ⟨d0, d1, -, -⟩ := oδ_bd (out := out) ho
  have key : L.Xq r (s + 1) ≤ (L.ocell out s r).xR + L.oδ fm out := by
    rw [ocell_xR]; split_ifs with hc
    · rw [hc.2, Xq_N]; linarith
    · linarith
  have key' : (L.Xq r (s + 1) : ℝ) ≤ ((L.ocell out s r).xR : ℝ) + (L.oδ fm out : ℝ) := by
    exact_mod_cast key
  simp only [wt, tX, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, abs_one]
  linarith

theorem cl_left (ho : L.OutOK wm fm) :
    RowIn (L.pt.cell s r) (L.oδ fm out) (![-1, 0], -((L.ocell out s r).xL : ℝ)) := by
  refine ⟨(![-1, 0], -L.pt.g.X r s), tmem_full (by simp [Tmpl.full]), _, Sim.refl _, ?_⟩
  obtain ⟨d0, d1, -, -⟩ := oδ_bd (out := out) ho
  have key : (L.ocell out s r).xL ≤ L.Xq r s + L.oδ fm out := by
    rw [ocell_xL]; split_ifs with hc
    · rw [hc.2, Xq_zero]; linarith
    · linarith
  have key' : ((L.ocell out s r).xL : ℝ) ≤ (L.Xq r s : ℝ) + (L.oδ fm out : ℝ) := by
    exact_mod_cast key
  simp only [wt, tX, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, abs_neg, abs_one]
  linarith

theorem cl_top (ho : L.OutOK wm fm) :
    RowIn (L.pt.cell s r) (L.oδ fm out) (![0, 1], ((L.ocell out s r).yT : ℝ)) := by
  refine ⟨(![0, 1], L.pt.g.Y (r + 1) s), tmem_full (by simp [Tmpl.full]), _, Sim.refl _, ?_⟩
  obtain ⟨d0, -, -, -⟩ := oδ_bd (out := out) ho
  have : (0 : ℝ) ≤ (L.oδ fm out : ℝ) := by exact_mod_cast d0
  simp only [wt, tY, ocell_yT, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, abs_one]
  linarith

theorem cl_sw (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) (hr : r < L.N)
    {c : ℚ × ℚ} (hc : (L.ocell out s r).sw = some c) :
    RowIn (L.pt.cell s r) (L.oδ fm out)
      (segRow (qp ((L.ocell out s r).xL, c.2)) (qp (c.1, (L.ocell out s r).yB))) := by
  obtain ⟨d0, d1, -, -⟩ := oδ_bd (out := out) ho
  have hd0 : (0 : ℝ) ≤ (L.oδ fm out : ℝ) := by exact_mod_cast d0
  rcases L.osw (out := out) (s := s) (r := r) with hE | ⟨h1, h2, hE⟩ | ⟨i, h0, hi, hE⟩ <;>
    rw [hE] at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  · rw [xL_of (fun hc => absurd hc.2 (by omega)), yB_of (by omega)]
    obtain ⟨l0, -, m1⟩ := h.jn h1 hr h2 hs
    obtain ⟨e0, e1⟩ := odel_bd h ho (out := out) r s
    refine row_in (c := -(L.lam r s * L.Xq r s + L.Yq r (s - 1))) ?_
      (sim_swJ l0 (by linarith) e0 (OK.runX h1 hr h2 hs) (OK.runY h1 hr h2 hs)) ?_
    · rw [← tBL]; exact tmem_full (by simp [Tmpl.full, h1, h2])
    · exact shift_le (by exact_mod_cast e1.trans d1) hd0 (wt_ge1 (by norm_num))
  · subst h0 hi
    have hp := (ho.ancP i).2
    have h3 := h.ar3 i
    rw [xL_pc ⟨hp, rfl⟩, yB_of (by omega)]
    obtain ⟨a0, -, -, -, a5⟩ := ancL_bd h ho (out := out) i
    refine row_eq hd0 (c := -(L.aL i * (L.Yq (L.ar i) 0 + 1 / 5))) ?_ (sim_swA a0 a5)
    rw [← tLup]
    exact tmem_extra (Tmpl.mem_extra_iff.2 (Or.inl ⟨i, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩))

theorem cl_se (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
    {c : ℚ × ℚ} (hc : (L.ocell out s r).se = some c) :
    RowIn (L.pt.cell s r) (L.oδ fm out)
      (segRow (qp (c.1, (L.ocell out s r).yB)) (qp ((L.ocell out s r).xR, c.2))) := by
  obtain ⟨d0, d1, -, d3⟩ := oδ_bd (out := out) ho
  have hd0 : (0 : ℝ) ≤ (L.oδ fm out : ℝ) := by exact_mod_cast d0
  rcases L.ose (out := out) (s := s) (r := r) with hE | ⟨i, h1, hi, hE⟩ |
    ⟨b, e, h1, h0, hb, hE⟩ <;>
    rw [hE] at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  · subst hi
    have hp := (ho.ancP i).2
    have h3 := h.ar3 i
    rw [xR_pc ⟨hp, h1⟩, yB_of (by omega)]
    obtain ⟨a0, -, -, -, a5⟩ := ancR_bd h ho (out := out) i
    refine row_eq hd0 (c := (L.N : ℚ) - L.aR i * (L.Yq (L.ar i) s + 1 / 5)) ?_ (sim_seA a0 a5)
    rw [← tRup i h1]
    exact tmem_extra (Tmpl.mem_extra_iff.2 (Or.inl ⟨i, Or.inr (Or.inr (Or.inr ⟨h1, rfl, rfl⟩))⟩))
  · subst h0 hb
    rw [xR_of (fun hc => h1 hc.2), yB_fl rfl]
    obtain ⟨k0, -, -, -, -⟩ := slot_bd h ho (out := out) b e (L.sc b e)
    obtain ⟨g1, -⟩ := h.sg b
    refine row_in (c := L.sg b * L.Xq 0 (L.sc b e + 1) - L.pl) ?_
      (sim_slot (by linarith) k0) ?_
    · rw [← tslot]; exact tmem_extraP (PT.mem_extraP_iff.2 (Or.inl ⟨b, e, rfl, rfl, rfl⟩))
    · exact shift_le (by exact_mod_cast d3 b e) hd0 (wt_ge1 (by norm_num))

theorem cl_ne (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
    {c : ℚ × ℚ} (hc : (L.ocell out s r).ne = some c) :
    RowIn (L.pt.cell s r) (L.oδ fm out)
      (segRow (qp ((L.ocell out s r).xR, c.1)) (qp (c.2, (L.ocell out s r).yT))) := by
  obtain ⟨d0, d1, -, -⟩ := oδ_bd (out := out) ho
  have hd0 : (0 : ℝ) ≤ (L.oδ fm out : ℝ) := by exact_mod_cast d0
  rcases L.one (out := out) (s := s) (r := r) with hE | ⟨h1, h2, hE⟩ | ⟨i, h1, hi, hE⟩ |
    ⟨c', h1, h2, hc', hE⟩ <;>
    rw [hE] at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  · rw [ocell_yT, xR_of (fun hc => absurd hc.2 (by omega))]
    have hx := OK.runX (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    have hy := OK.runY (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    simp only [Nat.add_sub_cancel] at hx hy
    obtain ⟨l0, -, m1⟩ := h.jn (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    obtain ⟨e0, e1⟩ := odel_bd h ho (out := out) (r + 1) (s + 1)
    refine row_in (c := L.lam (r + 1) (s + 1) * L.Xq (r + 1) (s + 1) + L.Yq (r + 1) s) ?_
      (sim_neJ l0 (by linarith) e0 hx hy) ?_
    · rw [← tTR]; exact tmem_full (by simp [Tmpl.full, h1, h2])
    · exact shift_le (by exact_mod_cast e1.trans d1) hd0 (wt_ge1 (by norm_num))
  · have hp := (ho.ancP i).1
    rw [hi, Nat.add_sub_cancel] at hp
    rw [ocell_yT, xR_pc ⟨hp, h1⟩]
    obtain ⟨a0, -, -, -, a5⟩ := ancR_bd h ho (out := out) i
    refine row_eq hd0 (c := (L.N : ℚ) + L.aR i * (L.Yq (r + 1) s - 1 / 5)) ?_ (sim_neA a0 a5)
    rw [← hi, ← tRlo i h1]
    exact tmem_extra (Tmpl.mem_extra_iff.2 (Or.inl ⟨i, Or.inr (Or.inr (Or.inl ⟨h1, hi, rfl⟩))⟩))
  · obtain ⟨q0, -, -, -⟩ := cutL_bd h c'
    obtain ⟨f1, -⟩ := h.fL c'
    have ex : L.Xq r (s + 1) = L.XTq (L.cc c' - 1) := by
      rw [XTq, show L.cc c' - 1 = s + 1 by omega, show L.N - 1 = r by omega]
    rw [ocell_yT, xR_of (fun hc => h1 hc.2), h2, h.Yq_N, ex]
    refine row_eq hd0 (c := (L.N : ℚ) - L.odL c' + L.fL c' * L.XTq (L.cc c' - 1)) ?_
      (sim_neC q0 (by linarith))
    rw [← tLo]
    exact tmem_extraP (PT.mem_extraP_iff.2 (Or.inr ⟨c', Or.inl ⟨h2, hc', rfl⟩⟩))

theorem cl_nw (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
    {c : ℚ × ℚ} (hc : (L.ocell out s r).nw = some c) :
    RowIn (L.pt.cell s r) (L.oδ fm out)
      (segRow (qp (c.1, (L.ocell out s r).yT)) (qp ((L.ocell out s r).xL, c.2))) := by
  obtain ⟨d0, d1, -, -⟩ := oδ_bd (out := out) ho
  have hd0 : (0 : ℝ) ≤ (L.oδ fm out : ℝ) := by exact_mod_cast d0
  rcases L.onw (out := out) (s := s) (r := r) with hE | ⟨i, h0, hi, hE⟩ |
    ⟨c', h0, h2, hc', hE⟩ <;>
    rw [hE] at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  · subst h0
    have hp := (ho.ancP i).1
    rw [hi, Nat.add_sub_cancel] at hp
    rw [xL_pc ⟨hp, rfl⟩, ocell_yT]
    obtain ⟨a0, -, -, -, a5⟩ := ancL_bd h ho (out := out) i
    refine row_eq hd0 (c := L.aL i * (L.Yq (r + 1) 0 - 1 / 5)) ?_ (sim_nwA a0 a5)
    rw [← hi, ← tLlo]
    exact tmem_extra (Tmpl.mem_extra_iff.2 (Or.inl ⟨i, Or.inl ⟨rfl, hi, rfl⟩⟩))
  · obtain ⟨q0, -, -, -⟩ := cutR_bd h c'
    obtain ⟨f1, -⟩ := h.fR c'
    have ex : L.Xq r s = L.XTq (L.cc c' + 1) := by
      rw [XTq, hc', show L.N - 1 = r by omega]
    rw [xL_of (fun hc => h0 hc.2), ocell_yT, h2, h.Yq_N, ex]
    refine row_eq hd0 (c := (L.N : ℚ) - L.odR c' - L.fR c' * L.XTq (L.cc c' + 1)) ?_
      (sim_nwC q0 (by linarith))
    rw [← tRo]
    exact tmem_extraP (PT.mem_extraP_iff.2 (Or.inr ⟨c', Or.inr (Or.inr (Or.inr ⟨h2, hc', rfl⟩))⟩))

theorem cl_slT (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) {y : ℚ}
    (hy : (L.ocell out s r).slant = some (true, y)) :
    RowIn (L.pt.cell s r) (L.oδ fm out)
      (segRow (qp ((L.ocell out s r).xR, (L.ocell out s r).yT)) (qp ((L.ocell out s r).xL, y))) := by
  obtain ⟨d0, -, -, -⟩ := oδ_bd (out := out) ho
  have hd0 : (0 : ℝ) ≤ (L.oδ fm out : ℝ) := by exact_mod_cast d0
  rcases L.oslant (out := out) (s := s) (r := r) with hS | ⟨c, h1, hc, hS⟩ | ⟨c, h1, hc, hS⟩ <;>
    rw [hS] at hy <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, true_and, false_and] at hy
  · subst hy
    have hnp := not_paired_top ho h1
    have h4 := h.cc4 c
    have hg := h.gapX (L.N - 1) (s := L.cc c - 1) (by have := h.ccN c; omega)
    rw [show L.cc c - 1 + 1 = L.cc c by omega] at hg
    have ex1 : L.Xq r (s + 1) = L.XTq (L.cc c) := by rw [XTq, hc, show L.N - 1 = r by omega]
    have ex0 : L.Xq r s = L.XTq (L.cc c - 1) := by
      rw [XTq, show L.cc c - 1 = s by omega, show L.N - 1 = r by omega]
    rw [xR_of (fun hc => hnp hc.1), xL_of (fun hc => hnp hc.1), ocell_yT, h1, h.Yq_N, ex1, ex0]
    refine row_eq hd0 (c := (L.N : ℚ) - L.odL c - L.gL c * L.XTq (L.cc c - 1)) ?_
      (sim_slT (by unfold XTq; linarith [hg.1]) rfl)
    rw [← tLi]
    exact tmem_extraP (PT.mem_extraP_iff.2 (Or.inr ⟨c, Or.inr (Or.inl ⟨h1, hc, rfl⟩)⟩))

theorem cl_slF (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) {y : ℚ}
    (hy : (L.ocell out s r).slant = some (false, y)) :
    RowIn (L.pt.cell s r) (L.oδ fm out)
      (segRow (qp ((L.ocell out s r).xR, y)) (qp ((L.ocell out s r).xL, (L.ocell out s r).yT))) := by
  obtain ⟨d0, -, -, -⟩ := oδ_bd (out := out) ho
  have hd0 : (0 : ℝ) ≤ (L.oδ fm out : ℝ) := by exact_mod_cast d0
  rcases L.oslant (out := out) (s := s) (r := r) with hS | ⟨c, h1, hc, hS⟩ | ⟨c, h1, hc, hS⟩ <;>
    rw [hS] at hy <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, true_and, false_and] at hy
  · subst hy
    have hnp := not_paired_top ho h1
    have hg := h.gapX (L.N - 1) (s := L.cc c) (by have := h.ccN c; omega)
    have ex1 : L.Xq r (s + 1) = L.XTq (L.cc c + 1) := by
      rw [XTq, hc, show L.N - 1 = r by omega]
    have ex0 : L.Xq r s = L.XTq (L.cc c) := by rw [XTq, hc, show L.N - 1 = r by omega]
    rw [xR_of (fun hc => hnp hc.1), xL_of (fun hc => hnp hc.1), ocell_yT, h1, h.Yq_N, ex1, ex0]
    refine row_eq hd0 (c := (L.N : ℚ) - L.odR c + L.gR c * L.XTq (L.cc c + 1)) ?_
      (sim_slF (by unfold XTq; linarith [hg.1]) rfl)
    rw [← tRi]
    exact tmem_extraP (PT.mem_extraP_iff.2 (Or.inr ⟨c, Or.inr (Or.inr (Or.inl ⟨h1, hc, rfl⟩))⟩))

/-- The roof contains the template cell. -/
theorem cl_roof (ho : L.OutOK wm fm) {t : ℚ × ℚ} (ht : (L.ocell out s r).roof = some t) :
    (∀ y ∈ HSet (L.pt.cell s r), (segRow (qp ((L.ocell out s r).xR, (L.ocell out s r).yT))
      (qp t)).1 ⬝ᵥ y ≤ (segRow (qp ((L.ocell out s r).xR, (L.ocell out s r).yT)) (qp t)).2) ∧
    (∀ y ∈ HSet (L.pt.cell s r), (segRow (qp t) (qp ((L.ocell out s r).xL,
      (L.ocell out s r).yT))).1 ⬝ᵥ y ≤ (segRow (qp t) (qp ((L.ocell out s r).xL,
        (L.ocell out s r).yT))).2) := by
  rcases L.oroof (out := out) (s := s) (r := r) with hR | ⟨t', -, h1, htip, hR⟩ <;> rw [hR] at ht
  · cases ht
  cases ht
  obtain ⟨c1, c2, c3⟩ := ho.tipX s t htip
  have hnp := not_paired_top ho h1
  have hr' : L.N - 1 = r := by omega
  rw [xR_of (fun hc => hnp hc.1), xL_of (fun hc => hnp hc.1), ocell_yT, h1, Yq_N0]
  rw [XTq, hr'] at c1 c2
  have c1' : (L.Xq r s : ℝ) < t.1 := by exact_mod_cast c1
  have c2' : (t.1 : ℝ) < L.Xq r (s + 1) := by exact_mod_cast c2
  have c3' : ((L.N : ℚ) : ℝ) < t.2 := by exact_mod_cast c3
  constructor <;> intro y hy <;> rw [seg_iff] <;> obtain ⟨b0, b1, b2⟩ := tbox hy <;>
    rw [h1, Yq_N0] at b2 <;> dsimp only
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (t.2 : ℝ) - ((L.N : ℚ) : ℝ))
      (by linarith : (0 : ℝ) ≤ ((L.Xq r (s + 1) : ℚ) : ℝ) - y 0),
      mul_nonneg (by linarith : (0 : ℝ) ≤ ((L.Xq r (s + 1) : ℚ) : ℝ) - t.1)
      (by linarith : (0 : ℝ) ≤ ((L.N : ℚ) : ℝ) - y 1)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (t.2 : ℝ) - ((L.N : ℚ) : ℝ))
      (by linarith : (0 : ℝ) ≤ y 0 - ((L.Xq r s : ℚ) : ℝ)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ t.1 - ((L.Xq r s : ℚ) : ℝ))
      (by linarith : (0 : ℝ) ≤ ((L.N : ℚ) : ℝ) - y 1)]

/-- **The template cell is close to the cell**, with margin `oδ`: `p + fm` for the output and
`0` for the template. -/
theorem close_gen (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N)
    (hr : r < L.N) : Close (L.pt.cell s r) (L.ocell out s r).natRows (L.oδ fm out) := by
  obtain ⟨d0, -, -, -⟩ := oδ_bd (out := out) ho
  apply close_of_sim (by exact_mod_cast d0)
  intro q hq
  rcases PCellG.mem_natRowsO hq with rfl | rfl | rfl | ⟨-, -, rfl⟩ | ⟨c, hc, rfl⟩ |
    ⟨c, hc, rfl⟩ | ⟨-, -, c, hc, rfl⟩ | ⟨-, -, c, hc, rfl⟩ | ⟨t, ht, rfl | rfl⟩ |
    ⟨-, y, hy, rfl⟩ | ⟨-, y, hy, rfl⟩
  · exact Or.inl (cl_bot ho)
  · exact Or.inl (cl_right ho)
  · exact Or.inl (cl_left ho)
  · exact Or.inl (cl_top ho)
  · exact Or.inl (cl_sw h ho hs hr hc)
  · exact Or.inl (cl_se h ho hc)
  · exact Or.inl (cl_ne h ho hc)
  · exact Or.inl (cl_nw h ho hc)
  · exact Or.inr (cl_roof ho ht).1
  · exact Or.inr (cl_roof ho ht).2
  · exact Or.inl (cl_slT h ho hy)
  · exact Or.inl (cl_slF h ho hy)

/-- **The output cell is close to the template cell**: the template cell lies in the output cell
moved outwards by `p + fm`, in the sense of `Close`. -/
theorem close_cell (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N)
    (hr : r < L.N) : Close (L.pt.cell s r) (L.ocell true s r).natRows ((L.p + fm : ℚ) : ℝ) :=
  close_gen h ho hs hr (out := true)

/-- The template cell lies in the cell with `out = false`. -/
theorem tcell_sub (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N)
    (hr : r < L.N) : HSet (L.pt.cell s r) ⊆ HSet (L.ocell false s r).natRows := by
  have := close_gen h ho hs hr (out := false)
  have e : ((L.oδ fm false : ℚ) : ℝ) = 0 := by simp [oδ]
  rw [e] at this
  exact sub_of_close this

end Close

/-! ## The template cells are the cells with `out = false` -/

section Tmpl

variable {η ρ M gm δ wm κ fm : ℚ} {s r : ℕ}

/-- The left side of a cell is left of its right side. -/
theorem xL_lt_xR (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) {out : Bool} (hs : s < L.N) :
    (L.ocell out s r).xL < (L.ocell out s r).xR := by
  have := (oxL h ho hs (out := out) (r := r)).2
  have := (oxR h ho hs (out := out) (r := r)).1
  linarith

/-- The top row of the template holds on a cell with a slanted top. -/
theorem tb_top (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) (hr : r < L.N) :
    (∃ q' ∈ (L.ocell false s r).natRows, Sim (![0, 1], L.pt.g.Y (r + 1) s) q') ∨
      ∀ y ∈ HSet (L.ocell false s r).natRows,
        (![0, 1], L.pt.g.Y (r + 1) s).1 ⬝ᵥ y ≤ (![0, 1], L.pt.g.Y (r + 1) s).2 := by
  have hg := ocell_good h ho hs hr (out := false)
  have hx : ((L.ocell false s r).xL : ℝ) < (L.ocell false s r).xR := by
    exact_mod_cast xL_lt_xR h ho hs
  rcases L.oslant (out := false) (s := s) (r := r) with hS | ⟨c, -, -, hS⟩ | ⟨c, -, -, hS⟩
  · exact Or.inl ⟨_, PCellG.mem_topO roof_false hS, by rw [ocell_yT, tY]; exact Sim.refl _⟩
  · right
    intro y hy
    have r1 := hy _ (PCellG.mem_rightO _)
    have r2 := hy _ (PCellG.mem_slTO roof_false hS)
    have hyy : ((L.N - L.odL c : ℚ) : ℝ) < (L.ocell false s r).yT := by
      exact_mod_cast (hg.slant true _ hS).2.2.2
    rw [seg_iff] at r2
    simp only [dot_vec] at r1 ⊢
    rw [tY, ← ocell_yT (out := false)]
    dsimp only at r2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (L.ocell false s r).yT - ((L.N - L.odL c : ℚ) : ℝ))
      (by linarith : (0 : ℝ) ≤ (L.ocell false s r).xR - y 0)]
  · right
    intro y hy
    have r1 := hy _ (PCellG.mem_leftO _)
    have r2 := hy _ (PCellG.mem_slFO roof_false hS)
    have hyy : ((L.N - L.odR c : ℚ) : ℝ) < (L.ocell false s r).yT := by
      exact_mod_cast (hg.slant false _ hS).2.2.2
    rw [seg_iff] at r2
    simp only [dot_vec] at r1 ⊢
    rw [tY, ← ocell_yT (out := false)]
    dsimp only at r2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (L.ocell false s r).yT - ((L.N - L.odR c : ℚ) : ℝ))
      (by linarith : (0 : ℝ) ≤ y 0 - (L.ocell false s r).xL)]

theorem tb_full (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) (hr : r < L.N)
    {q : P × ℝ} (hq : q ∈ L.pt.g.full s r) :
    (∃ q' ∈ (L.ocell false s r).natRows, Sim q q') ∨
      ∀ y ∈ HSet (L.ocell false s r).natRows, q.1 ⬝ᵥ y ≤ q.2 := by
  simp only [Tmpl.full, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_ite_nil_right] at hq
  rcases hq with (rfl | rfl | rfl | rfl) | ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩
  · exact Or.inl ⟨_, PCellG.mem_leftO _, by rw [xL_false, tX]; exact Sim.refl _⟩
  · exact Or.inl ⟨_, PCellG.mem_rightO _, by rw [xR_false, tX]; exact Sim.refl _⟩
  · exact Or.inl ⟨_, PCellG.mem_botO _, by rw [yB_false, tY]; exact Sim.refl _⟩
  · exact tb_top h ho hs hr
  · left
    refine ⟨_, PCellG.mem_swO (sw_jn h1 h2), ?_⟩
    rw [tBL, xL_false, yB_false]
    obtain ⟨l0, -, m1⟩ := h.jn h1 hr h2 hs
    have hS := sim_swJ (d := L.odel false r s) l0 (by linarith) (le_of_eq (odel_false r s).symm)
      (OK.runX h1 hr h2 hs) (OK.runY h1 hr h2 hs)
    rw [show -(L.lam r s * L.Xq r s + L.Yq r (s - 1)) - L.odel false r s =
      -(L.lam r s * L.Xq r s + L.Yq r (s - 1)) by rw [odel_false, sub_zero]] at hS
    exact hS.symm
  · left
    change r + 1 < L.N at h1
    change s + 1 < L.N at h2
    refine ⟨_, PCellG.mem_neO roof_false (slant_none (by omega)) (ne_jn h1 h2), ?_⟩
    rw [tTR, xR_false, ocell_yT]
    have hx := OK.runX (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    have hy := OK.runY (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    simp only [Nat.add_sub_cancel] at hx hy
    obtain ⟨l0, -, m1⟩ := h.jn (r := r + 1) (s := s + 1) (by omega) h1 (by omega) h2
    have hS := sim_neJ (d := L.odel false (r + 1) (s + 1)) l0 (by linarith)
      (le_of_eq (odel_false _ _).symm) hx hy
    rw [show L.lam (r + 1) (s + 1) * L.Xq (r + 1) (s + 1) + L.Yq (r + 1) s -
      L.odel false (r + 1) (s + 1) = L.lam (r + 1) (s + 1) * L.Xq (r + 1) (s + 1) +
        L.Yq (r + 1) s by rw [odel_false, sub_zero]] at hS
    exact hS.symm

theorem tb_extra (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) {q : P × ℝ}
    (hq : q ∈ L.pt.g.extra s r) :
    (∃ q' ∈ (L.ocell false s r).natRows, Sim q q') ∨
      ∀ y ∈ HSet (L.ocell false s r).natRows, q.1 ⬝ᵥ y ≤ q.2 := by
  left
  rcases Tmpl.mem_extra_iff.1 hq with ⟨i, ⟨h0, hi, rfl⟩ | ⟨h0, hi, rfl⟩ | ⟨h1, hi, rfl⟩ |
    ⟨h1, hi, rfl⟩⟩ | ⟨j, -⟩
  · change L.ar i = r + 1 at hi
    subst h0
    have hp := (ho.ancP i).1
    rw [hi, Nat.add_sub_cancel] at hp
    obtain ⟨a0, -, -, -, a5⟩ := ancL_bd h ho (out := false) i
    refine ⟨_, PCellG.mem_nwO roof_false (slant_none (by have := h.arN i; omega))
      (nw_anc h i hi), ?_⟩
    rw [tLlo, xL_pc ⟨hp, rfl⟩, ocell_yT, hi]
    exact (sim_nwA a0 a5).symm
  · change L.ar i = r at hi
    subst h0 hi
    have hp := (ho.ancP i).2
    have h3 := h.ar3 i
    obtain ⟨a0, -, -, -, a5⟩ := ancL_bd h ho (out := false) i
    refine ⟨_, PCellG.mem_swO (sw_anc h i rfl), ?_⟩
    rw [tLup, xL_pc ⟨hp, rfl⟩, yB_of (by omega)]
    exact (sim_swA a0 a5).symm
  · change L.ar i = r + 1 at hi
    change s + 1 = L.N at h1
    have hp := (ho.ancP i).1
    rw [hi, Nat.add_sub_cancel] at hp
    obtain ⟨a0, -, -, -, a5⟩ := ancR_bd h ho (out := false) i
    refine ⟨_, PCellG.mem_neO roof_false (slant_none (by have := h.arN i; omega))
      (ne_anc h i hi h1), ?_⟩
    rw [tRlo i h1, xR_pc ⟨hp, h1⟩, ocell_yT, hi]
    exact (sim_neA a0 a5).symm
  · change L.ar i = r at hi
    change s + 1 = L.N at h1
    subst hi
    have hp := (ho.ancP i).2
    have h3 := h.ar3 i
    obtain ⟨a0, -, -, -, a5⟩ := ancR_bd h ho (out := false) i
    refine ⟨_, PCellG.mem_seO (se_anc h i rfl h1), ?_⟩
    rw [tRup i h1, xR_pc ⟨hp, h1⟩, yB_of (by omega)]
    exact (sim_seA a0 a5).symm
  · exact Fin.elim0 j

/-- A cell with a corner cut has no slant. -/
theorem slant_of_ne (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N)
    (hr : r < L.N) {c : ℚ × ℚ} (hc : (L.ocell false s r).ne = some c) :
    (L.ocell false s r).slant = none := by
  rcases hS : (L.ocell false s r).slant with _ | ⟨b, y⟩
  · rfl
  · have := ((ocell_good h ho hs hr).slant b y hS).1
    rw [hc] at this; cases this

theorem slant_of_nw (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N)
    (hr : r < L.N) {c : ℚ × ℚ} (hc : (L.ocell false s r).nw = some c) :
    (L.ocell false s r).slant = none := by
  rcases hS : (L.ocell false s r).slant with _ | ⟨b, y⟩
  · rfl
  · have := ((ocell_good h ho hs hr).slant b y hS).2.1
    rw [hc] at this; cases this

theorem tb_extraP (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N) (hr : r < L.N)
    {q : P × ℝ} (hq : q ∈ L.pt.extraP s r) :
    (∃ q' ∈ (L.ocell false s r).natRows, Sim q q') ∨
      ∀ y ∈ HSet (L.ocell false s r).natRows, q.1 ⬝ᵥ y ≤ q.2 := by
  left
  rcases PT.mem_extraP_iff.1 hq with ⟨b, e, h0, hb, rfl⟩ |
    ⟨c, ⟨h1, hc, rfl⟩ | ⟨h1, hc, rfl⟩ | ⟨h1, hc, rfl⟩ | ⟨h1, hc, rfl⟩⟩
  · change L.sc b e = s at hb
    subst h0 hb
    obtain ⟨k0, -, -, -, -⟩ := slot_bd h ho (out := false) b e (L.sc b e)
    obtain ⟨g1, -⟩ := h.sg b
    have hN := ho.scN b e
    refine ⟨_, PCellG.mem_seO (se_slot ho b e), ?_⟩
    rw [tslot, xR_of (fun hc => by omega), yB_fl rfl]
    have hS := sim_slot (px := L.Xq 0 (L.sc b e + 1)) (by linarith : (0 : ℚ) < L.sg b) k0
    rw [show L.sg b * L.Xq 0 (L.sc b e + 1) - L.pl - L.osh false b e =
      L.sg b * L.Xq 0 (L.sc b e + 1) - L.pl by simp [osh]] at hS
    exact hS.symm
  · change r + 1 = L.N at h1
    change L.cc c = s + 2 at hc
    have hne := ne_cut h c h1 hc (out := false)
    obtain ⟨q0, -, -, -⟩ := cutL_bd h c
    obtain ⟨f1, -⟩ := h.fL c
    refine ⟨_, PCellG.mem_neO roof_false (slant_of_ne h ho hs hr hne) hne, ?_⟩
    have ex : L.Xq r (s + 1) = L.XTq (L.cc c - 1) := by
      rw [XTq, show L.cc c - 1 = s + 1 by omega, show L.N - 1 = r by omega]
    rw [tLo, xR_of (fun hc => by have := h.ccN c; omega), ocell_yT, h1, Yq_N0, ex]
    exact (sim_neC q0 (by linarith)).symm
  · change r + 1 = L.N at h1
    change L.cc c = s + 1 at hc
    have hnp := not_paired_top ho h1
    have h4 := h.cc4 c
    have hg := h.gapX (L.N - 1) (s := L.cc c - 1) (by have := h.ccN c; omega)
    rw [show L.cc c - 1 + 1 = L.cc c by omega] at hg
    refine ⟨_, PCellG.mem_slTO roof_false (sl_true h c h1 hc), ?_⟩
    have ex1 : L.Xq r (s + 1) = L.XTq (L.cc c) := by rw [XTq, hc, show L.N - 1 = r by omega]
    have ex0 : L.Xq r s = L.XTq (L.cc c - 1) := by
      rw [XTq, show L.cc c - 1 = s by omega, show L.N - 1 = r by omega]
    rw [tLi, xR_of (fun hc => hnp hc.1), xL_of (fun hc => hnp hc.1), ocell_yT, h1, Yq_N0, ex1, ex0]
    exact (sim_slT (by unfold XTq; linarith [hg.1]) rfl).symm
  · change r + 1 = L.N at h1
    change L.cc c = s at hc
    have hnp := not_paired_top ho h1
    have hg := h.gapX (L.N - 1) (s := L.cc c) (by have := h.ccN c; omega)
    refine ⟨_, PCellG.mem_slFO roof_false (sl_false h c h1 hc), ?_⟩
    have ex1 : L.Xq r (s + 1) = L.XTq (L.cc c + 1) := by
      rw [XTq, hc, show L.N - 1 = r by omega]
    have ex0 : L.Xq r s = L.XTq (L.cc c) := by rw [XTq, hc, show L.N - 1 = r by omega]
    rw [tRi, xR_of (fun hc => hnp hc.1), xL_of (fun hc => hnp hc.1), ocell_yT, h1, Yq_N0, ex1, ex0]
    exact (sim_slF (by unfold XTq; linarith [hg.1]) rfl).symm
  · change r + 1 = L.N at h1
    change L.cc c + 1 = s at hc
    have hnw := nw_cut h c h1 hc (out := false)
    obtain ⟨q0, -, -, -⟩ := cutR_bd h c
    obtain ⟨f1, -⟩ := h.fR c
    refine ⟨_, PCellG.mem_nwO roof_false (slant_of_nw h ho hs hr hnw) hnw, ?_⟩
    have ex : L.Xq r s = L.XTq (L.cc c + 1) := by
      rw [XTq, hc, show L.N - 1 = r by omega]
    rw [tRo, xL_of (fun hc' => by have := h.cc4 c; omega), ocell_yT, h1, Yq_N0, ex]
    exact (sim_nwC q0 (by linarith)).symm

/-- The cell with `out = false` lies in the template cell. -/
theorem natRows_sub (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N)
    (hr : r < L.N) : HSet (L.ocell false s r).natRows ⊆ HSet (L.pt.cell s r) := by
  apply hSet_sub
  intro q hq
  have hq' : q ∈ (L.pt.g.full s r ++ L.pt.g.extra s r) ++ L.pt.extraP s r := hq
  rcases List.mem_append.1 hq' with hq' | hq'
  · rcases List.mem_append.1 hq' with hq' | hq'
    · exact tb_full h ho hs hr hq'
    · exact tb_extra h ho hq'
  · exact tb_extraP h ho hs hr hq'

/-- **With `out = false`, the rows of the cell cut out the template cell.** -/
theorem hSet_tcell (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm) (hs : s < L.N)
    (hr : r < L.N) : HSet (L.ocell false s r).natRows = HSet (L.pt.cell s r) :=
  Set.Subset.antisymm (natRows_sub h ho hs hr) (tcell_sub h ho hs hr)

end Tmpl

end PLay

end Hull.Per
