import Per.POut
import Per.POutP
import Cham.Contacts

/-!
# Contacts of the perimeter output with the fillers, the frame and the cut triangles

Layer III of the soundness argument (`sec:alsbound`, "Errors at the outputs"): the contact
inequalities of the perimeter output that involve the two copies of the frame, the fillers and
the cut triangles. The contacts between cells, the walls of the unpaired rows and the anchors
are in `Per/PCont.lean`.

Coordinates are those of `Per/Pocket.lean` after `lem:perlock` (`Per/Lock.lean`): the left copy of
the frame is `frameK w N` (right side `x = 0`, top `y = N`), unmoved; the right copy is
`frameK w N` translated by `(w + σ, q)`, i.e. its nominal position `(w, 0)` translated by `(σ, q)`
(`shift_rframe`). Every statement takes the two pieces of one contact, their (small)
translations and the disjointness of the interiors of the two translates, in the form of the
fields of `PPlace` (`Per/PCont.lean`: `frame j`, `disj j j'`, with the output pieces `oset`).
With `m = 12/5`:

* `redge`, `qedge2`: a shared edge between two convex sets with real (rational) ends, as
  `Cham.edge_contact` with box size `2` and a single margin `e`, `48 δ < e`.
* `fLow_wall`, `fLow_cut`, `fLow_lift`: the lower filler `fLowV` of the upper pocket at `(x, y)`
  has `0 ≤ x` (left copy, side `x = 0`) and `m x ≤ y - (q - m σ)` (cut of the right copy), so its
  adjusted lift `y - (q - m σ)` is nonnegative.
* `fRight_cut`: the right filler `fRightO` (raised corner) has `m x ≤ y - (q - m σ)`.
* `bot_wall`, `bot_cut`: the bottom filler is modelled as any convex set `B ⊇ pkBot w N` (the
  output piece, the pocket triangle with one extra vertex on its outward side, is one); at
  `(x, y)` it has `0 ≤ x` and, in the outward coordinates of the bottom pocket (lift `-y`, shift of
  the sloping line `-q - m σ`), `m x ≤ -y - (-q - m σ)`.
* `cutLo`, `cutLi`, `cutRi`, `cutRo`: the four slanted sides of a cut `c` (central seam
  `cc = L.cc c`). The left piece `cutLO` rests on the top cells of the columns `cc - 2` (outer
  side, slope `-fL`) and `cc - 1` (inner side, slope `gL`), the right piece `cutRO` on those of
  the columns `cc` (inner, slope `-gR`) and `cc + 1` (outer, slope `fR`). With `n` the upward
  normal of the side, `n ⬝ T(cell) ≤ n ⬝ T(piece)`: the values `y + fL x`, `y - gL x`,
  `y + gR x`, `y - fR x` of the piece bound those of the cell (`eq:fourvals`).
* `perV`: two support inequalities `y + f x ≥ A₁ ≥ y* + f x* - e`, `y - g x ≥ A₂ ≥ y* - g x* - e`
  give `y ≥ y* + min f g |x - x*| - e` (`eq:perV`); `cutL_perV`, `cutR_perV` combine it with the
  contacts of a cut.

All the inequalities are invariant under a common vertical translation, so they hold verbatim
in the adjusted coordinates of `sec:alsbound`. The smallness hypotheses: every translation (and
`σ`, `q`) is bounded by `δt` in each coordinate, with `120 δt < 1` for the frames and fillers and
`120 δt < wm` for the cuts (`wm ≤ 1/5` the least run of `PLay.OK`, a lower bound of the depths
and of the outer runs of the cut triangles). Besides `PLay.OK`, `PLay.OutOK` and `PLay.POK`, the
frame contacts assume `7 N ≤ w` (and `1 ≤ N` for the bottom pocket, stated for any real `N`).
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

namespace PContF

/-! ## Shared edges with one margin -/

/-- **A shared edge with real ends** `(x₁, y₁) → (x₂, y₂)`: the convex set `A` contains the edge
and a point `(xa, ya)` on its left, `B` the edge and a point `(xb, yb)` on its right, all within
`2` of the ends in each coordinate, with cross products at least `e`. Translates by `ta`, `tb`
(bounded by `δ`, `48 δ < e`) with disjoint interiors keep `A` on the left of `B`. -/
theorem redge {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B)
    {x1 y1 x2 y2 xa ya xb yb e δ : ℝ} {ta tb : P}
    (h1A : (![x1, y1] : P) ∈ A) (h2A : (![x2, y2] : P) ∈ A) (h3A : (![xa, ya] : P) ∈ A)
    (h1B : (![x1, y1] : P) ∈ B) (h2B : (![x2, y2] : P) ∈ B) (h3B : (![xb, yb] : P) ∈ B)
    (ha : |xa - x1| ≤ 2 ∧ |ya - y1| ≤ 2 ∧ |xa - x2| ≤ 2 ∧ |ya - y2| ≤ 2)
    (hb : |xb - x1| ≤ 2 ∧ |yb - y1| ≤ 2 ∧ |xb - x2| ≤ 2 ∧ |yb - y2| ≤ 2)
    (hDa : e ≤ (x2 - x1) * (ya - y1) - (y2 - y1) * (xa - x1))
    (hDb : e ≤ (x1 - x2) * (yb - y2) - (y1 - y2) * (xb - x2))
    (hta : ∀ c, |ta c| ≤ δ) (htb : ∀ c, |tb c| ≤ δ) (hδ : 48 * δ < e)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) :
    (y2 - y1) * ta 0 - (x2 - x1) * ta 1 ≤ (y2 - y1) * tb 0 - (x2 - x1) * tb 1 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hta 0)
  have he : 0 < e := by linarith
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have key := edge_contact (r := e / 8) (M := 2) hA hB h1A h2A h3A h1B h2B h3B
    (fun c => by fin_cases c <;> simp <;> constructor <;> assumption)
    (fun c => by fin_cases c <;> simp <;> constructor <;> assumption)
    (by norm_num) (by simp [det2]; linarith) (by simp [det2]; linarith) (by positivity) hta htb
    (by linarith) hd
  simp only [segRow, dot_two, cons_val_zero, cons_val_one] at key
  linarith

/-- **A shared edge with rational ends** (`redge` for points `qp (x, y)` and rational margins). -/
theorem qedge2 {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B)
    {x1 y1 x2 y2 xa ya xb yb e : ℚ} {ta tb : P} {δ : ℝ}
    (h1A : qp (x1, y1) ∈ A) (h2A : qp (x2, y2) ∈ A) (h3A : qp (xa, ya) ∈ A)
    (h1B : qp (x1, y1) ∈ B) (h2B : qp (x2, y2) ∈ B) (h3B : qp (xb, yb) ∈ B)
    (ha : |xa - x1| ≤ 2 ∧ |ya - y1| ≤ 2 ∧ |xa - x2| ≤ 2 ∧ |ya - y2| ≤ 2)
    (hb : |xb - x1| ≤ 2 ∧ |yb - y1| ≤ 2 ∧ |xb - x2| ≤ 2 ∧ |yb - y2| ≤ 2)
    (hDa : e ≤ (x2 - x1) * (ya - y1) - (y2 - y1) * (xa - x1))
    (hDb : e ≤ (x1 - x2) * (yb - y2) - (y1 - y2) * (xb - x2))
    (hta : ∀ c, |ta c| ≤ δ) (htb : ∀ c, |tb c| ≤ δ) (hδ : 48 * δ < e)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) :
    ((y2 : ℝ) - y1) * ta 0 - ((x2 : ℝ) - x1) * ta 1 ≤
      ((y2 : ℝ) - y1) * tb 0 - ((x2 : ℝ) - x1) * tb 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  exact redge (e := (e : ℝ)) hA hB h1A h2A h3A h1B h2B h3B
    ⟨by exact_mod_cast a1, by exact_mod_cast a2, by exact_mod_cast a3, by exact_mod_cast a4⟩
    ⟨by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3, by exact_mod_cast b4⟩
    (by exact_mod_cast hDa) (by exact_mod_cast hDb) hta htb hδ hd

/-! ## The two copies of the frame -/

/-- The points of the frame `frameK w N`. -/
theorem mem_frame {w N x y : ℝ} : (![x, y] : P) ∈ HSet (frameK w N) ↔
    x ≤ 0 ∧ y ≤ N ∧ N - 10 * w ≤ y ∧ -w ≤ x ∧ -12 * x + 5 * y ≤ 12 * w - 12 * N ∧
      -12 * x - 5 * y ≤ 62 * w - 22 * N := by
  simp only [HSet, frameK, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec, cons_val_zero, cons_val_one]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The translate of a set by `![a, b]`. -/
theorem mem_shift_vec {S : Set P} {a b x y : ℝ} :
    (![x, y] : P) ∈ Shift S ![a, b] ↔ (![x - a, y - b] : P) ∈ S := by
  simp only [Shift, mem_setOf_eq]
  have e : (![x, y] : P) - ![a, b] = ![x - a, y - b] := by
    funext i; fin_cases i <;> simp
  rw [e]

/-- The points of the right copy of the frame in its nominal position `(w, 0)`. -/
theorem mem_rframe {w N x y : ℝ} : (![x, y] : P) ∈ Shift (HSet (frameK w N)) ![w, 0] ↔
    x ≤ w ∧ y ≤ N ∧ N - 10 * w ≤ y ∧ 0 ≤ x ∧ -12 * x + 5 * y ≤ -12 * N ∧
      -12 * x - 5 * y ≤ 50 * w - 22 * N := by
  rw [mem_shift_vec, mem_frame]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **The right copy** at `(w + σ, q)` is the nominal copy at `(w, 0)` translated by `(σ, q)`. -/
theorem shift_rframe (S : Set P) (w σ q : ℝ) :
    Shift S ![w + σ, q] = Shift (Shift S ![w, 0]) ![σ, q] := by
  ext z
  simp only [Shift, mem_setOf_eq]
  have e : z - ![w + σ, q] = z - ![σ, q] - ![w, 0] := by
    funext i
    fin_cases i
    · show z 0 - (w + σ) = z 0 - σ - w; ring
    · show z 1 - q = z 1 - q - 0; ring
  rw [e]

/-- A vector `(σ, q)` with `|σ|, |q| ≤ δ` is bounded by `δ` in each coordinate. -/
theorem vec_small {σ q δ : ℝ} (hσ : |σ| ≤ δ) (hq : |q| ≤ δ) : ∀ c, |(![σ, q] : P) c| ≤ δ := by
  intro c; fin_cases c <;> simpa

/-- The zero translation is bounded by any `δ ≥ 0`. -/
theorem zero_small {δ : ℝ} (hδ : 0 ≤ δ) : ∀ c, |(0 : P) c| ≤ δ := by
  intro c; simpa using hδ

/-- Bounds `|x| ≤ 2` from two linear inequalities. -/
theorem abs_le_two {x : ℝ} (h1 : -2 ≤ x) (h2 : x ≤ 2) : |x| ≤ 2 := abs_le.2 ⟨h1, h2⟩

/-! ## The fillers of the upper pocket -/

section Fillers

variable {L : PLay} (hP : L.POK)

include hP in
/-- The side of the grid is at least `1`. -/
theorem N1 : (1 : ℝ) ≤ L.N := by exact_mod_cast hP.N0

/-- Points of the lower filler `x ≥ 0`, `y ≤ 0`, `12 x - 5 y ≤ 12 N`. -/
theorem mem_fLowV {x y : ℝ} (h0 : 0 ≤ x) (h1 : y ≤ 0) (h2 : 12 * x - 5 * y ≤ 12 * L.N) :
    (![x, y] : P) ∈ (L.fLowV hP).set := by
  rw [PLay.set_fLowV]
  exact PT.mem_fLow.2 ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩

/-- Points of the right filler `x ≥ N`, `y ≤ N`, `12 x - 5 y ≤ 12 N` (inside the output piece with
its raised corner). -/
theorem mem_fRightO {hr : ℚ} (hr0 : 0 < hr) {x y : ℝ} (h0 : (L.N : ℝ) ≤ x) (h1 : y ≤ L.N)
    (h2 : 12 * x - 5 * y ≤ 12 * L.N) : (![x, y] : P) ∈ (L.fRightO hP hr hr0).set :=
  PLay.sub_fRightO hP hr hr0
    (PT.mem_fRight.2 ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩)

/-- **The lower filler against the left copy** (side `x = 0`): its horizontal translation is
nonnegative. -/
theorem fLow_wall {w δt : ℝ} (hw : 7 * (L.N : ℝ) ≤ w) {t : P} (ht : ∀ i, |t i| ≤ δt)
    (hδ : 120 * δt < 1)
    (hd : Disjoint (interior (HSet (frameK w L.N))) (interior (Shift (L.fLowV hP).set t))) :
    0 ≤ t 0 := by
  have hN : (1 : ℝ) ≤ L.N := N1 hP
  have hδ0 : 0 ≤ δt := (abs_nonneg _).trans (ht 0)
  rw [← shift_zero (HSet (frameK w L.N))] at hd
  have key := redge (x1 := 0) (y1 := -1) (x2 := 0) (y2 := 0) (xa := -1 / 2) (ya := -1 / 2)
    (xb := 1 / 2) (yb := -1 / 2) (e := 1 / 2) (convex_hSet _) (VL.convex _)
    (mem_frame.2 ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_frame.2 ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_frame.2 ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_fLowV hP (by norm_num) (by norm_num) (by linarith))
    (mem_fLowV hP (by norm_num) (by norm_num) (by linarith))
    (mem_fLowV hP (by norm_num) (by norm_num) (by linarith))
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact abs_le_two (by norm_num) (by norm_num))
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact abs_le_two (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (zero_small hδ0) ht (by linarith) hd
  simp only [Pi.zero_apply] at key
  linarith

/-- **The lower filler against the cut of the right copy** at `(w + σ, q)`: with `m = 12/5`,
`m x ≤ y - (q - m σ)` for its translation `(x, y)`. -/
theorem fLow_cut {w σ q δt : ℝ} (hw : 7 * (L.N : ℝ) ≤ w) {t : P} (ht : ∀ i, |t i| ≤ δt)
    (hσ : |σ| ≤ δt) (hq : |q| ≤ δt) (hδ : 120 * δt < 1)
    (hd : Disjoint (interior (Shift (HSet (frameK w L.N)) ![w + σ, q]))
      (interior (Shift (L.fLowV hP).set t))) :
    12 / 5 * t 0 ≤ t 1 - (q - 12 / 5 * σ) := by
  have hN : (1 : ℝ) ≤ L.N := N1 hP
  have hδ0 : 0 ≤ δt := (abs_nonneg _).trans (ht 0)
  rw [shift_rframe] at hd
  have key := redge (x1 := L.N - 5 / 12) (y1 := -1) (x2 := L.N) (y2 := 0) (xa := L.N - 1)
    (ya := -1) (xb := L.N) (yb := -1) (e := 5 / 12) (VL.convex _) (convex_shift (convex_hSet _) _)
    (mem_fLowV hP (by linarith) (by norm_num) (by linarith))
    (mem_fLowV hP (by linarith) (by norm_num) (by linarith))
    (mem_fLowV hP (by linarith) (by norm_num) (by linarith))
    (mem_rframe.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_rframe.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_rframe.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact abs_le_two (by linarith) (by linarith))
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact abs_le_two (by linarith) (by linarith))
    (by linarith) (by linarith) ht (vec_small hσ hq) (by linarith) hd.symm
  simp only [cons_val_zero, cons_val_one] at key
  linarith

/-- **The adjusted lift of the lower filler is nonnegative**: `0 ≤ y - (q - m σ)`. -/
theorem fLow_lift {w σ q δt : ℝ} (hw : 7 * (L.N : ℝ) ≤ w) {t : P} (ht : ∀ i, |t i| ≤ δt)
    (hσ : |σ| ≤ δt) (hq : |q| ≤ δt) (hδ : 120 * δt < 1)
    (hd0 : Disjoint (interior (HSet (frameK w L.N))) (interior (Shift (L.fLowV hP).set t)))
    (hd1 : Disjoint (interior (Shift (HSet (frameK w L.N)) ![w + σ, q]))
      (interior (Shift (L.fLowV hP).set t))) :
    0 ≤ t 1 - (q - 12 / 5 * σ) := by
  have h0 := fLow_wall hP hw ht hδ hd0
  have h1 := fLow_cut hP hw ht hσ hq hδ hd1
  linarith

/-- **The right filler against the cut of the right copy**: with `m = 12/5`,
`m x ≤ y - (q - m σ)` for its translation `(x, y)` (the output piece with its raised corner). -/
theorem fRight_cut {hr : ℚ} (hr0 : 0 < hr) {w σ q δt : ℝ} (hw : 7 * (L.N : ℝ) ≤ w) {t : P}
    (ht : ∀ i, |t i| ≤ δt) (hσ : |σ| ≤ δt) (hq : |q| ≤ δt) (hδ : 120 * δt < 1)
    (hd : Disjoint (interior (Shift (HSet (frameK w L.N)) ![w + σ, q]))
      (interior (Shift (L.fRightO hP hr hr0).set t))) :
    12 / 5 * t 0 ≤ t 1 - (q - 12 / 5 * σ) := by
  have hN : (1 : ℝ) ≤ L.N := N1 hP
  have hδ0 : 0 ≤ δt := (abs_nonneg _).trans (ht 0)
  rw [shift_rframe] at hd
  have key := redge (x1 := L.N) (y1 := 0) (x2 := L.N + 5 / 12) (y2 := 1) (xa := L.N)
    (ya := 1) (xb := L.N + 1) (yb := 0) (e := 5 / 12) (VL.convex _) (convex_shift (convex_hSet _) _)
    (mem_fRightO hP hr0 (by linarith) (by linarith) (by linarith))
    (mem_fRightO hP hr0 (by linarith) (by linarith) (by linarith))
    (mem_fRightO hP hr0 (by linarith) (by linarith) (by linarith))
    (mem_rframe.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_rframe.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_rframe.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact abs_le_two (by linarith) (by linarith))
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact abs_le_two (by linarith) (by linarith))
    (by linarith) (by linarith) ht (vec_small hσ hq) (by linarith) hd.symm
  simp only [cons_val_zero, cons_val_one] at key
  linarith

end Fillers

/-! ## The bottom filler -/

section Bottom

variable {w N : ℝ} (hN : 1 ≤ N) (hw : 7 * N ≤ w) {B : Set P} (hB : Convex ℝ B)
  (hsub : HSet (pkBot w N) ⊆ B)
include hN hw hB hsub

omit hN hw hB in
/-- Points of the bottom pocket `x ≥ 0`, `y ≥ N - 10 w`, `12 x + 5 y ≤ 22 N - 50 w` are in `B`. -/
theorem mem_bot {x y : ℝ} (h0 : 0 ≤ x) (h1 : N - 10 * w ≤ y)
    (h2 : 12 * x + 5 * y ≤ 22 * N - 50 * w) : (![x, y] : P) ∈ B :=
  hsub (mem_pkBot.2 ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩)

/-- **The bottom filler against the left copy** (side `x = 0` of the bottom pocket): its
horizontal translation is nonnegative. `B` is any convex set containing the bottom pocket. -/
theorem bot_wall {δt : ℝ} {t : P} (ht : ∀ i, |t i| ≤ δt) (hδ : 120 * δt < 1)
    (hd : Disjoint (interior (HSet (frameK w N))) (interior (Shift B t))) : 0 ≤ t 0 := by
  have hδ0 : 0 ≤ δt := (abs_nonneg _).trans (ht 0)
  rw [← shift_zero (HSet (frameK w N))] at hd
  have key := redge (x1 := 0) (y1 := N - 10 * w) (x2 := 0) (y2 := N - 10 * w + 1)
    (xa := -1 / 2) (ya := N - 10 * w + 1 / 2) (xb := 1 / 2) (yb := N - 10 * w + 1 / 2)
    (e := 1 / 2) (convex_hSet _) hB
    (mem_frame.2 ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_frame.2 ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_frame.2 ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_bot hsub (by norm_num) (by linarith) (by linarith))
    (mem_bot hsub (by norm_num) (by linarith) (by linarith))
    (mem_bot hsub (by norm_num) (by linarith) (by linarith))
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact abs_le_two (by linarith) (by linarith))
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact abs_le_two (by linarith) (by linarith))
    (by linarith) (by linarith) (zero_small hδ0) ht (by linarith) hd
  simp only [Pi.zero_apply] at key
  linarith

/-- **The bottom filler against the lower cut of the right copy** at `(w + σ, q)`. In the
outward coordinates of the bottom pocket (vertical axis pointing down) its lift is `-y`, and the
sloping line moves by `-q - m σ` at fixed abscissa: `m x ≤ -y - (-q - m σ)` with `m = 12/5` for
its translation `(x, y)`. -/
theorem bot_cut {σ q δt : ℝ} {t : P} (ht : ∀ i, |t i| ≤ δt) (hσ : |σ| ≤ δt) (hq : |q| ≤ δt)
    (hδ : 120 * δt < 1)
    (hd : Disjoint (interior (Shift (HSet (frameK w N)) ![w + σ, q])) (interior (Shift B t))) :
    12 / 5 * t 0 ≤ -t 1 - (-q - 12 / 5 * σ) := by
  have hδ0 : 0 ≤ δt := (abs_nonneg _).trans (ht 0)
  rw [shift_rframe] at hd
  have key := redge (x1 := 17 * N / 12) (y1 := N - 10 * w) (x2 := 17 * N / 12 - 5 / 12)
    (y2 := N - 10 * w + 1) (xa := 17 * N / 12 - 1) (ya := N - 10 * w) (xb := 17 * N / 12)
    (yb := N - 10 * w + 1) (e := 5 / 12) hB (convex_shift (convex_hSet _) _)
    (mem_bot hsub (by linarith) (by linarith) (by linarith))
    (mem_bot hsub (by linarith) (by linarith) (by linarith))
    (mem_bot hsub (by linarith) (by linarith) (by linarith))
    (mem_rframe.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_rframe.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (mem_rframe.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact abs_le_two (by linarith) (by linarith))
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact abs_le_two (by linarith) (by linarith))
    (by linarith) (by linarith) ht (vec_small hσ hq) (by linarith) hd.symm
  simp only [cons_val_zero, cons_val_one] at key
  linarith

end Bottom

/-! ## The cut triangles -/

section Cuts

variable {L : PLay} {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
  (hP : L.POK)

include h in
/-- The two runs of a cut: the seams `XT (cc - 1)`, `XT cc`, `XT (cc + 1)` are about `1` apart. -/
theorem cut_runs (c : Fin L.nC) :
    98 / 100 ≤ L.XTq (L.cc c) - L.XTq (L.cc c - 1) ∧
      L.XTq (L.cc c) - L.XTq (L.cc c - 1) ≤ 102 / 100 ∧
      98 / 100 ≤ L.XTq (L.cc c + 1) - L.XTq (L.cc c) ∧
        L.XTq (L.cc c + 1) - L.XTq (L.cc c) ≤ 102 / 100 := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have h1 := h.gapX (L.N - 1) (s := L.cc c - 1) (by omega)
  have h2 := h.gapX (L.N - 1) (s := L.cc c) (by omega)
  rw [show L.cc c - 1 + 1 = L.cc c by omega] at h1
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

include h in
/-- The depths of the two triangles of a cut are at least `98/100 wm`. -/
theorem cut_depths (c : Fin L.nC) : 98 / 100 * wm ≤ L.odL c ∧ 98 / 100 * wm ≤ L.odR c := by
  obtain ⟨a1, -, a3, -⟩ := cut_runs h c
  have hw := h.wm0
  have hg := h.wg
  obtain ⟨g1, -⟩ := h.gL c
  obtain ⟨g2, -⟩ := h.gR c
  constructor
  · show _ ≤ L.gL c * (L.XTq (L.cc c) - L.XTq (L.cc c - 1))
    nlinarith
  · show _ ≤ L.gR c * (L.XTq (L.cc c + 1) - L.XTq (L.cc c))
    nlinarith

/-- The vertices of the left piece of a cut. -/
theorem mem_cutLO (c : Fin L.nC) :
    qp (L.XTq (L.cc c - 1) - L.odL c / L.fL c, (L.N : ℚ)) ∈ (L.cutLO hP c).set ∧
      qp (L.XTq (L.cc c - 1), (L.N : ℚ) - L.odL c) ∈ (L.cutLO hP c).set ∧
      qp (L.XTq (L.cc c), (L.N : ℚ)) ∈ (L.cutLO hP c).set :=
  ⟨(L.cutLO hP c).mem_set (a := ((L.XTq (L.cc c - 1) - L.dLq c / L.fL c, (L.N : ℚ)), 0))
      (by simp [PLay.cutLO, Pp.cutL]),
    (L.cutLO hP c).mem_set (a := ((L.XTq (L.cc c - 1), (L.N : ℚ) - L.dLq c), 2))
      (by simp [PLay.cutLO, Pp.cutL]),
    (L.cutLO hP c).mem_set (a := ((L.XTq (L.cc c), (L.N : ℚ)), 3))
      (by simp [PLay.cutLO, Pp.cutL])⟩

/-- The vertices of the right piece of a cut. -/
theorem mem_cutRO (c : Fin L.nC) :
    qp (L.XTq (L.cc c), (L.N : ℚ)) ∈ (L.cutRO hP c).set ∧
      qp (L.XTq (L.cc c + 1), (L.N : ℚ) - L.odR c) ∈ (L.cutRO hP c).set ∧
      qp (L.XTq (L.cc c + 1) + L.odR c / L.fR c, (L.N : ℚ)) ∈ (L.cutRO hP c).set :=
  ⟨(L.cutRO hP c).mem_set (a := ((L.XTq (L.cc c), (L.N : ℚ)), 0))
      (by simp [PLay.cutRO, Pp.cutR]),
    (L.cutRO hP c).mem_set (a := ((L.XTq (L.cc c + 1), (L.N : ℚ) - L.dRq c), 2))
      (by simp [PLay.cutRO, Pp.cutR]),
    (L.cutRO hP c).mem_set (a := ((L.XTq (L.cc c + 1) + L.dRq c / L.fR c, (L.N : ℚ)), 4))
      (by simp [PLay.cutRO, Pp.cutR])⟩

/-- The top row index `N - 1` as a rational. -/
theorem top_cast (hN : 1 ≤ L.N) : ((L.N - 1 : ℕ) : ℚ) = (L.N : ℚ) - 1 := by
  rw [Nat.cast_sub hN, Nat.cast_one]

include h ho in
/-- The top cell of the column `cc - 2` of a cut: its upper right corner is cut by the outer side
of the left triangle, from `(XT (cc - 1), N - dL)` to `(XT (cc - 1) - dL / fL, N)`, and its right
side contains `(XT (cc - 1), N - 7/10)`. -/
theorem cellLo (c : Fin L.nC) :
    qp (L.XTq (L.cc c - 1) - L.odL c / L.fL c, (L.N : ℚ)) ∈
        HSet (L.ocell true (L.cc c - 2) (L.N - 1)).natRows ∧
      qp (L.XTq (L.cc c - 1), (L.N : ℚ) - L.odL c) ∈
        HSet (L.ocell true (L.cc c - 2) (L.N - 1)).natRows ∧
      qp (L.XTq (L.cc c - 1), (L.N : ℚ) - 7 / 10) ∈
        HSet (L.ocell true (L.cc c - 2) (L.N - 1)).natRows := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hs : L.cc c - 2 < L.N := by omega
  have hr : L.N - 1 < L.N := by omega
  have hr1 : L.N - 1 + 1 = L.N := by omega
  have hg := PLay.ocell_good (out := true) h ho hs hr
  have hne := PLay.ne_cut (out := true) (s := L.cc c - 2) h c hr1 (by omega)
  have hsl : (L.ocell true (L.cc c - 2) (L.N - 1)).slant = none := by
    rcases hS : (L.ocell true (L.cc c - 2) (L.N - 1)).slant with _ | ⟨b, y⟩
    · rfl
    · have := (hg.slant b y hS).1; rw [hne] at this; cases this
  have hrf : (L.ocell true (L.cc c - 2) (L.N - 1)).roof = none := by
    rcases hR : (L.ocell true (L.cc c - 2) (L.N - 1)).roof with _ | t
    · rfl
    · have := (hg.roof t hR).1; rw [hne] at this; cases this
  have hxR : (L.ocell true (L.cc c - 2) (L.N - 1)).xR = L.XTq (L.cc c - 1) := by
    rw [PLay.xR_of (fun hc => absurd hc.2 (by omega))]
    show L.Xq (L.N - 1) (L.cc c - 2 + 1) = L.Xq (L.N - 1) (L.cc c - 1)
    rw [show L.cc c - 2 + 1 = L.cc c - 1 by omega]
  have hyT : (L.ocell true (L.cc c - 2) (L.N - 1)).yT = L.N := by
    rw [PLay.ocell_yT, hr1, h.Yq_N]
  have ht0 : (L.ocell true (L.cc c - 2) (L.N - 1)).t0 = L.XTq (L.cc c - 1) - L.odL c / L.fL c := by
    unfold PCellG.t0; rw [hne]; rfl
  have hr1' : (L.ocell true (L.cc c - 2) (L.N - 1)).r1 = L.N - L.odL c := by
    unfold PCellG.r1; rw [hsl]; simp only [hne, Option.map_some, Option.getD_some]
  have hset := PCellG.hSet_toVL hg
  have k1 := (PCellG.toVL hg).mem_set (PCellG.t0_mem hrf hsl)
  obtain ⟨k, hk⟩ := PCellG.r1_mem hg
  have k2 := (PCellG.toVL hg).mem_set hk
  have k3 := PCellG.pt_right hg (y := (L.N : ℚ) - 7 / 10)
    (by have := PLay.or0 h ho hr (out := true) (s := L.cc c - 2); rw [top_cast (by omega)] at this
        linarith)
    (by have := PLay.or1 h ho hr (out := true) (s := L.cc c - 2); rw [top_cast (by omega)] at this
        linarith)
  rw [ht0, hyT] at k1
  rw [hxR, hr1'] at k2
  rw [hxR] at k3
  rw [hset]
  exact ⟨k1, k2, k3⟩

/-- Clearing a positive factor in a support inequality. -/
theorem supp_of_mul {k a b : ℝ} (hk : 0 < k) (h : k * b ≤ k * a) : b ≤ a :=
  le_of_mul_le_mul_left h hk

include h ho in
/-- **The outer side of the left triangle of a cut** on the top cell of the column `cc - 2`:
`y + fL x` of the cell is at most that of the triangle (upward normal `(fL, 1)`). -/
theorem cutLo (c : Fin L.nC) {tT tC : P} {δt : ℝ} (hT : ∀ i, |tT i| ≤ δt)
    (hC : ∀ i, |tC i| ≤ δt) (hδ : 120 * δt < wm)
    (hd : Disjoint (interior (Shift (L.cutLO hP c).set tT))
      (interior (Shift (HSet (L.ocell true (L.cc c - 2) (L.N - 1)).natRows) tC))) :
    tC 1 + (L.fL c : ℝ) * tC 0 ≤ tT 1 + (L.fL c : ℝ) * tT 0 := by
  have hδ0 : 0 ≤ δt := (abs_nonneg _).trans (hT 0)
  obtain ⟨t1, t2, t3⟩ := mem_cutLO hP c
  obtain ⟨c1, c2, c3⟩ := cellLo h ho c
  obtain ⟨r1, r2, -, -⟩ := cut_runs h c
  obtain ⟨d1, -⟩ := cut_depths h c
  obtain ⟨d0, d2, u0, u1⟩ := PLay.cutL_bd h c
  obtain ⟨f1, f2⟩ := h.fL c
  have hw := h.wm0
  have hw5 := h.wm5
  have hf0 : 0 < L.fL c := by linarith
  have hu : L.odL c / L.fL c * L.fL c = L.odL c := div_mul_cancel₀ _ hf0.ne'
  have hu2 : 2 * L.odL c ≤ L.odL c / L.fL c := by nlinarith
  have key := qedge2 (x1 := L.XTq (L.cc c - 1) - L.odL c / L.fL c) (y1 := (L.N : ℚ))
    (x2 := L.XTq (L.cc c - 1)) (y2 := (L.N : ℚ) - L.odL c) (xa := L.XTq (L.cc c)) (ya := (L.N : ℚ))
    (xb := L.XTq (L.cc c - 1)) (yb := (L.N : ℚ) - 7 / 10) (e := wm / 2) (VL.convex _)
    (convex_hSet _) t1 t2 t3 c1 c2 c3
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith)
    (by nlinarith) (by nlinarith) hT hC (by push_cast; linarith) hd
  push_cast at key
  have hU : (0 : ℝ) < (L.odL c : ℝ) / L.fL c := by exact_mod_cast u0
  have hdU : (L.odL c : ℝ) = L.fL c * ((L.odL c : ℝ) / L.fL c) := by
    have : (L.fL c : ℝ) ≠ 0 := by exact_mod_cast hf0.ne'
    field_simp
  set U := (L.odL c : ℝ) / L.fL c
  refine supp_of_mul hU ?_
  rw [hdU] at key
  linarith

include h ho in
/-- The top cell of the column `cc - 1` of a cut: its slanted top is the inner side of the left
triangle, from `(XT cc, N)` down to `(XT (cc - 1), N - dL)`, and its left side contains
`(XT (cc - 1), N - 7/10)`. -/
theorem cellLi (c : Fin L.nC) :
    qp (L.XTq (L.cc c - 1), (L.N : ℚ) - L.odL c) ∈
        HSet (L.ocell true (L.cc c - 1) (L.N - 1)).natRows ∧
      qp (L.XTq (L.cc c), (L.N : ℚ)) ∈ HSet (L.ocell true (L.cc c - 1) (L.N - 1)).natRows ∧
      qp (L.XTq (L.cc c - 1), (L.N : ℚ) - 7 / 10) ∈
        HSet (L.ocell true (L.cc c - 1) (L.N - 1)).natRows := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hs : L.cc c - 1 < L.N := by omega
  have hr : L.N - 1 < L.N := by omega
  have hr1 : L.N - 1 + 1 = L.N := by omega
  have hg := PLay.ocell_good (out := true) h ho hs hr
  have hsl := PLay.sl_true (out := true) (s := L.cc c - 1) h c hr1 (by omega)
  have hxR : (L.ocell true (L.cc c - 1) (L.N - 1)).xR = L.XTq (L.cc c) := by
    rw [PLay.xR_of (fun hc => absurd hc.2 (by omega))]
    show L.Xq (L.N - 1) (L.cc c - 1 + 1) = L.Xq (L.N - 1) (L.cc c)
    rw [show L.cc c - 1 + 1 = L.cc c by omega]
  have hxL : (L.ocell true (L.cc c - 1) (L.N - 1)).xL = L.XTq (L.cc c - 1) :=
    PLay.xL_of (fun hc => absurd hc.2 (by omega))
  have hyT : (L.ocell true (L.cc c - 1) (L.N - 1)).yT = L.N := by
    rw [PLay.ocell_yT, hr1, h.Yq_N]
  have hset := PCellG.hSet_toVL hg
  obtain ⟨k1, k2⟩ := PCellG.slant_true_mem hg hsl
  have m1 := (PCellG.toVL hg).mem_set k1
  have m2 := (PCellG.toVL hg).mem_set k2
  have m3 := PCellG.pt_left hg (y := (L.N : ℚ) - 7 / 10)
    (by have := PLay.ol1 h ho hr (out := true) (s := L.cc c - 1); rw [top_cast (by omega)] at this
        linarith)
    (by have := PLay.ol0 h ho hr (out := true) (s := L.cc c - 1); rw [top_cast (by omega)] at this
        linarith)
  rw [hxR, hyT] at m1
  rw [hxL] at m2 m3
  rw [hset]
  exact ⟨m2, m1, m3⟩

include h ho in
/-- The top cell of the column `cc` of a cut: its slanted top is the inner side of the right
triangle, from `(XT (cc + 1), N - dR)` up to `(XT cc, N)`, and its right side contains
`(XT (cc + 1), N - 7/10)`. -/
theorem cellRi (c : Fin L.nC) :
    qp (L.XTq (L.cc c), (L.N : ℚ)) ∈ HSet (L.ocell true (L.cc c) (L.N - 1)).natRows ∧
      qp (L.XTq (L.cc c + 1), (L.N : ℚ) - L.odR c) ∈
        HSet (L.ocell true (L.cc c) (L.N - 1)).natRows ∧
      qp (L.XTq (L.cc c + 1), (L.N : ℚ) - 7 / 10) ∈
        HSet (L.ocell true (L.cc c) (L.N - 1)).natRows := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hs : L.cc c < L.N := by omega
  have hr : L.N - 1 < L.N := by omega
  have hr1 : L.N - 1 + 1 = L.N := by omega
  have hg := PLay.ocell_good (out := true) h ho hs hr
  have hsl := PLay.sl_false (out := true) (s := L.cc c) h c hr1 rfl
  have hxR : (L.ocell true (L.cc c) (L.N - 1)).xR = L.XTq (L.cc c + 1) :=
    PLay.xR_of (fun hc => absurd hc.2 (by omega))
  have hxL : (L.ocell true (L.cc c) (L.N - 1)).xL = L.XTq (L.cc c) :=
    PLay.xL_of (fun hc => absurd hc.2 (by omega))
  have hyT : (L.ocell true (L.cc c) (L.N - 1)).yT = L.N := by
    rw [PLay.ocell_yT, hr1, h.Yq_N]
  have hset := PCellG.hSet_toVL hg
  obtain ⟨k1, k2⟩ := PCellG.slant_false_mem hg hsl
  have m1 := (PCellG.toVL hg).mem_set k1
  have m2 := (PCellG.toVL hg).mem_set k2
  have m3 := PCellG.pt_right hg (y := (L.N : ℚ) - 7 / 10)
    (by have := PLay.or0 h ho hr (out := true) (s := L.cc c); rw [top_cast (by omega)] at this
        linarith)
    (by have := PLay.or1 h ho hr (out := true) (s := L.cc c); rw [top_cast (by omega)] at this
        linarith)
  rw [hxR] at m1 m3
  rw [hxL, hyT] at m2
  rw [hset]
  exact ⟨m2, m1, m3⟩

include h ho in
/-- The top cell of the column `cc + 1` of a cut: its upper left corner is cut by the outer side
of the right triangle, from `(XT (cc + 1) + dR / fR, N)` to `(XT (cc + 1), N - dR)`, and its left
side contains `(XT (cc + 1), N - 7/10)`. -/
theorem cellRo (c : Fin L.nC) :
    qp (L.XTq (L.cc c + 1), (L.N : ℚ) - L.odR c) ∈
        HSet (L.ocell true (L.cc c + 1) (L.N - 1)).natRows ∧
      qp (L.XTq (L.cc c + 1) + L.odR c / L.fR c, (L.N : ℚ)) ∈
        HSet (L.ocell true (L.cc c + 1) (L.N - 1)).natRows ∧
      qp (L.XTq (L.cc c + 1), (L.N : ℚ) - 7 / 10) ∈
        HSet (L.ocell true (L.cc c + 1) (L.N - 1)).natRows := by
  have hc4 := h.cc4 c
  have hcN := h.ccN c
  have hs : L.cc c + 1 < L.N := by omega
  have hr : L.N - 1 < L.N := by omega
  have hr1 : L.N - 1 + 1 = L.N := by omega
  have hg := PLay.ocell_good (out := true) h ho hs hr
  have hnw := PLay.nw_cut (out := true) (s := L.cc c + 1) h c hr1 rfl
  have hsl : (L.ocell true (L.cc c + 1) (L.N - 1)).slant = none := by
    rcases hS : (L.ocell true (L.cc c + 1) (L.N - 1)).slant with _ | ⟨b, y⟩
    · rfl
    · have := (hg.slant b y hS).2.1; rw [hnw] at this; cases this
  have hrf : (L.ocell true (L.cc c + 1) (L.N - 1)).roof = none := by
    rcases hR : (L.ocell true (L.cc c + 1) (L.N - 1)).roof with _ | t
    · rfl
    · have := (hg.roof t hR).2.1; rw [hnw] at this; cases this
  have hxL : (L.ocell true (L.cc c + 1) (L.N - 1)).xL = L.XTq (L.cc c + 1) :=
    PLay.xL_of (fun hc => absurd hc.2 (by omega))
  have hyT : (L.ocell true (L.cc c + 1) (L.N - 1)).yT = L.N := by
    rw [PLay.ocell_yT, hr1, h.Yq_N]
  have ht1 : (L.ocell true (L.cc c + 1) (L.N - 1)).t1 = L.XTq (L.cc c + 1) + L.odR c / L.fR c := by
    unfold PCellG.t1; rw [hnw]; rfl
  have hl0 : (L.ocell true (L.cc c + 1) (L.N - 1)).l0 = L.N - L.odR c := by
    unfold PCellG.l0; rw [hsl]; simp only [hnw, Option.map_some, Option.getD_some]
  have hset := PCellG.hSet_toVL hg
  obtain ⟨k, hk⟩ := PCellG.t1_mem hrf hsl
  have m1 := (PCellG.toVL hg).mem_set hk
  have m2 := (PCellG.toVL hg).mem_set (PCellG.l0_top_mem hg)
  have m3 := PCellG.pt_left hg (y := (L.N : ℚ) - 7 / 10)
    (by have := PLay.ol1 h ho hr (out := true) (s := L.cc c + 1); rw [top_cast (by omega)] at this
        linarith)
    (by have := PLay.ol0 h ho hr (out := true) (s := L.cc c + 1); rw [top_cast (by omega)] at this
        linarith)
  rw [ht1, hyT] at m1
  rw [hxL, hl0] at m2
  rw [hxL] at m3
  rw [hset]
  exact ⟨m2, m1, m3⟩

include h ho in
/-- **The inner side of the left triangle of a cut** on the top cell of the column `cc - 1`:
`y - gL x` of the cell is at most that of the triangle (upward normal `(-gL, 1)`). -/
theorem cutLi (c : Fin L.nC) {tT tC : P} {δt : ℝ} (hT : ∀ i, |tT i| ≤ δt)
    (hC : ∀ i, |tC i| ≤ δt) (hδ : 120 * δt < wm)
    (hd : Disjoint (interior (Shift (L.cutLO hP c).set tT))
      (interior (Shift (HSet (L.ocell true (L.cc c - 1) (L.N - 1)).natRows) tC))) :
    tC 1 - (L.gL c : ℝ) * tC 0 ≤ tT 1 - (L.gL c : ℝ) * tT 0 := by
  have hδ0 : 0 ≤ δt := (abs_nonneg _).trans (hT 0)
  obtain ⟨t1, t2, t3⟩ := mem_cutLO hP c
  obtain ⟨c1, c2, c3⟩ := cellLi h ho c
  obtain ⟨r1, r2, -, -⟩ := cut_runs h c
  obtain ⟨d1, -⟩ := cut_depths h c
  obtain ⟨d0, d2, u0, u1⟩ := PLay.cutL_bd h c
  have hw := h.wm0
  have hw5 := h.wm5
  have key := qedge2 (x1 := L.XTq (L.cc c - 1)) (y1 := (L.N : ℚ) - L.odL c)
    (x2 := L.XTq (L.cc c)) (y2 := (L.N : ℚ)) (xa := L.XTq (L.cc c - 1) - L.odL c / L.fL c)
    (ya := (L.N : ℚ)) (xb := L.XTq (L.cc c - 1)) (yb := (L.N : ℚ) - 7 / 10) (e := wm / 2)
    (VL.convex _) (convex_hSet _) t2 t3 t1 c1 c2 c3
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith)
    (by nlinarith) (by nlinarith) hT hC (by push_cast; linarith) hd
  have hdg : L.odL c = L.gL c * (L.XTq (L.cc c) - L.XTq (L.cc c - 1)) := rfl
  rw [hdg] at key
  push_cast at key
  have hD : (0 : ℝ) < (L.XTq (L.cc c) : ℝ) - L.XTq (L.cc c - 1) := by
    have := PLay.qlt (show (0 : ℚ) < L.XTq (L.cc c) - L.XTq (L.cc c - 1) by linarith)
    push_cast at this; linarith
  refine supp_of_mul hD ?_
  linarith

include h ho in
/-- **The inner side of the right triangle of a cut** on the top cell of the column `cc`:
`y + gR x` of the cell is at most that of the triangle (upward normal `(gR, 1)`). -/
theorem cutRi (c : Fin L.nC) {tT tC : P} {δt : ℝ} (hT : ∀ i, |tT i| ≤ δt)
    (hC : ∀ i, |tC i| ≤ δt) (hδ : 120 * δt < wm)
    (hd : Disjoint (interior (Shift (L.cutRO hP c).set tT))
      (interior (Shift (HSet (L.ocell true (L.cc c) (L.N - 1)).natRows) tC))) :
    tC 1 + (L.gR c : ℝ) * tC 0 ≤ tT 1 + (L.gR c : ℝ) * tT 0 := by
  have hδ0 : 0 ≤ δt := (abs_nonneg _).trans (hT 0)
  obtain ⟨t1, t2, t3⟩ := mem_cutRO hP c
  obtain ⟨c1, c2, c3⟩ := cellRi h ho c
  obtain ⟨-, -, r1, r2⟩ := cut_runs h c
  obtain ⟨-, d1⟩ := cut_depths h c
  obtain ⟨d0, d2, u0, u1⟩ := PLay.cutR_bd h c
  have hw := h.wm0
  have hw5 := h.wm5
  have key := qedge2 (x1 := L.XTq (L.cc c)) (y1 := (L.N : ℚ))
    (x2 := L.XTq (L.cc c + 1)) (y2 := (L.N : ℚ) - L.odR c)
    (xa := L.XTq (L.cc c + 1) + L.odR c / L.fR c) (ya := (L.N : ℚ)) (xb := L.XTq (L.cc c + 1))
    (yb := (L.N : ℚ) - 7 / 10) (e := wm / 2)
    (VL.convex _) (convex_hSet _) t1 t2 t3 c1 c2 c3
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith)
    (by nlinarith) (by nlinarith) hT hC (by push_cast; linarith) hd
  have hdg : L.odR c = L.gR c * (L.XTq (L.cc c + 1) - L.XTq (L.cc c)) := rfl
  rw [hdg] at key
  push_cast at key
  have hD : (0 : ℝ) < (L.XTq (L.cc c + 1) : ℝ) - L.XTq (L.cc c) := by
    have := PLay.qlt (show (0 : ℚ) < L.XTq (L.cc c + 1) - L.XTq (L.cc c) by linarith)
    push_cast at this; linarith
  refine supp_of_mul hD ?_
  linarith

include h ho in
/-- **The outer side of the right triangle of a cut** on the top cell of the column `cc + 1`:
`y - fR x` of the cell is at most that of the triangle (upward normal `(-fR, 1)`). -/
theorem cutRo (c : Fin L.nC) {tT tC : P} {δt : ℝ} (hT : ∀ i, |tT i| ≤ δt)
    (hC : ∀ i, |tC i| ≤ δt) (hδ : 120 * δt < wm)
    (hd : Disjoint (interior (Shift (L.cutRO hP c).set tT))
      (interior (Shift (HSet (L.ocell true (L.cc c + 1) (L.N - 1)).natRows) tC))) :
    tC 1 - (L.fR c : ℝ) * tC 0 ≤ tT 1 - (L.fR c : ℝ) * tT 0 := by
  have hδ0 : 0 ≤ δt := (abs_nonneg _).trans (hT 0)
  obtain ⟨t1, t2, t3⟩ := mem_cutRO hP c
  obtain ⟨c1, c2, c3⟩ := cellRo h ho c
  obtain ⟨-, -, r1, r2⟩ := cut_runs h c
  obtain ⟨-, d1⟩ := cut_depths h c
  obtain ⟨d0, d2, u0, u1⟩ := PLay.cutR_bd h c
  obtain ⟨f1, f2⟩ := h.fR c
  have hw := h.wm0
  have hw5 := h.wm5
  have hf0 : 0 < L.fR c := by linarith
  have hu : L.odR c / L.fR c * L.fR c = L.odR c := div_mul_cancel₀ _ hf0.ne'
  have hu2 : 2 * L.odR c ≤ L.odR c / L.fR c := by nlinarith
  have key := qedge2 (x1 := L.XTq (L.cc c + 1)) (y1 := (L.N : ℚ) - L.odR c)
    (x2 := L.XTq (L.cc c + 1) + L.odR c / L.fR c) (y2 := (L.N : ℚ)) (xa := L.XTq (L.cc c))
    (ya := (L.N : ℚ)) (xb := L.XTq (L.cc c + 1)) (yb := (L.N : ℚ) - 7 / 10) (e := wm / 2)
    (VL.convex _) (convex_hSet _) t2 t3 t1 c1 c2 c3
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith)
    (by nlinarith) (by nlinarith) hT hC (by push_cast; linarith) hd
  push_cast at key
  have hU : (0 : ℝ) < (L.odR c : ℝ) / L.fR c := by exact_mod_cast u0
  have hdU : (L.odR c : ℝ) = L.fR c * ((L.odR c : ℝ) / L.fR c) := by
    have : (L.fR c : ℝ) ≠ 0 := by exact_mod_cast hf0.ne'
    field_simp
  set U := (L.odR c : ℝ) / L.fR c
  refine supp_of_mul hU ?_
  rw [hdU] at key
  linarith

end Cuts

/-! ## Two support inequalities bound the lift (`eq:perV`) -/

/-- **Two-sided support** (`eq:perV`): if `y + f x ≥ A₁` and `y - g x ≥ A₂` with `A₁`, `A₂` at
least the intended values `y* + f x*`, `y* - g x*` up to an error `e`, then
`y ≥ y* + min f g |x - x*| - e`. -/
theorem perV {x y xs ys f g e A₁ A₂ : ℝ} (h1 : A₁ ≤ y + f * x)
    (h2 : A₂ ≤ y - g * x) (hA1 : ys + f * xs - e ≤ A₁) (hA2 : ys - g * xs - e ≤ A₂) :
    ys + min f g * |x - xs| - e ≤ y := by
  rcases le_total xs x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.2 hx)]
    have : min f g * (x - xs) ≤ g * (x - xs) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.2 hx)
    linarith
  · rw [abs_of_nonpos (sub_nonpos.2 hx)]
    have : min f g * -(x - xs) ≤ f * -(x - xs) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
    linarith

section CutsV

variable {L : PLay} {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
  (hP : L.POK)
include h ho

/-- **The left piece of a cut** at `t = (x, y)`, on the top cells of the columns `cc - 2` (at `a`)
and `cc - 1` (at `b`): if the support values `a₁ + fL a₀` and `b₁ - gL b₀` of the cells are at
least the intended `y* + fL x*` and `y* - gL x*` up to `e`, then
`y ≥ y* + min fL gL |x - x*| - e`. -/
theorem cutL_perV (c : Fin L.nC) {t a b : P} {δt xs ys e : ℝ} (ht : ∀ i, |t i| ≤ δt)
    (ha : ∀ i, |a i| ≤ δt) (hb : ∀ i, |b i| ≤ δt) (hδ : 120 * δt < wm)
    (hda : Disjoint (interior (Shift (L.cutLO hP c).set t))
      (interior (Shift (HSet (L.ocell true (L.cc c - 2) (L.N - 1)).natRows) a)))
    (hdb : Disjoint (interior (Shift (L.cutLO hP c).set t))
      (interior (Shift (HSet (L.ocell true (L.cc c - 1) (L.N - 1)).natRows) b)))
    (h1 : ys + (L.fL c : ℝ) * xs - e ≤ a 1 + (L.fL c : ℝ) * a 0)
    (h2 : ys - (L.gL c : ℝ) * xs - e ≤ b 1 - (L.gL c : ℝ) * b 0) :
    ys + min (L.fL c : ℝ) (L.gL c : ℝ) * |t 0 - xs| - e ≤ t 1 := by
  have k1 := cutLo h ho hP c ht ha hδ hda
  have k2 := cutLi h ho hP c ht hb hδ hdb
  exact perV (by linarith) (by linarith) h1 h2

/-- **The right piece of a cut** at `t = (x, y)`, on the top cells of the columns `cc` (at `a`)
and `cc + 1` (at `b`): if the support values `a₁ + gR a₀` and `b₁ - fR b₀` of the cells are at
least the intended `y* + gR x*` and `y* - fR x*` up to `e`, then
`y ≥ y* + min gR fR |x - x*| - e`. -/
theorem cutR_perV (c : Fin L.nC) {t a b : P} {δt xs ys e : ℝ} (ht : ∀ i, |t i| ≤ δt)
    (ha : ∀ i, |a i| ≤ δt) (hb : ∀ i, |b i| ≤ δt) (hδ : 120 * δt < wm)
    (hda : Disjoint (interior (Shift (L.cutRO hP c).set t))
      (interior (Shift (HSet (L.ocell true (L.cc c) (L.N - 1)).natRows) a)))
    (hdb : Disjoint (interior (Shift (L.cutRO hP c).set t))
      (interior (Shift (HSet (L.ocell true (L.cc c + 1) (L.N - 1)).natRows) b)))
    (h1 : ys + (L.gR c : ℝ) * xs - e ≤ a 1 + (L.gR c : ℝ) * a 0)
    (h2 : ys - (L.fR c : ℝ) * xs - e ≤ b 1 - (L.fR c : ℝ) * b 0) :
    ys + min (L.gR c : ℝ) (L.fR c : ℝ) * |t 0 - xs| - e ≤ t 1 := by
  have k1 := cutRi h ho hP c ht ha hδ hda
  have k2 := cutRo h ho hP c ht hb hδ hdb
  exact perV (by linarith) (by linarith) h1 h2

end CutsV

end PContF

end

end Hull.Per
