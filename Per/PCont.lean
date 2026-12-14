import Per.POut
import Per.POutP
import Per.PIneqs
import Cham.Contacts

/-!
# The contact inequalities of the perimeter output

Layer III of the soundness argument (`sec:alsbound`): after the rigidity theorem every output
piece of the upper pocket is translated by a small vector, and pieces sharing an edge of the
output satisfy a linear inequality between their translations. This file derives the fields of
`PIneqs` other than `floor` from a placement of the output pieces by small translations with
pairwise disjoint interiors, the left frame `frameK w N` (unmoved) included.

* `PLay.pcell`, `PLay.oset`: the cell `(s, r)` as a piece of the upper pocket, and the output
  pieces as sets (the cell `(s, r)` is the output cell `L.ocell true s r`, every other piece is its
  vertex list `PLay.outV`).
* `PPlace`: the translations `T`, bounded by `δt`, with disjoint interiors.
* Generic contacts with rational points (`vseam`, `hseam`), as `Cham.Lay.vert_contact`,
  `Cham.Lay.horiz_contact`, with a single margin `e`.
* The sides of an output cell (`PLay.oR_mem`, `PLay.oL_mem`, `PLay.oB_mem`, `PLay.oT_mem`).
* The contacts: `PPlace.row`, `PPlace.col` (the vertical and horizontal seams), `PPlace.diag` (the
  designated diagonals, not recessed in the output), `PPlace.wl`, `PPlace.wr` (the unpaired rows
  against the frame and the right filler), and the anchors `PPlace.aLw`, `PPlace.aLu`,
  `PPlace.aLl`, `PPlace.aRw`, `PPlace.aRu`, `PPlace.aRl`.
* `PPlace.ineqs`: the structure `PIneqs`, given the floor inequalities and the paired rows of the
  signals.

The smallness of the translations is `2400 δt < δ` (`δ` the separation of `PLay.OK`, a lower
bound of the anchor slopes) and `120 δt < wm` (`wm` the least run of a junction), as in the area
reduction (`Cham/Contacts.lean`, `Cham/ContactsA.lean`).
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

/-! ## The output pieces of the upper pocket as sets -/

namespace PLay

section Pieces

variable (L : PLay)

/-- The cell `(s, r)` as a piece of the upper pocket. -/
def pcell {s r : ℕ} (hs : s < L.N) (hr : r < L.N) : PPc L.pt :=
  .cell (mk2 (D := L.pt.g.D) ⟨s, hs⟩ ⟨r, hr⟩)

/-- **The output pieces of the upper pocket as sets**: the output cell for a cell, the vertex list
`outV` otherwise. -/
def oset (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr) :
    PPc L.pt → Set P
  | .cell k => HSet (L.ocell true (k 0) (k 1)).natRows
  | j => ((L.outV hP tall hr hr0 j).map VL.set).getD ∅

end Pieces

variable {L : PLay}

/-- Distinct cells are distinct pieces. -/
theorem pcell_ne {s r s' r' : ℕ} {hs : s < L.N} {hr : r < L.N} {hs' : s' < L.N}
    {hr' : r' < L.N} (h : s ≠ s' ∨ r ≠ r') : L.pcell hs hr ≠ L.pcell hs' hr' := by
  intro e
  have e' := PPc.cell.inj e
  rcases h with h | h
  · exact h (congrArg Fin.val (congrFun e' 0))
  · exact h (congrArg Fin.val (congrFun e' 1))

theorem oset_pcell (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    {s r : ℕ} (hs : s < L.N) (hr' : r < L.N) :
    L.oset hP tall hr hr0 (L.pcell hs hr') = HSet (L.ocell true s r).natRows := rfl

theorem oset_ancL (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    (i : Fin L.nA) : L.oset hP tall hr hr0 (.ancL i) = (L.ancLV hP i).set := rfl

theorem oset_ancR (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    (i : Fin L.nA) : L.oset hP tall hr hr0 (.ancR i) = (L.ancRV hP i).set := rfl

theorem oset_fRight (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr) :
    L.oset hP tall hr hr0 .fRight = (L.fRightO hP hr hr0).set := rfl

theorem ancLV_L (hP : L.POK) (i : Fin L.nA) : (L.ancLV hP i).L =
    [((0, L.Yq (L.ar i) 0 - 1 / 5), 2), ((L.aL i / 5, L.Yq (L.ar i) 0), 4),
      ((0, L.Yq (L.ar i) 0 + 1 / 5), 7)] := rfl

theorem ancRV_L (hP : L.POK) (i : Fin L.nA) : (L.ancRV hP i).L =
    [(((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1)), 0),
      (((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) - 1 / 5), 3),
      (((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) + 1 / 5), 6)] := rfl

/-- Points of the right filler of the template are in the output right filler. -/
theorem mem_fRightO (hP : L.POK) (hr : ℚ) (hr0 : 0 < hr) {z : P} (h0 : (L.N : ℝ) ≤ z 0)
    (h1 : z 1 ≤ L.N) (h2 : 12 * z 0 - 5 * z 1 ≤ 12 * L.N) : z ∈ (L.fRightO hP hr hr0).set :=
  sub_fRightO hP hr hr0 (PT.mem_fRight.2 ⟨h0, h1, h2⟩)

/-- The clearance of the output. -/
theorem opc_true : L.opc true = L.p := rfl

end PLay

/-- Points near the right side of the frame. -/
theorem mem_frameK_box {w N : ℝ} (hN : 1 ≤ N) (hw : 7 * N ≤ w) {z : P} (h0 : -1 ≤ z 0)
    (h1 : z 0 ≤ 0) (h2 : 0 ≤ z 1) (h3 : z 1 ≤ N) : z ∈ HSet (frameK w N) := by
  simp only [HSet, frameK, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Rational points near the right side of the frame. -/
theorem qp_frameK {w : ℝ} {N : ℕ} (hN : 1 ≤ N) (hw : 7 * (N : ℝ) ≤ w) {x y : ℚ} (h0 : -1 ≤ x)
    (h1 : x ≤ 0) (h2 : 0 ≤ y) (h3 : y ≤ N) : qp (x, y) ∈ HSet (frameK w N) :=
  mem_frameK_box (by exact_mod_cast hN) hw (by simp only [qp0]; exact_mod_cast h0)
    (by simp only [qp0]; exact_mod_cast h1) (by simp only [qp1]; exact_mod_cast h2)
    (by simp only [qp1]; exact_mod_cast h3)

/-- Rational points of the right filler of the template are in the output right filler. -/
theorem PLay.qp_fRightO {L : PLay} (hP : L.POK) (hr : ℚ) (hr0 : 0 < hr) {x y : ℚ}
    (h0 : (L.N : ℚ) ≤ x) (h1 : y ≤ L.N) (h2 : 12 * x - 5 * y ≤ 12 * L.N) :
    qp (x, y) ∈ (L.fRightO hP hr hr0).set :=
  L.mem_fRightO hP hr hr0 (by simp only [qp0]; exact_mod_cast h0)
    (by simp only [qp1]; exact_mod_cast h1)
    (by simp only [qp0, qp1]; exact_mod_cast h2)

/-! ## Contacts along axis-parallel seams with one margin -/

/-- **A vertical seam** `x = const` of length `2/5` shared by the left piece `A` and the right
piece `B`, with points of `A` and `B` at horizontal distance in `[e, 2]` from it: the left piece
stays left of the right one. -/
theorem vseam {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B) {x y xa ya xb yb e : ℚ}
    {ta tb : P} {δt : ℝ}
    (h1A : qp (x, y) ∈ A) (h2A : qp (x, y + 2 / 5) ∈ A) (h3A : qp (xa, ya) ∈ A)
    (h1B : qp (x, y) ∈ B) (h2B : qp (x, y + 2 / 5) ∈ B) (h3B : qp (xb, yb) ∈ B)
    (he : 0 < e) (ha : e ≤ x - xa) (ha' : x - xa ≤ 2) (hb : e ≤ xb - x) (hb' : xb - x ≤ 2)
    (hya : |ya - y| ≤ 1) (hyb : |yb - y| ≤ 1)
    (hta : ∀ c, |ta c| ≤ δt) (htb : ∀ c, |tb c| ≤ δt) (hδ : 120 * δt < e)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) : ta 0 ≤ tb 0 := by
  obtain ⟨ya1, ya2⟩ := abs_le.1 hya
  obtain ⟨yb1, yb2⟩ := abs_le.1 hyb
  exact Lay.vert_contact (M := 2) (r := e / 20) hA hB h1A h2A h3A h1B h2B h3B (by norm_num)
    (by positivity) (by linarith)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    (by simp only; nlinarith) (by simp only; nlinarith) hta htb (by push_cast; linarith) hd

/-- **A horizontal seam** `y = const` of length `2/5` shared by the upper piece `A` and the lower
piece `B`, with points of `A` and `B` at vertical distance in `[e, 2]` from it: the lower piece
stays below the upper one. -/
theorem hseam {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B) {x y xa ya xb yb e : ℚ}
    {ta tb : P} {δt : ℝ}
    (h1A : qp (x, y) ∈ A) (h2A : qp (x + 2 / 5, y) ∈ A) (h3A : qp (xa, ya) ∈ A)
    (h1B : qp (x, y) ∈ B) (h2B : qp (x + 2 / 5, y) ∈ B) (h3B : qp (xb, yb) ∈ B)
    (he : 0 < e) (ha : e ≤ ya - y) (ha' : ya - y ≤ 2) (hb : e ≤ y - yb) (hb' : y - yb ≤ 2)
    (hxa : |xa - x| ≤ 1) (hxb : |xb - x| ≤ 1)
    (hta : ∀ c, |ta c| ≤ δt) (htb : ∀ c, |tb c| ≤ δt) (hδ : 120 * δt < e)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) : tb 1 ≤ ta 1 := by
  obtain ⟨xa1, xa2⟩ := abs_le.1 hxa
  obtain ⟨xb1, xb2⟩ := abs_le.1 hxb
  exact Lay.horiz_contact (M := 2) (r := e / 20) hA hB h1A h2A h3A h1B h2B h3B (by norm_num)
    (by positivity) (by linarith)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    (abs_le.2 ⟨by linarith, by linarith⟩)
    (by simp only; nlinarith) (by simp only; nlinarith) hta htb (by push_cast; linarith) hd

/-! ## The sides of an output cell -/

namespace PLay

section Sides

variable {L : PLay} {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
  {s r : ℕ}
include h ho

/-- The vertices of an output cell are in its set. -/
theorem overt (hs : s < L.N) (hr : r < L.N) {a : (ℚ × ℚ) × ℕ} (ha : a ∈ (L.ocell true s r).verts) :
    qp a.1 ∈ HSet (L.ocell true s r).natRows := by
  rw [PCellG.hSet_toVL (ocell_good h ho hs hr)]
  exact (PCellG.toVL _).mem_set ha

/-- The right side of an output cell contains `[r + 3/10, r + 7/10]`. -/
theorem oR_mem (hs : s < L.N) (hr : r < L.N) {y : ℚ} (h0 : (r : ℚ) + 3 / 10 ≤ y)
    (h1 : y ≤ r + 7 / 10) : qp ((L.ocell true s r).xR, y) ∈ HSet (L.ocell true s r).natRows := by
  rw [PCellG.hSet_toVL (ocell_good h ho hs hr)]
  exact PCellG.pt_right _ (by linarith [or0 h ho hr (out := true) (s := s)])
    (by linarith [or1 h ho hr (out := true) (s := s)])

/-- The left side of an output cell contains `[r + 3/10, r + 7/10]`. -/
theorem oL_mem (hs : s < L.N) (hr : r < L.N) {y : ℚ} (h0 : (r : ℚ) + 3 / 10 ≤ y)
    (h1 : y ≤ r + 7 / 10) : qp ((L.ocell true s r).xL, y) ∈ HSet (L.ocell true s r).natRows := by
  rw [PCellG.hSet_toVL (ocell_good h ho hs hr)]
  exact PCellG.pt_left _ (by linarith [ol1 h ho hr (out := true) (s := s)])
    (by linarith [ol0 h ho hr (out := true) (s := s)])

/-- The bottom side of an output cell contains `[s + 1/10, s + 9/10]`. -/
theorem oB_mem (hs : s < L.N) (hr : r < L.N) {x : ℚ} (h0 : (s : ℚ) + 1 / 10 ≤ x)
    (h1 : x ≤ s + 9 / 10) : qp (x, (L.ocell true s r).yB) ∈ HSet (L.ocell true s r).natRows := by
  rw [PCellG.hSet_toVL (ocell_good h ho hs hr)]
  exact PCellG.pt_bot _ (by linarith [ob0 h ho hs hr (out := true)])
    (by linarith [ob1 h ho hs (out := true) (r := r)])

/-- Below the top row, the top side of a cell ends right of `s + 9/10`. -/
theorem t0_in (hs : s < L.N) (hr : r + 1 < L.N) : (s : ℚ) + 9 / 10 ≤ (L.ocell true s r).t0 := by
  unfold PCellG.t0
  rcases L.one (out := true) (s := s) (r := r) with hE | ⟨h1, h2, hE⟩ | ⟨i, h1, hi, hE⟩ |
    ⟨c, h1, h2, hc, hE⟩ <;>
    rw [hE] <;> simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
  · linarith [(oxR h ho hs (out := true) (r := r)).1]
  · have := h.nearXq (r + 1) (s := s + 1) (by omega)
    push_cast at this
    obtain ⟨-, d1⟩ := odel_div h ho (out := true) (r := r + 1) (s := s + 1) (by omega) h1
      (by omega) h2
    have hp := (opc_bd h ho (out := true)).2
    linarith [this.2]
  · obtain ⟨-, a2, -⟩ := ancR_bd h ho (out := true) i
    have e : (L.N : ℚ) = s + 1 := by rw [← h1]; push_cast; ring
    rw [e]; linarith
  · omega

/-- Below the top row, the top side of a cell starts left of `s + 1/10`. -/
theorem t1_in (hs : s < L.N) (hr : r + 1 < L.N) : (L.ocell true s r).t1 ≤ s + 1 / 10 := by
  unfold PCellG.t1
  rcases L.onw (out := true) (s := s) (r := r) with hE | ⟨i, h0, hi, hE⟩ |
    ⟨c, h0, h2, hc, hE⟩ <;>
    rw [hE] <;> simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some]
  · linarith [(oxL h ho hs (out := true) (r := r)).2]
  · obtain ⟨-, a2, -⟩ := ancL_bd h ho (out := true) i
    have : (0 : ℚ) ≤ s := by positivity
    linarith
  · omega

omit h ho in
theorem roof_none (hr : r + 1 < L.N) : (L.ocell true s r).roof = none :=
  (L.oroof (out := true) (s := s) (r := r)).resolve_right fun ⟨_, _, h1, _⟩ => by omega

/-- Below the top row, the top side of a cell contains `[s + 1/10, s + 9/10]`. -/
theorem oT_mem (hs : s < L.N) (hr : r + 1 < L.N) {x : ℚ} (h0 : (s : ℚ) + 1 / 10 ≤ x)
    (h1 : x ≤ s + 9 / 10) : qp (x, (L.ocell true s r).yT) ∈ HSet (L.ocell true s r).natRows := by
  rw [PCellG.hSet_toVL (ocell_good h ho hs (by omega))]
  exact PCellG.pt_top _ (roof_none hr) (slant_none (by omega))
    (by linarith [t1_in h ho hs hr]) (by linarith [t0_in h ho hs hr])

end Sides

/-- The smallness `2400 δt < δ` bounds `120 δt` by every margin `e ≥ 1/160`. -/
theorem sm_of {η ρ M gm δ wm κ : ℚ} {L : PLay} (h : L.OK η ρ M gm δ wm κ) {δt : ℝ}
    (hsA : 2400 * δt < δ) {e : ℚ} (he : 1 / 160 ≤ e) : 120 * δt < e := by
  have h1 := qle h.δ8
  have h2 := qle he
  push_cast at h1 h2
  linarith

end PLay

/-! ## The placement -/

/-- **A placement of the output of the upper pocket** by translations `T` bounded by `δt`, with
pairwise disjoint interiors, and disjoint from the left frame `frameK w N`, which is not moved. -/
structure PPlace (L : PLay) (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    (w δt : ℝ) where
  T : PPc L.pt → P
  small : ∀ j i, |T j i| ≤ δt
  disj : ∀ j j', j ≠ j' → Disjoint (interior (Shift (L.oset hP tall hr hr0 j) (T j)))
    (interior (Shift (L.oset hP tall hr hr0 j') (T j')))
  frame : ∀ j, Disjoint (interior (HSet (frameK w L.N)))
    (interior (Shift (L.oset hP tall hr hr0 j) (T j)))

namespace PPlace

variable {L : PLay} {hP : L.POK} {tall : Fin L.nB → Fin 2 → Bool} {hr : ℚ} {hr0 : 0 < hr}
  {w δt : ℝ} (Q : PPlace L hP tall hr hr0 w δt)

/-- The horizontal translation of the cell `(s, r)` (`0` outside the grid). -/
def X (s r : ℕ) : ℝ := if h : s < L.N ∧ r < L.N then Q.T (L.pcell h.1 h.2) 0 else 0

/-- The vertical translation of the cell `(s, r)` (`0` outside the grid). -/
def Y (s r : ℕ) : ℝ := if h : s < L.N ∧ r < L.N then Q.T (L.pcell h.1 h.2) 1 else 0

theorem X_eq {s r : ℕ} (hs : s < L.N) (hr' : r < L.N) : Q.X s r = Q.T (L.pcell hs hr') 0 := by
  unfold X; rw [dif_pos ⟨hs, hr'⟩]

theorem Y_eq {s r : ℕ} (hs : s < L.N) (hr' : r < L.N) : Q.Y s r = Q.T (L.pcell hs hr') 1 := by
  unfold Y; rw [dif_pos ⟨hs, hr'⟩]

include Q in
/-- The bound of the translations is nonnegative. -/
theorem δt0 : 0 ≤ δt := (abs_nonneg _).trans (Q.small .fLow 0)

include Q in
theorem zero_small : ∀ c, |(0 : P) c| ≤ δt := fun c => by
  rw [Pi.zero_apply, abs_zero]; exact Q.δt0

/-- The frame disjointness with the frame written as translated by `0`. -/
theorem frame' (j : PPc L.pt) : Disjoint (interior (Shift (HSet (frameK w L.N)) 0))
    (interior (Shift (L.oset hP tall hr hr0 j) (Q.T j))) := by
  rw [shift_zero]; exact Q.frame j

/-! ## The seams of the grid -/

section Grid

variable {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
include h ho

/-- **Rows** (`PIneqs.row`): the cells `(s, r)` and `(s + 1, r)` share the seam `x = Xq r (s+1)`. -/
theorem row (hsA : 2400 * δt < δ) {s r : ℕ} (hs : s + 1 < L.N) (hr' : r < L.N) :
    Q.X s r ≤ Q.X (s + 1) r := by
  have hsN : s < L.N := by omega
  rw [Q.X_eq hsN hr', Q.X_eq hs hr']
  have hd := Q.disj _ _ (PLay.pcell_ne (hs := hsN) (hr := hr') (hs' := hs) (hr' := hr')
    (Or.inl (by omega)))
  rw [PLay.oset_pcell, PLay.oset_pcell] at hd
  have hx1 : (L.ocell true s r).xR = L.Xq r (s + 1) := PLay.xR_of (fun hc => by omega)
  have hx2 : (L.ocell true (s + 1) r).xL = L.Xq r (s + 1) := PLay.xL_of (fun hc => by omega)
  have a1 := PLay.oxL h ho (out := true) (s := s) (r := r) hsN
  have a2 := PLay.oxR h ho (out := true) (s := s + 1) (r := r) hs
  have g := h.nearXq r (s := s + 1) hs.le
  push_cast at a2 g
  refine vseam (convex_hSet _) (convex_hSet _) (x := L.Xq r (s + 1)) (y := (r : ℚ) + 3 / 10)
    (xa := (L.ocell true s r).xL) (ya := (r : ℚ) + 1 / 2) (xb := (L.ocell true (s + 1) r).xR)
    (yb := (r : ℚ) + 1 / 2) (e := 1 / 2) ?_ ?_
    (PLay.oL_mem h ho hsN hr' (by linarith) (by linarith)) ?_ ?_
    (PLay.oR_mem h ho hs hr' (by linarith) (by linarith))
    (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (Q.small _) (Q.small _) (PLay.sm_of h hsA (by norm_num)) hd
  · rw [← hx1]; exact PLay.oR_mem h ho hsN hr' le_rfl (by linarith)
  · rw [← hx1]; exact PLay.oR_mem h ho hsN hr' (by linarith) (by linarith)
  · rw [← hx2]; exact PLay.oL_mem h ho hs hr' le_rfl (by linarith)
  · rw [← hx2]; exact PLay.oL_mem h ho hs hr' (by linarith) (by linarith)

/-- **Columns** (`PIneqs.col`): the cells `(s, r)` and `(s, r + 1)` share the seam
`y = Yq (r+1) s`. -/
theorem col (hsA : 2400 * δt < δ) {s r : ℕ} (hs : s < L.N) (hr' : r + 1 < L.N) :
    Q.Y s r ≤ Q.Y s (r + 1) := by
  have hrN : r < L.N := by omega
  rw [Q.Y_eq hs hrN, Q.Y_eq hs hr']
  have hd := Q.disj _ _ (PLay.pcell_ne (hs := hs) (hr := hr') (hs' := hs) (hr' := hrN)
    (Or.inr (by omega)))
  rw [PLay.oset_pcell, PLay.oset_pcell] at hd
  have hy1 : (L.ocell true s (r + 1)).yB = L.Yq (r + 1) s := PLay.yB_of (by omega)
  have hy2 : (L.ocell true s r).yT = L.Yq (r + 1) s := rfl
  have a1 := PLay.oxL h ho (out := true) (s := s) (r := r + 1) hs
  have a2 := PLay.oxL h ho (out := true) (s := s) (r := r) hs
  have g := h.nearYq s (r := r + 1) hr'.le
  push_cast at g
  refine hseam (convex_hSet _) (convex_hSet _) (x := (s : ℚ) + 3 / 10) (ya := (r : ℚ) + 3 / 2)
    (xa := (L.ocell true s (r + 1)).xL) (xb := (L.ocell true s r).xL) (yb := (r : ℚ) + 1 / 2)
    (y := L.Yq (r + 1) s) (e := 1 / 4) ?_ ?_
    (PLay.oL_mem h ho hs hr' (by push_cast; linarith) (by push_cast; linarith)) ?_ ?_
    (PLay.oL_mem h ho hs hrN (by linarith) (by linarith))
    (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (Q.small _) (Q.small _) (PLay.sm_of h hsA (by norm_num)) hd
  · rw [← hy1]; exact PLay.oB_mem h ho hs hr' (by linarith) (by linarith)
  · rw [← hy1]; exact PLay.oB_mem h ho hs hr' (by linarith) (by linarith)
  · rw [← hy2]; exact PLay.oT_mem h ho hs hr' (by linarith) (by linarith)
  · rw [← hy2]; exact PLay.oT_mem h ho hs hr' (by linarith) (by linarith)

/-- **The left wall** (`PIneqs.wl`): the cell `(0, r)` of an unpaired row touches the right side
`x = 0` of the frame. -/
theorem wl (hw : 7 * (L.N : ℝ) ≤ w) (hsA : 2400 * δt < δ) {r : ℕ} (hr' : r < L.N)
    (hp : L.paired r = false) : 0 ≤ Q.X 0 r := by
  have h0N : 0 < L.N := by omega
  rw [Q.X_eq h0N hr']
  have hd := Q.frame' (L.pcell h0N hr')
  rw [PLay.oset_pcell] at hd
  have hx : (L.ocell true 0 r).xL = 0 := by
    rw [PLay.xL_of (fun hc => by rw [hp] at hc; exact Bool.false_ne_true hc.1), PLay.Xq_zero]
  have a2 := PLay.oxR h ho (out := true) (s := 0) (r := r) h0N
  push_cast at a2
  have hN : (1 : ℝ) ≤ L.N := by exact_mod_cast h0N
  have hrN : (r : ℝ) + 1 ≤ L.N := by exact_mod_cast hr'
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have key := vseam (convex_hSet _) (convex_hSet _) (x := 0) (y := (r : ℚ) + 3 / 10)
    (xa := -1 / 2) (ya := (r : ℚ) + 1 / 2) (yb := (r : ℚ) + 1 / 2) (e := 1 / 2)
    (mem_frameK_box hN hw (by simp) (by simp) (by simp; linarith) (by simp; linarith))
    (mem_frameK_box hN hw (by simp) (by simp) (by simp; linarith) (by simp; linarith))
    (mem_frameK_box hN hw (by simp; norm_num) (by simp; norm_num) (by simp; linarith)
      (by simp; linarith))
    (by rw [← hx]; exact PLay.oL_mem h ho h0N hr' le_rfl (by linarith))
    (by rw [← hx]; exact PLay.oL_mem h ho h0N hr' (by linarith) (by linarith))
    (PLay.oR_mem h ho h0N hr' (by linarith) (by linarith))
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    Q.zero_small (Q.small _) (PLay.sm_of h hsA (by norm_num)) hd
  simpa using key

/-- **The right filler** (`PIneqs.wr`): the cell `(N - 1, r)` of an unpaired row touches the left
side `x = N` of the right filler. -/
theorem wr (hsA : 2400 * δt < δ) {r : ℕ} (hr' : r < L.N) (hp : L.paired r = false) :
    Q.X (L.N - 1) r ≤ Q.T .fRight 0 := by
  have h0N : 0 < L.N := by omega
  have hsN : L.N - 1 < L.N := by omega
  rw [Q.X_eq hsN hr']
  have hd := Q.disj (L.pcell hsN hr') .fRight (by intro e; cases e)
  rw [PLay.oset_pcell, PLay.oset_fRight] at hd
  have hx : (L.ocell true (L.N - 1) r).xR = L.N := by
    rw [PLay.xR_of (fun hc => by rw [hp] at hc; exact Bool.false_ne_true hc.1),
      Nat.sub_add_cancel h0N, PLay.Xq_N]
  have a1 := PLay.oxL h ho (out := true) (s := L.N - 1) (r := r) hsN
  have hc : ((L.N - 1 : ℕ) : ℚ) = L.N - 1 := by rw [Nat.cast_sub h0N]; simp
  rw [hc] at a1
  have hrN : (r : ℝ) + 1 ≤ L.N := by exact_mod_cast hr'
  have hrp : (0 : ℝ) ≤ r := by positivity
  refine vseam (convex_hSet _) (VL.convex _) (x := L.N) (y := (r : ℚ) + 3 / 10)
    (ya := (r : ℚ) + 1 / 2) (xb := (L.N : ℚ) + 1 / 5) (yb := (r : ℚ) + 1 / 2) (e := 1 / 5)
    (by rw [← hx]; exact PLay.oR_mem h ho hsN hr' le_rfl (by linarith))
    (by rw [← hx]; exact PLay.oR_mem h ho hsN hr' (by linarith) (by linarith))
    (PLay.oL_mem h ho hsN hr' (by linarith) (by linarith))
    (PLay.mem_fRightO hP hr hr0 (by simp) (by simp; linarith) (by simp; linarith))
    (PLay.mem_fRightO hP hr hr0 (by simp) (by simp; linarith) (by simp; linarith))
    (PLay.mem_fRightO hP hr hr0 (by simp) (by simp; linarith) (by simp; linarith))
    (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (Q.small _) (Q.small _) (PLay.sm_of h hsA (by norm_num)) hd

end Grid

/-! ## The designated diagonals -/

section Diag

variable {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
include h ho

/-- **A designated diagonal** (`PIneqs.diag`) at the junction `(r + 1, s + 1)`: the short edge of
slope `-λ` from `(Xq (r+1) (s+1), Yq (r+1) s)` to `(Xq r (s+1), Yq (r+1) (s+1))` is shared by the
lower left cell `(s, r)` and the upper right cell `(s + 1, r + 1)` (not recessed, `odel = 0`). -/
theorem diag (hsJ : 120 * δt < wm) {s r : ℕ} (hs : s + 1 < L.N) (hr' : r + 1 < L.N)
    (hdes : L.des (r + 1) (s + 1) = true) :
    (L.lam (r + 1) (s + 1) : ℝ) * Q.X s r + Q.Y s r ≤
      (L.lam (r + 1) (s + 1) : ℝ) * Q.X (s + 1) (r + 1) + Q.Y (s + 1) (r + 1) := by
  have hsN : s < L.N := by omega
  have hrN : r < L.N := by omega
  rw [Q.X_eq hsN hrN, Q.Y_eq hsN hrN, Q.X_eq hs hr', Q.Y_eq hs hr']
  have hd := Q.disj _ _ (PLay.pcell_ne (hs := hs) (hr := hr') (hs' := hsN) (hr' := hrN)
    (Or.inl (by omega)))
  rw [PLay.oset_pcell, PLay.oset_pcell] at hd
  have hz : L.odel true (r + 1) (s + 1) = 0 := by simp [PLay.odel, hdes]
  obtain ⟨hl0, -, hl1⟩ := h.jn (r := r + 1) (s := s + 1) (by omega) hr' (by omega) hs
  have eX := PLay.OK.runX (L := L) (r := r + 1) (s := s + 1) (by omega) hr' (by omega) hs
  have eY := PLay.OK.runY (L := L) (r := r + 1) (s := s + 1) (by omega) hr' (by omega) hs
  simp only [Nat.add_sub_cancel] at eX eY
  have hAxL : (L.ocell true (s + 1) (r + 1)).xL = L.Xq (r + 1) (s + 1) :=
    PLay.xL_of (fun hc => by omega)
  have hAyB : (L.ocell true (s + 1) (r + 1)).yB = L.Yq (r + 1) (s + 1) := PLay.yB_of (by omega)
  have hBxR : (L.ocell true s r).xR = L.Xq r (s + 1) := PLay.xR_of (fun hc => by omega)
  have hByT : (L.ocell true s r).yT = L.Yq (r + 1) s := rfl
  have hAsw : (L.ocell true (s + 1) (r + 1)).sw = some (L.Xq r (s + 1), L.Yq (r + 1) s) := by
    rw [PLay.sw_jn (by omega) (by omega), hz]; simp
  have hBne : (L.ocell true s r).ne = some (L.Yq (r + 1) (s + 1), L.Xq (r + 1) (s + 1)) := by
    rw [PLay.ne_jn hr' hs, hz]; simp
  have hroof : (L.ocell true s r).roof = none := PLay.roof_none hr'
  have hsl : (L.ocell true s r).slant = none := PLay.slant_none (by omega)
  have hAb0 : (L.ocell true (s + 1) (r + 1)).b0 = L.Xq r (s + 1) := by
    simp only [PCellG.b0, hAsw, Option.map_some, Option.getD_some]
  have hAl1 : (L.ocell true (s + 1) (r + 1)).l1 = L.Yq (r + 1) s := by
    simp only [PCellG.l1, hAsw, Option.map_some, Option.getD_some]
  have hBr1 : (L.ocell true s r).r1 = L.Yq (r + 1) (s + 1) := by
    simp only [PCellG.r1, hsl, hBne, Option.map_some, Option.getD_some]
  have hBt0 : (L.ocell true s r).t0 = L.Xq (r + 1) (s + 1) := by
    simp only [PCellG.t0, hBne, Option.map_some, Option.getD_some]
  -- the shared edge
  have h1A : qp (L.Xq (r + 1) (s + 1), L.Yq (r + 1) s) ∈
      HSet (L.ocell true (s + 1) (r + 1)).natRows := by
    have := PLay.overt h ho hs hr' (PCellG.l0_mem (L.ocell true (s + 1) (r + 1)))
    rwa [hAxL, hAl1] at this
  have h2A : qp (L.Xq r (s + 1), L.Yq (r + 1) (s + 1)) ∈
      HSet (L.ocell true (s + 1) (r + 1)).natRows := by
    have := PLay.overt h ho hs hr' (PCellG.b0_mem (L.ocell true (s + 1) (r + 1)))
    rwa [hAb0, hAyB] at this
  have h1B : qp (L.Xq (r + 1) (s + 1), L.Yq (r + 1) s) ∈ HSet (L.ocell true s r).natRows := by
    have := PLay.overt h ho hsN hrN (PCellG.t0_mem hroof hsl)
    rwa [hBt0, hByT] at this
  have h2B : qp (L.Xq r (s + 1), L.Yq (r + 1) (s + 1)) ∈ HSet (L.ocell true s r).natRows := by
    obtain ⟨k, hk⟩ := PCellG.r1_mem (PLay.ocell_good h ho hsN hrN (out := true))
    have := PLay.overt h ho hsN hrN hk
    rwa [hBxR, hBr1] at this
  -- the points off the edge
  have h3A : qp ((L.ocell true (s + 1) (r + 1)).xR, (r : ℚ) + 3 / 2) ∈
      HSet (L.ocell true (s + 1) (r + 1)).natRows :=
    PLay.oR_mem h ho hs hr' (by push_cast; linarith) (by push_cast; linarith)
  have h3B : qp ((L.ocell true s r).xL, (r : ℚ) + 1 / 2) ∈ HSet (L.ocell true s r).natRows :=
    PLay.oL_mem h ho hsN hrN (by linarith) (by linarith)
  obtain ⟨xa1, xa2⟩ := PLay.oxR h ho (out := true) (s := s + 1) (r := r + 1) hs
  obtain ⟨xb1, xb2⟩ := PLay.oxL h ho (out := true) (s := s) (r := r) hsN
  push_cast at xa1 xa2
  have x1 := h.nearXq (r + 1) (s := s + 1) hs.le
  have x2 := h.nearXq r (s := s + 1) hs.le
  have y1 := h.nearYq s (r := r + 1) hr'.le
  have y2 := h.nearYq (s + 1) (r := r + 1) hr'.le
  push_cast at x1 x2 y1 y2
  obtain ⟨x1a, x1b⟩ := x1
  obtain ⟨x2a, x2b⟩ := x2
  obtain ⟨y1a, y1b⟩ := y1
  obtain ⟨y2a, y2b⟩ := y2
  have ha1 : |(L.ocell true (s + 1) (r + 1)).xR - L.Xq (r + 1) (s + 1)| ≤ 2 ∧
      |(r : ℚ) + 3 / 2 - L.Yq (r + 1) s| ≤ 2 :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have ha2 : |(L.ocell true (s + 1) (r + 1)).xR - L.Xq r (s + 1)| ≤ 2 ∧
      |(r : ℚ) + 3 / 2 - L.Yq (r + 1) (s + 1)| ≤ 2 :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hb1 : |(L.ocell true s r).xL - L.Xq (r + 1) (s + 1)| ≤ 2 ∧
      |(r : ℚ) + 1 / 2 - L.Yq (r + 1) s| ≤ 2 :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hb2 : |(L.ocell true s r).xL - L.Xq r (s + 1)| ≤ 2 ∧
      |(r : ℚ) + 1 / 2 - L.Yq (r + 1) (s + 1)| ≤ 2 :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hwl : wm ≤ L.l (r + 1) (s + 1) := (h.l (r + 1) (s + 1) ⟨by omega, hr', by omega, hs⟩).1
  generalize L.l (r + 1) (s + 1) = l at eX eY hl0 hwl
  generalize L.lam (r + 1) (s + 1) = lam at eY hl1 ⊢
  have eY' : L.Yq (r + 1) (s + 1) - L.Yq (r + 1) s = -(lam * l) := by linarith only [eY]
  have hl0' : 0 ≤ l := hl0.le
  have hlam0 : 0 ≤ lam := by linarith only [hl1]
  have hDa : 4 * (l / 20) * 2 ≤ (L.Xq r (s + 1) - L.Xq (r + 1) (s + 1)) *
      ((r : ℚ) + 3 / 2 - L.Yq (r + 1) s) - (L.Yq (r + 1) (s + 1) - L.Yq (r + 1) s) *
      ((L.ocell true (s + 1) (r + 1)).xR - L.Xq (r + 1) (s + 1)) := by
    rw [eX, eY']
    have e1 : 0 ≤ (L.ocell true (s + 1) (r + 1)).xR - L.Xq (r + 1) (s + 1) := by
      linarith only [xa1, x1a]
    have e3 := mul_nonneg (mul_nonneg hlam0 hl0') e1
    have e4 : l * (1 / 2 - 1 / 100) ≤ l * ((r : ℚ) + 3 / 2 - L.Yq (r + 1) s) :=
      mul_le_mul_of_nonneg_left (by linarith only [y1a]) hl0'
    have e : l * ((r : ℚ) + 3 / 2 - L.Yq (r + 1) s) -
        -(lam * l) * ((L.ocell true (s + 1) (r + 1)).xR - L.Xq (r + 1) (s + 1)) =
        l * ((r : ℚ) + 3 / 2 - L.Yq (r + 1) s) +
        lam * l * ((L.ocell true (s + 1) (r + 1)).xR - L.Xq (r + 1) (s + 1)) := by ring
    rw [e]; linarith only [e3, e4, hl0']
  have hDb : 4 * (l / 20) * 2 ≤ (L.Xq (r + 1) (s + 1) - L.Xq r (s + 1)) *
      ((r : ℚ) + 1 / 2 - L.Yq (r + 1) (s + 1)) - (L.Yq (r + 1) s - L.Yq (r + 1) (s + 1)) *
      ((L.ocell true s r).xL - L.Xq r (s + 1)) := by
    rw [eY, show L.Xq (r + 1) (s + 1) - L.Xq r (s + 1) = -l by linarith only [eX]]
    have e1 : 0 ≤ L.Xq r (s + 1) - (L.ocell true s r).xL := by linarith only [xb2, x2b]
    have e3 := mul_nonneg (mul_nonneg hlam0 hl0') e1
    have e4 : l * (1 / 2 - 1 / 100) ≤ l * (L.Yq (r + 1) (s + 1) - ((r : ℚ) + 1 / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [y2b]) hl0'
    have e : -l * ((r : ℚ) + 1 / 2 - L.Yq (r + 1) (s + 1)) -
        lam * l * ((L.ocell true s r).xL - L.Xq r (s + 1)) =
        l * (L.Yq (r + 1) (s + 1) - ((r : ℚ) + 1 / 2)) +
        lam * l * (L.Xq r (s + 1) - (L.ocell true s r).xL) := by ring
    rw [e]; linarith only [e3, e4, hl0']
  have hδ' : 6 * δt < ((l / 20 : ℚ) : ℝ) := by
    have := PLay.qle hwl
    push_cast at this ⊢
    linarith
  have key := Lay.qedge (M := 2) (r := l / 20) (p1 := (L.Xq (r + 1) (s + 1), L.Yq (r + 1) s))
    (p2 := (L.Xq r (s + 1), L.Yq (r + 1) (s + 1)))
    (a := ((L.ocell true (s + 1) (r + 1)).xR, (r : ℚ) + 3 / 2))
    (b := ((L.ocell true s r).xL, (r : ℚ) + 1 / 2))
    (convex_hSet _) (convex_hSet _) h1A h2A h3A h1B h2B h3B (by norm_num) (by positivity)
    ha1 ha2 hb1 hb2 hDa hDb (Q.small _) (Q.small _) hδ' hd
  rw [eX, eY'] at key
  push_cast at key
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl0
  have : (l : ℝ) * ((lam : ℝ) * Q.T (L.pcell hsN hrN) 0 + Q.T (L.pcell hsN hrN) 1) ≤
      l * ((lam : ℝ) * Q.T (L.pcell hs hr') 0 + Q.T (L.pcell hs hr') 1) := by linarith only [key]
  exact le_of_mul_le_mul_left this hl'

end Diag

/-! ## The anchors against the frame and the right filler -/

/-- The margin of the anchor contacts. -/
theorem sm_anc {δ : ℚ} (hsA : 2400 * δt < δ) {a : ℚ} (ha : δ ≤ a) : 2400 * δt < a := by
  have := PLay.qle ha
  linarith

section Walls

variable {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
include h ho

/-- **A left anchor touches the frame** (`PIneqs.aLw`). -/
theorem aLw (hw : 7 * (L.N : ℝ) ≤ w) (hsA : 2400 * δt < δ) (i : Fin L.nA) :
    0 ≤ Q.T (.ancL i) 0 := by
  have hd := Q.frame' (.ancL i)
  rw [PLay.oset_ancL] at hd
  have hY := h.nearYq 0 (r := L.ar i) (by have := h.arN i; omega)
  have hR3 : (3 : ℚ) ≤ L.ar i := by exact_mod_cast h.ar3 i
  have hRN : (L.ar i : ℚ) + 2 ≤ L.N := by exact_mod_cast h.arN i
  obtain ⟨ha0, ha5, -⟩ := PLay.ancL_bd h ho (out := true) i
  have hN : 1 ≤ L.N := by have := h.N6; omega
  have hm := sm_anc hsA (h.aL i).1
  have := Q.δt0
  have e : L.Yq (L.ar i) 0 - 1 / 5 + 2 / 5 = L.Yq (L.ar i) 0 + 1 / 5 := by ring
  have hv : qp (0, L.Yq (L.ar i) 0 - 1 / 5 + 2 / 5) ∈ (L.ancLV hP i).set := by
    rw [e]
    exact (L.ancLV hP i).mem_set (a := ((0, L.Yq (L.ar i) 0 + 1 / 5), 7)) (by simp [PLay.ancLV_L])
  have key := vseam (convex_hSet _) (VL.convex _) (x := 0) (y := L.Yq (L.ar i) 0 - 1 / 5)
    (xa := -1 / 2) (ya := L.Yq (L.ar i) 0) (xb := L.aL i / 5) (yb := L.Yq (L.ar i) 0)
    (e := L.aL i / 5)
    (qp_frameK hN hw (by norm_num) le_rfl (by linarith) (by linarith))
    (qp_frameK hN hw (by norm_num) le_rfl (by linarith) (by linarith))
    (qp_frameK hN hw (by norm_num) (by norm_num) (by linarith) (by linarith))
    ((L.ancLV hP i).mem_set (a := ((0, L.Yq (L.ar i) 0 - 1 / 5), 2)) (by simp [PLay.ancLV_L]))
    hv
    ((L.ancLV hP i).mem_set (a := ((L.aL i / 5, L.Yq (L.ar i) 0), 4)) (by simp [PLay.ancLV_L]))
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    Q.zero_small (Q.small _) (by push_cast; linarith) hd
  simpa using key

/-- **A right anchor touches the right filler** (`PIneqs.aRw`). -/
theorem aRw (hsA : 2400 * δt < δ) (i : Fin L.nA) : Q.T (.ancR i) 0 ≤ Q.T .fRight 0 := by
  have hd := Q.disj (.ancR i) .fRight (by intro e; cases e)
  rw [PLay.oset_ancR, PLay.oset_fRight] at hd
  have hY := h.nearYq (L.N - 1) (r := L.ar i) (by have := h.arN i; omega)
  have hR3 : (3 : ℚ) ≤ L.ar i := by exact_mod_cast h.ar3 i
  have hRN : (L.ar i : ℚ) + 2 ≤ L.N := by exact_mod_cast h.arN i
  obtain ⟨ha0, ha5, -⟩ := PLay.ancR_bd h ho (out := true) i
  have hm := sm_anc hsA (h.aR i).1
  have := Q.δt0
  have e : L.Yq (L.ar i) (L.N - 1) - 1 / 5 + 2 / 5 = L.Yq (L.ar i) (L.N - 1) + 1 / 5 := by ring
  have hv : qp ((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) - 1 / 5 + 2 / 5) ∈ (L.ancRV hP i).set := by
    rw [e]
    exact (L.ancRV hP i).mem_set (a := (((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) + 1 / 5), 6))
      (by simp [PLay.ancRV_L])
  exact vseam (VL.convex _) (VL.convex _) (x := L.N) (y := L.Yq (L.ar i) (L.N - 1) - 1 / 5)
    (xa := (L.N : ℚ) - L.aR i / 5) (ya := L.Yq (L.ar i) (L.N - 1)) (xb := (L.N : ℚ) + 1 / 5)
    (yb := L.Yq (L.ar i) (L.N - 1)) (e := L.aR i / 5)
    ((L.ancRV hP i).mem_set (a := (((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) - 1 / 5), 3))
      (by simp [PLay.ancRV_L]))
    hv
    ((L.ancRV hP i).mem_set (a := (((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1)), 0))
      (by simp [PLay.ancRV_L]))
    (PLay.qp_fRightO hP hr hr0 le_rfl (by linarith) (by linarith))
    (PLay.qp_fRightO hP hr hr0 le_rfl (by linarith) (by linarith))
    (PLay.qp_fRightO hP hr hr0 (by linarith) (by linarith) (by linarith))
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (Q.small _) (Q.small _) (by push_cast; linarith) hd

end Walls

/-! ## The steep sides of the anchors -/

section Anchors

variable {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
include h ho

/-- **The upper side of a left anchor** (`PIneqs.aLu`): `u + aL v ≤ X(0, R) + aL Y(0, R)` for the
anchor row `R = ar i`. The shared edge runs from `(p, Y + 1/5 - p/aL)` to `(aL/5, Y)`. -/
theorem aLu (hsA : 2400 * δt < δ) (i : Fin L.nA) :
    Q.T (.ancL i) 0 + (L.aL i : ℝ) * Q.T (.ancL i) 1 ≤
      Q.X 0 (L.ar i) + (L.aL i : ℝ) * Q.Y 0 (L.ar i) := by
  have hR3 := h.ar3 i
  have hRN := h.arN i
  have h0N : 0 < L.N := by omega
  have hRN' : L.ar i < L.N := by omega
  rw [Q.X_eq h0N hRN', Q.Y_eq h0N hRN']
  have hd := Q.disj (L.pcell h0N hRN') (.ancL i) (by intro e; cases e)
  rw [PLay.oset_pcell, PLay.oset_ancL] at hd
  have hY := h.nearYq 0 (r := L.ar i) hRN'.le
  obtain ⟨ha0, ha5, hk0, hk1, hτa⟩ := PLay.ancL_bd h ho (out := true) i
  rw [PLay.opc_true] at hk0 hk1 hτa
  have hp0 := ho.p0
  have hsw : (L.ocell true 0 (L.ar i)).sw =
      some (L.aL i / 5, L.Yq (L.ar i) 0 + 1 / 5 - L.p / L.aL i) := by
    rw [PLay.sw_anc h i rfl, PLay.opc_true]
  have hxL : (L.ocell true 0 (L.ar i)).xL = L.p := by
    rw [PLay.xL_pc ⟨(ho.ancP i).2, rfl⟩, PLay.opc_true]
  have hyB : (L.ocell true 0 (L.ar i)).yB = L.Yq (L.ar i) 0 := PLay.yB_of (by omega)
  have hb0 : (L.ocell true 0 (L.ar i)).b0 = L.aL i / 5 := by
    simp only [PCellG.b0, hsw, Option.map_some, Option.getD_some]
  have hl1 : (L.ocell true 0 (L.ar i)).l1 = L.Yq (L.ar i) 0 + 1 / 5 - L.p / L.aL i := by
    simp only [PCellG.l1, hsw, Option.map_some, Option.getD_some]
  obtain ⟨xb1, xb2⟩ := PLay.oxR h ho (out := true) (s := 0) (r := L.ar i) h0N
  push_cast at xb1 xb2
  have h3A : qp ((L.ocell true 0 (L.ar i)).xR, (L.ar i : ℚ) + 1 / 2) ∈
      HSet (L.ocell true 0 (L.ar i)).natRows :=
    PLay.oR_mem h ho h0N hRN' (by linarith) (by linarith)
  have h1A : qp (L.p, L.Yq (L.ar i) 0 + 1 / 5 - L.p / L.aL i) ∈
      HSet (L.ocell true 0 (L.ar i)).natRows := by
    have := PLay.overt h ho h0N hRN' (PCellG.l0_mem (L.ocell true 0 (L.ar i)))
    rwa [hxL, hl1] at this
  have h2A : qp (L.aL i / 5, L.Yq (L.ar i) 0) ∈ HSet (L.ocell true 0 (L.ar i)).natRows := by
    have := PLay.overt h ho h0N hRN' (PCellG.b0_mem (L.ocell true 0 (L.ar i)))
    rwa [hb0, hyB] at this
  have h2B : qp (L.aL i / 5, L.Yq (L.ar i) 0) ∈ (L.ancLV hP i).set :=
    (L.ancLV hP i).mem_set (a := ((L.aL i / 5, L.Yq (L.ar i) 0), 4)) (by simp [PLay.ancLV_L])
  have h3B : qp (0, L.Yq (L.ar i) 0 - 1 / 5) ∈ (L.ancLV hP i).set :=
    (L.ancLV hP i).mem_set (a := ((0, L.Yq (L.ar i) 0 - 1 / 5), 2)) (by simp [PLay.ancLV_L])
  have h1B : qp (L.p, L.Yq (L.ar i) 0 + 1 / 5 - L.p / L.aL i) ∈ (L.ancLV hP i).set := by
    have := (L.ancLV hP i).mem_lerp (a := ((L.aL i / 5, L.Yq (L.ar i) 0), 4))
      (b := ((0, L.Yq (L.ar i) 0 + 1 / 5), 7)) (by simp [PLay.ancLV_L]) (by simp [PLay.ancLV_L])
      (θ := 1 - 5 * L.p / L.aL i) (by rw [sub_nonneg, div_le_one ha0]; linarith)
      (by rw [sub_le_self_iff]; positivity)
    convert this using 2
    simp only
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  have hka : L.p = L.p / L.aL i * L.aL i := by field_simp
  generalize L.p / L.aL i = k at hk0 hk1 hka h1A h1B
  generalize L.Yq (L.ar i) 0 = Y at hY h1A h2A h1B h2B h3B
  generalize hτ : L.p = τ at hka h1A h1B hτa hp0
  have hkk : 0 < 1 / 5 - k := by linarith
  have hDa : 4 * (L.aL i / 400) * 2 ≤ (L.aL i / 5 - τ) * ((L.ar i : ℚ) + 1 / 2 -
      (Y + 1 / 5 - k)) - (Y - (Y + 1 / 5 - k)) * ((L.ocell true 0 (L.ar i)).xR - τ) := by
    have e1 : L.aL i / 5 - τ = L.aL i * (1 / 5 - k) := by rw [hka]; ring
    have e2 : (Y - (Y + 1 / 5 - k)) * ((L.ocell true 0 (L.ar i)).xR - τ) =
        -((1 / 5 - k) * ((L.ocell true 0 (L.ar i)).xR - τ)) := by ring
    rw [e1, e2]
    have h1 : 0 ≤ L.aL i * (1 / 5 - k) * ((L.ar i : ℚ) + 1 / 2 - (Y + 1 / 5 - k)) :=
      mul_nonneg (mul_nonneg ha0.le hkk.le) (by linarith)
    have h2 : (1 / 5 - 1 / 500) * (1 / 2) ≤ (1 / 5 - k) * ((L.ocell true 0 (L.ar i)).xR - τ) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) hkk.le
    linarith only [h1, h2, ha5]
  have hDb : 4 * (L.aL i / 400) * 2 ≤ (τ - L.aL i / 5) * (Y - 1 / 5 - Y) -
      (Y + 1 / 5 - k - Y) * (0 - L.aL i / 5) := by
    rw [hka]
    have : 0 ≤ L.aL i * ((1 / 5 - k) - 1 / 20) := mul_nonneg ha0.le (by linarith)
    linarith only [this]
  have hδ' : 6 * δt < ((L.aL i / 400 : ℚ) : ℝ) := by
    have := sm_anc hsA (h.aL i).1
    push_cast; linarith
  have key := Lay.qedge (M := 2) (r := L.aL i / 400) (p1 := (τ, Y + 1 / 5 - k))
    (p2 := (L.aL i / 5, Y)) (a := ((L.ocell true 0 (L.ar i)).xR, (L.ar i : ℚ) + 1 / 2))
    (b := (0, Y - 1 / 5)) (convex_hSet _) (VL.convex _) h1A h2A h3A h1B h2B h3B
    (by norm_num) (by positivity)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    hDa hDb (Q.small _) (Q.small _) hδ' hd
  have e1 : Y - (Y + 1 / 5 - k) = -(1 / 5 - k) := by ring
  have e2 : L.aL i / 5 - τ = L.aL i * (1 / 5 - k) := by rw [hka]; ring
  simp only [e1, e2] at key
  push_cast at key
  have hk' : (0 : ℝ) < 1 / 5 - k := by
    have := (Rat.cast_lt (K := ℝ)).2 hkk; push_cast at this; linarith
  have : ((1 : ℝ) / 5 - k) * (Q.T (.ancL i) 0 + (L.aL i : ℝ) * Q.T (.ancL i) 1) ≤
      (1 / 5 - k) * (Q.T (L.pcell h0N hRN') 0 + (L.aL i : ℝ) * Q.T (L.pcell h0N hRN') 1) := by
    linarith only [key]
  exact le_of_mul_le_mul_left this hk'

/-- **The lower side of a left anchor** (`PIneqs.aLl`): `u - aL v ≤ X(0, R-1) - aL Y(0, R-1)` for
the anchor row `R = ar i`. The shared edge runs from `(aL/5, Y)` to `(p, Y - 1/5 + p/aL)`. -/
theorem aLl (hsA : 2400 * δt < δ) (i : Fin L.nA) :
    Q.T (.ancL i) 0 - (L.aL i : ℝ) * Q.T (.ancL i) 1 ≤
      Q.X 0 (L.ar i - 1) - (L.aL i : ℝ) * Q.Y 0 (L.ar i - 1) := by
  have hR3 := h.ar3 i
  have hRN := h.arN i
  have h0N : 0 < L.N := by omega
  have hRN' : L.ar i - 1 < L.N := by omega
  have hR1 : L.ar i - 1 + 1 = L.ar i := by omega
  rw [Q.X_eq h0N hRN', Q.Y_eq h0N hRN']
  have hd := Q.disj (L.pcell h0N hRN') (.ancL i) (by intro e; cases e)
  rw [PLay.oset_pcell, PLay.oset_ancL] at hd
  have hY := h.nearYq 0 (r := L.ar i) (by omega)
  obtain ⟨ha0, ha5, hk0, hk1, hτa⟩ := PLay.ancL_bd h ho (out := true) i
  rw [PLay.opc_true] at hk0 hk1 hτa
  have hp0 := ho.p0
  have hg := PLay.ocell_good h ho (out := true) h0N hRN'
  have hnw : (L.ocell true 0 (L.ar i - 1)).nw =
      some (L.aL i / 5, L.Yq (L.ar i) 0 - 1 / 5 + L.p / L.aL i) := by
    rw [PLay.nw_anc h i hR1.symm, PLay.opc_true, hR1]
  have hxL : (L.ocell true 0 (L.ar i - 1)).xL = L.p := by
    rw [PLay.xL_pc ⟨(ho.ancP i).1, rfl⟩, PLay.opc_true]
  have hyT : (L.ocell true 0 (L.ar i - 1)).yT = L.Yq (L.ar i) 0 := by rw [PLay.ocell_yT, hR1]
  have hroof : (L.ocell true 0 (L.ar i - 1)).roof = none := PLay.roof_none (by omega)
  have hsl : (L.ocell true 0 (L.ar i - 1)).slant = none := PLay.slant_none (by omega)
  have ht1 : (L.ocell true 0 (L.ar i - 1)).t1 = L.aL i / 5 := by
    simp only [PCellG.t1, hnw, Option.map_some, Option.getD_some]
  have hl0 : (L.ocell true 0 (L.ar i - 1)).l0 = L.Yq (L.ar i) 0 - 1 / 5 + L.p / L.aL i := by
    simp only [PCellG.l0, hsl, hnw, Option.map_some, Option.getD_some]
  obtain ⟨xb1, xb2⟩ := PLay.oxR h ho (out := true) (s := 0) (r := L.ar i - 1) h0N
  push_cast at xb1 xb2
  have hRc : ((L.ar i - 1 : ℕ) : ℚ) = L.ar i - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h3A : qp ((L.ocell true 0 (L.ar i - 1)).xR, (L.ar i : ℚ) - 1 / 2) ∈
      HSet (L.ocell true 0 (L.ar i - 1)).natRows :=
    PLay.oR_mem h ho h0N hRN' (by rw [hRc]; linarith) (by rw [hRc]; linarith)
  have h1A : qp (L.aL i / 5, L.Yq (L.ar i) 0) ∈ HSet (L.ocell true 0 (L.ar i - 1)).natRows := by
    obtain ⟨c, hc⟩ := PCellG.t1_mem hroof hsl
    have := PLay.overt h ho h0N hRN' hc
    rwa [ht1, hyT] at this
  have h2A : qp (L.p, L.Yq (L.ar i) 0 - 1 / 5 + L.p / L.aL i) ∈
      HSet (L.ocell true 0 (L.ar i - 1)).natRows := by
    have := PLay.overt h ho h0N hRN' (PCellG.l0_top_mem hg)
    rwa [hxL, hl0] at this
  have h1B : qp (L.aL i / 5, L.Yq (L.ar i) 0) ∈ (L.ancLV hP i).set :=
    (L.ancLV hP i).mem_set (a := ((L.aL i / 5, L.Yq (L.ar i) 0), 4)) (by simp [PLay.ancLV_L])
  have h3B : qp (0, L.Yq (L.ar i) 0 + 1 / 5) ∈ (L.ancLV hP i).set :=
    (L.ancLV hP i).mem_set (a := ((0, L.Yq (L.ar i) 0 + 1 / 5), 7)) (by simp [PLay.ancLV_L])
  have h2B : qp (L.p, L.Yq (L.ar i) 0 - 1 / 5 + L.p / L.aL i) ∈ (L.ancLV hP i).set := by
    have := (L.ancLV hP i).mem_lerp (a := ((0, L.Yq (L.ar i) 0 - 1 / 5), 2))
      (b := ((L.aL i / 5, L.Yq (L.ar i) 0), 4)) (by simp [PLay.ancLV_L]) (by simp [PLay.ancLV_L])
      (θ := 5 * L.p / L.aL i) (by positivity) (by rw [div_le_one ha0]; linarith)
    convert this using 2
    simp only
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  have hka : L.p = L.p / L.aL i * L.aL i := by field_simp
  generalize L.p / L.aL i = k at hk0 hk1 hka h2A h2B
  generalize L.Yq (L.ar i) 0 = Y at hY h1A h2A h1B h2B h3B
  generalize hτ : L.p = τ at hka h2A h2B hτa hp0
  have hkk : 0 < 1 / 5 - k := by linarith
  have hDa : 4 * (L.aL i / 400) * 2 ≤ (τ - L.aL i / 5) * ((L.ar i : ℚ) - 1 / 2 - Y) -
      (Y - 1 / 5 + k - Y) * ((L.ocell true 0 (L.ar i - 1)).xR - L.aL i / 5) := by
    have e : (τ - L.aL i / 5) * ((L.ar i : ℚ) - 1 / 2 - Y) -
        (Y - 1 / 5 + k - Y) * ((L.ocell true 0 (L.ar i - 1)).xR - L.aL i / 5) =
        L.aL i * (1 / 5 - k) * (Y - ((L.ar i : ℚ) - 1 / 2)) +
        (1 / 5 - k) * ((L.ocell true 0 (L.ar i - 1)).xR - L.aL i / 5) := by rw [hka]; ring
    rw [e]
    have h1 : 0 ≤ L.aL i * (1 / 5 - k) * (Y - ((L.ar i : ℚ) - 1 / 2)) :=
      mul_nonneg (mul_nonneg ha0.le hkk.le) (by linarith)
    have h2 : (1 / 5 - 1 / 500) * (1 / 2) ≤
        (1 / 5 - k) * ((L.ocell true 0 (L.ar i - 1)).xR - L.aL i / 5) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) hkk.le
    linarith only [h1, h2, ha5]
  have hDb : 4 * (L.aL i / 400) * 2 ≤ (L.aL i / 5 - τ) * (Y + 1 / 5 - (Y - 1 / 5 + k)) -
      (Y - (Y - 1 / 5 + k)) * (0 - τ) := by
    have e : (L.aL i / 5 - τ) * (Y + 1 / 5 - (Y - 1 / 5 + k)) - (Y - (Y - 1 / 5 + k)) * (0 - τ) =
        2 / 5 * (L.aL i * (1 / 5 - k)) := by rw [hka]; ring
    rw [e]
    have : 0 ≤ L.aL i * ((1 / 5 - k) - 1 / 20) := mul_nonneg ha0.le (by linarith)
    linarith only [this]
  have hδ' : 6 * δt < ((L.aL i / 400 : ℚ) : ℝ) := by
    have := sm_anc hsA (h.aL i).1
    push_cast; linarith
  have key := Lay.qedge (M := 2) (r := L.aL i / 400) (p1 := (L.aL i / 5, Y))
    (p2 := (τ, Y - 1 / 5 + k)) (a := ((L.ocell true 0 (L.ar i - 1)).xR, (L.ar i : ℚ) - 1 / 2))
    (b := (0, Y + 1 / 5)) (convex_hSet _) (VL.convex _) h1A h2A h3A h1B h2B h3B
    (by norm_num) (by positivity)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    hDa hDb (Q.small _) (Q.small _) hδ' hd
  have e1 : Y - 1 / 5 + k - Y = -(1 / 5 - k) := by ring
  have e2 : τ - L.aL i / 5 = -(L.aL i * (1 / 5 - k)) := by rw [hka]; ring
  simp only [e1, e2] at key
  push_cast at key
  have hk' : (0 : ℝ) < 1 / 5 - k := by
    have := (Rat.cast_lt (K := ℝ)).2 hkk; push_cast at this; linarith
  have : ((1 : ℝ) / 5 - k) * (Q.T (.ancL i) 0 - (L.aL i : ℝ) * Q.T (.ancL i) 1) ≤
      (1 / 5 - k) * (Q.T (L.pcell h0N hRN') 0 - (L.aL i : ℝ) * Q.T (L.pcell h0N hRN') 1) := by
    linarith only [key]
  exact le_of_mul_le_mul_left this hk'

/-- **The upper side of a right anchor** (`PIneqs.aRu`):
`X(N-1, R) - aR Y(N-1, R) ≤ u - aR v` for the anchor row `R = ar i`. The shared edge runs from
`(N - aR/5, Y)` to `(N - p, Y + 1/5 - p/aR)`. -/
theorem aRu (hsA : 2400 * δt < δ) (i : Fin L.nA) :
    Q.X (L.N - 1) (L.ar i) - (L.aR i : ℝ) * Q.Y (L.N - 1) (L.ar i) ≤
      Q.T (.ancR i) 0 - (L.aR i : ℝ) * Q.T (.ancR i) 1 := by
  have hR3 := h.ar3 i
  have hRN := h.arN i
  have hsN : L.N - 1 < L.N := by omega
  have hN1 : L.N - 1 + 1 = L.N := by omega
  have hRN' : L.ar i < L.N := by omega
  rw [Q.X_eq hsN hRN', Q.Y_eq hsN hRN']
  have hd := Q.disj (L.pcell hsN hRN') (.ancR i) (by intro e; cases e)
  rw [PLay.oset_pcell, PLay.oset_ancR] at hd
  have hY := h.nearYq (L.N - 1) (r := L.ar i) hRN'.le
  obtain ⟨ha0, ha5, hk0, hk1, hτa⟩ := PLay.ancR_bd h ho (out := true) i
  rw [PLay.opc_true] at hk0 hk1 hτa
  have hp0 := ho.p0
  have hse : (L.ocell true (L.N - 1) (L.ar i)).se =
      some ((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1) + 1 / 5 - L.p / L.aR i) := by
    rw [PLay.se_anc h i rfl hN1, PLay.opc_true]
  have hxR : (L.ocell true (L.N - 1) (L.ar i)).xR = (L.N : ℚ) - L.p := by
    rw [PLay.xR_pc ⟨(ho.ancP i).2, hN1⟩, PLay.opc_true]
  have hyB : (L.ocell true (L.N - 1) (L.ar i)).yB = L.Yq (L.ar i) (L.N - 1) :=
    PLay.yB_of (by omega)
  have hb1 : (L.ocell true (L.N - 1) (L.ar i)).b1 = (L.N : ℚ) - L.aR i / 5 := by
    simp only [PCellG.b1, hse, Option.map_some, Option.getD_some]
  have hr0 : (L.ocell true (L.N - 1) (L.ar i)).r0 =
      L.Yq (L.ar i) (L.N - 1) + 1 / 5 - L.p / L.aR i := by
    simp only [PCellG.r0, hse, Option.map_some, Option.getD_some]
  obtain ⟨xa1, xa2⟩ := PLay.oxL h ho (out := true) (s := L.N - 1) (r := L.ar i) hsN
  have hNc : ((L.N - 1 : ℕ) : ℚ) = L.N - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hNc] at xa1 xa2
  have h3A : qp ((L.ocell true (L.N - 1) (L.ar i)).xL, (L.ar i : ℚ) + 1 / 2) ∈
      HSet (L.ocell true (L.N - 1) (L.ar i)).natRows :=
    PLay.oL_mem h ho hsN hRN' (by linarith) (by linarith)
  have h1A : qp ((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1)) ∈
      HSet (L.ocell true (L.N - 1) (L.ar i)).natRows := by
    have := PLay.overt h ho hsN hRN' (PCellG.b1_mem (L.ocell true (L.N - 1) (L.ar i)))
    rwa [hb1, hyB] at this
  have h2A : qp ((L.N : ℚ) - L.p, L.Yq (L.ar i) (L.N - 1) + 1 / 5 - L.p / L.aR i) ∈
      HSet (L.ocell true (L.N - 1) (L.ar i)).natRows := by
    have := PLay.overt h ho hsN hRN' (PCellG.r0_mem (L.ocell true (L.N - 1) (L.ar i)))
    rwa [hxR, hr0] at this
  have h1B : qp ((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1)) ∈ (L.ancRV hP i).set :=
    (L.ancRV hP i).mem_set (a := (((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1)), 0))
      (by simp [PLay.ancRV_L])
  have h3B : qp ((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) - 1 / 5) ∈ (L.ancRV hP i).set :=
    (L.ancRV hP i).mem_set (a := (((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) - 1 / 5), 3))
      (by simp [PLay.ancRV_L])
  have h2B : qp ((L.N : ℚ) - L.p, L.Yq (L.ar i) (L.N - 1) + 1 / 5 - L.p / L.aR i) ∈
      (L.ancRV hP i).set := by
    have := (L.ancRV hP i).mem_lerp
      (a := (((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1)), 0))
      (b := (((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) + 1 / 5), 6)) (by simp [PLay.ancRV_L])
      (by simp [PLay.ancRV_L]) (θ := 1 - 5 * L.p / L.aR i)
      (by rw [sub_nonneg, div_le_one ha0]; linarith) (by rw [sub_le_self_iff]; positivity)
    convert this using 2
    simp only
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  have hka : L.p = L.p / L.aR i * L.aR i := by field_simp
  generalize L.p / L.aR i = k at hk0 hk1 hka h2A h2B
  generalize L.Yq (L.ar i) (L.N - 1) = Y at hY h1A h2A h1B h2B h3B
  generalize hτ : L.p = τ at hka h2A h2B hτa hp0
  have hkk : 0 < 1 / 5 - k := by linarith
  have hDa : 4 * (L.aR i / 400) * 2 ≤ ((L.N : ℚ) - τ - ((L.N : ℚ) - L.aR i / 5)) *
      ((L.ar i : ℚ) + 1 / 2 - Y) - (Y + 1 / 5 - k - Y) *
      ((L.ocell true (L.N - 1) (L.ar i)).xL - ((L.N : ℚ) - L.aR i / 5)) := by
    have e : ((L.N : ℚ) - τ - ((L.N : ℚ) - L.aR i / 5)) * ((L.ar i : ℚ) + 1 / 2 - Y) -
        (Y + 1 / 5 - k - Y) * ((L.ocell true (L.N - 1) (L.ar i)).xL - ((L.N : ℚ) - L.aR i / 5)) =
        L.aR i * (1 / 5 - k) * ((L.ar i : ℚ) + 1 / 2 - Y) +
        (1 / 5 - k) * ((L.N : ℚ) - L.aR i / 5 - (L.ocell true (L.N - 1) (L.ar i)).xL) := by
      rw [hka]; ring
    rw [e]
    have h1 : 0 ≤ L.aR i * (1 / 5 - k) * ((L.ar i : ℚ) + 1 / 2 - Y) :=
      mul_nonneg (mul_nonneg ha0.le hkk.le) (by linarith)
    have h2 : (1 / 5 - 1 / 500) * (1 / 2) ≤
        (1 / 5 - k) * ((L.N : ℚ) - L.aR i / 5 - (L.ocell true (L.N - 1) (L.ar i)).xL) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) hkk.le
    linarith only [h1, h2, ha5]
  have hDb : 4 * (L.aR i / 400) * 2 ≤ ((L.N : ℚ) - L.aR i / 5 - ((L.N : ℚ) - τ)) *
      (Y - 1 / 5 - (Y + 1 / 5 - k)) - (Y - (Y + 1 / 5 - k)) * ((L.N : ℚ) - ((L.N : ℚ) - τ)) := by
    have e : ((L.N : ℚ) - L.aR i / 5 - ((L.N : ℚ) - τ)) * (Y - 1 / 5 - (Y + 1 / 5 - k)) -
        (Y - (Y + 1 / 5 - k)) * ((L.N : ℚ) - ((L.N : ℚ) - τ)) =
        2 / 5 * (L.aR i * (1 / 5 - k)) := by rw [hka]; ring
    rw [e]
    have : 0 ≤ L.aR i * ((1 / 5 - k) - 1 / 20) := mul_nonneg ha0.le (by linarith)
    linarith only [this]
  have hδ' : 6 * δt < ((L.aR i / 400 : ℚ) : ℝ) := by
    have := sm_anc hsA (h.aR i).1
    push_cast; linarith
  have key := Lay.qedge (M := 2) (r := L.aR i / 400) (p1 := ((L.N : ℚ) - L.aR i / 5, Y))
    (p2 := ((L.N : ℚ) - τ, Y + 1 / 5 - k))
    (a := ((L.ocell true (L.N - 1) (L.ar i)).xL, (L.ar i : ℚ) + 1 / 2))
    (b := ((L.N : ℚ), Y - 1 / 5)) (convex_hSet _) (VL.convex _) h1A h2A h3A h1B h2B h3B
    (by norm_num) (by positivity)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    hDa hDb (Q.small _) (Q.small _) hδ' hd
  have e1 : Y + 1 / 5 - k - Y = 1 / 5 - k := by ring
  have e2 : (L.N : ℚ) - τ - ((L.N : ℚ) - L.aR i / 5) = L.aR i * (1 / 5 - k) := by rw [hka]; ring
  simp only [e1, e2] at key
  push_cast at key
  have hk' : (0 : ℝ) < 1 / 5 - k := by
    have := (Rat.cast_lt (K := ℝ)).2 hkk; push_cast at this; linarith
  have : ((1 : ℝ) / 5 - k) * (Q.T (L.pcell hsN hRN') 0 - (L.aR i : ℝ) * Q.T (L.pcell hsN hRN') 1) ≤
      (1 / 5 - k) * (Q.T (.ancR i) 0 - (L.aR i : ℝ) * Q.T (.ancR i) 1) := by
    linarith only [key]
  exact le_of_mul_le_mul_left this hk'

/-- **The lower side of a right anchor** (`PIneqs.aRl`):
`X(N-1, R-1) + aR Y(N-1, R-1) ≤ u + aR v` for the anchor row `R = ar i`. The shared edge runs
from `(N - p, Y - 1/5 + p/aR)` to `(N - aR/5, Y)`. -/
theorem aRl (hsA : 2400 * δt < δ) (i : Fin L.nA) :
    Q.X (L.N - 1) (L.ar i - 1) + (L.aR i : ℝ) * Q.Y (L.N - 1) (L.ar i - 1) ≤
      Q.T (.ancR i) 0 + (L.aR i : ℝ) * Q.T (.ancR i) 1 := by
  have hR3 := h.ar3 i
  have hRN := h.arN i
  have hsN : L.N - 1 < L.N := by omega
  have hN1 : L.N - 1 + 1 = L.N := by omega
  have hRN' : L.ar i - 1 < L.N := by omega
  have hR1 : L.ar i - 1 + 1 = L.ar i := by omega
  rw [Q.X_eq hsN hRN', Q.Y_eq hsN hRN']
  have hd := Q.disj (L.pcell hsN hRN') (.ancR i) (by intro e; cases e)
  rw [PLay.oset_pcell, PLay.oset_ancR] at hd
  have hY := h.nearYq (L.N - 1) (r := L.ar i) (by omega)
  obtain ⟨ha0, ha5, hk0, hk1, hτa⟩ := PLay.ancR_bd h ho (out := true) i
  rw [PLay.opc_true] at hk0 hk1 hτa
  have hp0 := ho.p0
  have hg := PLay.ocell_good h ho (out := true) hsN hRN'
  have hne : (L.ocell true (L.N - 1) (L.ar i - 1)).ne =
      some (L.Yq (L.ar i) (L.N - 1) - 1 / 5 + L.p / L.aR i, (L.N : ℚ) - L.aR i / 5) := by
    rw [PLay.ne_anc h i hR1.symm hN1, PLay.opc_true, hR1]
  have hxR : (L.ocell true (L.N - 1) (L.ar i - 1)).xR = (L.N : ℚ) - L.p := by
    rw [PLay.xR_pc ⟨(ho.ancP i).1, hN1⟩, PLay.opc_true]
  have hyT : (L.ocell true (L.N - 1) (L.ar i - 1)).yT = L.Yq (L.ar i) (L.N - 1) := by
    rw [PLay.ocell_yT, hR1]
  have hroof : (L.ocell true (L.N - 1) (L.ar i - 1)).roof = none := PLay.roof_none (by omega)
  have hsl : (L.ocell true (L.N - 1) (L.ar i - 1)).slant = none := PLay.slant_none (by omega)
  have hr1 : (L.ocell true (L.N - 1) (L.ar i - 1)).r1 =
      L.Yq (L.ar i) (L.N - 1) - 1 / 5 + L.p / L.aR i := by
    simp only [PCellG.r1, hsl, hne, Option.map_some, Option.getD_some]
  have ht0 : (L.ocell true (L.N - 1) (L.ar i - 1)).t0 = (L.N : ℚ) - L.aR i / 5 := by
    simp only [PCellG.t0, hne, Option.map_some, Option.getD_some]
  obtain ⟨xa1, xa2⟩ := PLay.oxL h ho (out := true) (s := L.N - 1) (r := L.ar i - 1) hsN
  have hNc : ((L.N - 1 : ℕ) : ℚ) = L.N - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hNc] at xa1 xa2
  have hRc : ((L.ar i - 1 : ℕ) : ℚ) = L.ar i - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h3A : qp ((L.ocell true (L.N - 1) (L.ar i - 1)).xL, (L.ar i : ℚ) - 1 / 2) ∈
      HSet (L.ocell true (L.N - 1) (L.ar i - 1)).natRows :=
    PLay.oL_mem h ho hsN hRN' (by rw [hRc]; linarith) (by rw [hRc]; linarith)
  have h1A : qp ((L.N : ℚ) - L.p, L.Yq (L.ar i) (L.N - 1) - 1 / 5 + L.p / L.aR i) ∈
      HSet (L.ocell true (L.N - 1) (L.ar i - 1)).natRows := by
    obtain ⟨c, hc⟩ := PCellG.r1_mem hg
    have := PLay.overt h ho hsN hRN' hc
    rwa [hxR, hr1] at this
  have h2A : qp ((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1)) ∈
      HSet (L.ocell true (L.N - 1) (L.ar i - 1)).natRows := by
    have := PLay.overt h ho hsN hRN' (PCellG.t0_mem hroof hsl)
    rwa [ht0, hyT] at this
  have h2B : qp ((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1)) ∈ (L.ancRV hP i).set :=
    (L.ancRV hP i).mem_set (a := (((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1)), 0))
      (by simp [PLay.ancRV_L])
  have h3B : qp ((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) + 1 / 5) ∈ (L.ancRV hP i).set :=
    (L.ancRV hP i).mem_set (a := (((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) + 1 / 5), 6))
      (by simp [PLay.ancRV_L])
  have h1B : qp ((L.N : ℚ) - L.p, L.Yq (L.ar i) (L.N - 1) - 1 / 5 + L.p / L.aR i) ∈
      (L.ancRV hP i).set := by
    have := (L.ancRV hP i).mem_lerp (a := (((L.N : ℚ), L.Yq (L.ar i) (L.N - 1) - 1 / 5), 3))
      (b := (((L.N : ℚ) - L.aR i / 5, L.Yq (L.ar i) (L.N - 1)), 0)) (by simp [PLay.ancRV_L])
      (by simp [PLay.ancRV_L]) (θ := 5 * L.p / L.aR i) (by positivity)
      (by rw [div_le_one ha0]; linarith)
    convert this using 2
    simp only
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  have hka : L.p = L.p / L.aR i * L.aR i := by field_simp
  generalize L.p / L.aR i = k at hk0 hk1 hka h1A h1B
  generalize L.Yq (L.ar i) (L.N - 1) = Y at hY h1A h2A h1B h2B h3B
  generalize hτ : L.p = τ at hka h1A h1B hτa hp0
  have hkk : 0 < 1 / 5 - k := by linarith
  have hDa : 4 * (L.aR i / 400) * 2 ≤ ((L.N : ℚ) - L.aR i / 5 - ((L.N : ℚ) - τ)) *
      ((L.ar i : ℚ) - 1 / 2 - (Y - 1 / 5 + k)) - (Y - (Y - 1 / 5 + k)) *
      ((L.ocell true (L.N - 1) (L.ar i - 1)).xL - ((L.N : ℚ) - τ)) := by
    have e : ((L.N : ℚ) - L.aR i / 5 - ((L.N : ℚ) - τ)) * ((L.ar i : ℚ) - 1 / 2 - (Y - 1 / 5 + k)) -
        (Y - (Y - 1 / 5 + k)) * ((L.ocell true (L.N - 1) (L.ar i - 1)).xL - ((L.N : ℚ) - τ)) =
        L.aR i * (1 / 5 - k) * (Y - 1 / 5 + k - ((L.ar i : ℚ) - 1 / 2)) +
        (1 / 5 - k) * ((L.N : ℚ) - τ - (L.ocell true (L.N - 1) (L.ar i - 1)).xL) := by
      rw [hka]; ring
    rw [e]
    have h1 : 0 ≤ L.aR i * (1 / 5 - k) * (Y - 1 / 5 + k - ((L.ar i : ℚ) - 1 / 2)) :=
      mul_nonneg (mul_nonneg ha0.le hkk.le) (by linarith)
    have h2 : (1 / 5 - 1 / 500) * (1 / 2) ≤
        (1 / 5 - k) * ((L.N : ℚ) - τ - (L.ocell true (L.N - 1) (L.ar i - 1)).xL) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) hkk.le
    linarith only [h1, h2, ha5]
  have hDb : 4 * (L.aR i / 400) * 2 ≤ ((L.N : ℚ) - τ - ((L.N : ℚ) - L.aR i / 5)) *
      (Y + 1 / 5 - Y) - (Y - 1 / 5 + k - Y) * ((L.N : ℚ) - ((L.N : ℚ) - L.aR i / 5)) := by
    have e : ((L.N : ℚ) - τ - ((L.N : ℚ) - L.aR i / 5)) * (Y + 1 / 5 - Y) -
        (Y - 1 / 5 + k - Y) * ((L.N : ℚ) - ((L.N : ℚ) - L.aR i / 5)) =
        2 / 5 * (L.aR i * (1 / 5 - k)) := by rw [hka]; ring
    rw [e]
    have : 0 ≤ L.aR i * ((1 / 5 - k) - 1 / 20) := mul_nonneg ha0.le (by linarith)
    linarith only [this]
  have hδ' : 6 * δt < ((L.aR i / 400 : ℚ) : ℝ) := by
    have := sm_anc hsA (h.aR i).1
    push_cast; linarith
  have key := Lay.qedge (M := 2) (r := L.aR i / 400) (p1 := ((L.N : ℚ) - τ, Y - 1 / 5 + k))
    (p2 := ((L.N : ℚ) - L.aR i / 5, Y))
    (a := ((L.ocell true (L.N - 1) (L.ar i - 1)).xL, (L.ar i : ℚ) - 1 / 2))
    (b := ((L.N : ℚ), Y + 1 / 5)) (convex_hSet _) (VL.convex _) h1A h2A h3A h1B h2B h3B
    (by norm_num) (by positivity)
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    hDa hDb (Q.small _) (Q.small _) hδ' hd
  have e1 : Y - (Y - 1 / 5 + k) = 1 / 5 - k := by ring
  have e2 : (L.N : ℚ) - L.aR i / 5 - ((L.N : ℚ) - τ) = -(L.aR i * (1 / 5 - k)) := by
    rw [hka]; ring
  simp only [e1, e2] at key
  push_cast at key
  have hk' : (0 : ℝ) < 1 / 5 - k := by
    have := (Rat.cast_lt (K := ℝ)).2 hkk; push_cast at this; linarith
  have : ((1 : ℝ) / 5 - k) * (Q.T (L.pcell hsN hRN') 0 + (L.aR i : ℝ) * Q.T (L.pcell hsN hRN') 1) ≤
      (1 / 5 - k) * (Q.T (.ancR i) 0 + (L.aR i : ℝ) * Q.T (.ancR i) 1) := by
    linarith only [key]
  exact le_of_mul_le_mul_left this hk'

end Anchors

/-! ## The contact inequalities -/

section Ineqs

variable {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)

/-- **The contact inequalities of a placement** (`PIneqs`), with the translations `X`, `Y` of the
cells, the horizontal translation `rf` of the right filler and the translations of the anchors,
given the floor inequalities (`hfl`, a separate contact) and that the rows outside the signal
pairs are not paired in the layout (`hpair`). -/
def ineqs (hw : 7 * (L.N : ℝ) ≤ w) (hsA : 2400 * δt < δ) (hsJ : 120 * δt < wm) {nS : ℕ}
    (A : AncMap L nS) {fl : ℕ → ℝ} {sl : ℕ → Bool} {Mf : ℝ}
    (hfl : ∀ s, s < L.N → fl s - (if sl s then Mf * Q.T .fRight 0 else 0) ≤ Q.Y s 0)
    (hpair : ∀ r, r < L.N → ¬(2 ≤ r ∧ r < 3 * nS + 2 ∧ r % 3 ≠ 1) → L.paired r = false) :
    PIneqs L nS A fl sl Mf where
  X := Q.X
  Y := Q.Y
  rf := Q.T .fRight 0
  uL i := Q.T (.ancL i) 0
  vL i := Q.T (.ancL i) 1
  uR i := Q.T (.ancR i) 0
  vR i := Q.T (.ancR i) 1
  row _ _ hs hr' := Q.row h ho hsA hs hr'
  col _ _ hs hr' := Q.col h ho hsA hs hr'
  diag _ _ hs hr' hd := Q.diag h ho hsJ hs hr' hd
  floor := hfl
  wl r hr' hp := Q.wl h ho hw hsA hr' (hpair r hr' hp)
  wr r hr' hp := Q.wr h ho hsA hr' (hpair r hr' hp)
  aLw _ _ := Q.aLw h ho hw hsA _
  aLu a ha := by
    have := Q.aLu h ho hsA (A.idx a ha)
    rwa [A.row a ha] at this
  aLl a ha := by
    have := Q.aLl h ho hsA (A.idx a ha)
    rwa [A.row a ha, show 3 * a + 3 - 1 = 3 * a + 2 by omega] at this
  aRw _ _ := Q.aRw h ho hsA _
  aRu a ha := by
    have := Q.aRu h ho hsA (A.idx a ha)
    rwa [A.row a ha] at this
  aRl a ha := by
    have := Q.aRl h ho hsA (A.idx a ha)
    rwa [A.row a ha, show 3 * a + 3 - 1 = 3 * a + 2 by omega] at this

variable (hw : 7 * (L.N : ℝ) ≤ w) (hsA : 2400 * δt < δ) (hsJ : 120 * δt < wm) {nS : ℕ}
  (A : AncMap L nS) {fl : ℕ → ℝ} {sl : ℕ → Bool} {Mf : ℝ}
  (hfl : ∀ s, s < L.N → fl s - (if sl s then Mf * Q.T .fRight 0 else 0) ≤ Q.Y s 0)
  (hpair : ∀ r, r < L.N → ¬(2 ≤ r ∧ r < 3 * nS + 2 ∧ r % 3 ≠ 1) → L.paired r = false)

@[simp] theorem ineqs_X : (Q.ineqs h ho hw hsA hsJ A hfl hpair).X = Q.X := rfl
@[simp] theorem ineqs_Y : (Q.ineqs h ho hw hsA hsJ A hfl hpair).Y = Q.Y := rfl
@[simp] theorem ineqs_rf : (Q.ineqs h ho hw hsA hsJ A hfl hpair).rf = Q.T .fRight 0 := rfl

end Ineqs

end PPlace

end

end Hull.Per
