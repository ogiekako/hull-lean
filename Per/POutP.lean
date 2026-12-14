import Per.PLayOK
import Per.Pocket
import Cham.Pieces
import Cham.CellSides

/-!
# The output pieces of the perimeter reduction other than the grid cells

The pieces of the perimeter output other than the grid cells, as rational convex vertex lists
(`Cham.VL`), in the local coordinates of the upper pocket (`Per/PT.lean`: grid `[0, N]²`, rim at
`y = N`), and their comparison with the template `L.pt` of a rational layout `L : PLay`:

* the **anchors**: the triangles of the template (`Cham.Pc'.ancL`, `Cham.Pc'.ancR`);
* the **plugs** of a slot: the short plug is the template plug (leg `pl`), the tall plug has leg
  `pl + ht` and the same slope;
* the **cut triangles**: the template triangle, and the output quadrilateral with one more vertex
  `(XT cc, N + hcut c)` above the top of the central seam;
* the **fillers**: `fLow` as the template, `fRight` with its upper left corner raised by `hr`;
* the **frame** hexagon `frameK w N` and the **lower filler**: the pocket triangle with one more
  vertex `(xb, N + hb)` above its top side.

Generic pieces (rational coordinates as parameters) are in the namespace `Pp`; the pieces of a
layout take the facts `PLay.POK` (`PLay.OK.pok` derives them from `PLay.OK`). Each template piece
is the set of its vertex list (`set_ancLV`, `set_plugS`, `set_triL0`, …) and lies in its output
piece, so it is `Close` to it with margin `0` (`close_outV`); the frame and the pocket are the sets
of their vertex lists (`Pp.hSet_frame`, `Pp.set_pocket`).
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

/-! ## Generic facts -/

/-- Rows with the same members cut out the same set. -/
theorem hSet_congr_mem {A B : RRep} (h : ∀ q, q ∈ A ↔ q ∈ B) : HSet A = HSet B := by
  ext y
  simp only [HSet, mem_setOf_eq]
  exact ⟨fun hy q hq => hy q ((h q).2 hq), fun hy q hq => hy q ((h q).1 hq)⟩

/-- A vertex list whose edge rows are positive multiples of the rows `A`, in order, is cut out
by `A`. -/
theorem _root_.Hull.Cham.VL.set_eq_of_forall₂ (V : VL) {A : RRep}
    (h : List.Forall₂ Sim V.rows A) : V.set = HSet A := by
  rw [← V.hSet]; exact hSet_eq_of_forall₂ h

/-- A triangle is cut out by rows similar to its three edge rows. -/
theorem _root_.Hull.Cham.VL.set_tri (V : VL) {a b c : ℚ × ℚ} {i j k : ℕ}
    (hV : V.L = [(a, i), (b, j), (c, k)]) {q1 q2 q3 : P × ℝ}
    (s1 : Sim (segRow (qp a) (qp b)) q1) (s2 : Sim (segRow (qp b) (qp c)) q2)
    (s3 : Sim (segRow (qp c) (qp a)) q3) : V.set = HSet [q1, q2, q3] := by
  refine V.set_eq_of_forall₂ ?_
  rw [VL.rows, hV]
  simp only [ListRows, List.headD_cons, List.forall₂_cons]
  exact ⟨s1, s2, s3, List.Forall₂.nil⟩

/-- `Close` with margin `0`: the template is inside the output piece. -/
theorem close_zero_of_sub {L L' : RRep} (h : HSet L ⊆ HSet L') : Close L L' 0 := by
  intro x hx
  apply h
  intro q hq
  have := hx _ (mem_erode.2 ⟨q, hq, rfl⟩)
  simpa using this

/-- A larger margin keeps `Close`. -/
theorem Close.mono {L L' : RRep} {δ δ' : ℝ} (h : Close L L' δ) (hδ : δ ≤ δ') : Close L L' δ' := by
  intro x hx
  apply h
  intro q hq
  obtain ⟨q0, hq0, rfl⟩ := mem_erode.1 hq
  have h1 := hx _ (mem_erode.2 ⟨q0, hq0, rfl⟩)
  have h2 := mul_le_mul_of_nonneg_right hδ (wt_nonneg q0.1)
  simp only at h1 ⊢
  linarith

/-- A template inside an output vertex list is close to its rows. -/
theorem close_of_sub_set {L : RRep} {V : VL} (h : HSet L ⊆ V.set) : Close L V.rows 0 :=
  close_zero_of_sub (by rw [V.hSet]; exact h)

namespace Pp

/-! ## Plugs -/

/-- The plug with leg `l` and slope `sg` whose right side is on `x = px`: the triangle
`(px - l/sg, 0)`, `(px, 0)`, `(px, l)`. -/
def plug (px l sg : ℚ) (hl : 0 < l) (hs : 0 < sg) : VL where
  L := [((px - l / sg, 0), 1), ((px, 0), 3), ((px, l), 6)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < l := by exact_mod_cast hl
    have h2 : (0 : ℝ) < (l : ℝ) / sg := div_pos h1 (by exact_mod_cast hs)
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

theorem set_plug (px l sg : ℚ) (hl : 0 < l) (hs : 0 < sg) :
    (plug px l sg hl hs).set =
      HSet [(![0, -1], 0), (![1, 0], (px : ℝ)), (![-(sg : ℝ), 1], -((sg : ℝ) * px) + l)] := by
  have hs' : (sg : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hμ : (0 : ℝ) < (l : ℝ) / sg := div_pos hl' (by exact_mod_cast hs)
  refine VL.set_tri _ rfl ?_ ?_ ?_
  · exact sim_seg _ _ 0 (-1) 0 ((l : ℝ) / sg) hμ (by push_cast; ring) (by push_cast; ring)
      (by push_cast; ring)
  · exact sim_seg _ _ 1 0 px l hl' (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  · exact sim_seg _ _ (-(sg : ℝ)) 1 (-((sg : ℝ) * px) + l) ((l : ℝ) / sg) hμ
      (by push_cast; field_simp; ring) (by push_cast; ring) (by push_cast; ring)

/-- The plug with the shorter leg lies in the plug with the longer leg. -/
theorem plug_sub (px l l' sg : ℚ) (hl : 0 < l) (hl' : 0 < l') (hs : 0 < sg) (hll : l ≤ l') :
    (plug px l sg hl hs).set ⊆ (plug px l' sg hl' hs).set := by
  have hd : l / sg ≤ l' / sg := div_le_div_of_nonneg_right hll hs.le
  have hd0 : 0 ≤ l / sg := (div_pos hl hs).le
  refine VL.set_subset _ (VL.convex _) fun a ha => ?_
  simp only [plug, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact (plug px l' sg hl' hs).mem_horiz (a := ((px - l' / sg, 0), 1)) (b := ((px, 0), 3))
      (by simp [plug]) (by simp [plug]) rfl (by simp only; linarith) (by simp only; linarith)
  · exact (plug px l' sg hl' hs).mem_set (a := ((px, 0), 3)) (by simp [plug])
  · exact (plug px l' sg hl' hs).mem_vert (a := ((px, 0), 3)) (b := ((px, l'), 6))
      (by simp [plug]) (by simp [plug]) rfl (by simp only; linarith) (by simp only; linarith)

/-! ## Cut triangles -/

/-- The left triangle of a cut: apex `(X0, H - d)` on the seam `X0`, inner side up to the top
`(X1, H)` of the central seam, outer side up to `(X0 - d/f, H)` (slope `-f`). -/
def triL (X0 X1 H d f : ℚ) (hX : X0 < X1) (hd : 0 < d) (hf : 0 < f) : VL where
  L := [((X0 - d / f, H), 0), ((X0, H - d), 2), ((X1, H), 5)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < d := by exact_mod_cast hd
    have h2 : (0 : ℝ) < (d : ℝ) / f := div_pos h1 (by exact_mod_cast hf)
    have h3 : (X0 : ℝ) < X1 := by exact_mod_cast hX
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-- The left piece of a cut in the output: the triangle with the vertex `(X1, H + k)` added. -/
def cutL (X0 X1 H d f k : ℚ) (hX : X0 < X1) (hd : 0 < d) (hf : 0 < f) (hk : 0 < k) : VL where
  L := [((X0 - d / f, H), 0), ((X0, H - d), 2), ((X1, H), 3), ((X1, H + k), 6)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < d := by exact_mod_cast hd
    have h2 : (0 : ℝ) < (d : ℝ) / f := div_pos h1 (by exact_mod_cast hf)
    have h3 : (X0 : ℝ) < X1 := by exact_mod_cast hX
    have h4 : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-- The right triangle of a cut: from the top `(X1, H)` of the central seam, inner side down to
the apex `(X2, H - d)` on the seam `X2`, outer side (slope `f`) up to `(X2 + d/f, H)`. -/
def triR (X1 X2 H d f : ℚ) (hX : X1 < X2) (hd : 0 < d) (hf : 0 < f) : VL where
  L := [((X1, H), 0), ((X2, H - d), 2), ((X2 + d / f, H), 5)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < d := by exact_mod_cast hd
    have h2 : (0 : ℝ) < (d : ℝ) / f := div_pos h1 (by exact_mod_cast hf)
    have h3 : (X1 : ℝ) < X2 := by exact_mod_cast hX
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-- The right piece of a cut in the output: the triangle with the vertex `(X1, H + k)` added. -/
def cutR (X1 X2 H d f k : ℚ) (hX : X1 < X2) (hd : 0 < d) (hf : 0 < f) (hk : 0 < k) : VL where
  L := [((X1, H), 0), ((X2, H - d), 2), ((X2 + d / f, H), 4), ((X1, H + k), 7)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < d := by exact_mod_cast hd
    have h2 : (0 : ℝ) < (d : ℝ) / f := div_pos h1 (by exact_mod_cast hf)
    have h3 : (X1 : ℝ) < X2 := by exact_mod_cast hX
    have h4 : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-- The left triangle is cut out by the rows of `PT.triL` (inner slope `g`, `d = g (X1 - X0)`). -/
theorem set_triL (X0 X1 H d f g : ℚ) (hX : X0 < X1) (hd : 0 < d) (hf : 0 < f)
    (hg : d = g * (X1 - X0)) :
    (triL X0 X1 H d f hX hd hf).set =
      HSet [(![0, 1], (H : ℝ)), (![(g : ℝ), -1], (g : ℝ) * X0 - H + d),
        (![-(f : ℝ), -1], -((f : ℝ) * X0) - H + d)] := by
  have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hX' : (0 : ℝ) < X1 - X0 := sub_pos.2 (by exact_mod_cast hX)
  have hμ : (0 : ℝ) < (d : ℝ) / f := div_pos hd' (by exact_mod_cast hf)
  have hg' : (d : ℝ) = g * (X1 - X0) := by exact_mod_cast hg
  rw [VL.set_tri _ rfl
    (sim_seg _ _ (-(f : ℝ)) (-1) (-((f : ℝ) * X0) - H + d) ((d : ℝ) / f) hμ
      (by push_cast; field_simp; ring) (by push_cast; ring) (by push_cast; field_simp; ring))
    (sim_seg _ _ (g : ℝ) (-1) ((g : ℝ) * X0 - H + d) ((X1 : ℝ) - X0) hX'
      (by push_cast; linear_combination hg') (by push_cast; ring) (by push_cast; ring))
    (sim_seg _ _ 0 1 (H : ℝ) ((X1 : ℝ) - X0 + d / f) (by linarith)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))]
  exact hSet_congr_mem fun q => by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- The right triangle is cut out by the rows of `PT.triR` (inner slope `g`, `d = g (X2 - X1)`). -/
theorem set_triR (X1 X2 H d f g : ℚ) (hX : X1 < X2) (hd : 0 < d) (hf : 0 < f)
    (hg : d = g * (X2 - X1)) :
    (triR X1 X2 H d f hX hd hf).set =
      HSet [(![0, 1], (H : ℝ)), (![-(g : ℝ), -1], -((g : ℝ) * X2) - H + d),
        (![(f : ℝ), -1], (f : ℝ) * X2 - H + d)] := by
  have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hX' : (0 : ℝ) < X2 - X1 := sub_pos.2 (by exact_mod_cast hX)
  have hμ : (0 : ℝ) < (d : ℝ) / f := div_pos hd' (by exact_mod_cast hf)
  have hg' : (d : ℝ) = g * (X2 - X1) := by exact_mod_cast hg
  rw [VL.set_tri _ rfl
    (sim_seg _ _ (-(g : ℝ)) (-1) (-((g : ℝ) * X2) - H + d) ((X2 : ℝ) - X1) hX'
      (by push_cast; linear_combination -hg') (by push_cast; ring)
      (by push_cast; linear_combination -hg'))
    (sim_seg _ _ (f : ℝ) (-1) ((f : ℝ) * X2 - H + d) ((d : ℝ) / f) hμ
      (by push_cast; field_simp; ring) (by push_cast; ring) (by push_cast; ring))
    (sim_seg _ _ 0 1 (H : ℝ) ((X2 : ℝ) + d / f - X1) (by linarith)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))]
  exact hSet_congr_mem fun q => by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- The template triangle lies in the output piece of the left side of a cut. -/
theorem triL_sub (X0 X1 H d f k : ℚ) (hX : X0 < X1) (hd : 0 < d) (hf : 0 < f) (hk : 0 < k) :
    (triL X0 X1 H d f hX hd hf).set ⊆ (cutL X0 X1 H d f k hX hd hf hk).set := by
  refine VL.set_subset _ (VL.convex _) fun a ha => ?_
  simp only [triL, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact VL.mem_set _ (a := ((X0 - d / f, H), 0)) (by simp [cutL])
  · exact VL.mem_set _ (a := ((X0, H - d), 2)) (by simp [cutL])
  · exact VL.mem_set _ (a := ((X1, H), 3)) (by simp [cutL])

/-- The template triangle lies in the output piece of the right side of a cut. -/
theorem triR_sub (X1 X2 H d f k : ℚ) (hX : X1 < X2) (hd : 0 < d) (hf : 0 < f) (hk : 0 < k) :
    (triR X1 X2 H d f hX hd hf).set ⊆ (cutR X1 X2 H d f k hX hd hf hk).set := by
  refine VL.set_subset _ (VL.convex _) fun a ha => ?_
  simp only [triR, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact VL.mem_set _ (a := ((X1, H), 0)) (by simp [cutR])
  · exact VL.mem_set _ (a := ((X2, H - d), 2)) (by simp [cutR])
  · exact VL.mem_set _ (a := ((X2 + d / f, H), 4)) (by simp [cutR])

/-! ## Fillers, pocket and frame -/

/-- The filler below the grid: `(0, -12N/5)`, `(N, 0)`, `(0, 0)`. -/
def fLow (N : ℚ) (hN : 0 < N) : VL where
  L := [((0, -(12 * N / 5)), 2), ((N, 0), 5), ((0, 0), 7)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; linarith

theorem set_fLow (N : ℚ) (hN : 0 < N) :
    (fLow N hN).set = HSet [(![-1, 0], 0), (![0, 1], 0), (![12, -5], 12 * (N : ℝ))] := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [VL.set_tri _ rfl
    (sim_seg _ _ 12 (-5) (12 * (N : ℝ)) ((N : ℝ) / 5) (by positivity)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))
    (sim_seg _ _ 0 1 0 (N : ℝ) h1 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))
    (sim_seg _ _ (-1) 0 0 (12 * (N : ℝ) / 5) (by positivity)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))]
  exact hSet_congr_mem fun q => by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- The filler right of the grid: `(N, 0)`, `(17N/12, N)`, `(N, N)`. -/
def fRight (N : ℚ) (hN : 0 < N) : VL where
  L := [((N, 0), 2), ((17 * N / 12, N), 5), ((N, N), 7)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-- The output filler right of the grid: its corner `(N, N)` raised to `(N, N + hr)`. -/
def fRightO (N hr : ℚ) (hN : 0 < N) (hr0 : 0 < hr) : VL where
  L := [((N, 0), 2), ((17 * N / 12, N), 4), ((N, N + hr), 7)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : (0 : ℝ) < hr := by exact_mod_cast hr0
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

theorem set_fRight (N : ℚ) (hN : 0 < N) :
    (fRight N hN).set =
      HSet [(![-1, 0], -(N : ℝ)), (![0, 1], (N : ℝ)), (![12, -5], 12 * (N : ℝ))] := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [VL.set_tri _ rfl
    (sim_seg _ _ 12 (-5) (12 * (N : ℝ)) ((N : ℝ) / 12) (by positivity)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))
    (sim_seg _ _ 0 1 (N : ℝ) (5 * (N : ℝ) / 12) (by positivity)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))
    (sim_seg _ _ (-1) 0 (-(N : ℝ)) (N : ℝ) h1
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))]
  exact hSet_congr_mem fun q => by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

theorem fRight_sub (N hr : ℚ) (hN : 0 < N) (hr0 : 0 < hr) :
    (fRight N hN).set ⊆ (fRightO N hr hN hr0).set := by
  refine VL.set_subset _ (VL.convex _) fun a ha => ?_
  simp only [fRight, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact VL.mem_set _ (a := ((N, 0), 2)) (by simp [fRightO])
  · exact VL.mem_set _ (a := ((17 * N / 12, N), 4)) (by simp [fRightO])
  · exact (fRightO N hr hN hr0).mem_vert (a := ((N, 0), 2)) (b := ((N, N + hr), 7))
      (by simp [fRightO]) (by simp [fRightO]) rfl (by simp only; linarith)
      (by simp only; linarith)

/-- The pocket: `(0, -12N/5)`, `(17N/12, N)`, `(0, N)`. -/
def pocket (N : ℚ) (hN : 0 < N) : VL where
  L := [((0, -(12 * N / 5)), 2), ((17 * N / 12, N), 5), ((0, N), 7)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-- The lower filler: the pocket with the vertex `(xb, N + hb)` above its top side. -/
def lowF (N xb hb : ℚ) (hN : 0 < N) (hx0 : 0 < xb) (hx1 : xb < 17 * N / 12) (hb0 : 0 < hb) :
    VL where
  L := [((0, -(12 * N / 5)), 2), ((17 * N / 12, N), 4), ((xb, N + hb), 6), ((0, N), 7)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : (0 : ℝ) < xb := by exact_mod_cast hx0
    have h3 : (xb : ℝ) < 17 * N / 12 := by exact_mod_cast hx1
    have h4 : (0 : ℝ) < hb := by exact_mod_cast hb0
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

theorem set_pocket (N : ℚ) (hN : 0 < N) : (pocket N hN).set = HSet (pkTop (N : ℝ)) := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [VL.set_tri _ rfl
    (sim_seg _ _ 12 (-5) (12 * (N : ℝ)) (17 * (N : ℝ) / 60) (by positivity)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))
    (sim_seg _ _ 0 1 (N : ℝ) (17 * (N : ℝ) / 12) (by positivity)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))
    (sim_seg _ _ (-1) 0 0 (17 * (N : ℝ) / 5) (by positivity)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))]
  exact hSet_congr_mem fun q => by
    simp only [pkTop, List.mem_cons, List.not_mem_nil, or_false]; tauto

theorem pocket_sub (N xb hb : ℚ) (hN : 0 < N) (hx0 : 0 < xb) (hx1 : xb < 17 * N / 12)
    (hb0 : 0 < hb) : (pocket N hN).set ⊆ (lowF N xb hb hN hx0 hx1 hb0).set := by
  refine VL.set_subset _ (VL.convex _) fun a ha => ?_
  simp only [pocket, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact VL.mem_set _ (a := ((0, -(12 * N / 5)), 2)) (by simp [lowF])
  · exact VL.mem_set _ (a := ((17 * N / 12, N), 4)) (by simp [lowF])
  · exact VL.mem_set _ (a := ((0, N), 7)) (by simp [lowF])

/-- **The pocket lies in the lower filler.** -/
theorem pkTop_sub_lowF (N xb hb : ℚ) (hN : 0 < N) (hx0 : 0 < xb) (hx1 : xb < 17 * N / 12)
    (hb0 : 0 < hb) : HSet (pkTop (N : ℝ)) ⊆ (lowF N xb hb hN hx0 hx1 hb0).set := by
  rw [← set_pocket N hN]; exact pocket_sub N xb hb hN hx0 hx1 hb0

theorem close_lowF (N xb hb : ℚ) (hN : 0 < N) (hx0 : 0 < xb) (hx1 : xb < 17 * N / 12)
    (hb0 : 0 < hb) : Close (pkTop (N : ℝ)) (lowF N xb hb hN hx0 hx1 hb0).rows 0 :=
  close_of_sub_set (pkTop_sub_lowF N xb hb hN hx0 hx1 hb0)

/-- The frame hexagon `frameK w N` (`A = 17N/12`, `m A = 17N/5`): vertices `(-w, N - 10w + mA)`,
`(-w + A, N - 10w)`, `(0, N - 10w)`, `(0, N)`, `(-w + A, N)`, `(-w, N - mA)`. -/
def frame (w N : ℚ) (hN : 0 < N) (hw : 17 * N < 12 * w) : VL where
  L := [((-w, N - 10 * w + 17 * N / 5), 0), ((-w + 17 * N / 12, N - 10 * w), 1),
    ((0, N - 10 * w), 3), ((0, N), 5), ((-w + 17 * N / 12, N), 6), ((-w, N - 17 * N / 5), 7)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : 17 * (N : ℝ) < 12 * w := by exact_mod_cast hw
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-- **The frame is the set of its vertex list.** -/
theorem hSet_frame (w N : ℚ) (hN : 0 < N) (hw : 17 * N < 12 * w) :
    HSet (frameK (w : ℝ) (N : ℝ)) = (frame w N hN hw).set := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 17 * (N : ℝ) < 12 * w := by exact_mod_cast hw
  have e : (frame w N hN hw).set = HSet [(![-12, -5], 62 * (w : ℝ) - 22 * N),
      (![0, -1], 10 * (w : ℝ) - N), (![1, 0], 0), (![0, 1], (N : ℝ)),
      (![-12, 5], 12 * (w : ℝ) - 12 * N), (![-1, 0], (w : ℝ))] := by
    refine VL.set_eq_of_forall₂ _ ?_
    simp only [VL.rows, frame, ListRows, List.headD_cons, List.forall₂_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, List.Forall₂.nil⟩
    · exact sim_seg _ _ (-12) (-5) (62 * (w : ℝ) - 22 * N) (17 * (N : ℝ) / 60) (by positivity)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    · exact sim_seg _ _ 0 (-1) (10 * (w : ℝ) - N) ((w : ℝ) - 17 * N / 12) (by linarith)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    · exact sim_seg _ _ 1 0 0 (10 * (w : ℝ)) (by linarith)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    · exact sim_seg _ _ 0 1 (N : ℝ) ((w : ℝ) - 17 * N / 12) (by linarith)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    · exact sim_seg _ _ (-12) 5 (12 * (w : ℝ) - 12 * N) (17 * (N : ℝ) / 60) (by positivity)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    · exact sim_seg _ _ (-1) 0 (w : ℝ) (10 * (w : ℝ) - 34 * N / 5) (by linarith)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  rw [e]
  exact hSet_congr_mem fun q => by
    simp only [frameK, List.mem_cons, List.not_mem_nil, or_false]; tauto

end Pp


/-! ## The facts used from a layout -/

namespace PLay

variable (L : PLay)

/-- The facts on a layout used by its output pieces other than the cells (`OK.pok`). -/
structure POK : Prop where
  N0 : 0 < L.N
  pl0 : 0 < L.pl
  ht0 : 0 ≤ L.ht
  sg0 : ∀ b, 0 < L.sg b
  aL0 : ∀ i, 0 < L.aL i
  aR0 : ∀ i, 0 < L.aR i
  gL0 : ∀ c, 0 < L.gL c
  gR0 : ∀ c, 0 < L.gR c
  fL0 : ∀ c, 0 < L.fL c
  fR0 : ∀ c, 0 < L.fR c
  hcut0 : ∀ c, 0 < L.hcut c
  /-- The seams of the left triangle of a cut are in order. -/
  gapL : ∀ c, L.XTq (L.cc c - 1) < L.XTq (L.cc c)
  /-- The seams of the right triangle of a cut are in order. -/
  gapR : ∀ c, L.XTq (L.cc c) < L.XTq (L.cc c + 1)

/-- The right side of the cell carrying the slot `e` of the bit `b` (as `PT.px`). -/
def pxq (b : Fin L.nB) (e : Fin 2) : ℚ := L.Xq 0 (L.sc b e + 1)

/-- The depth of the left triangle of a cut (as `PT.dL`). -/
def dLq (c : Fin L.nC) : ℚ := L.gL c * (L.XTq (L.cc c) - L.XTq (L.cc c - 1))

/-- The depth of the right triangle of a cut (as `PT.dR`). -/
def dRq (c : Fin L.nC) : ℚ := L.gR c * (L.XTq (L.cc c + 1) - L.XTq (L.cc c))

/-- The casts of the template data. -/
theorem pt_px (b : Fin L.nB) (e : Fin 2) : L.pt.px b e = (L.pxq b e : ℝ) := by
  unfold PT.px pxq; rw [pt_g, GridPar.tmpl_X, X_cast]; rfl

theorem pt_dL (c : Fin L.nC) : L.pt.dL c = (L.dLq c : ℝ) := by
  unfold PT.dL dLq; rw [pt_gL, pt_cc, XT_cast, XT_cast]; push_cast; ring

theorem pt_dR (c : Fin L.nC) : L.pt.dR c = (L.dRq c : ℝ) := by
  unfold PT.dR dRq; rw [pt_gR, pt_cc, XT_cast, XT_cast]; push_cast; ring

theorem pt_HQ : L.pt.H = ((L.N : ℚ) : ℝ) := by unfold PT.H; rw [pt_H, Rat.cast_natCast]

theorem pt_NQ : L.pt.N = ((L.N : ℚ) : ℝ) := by unfold PT.N; rw [pt_W, Rat.cast_natCast]

namespace OK

variable {L} {η ρ M gm δ wm κ : ℚ} (h : L.OK η ρ M gm δ wm κ)
include h

/-- The seams of a left cut triangle are in order (`PT.XT_gap`). -/
theorem gapL (c : Fin L.nC) : L.XTq (L.cc c - 1) < L.XTq (L.cc c) := by
  have hgap := (PT.XT_gap h.gridOK (s := L.cc c) (by have := h.cc4 c; omega)
    (by rw [pt_W]; have := h.ccN c; omega)).1
  have hβ := h.gridOK.β_lt
  rw [XT_cast, XT_cast] at hgap
  have : ((L.XTq (L.cc c - 1) : ℚ) : ℝ) < L.XTq (L.cc c) := by linarith
  exact_mod_cast this

/-- The seams of a right cut triangle are in order (`PT.XT_gap`). -/
theorem gapR (c : Fin L.nC) : L.XTq (L.cc c) < L.XTq (L.cc c + 1) := by
  have hgap := (PT.XT_gap h.gridOK (s := L.cc c + 1) (by omega)
    (by rw [pt_W]; have := h.ccN c; omega)).1
  have hβ := h.gridOK.β_lt
  rw [Nat.add_sub_cancel, XT_cast, XT_cast] at hgap
  have : ((L.XTq (L.cc c) : ℚ) : ℝ) < L.XTq (L.cc c + 1) := by linarith
  exact_mod_cast this

/-- **The numeric conditions give the facts used by the output pieces**, given the extra height
of the tall plugs and the heights of the cut corners. -/
theorem pok (hht : 0 ≤ L.ht) (hc : ∀ c, 0 < L.hcut c) : L.POK where
  N0 := by have := h.N6; omega
  pl0 := h.pl0
  ht0 := hht
  sg0 b := by linarith [(h.sg b).1]
  aL0 i := h.δ0.trans_le (h.aL i).1
  aR0 i := h.δ0.trans_le (h.aR i).1
  gL0 c := h.gm0.trans_le (h.gL c).1
  gR0 c := h.gm0.trans_le (h.gR c).1
  fL0 c := by linarith [(h.fL c).1]
  fR0 c := by linarith [(h.fR c).1]
  hcut0 := hc
  gapL := h.gapL
  gapR := h.gapR

end OK

namespace POK

variable {L} (hP : L.POK)
include hP

theorem Nq0 : (0 : ℚ) < L.N := by exact_mod_cast hP.N0

theorem dL0 (c : Fin L.nC) : 0 < L.dLq c := mul_pos (hP.gL0 c) (sub_pos.2 (hP.gapL c))

theorem dR0 (c : Fin L.nC) : 0 < L.dRq c := mul_pos (hP.gR0 c) (sub_pos.2 (hP.gapR c))

theorem plT0 : 0 < L.pl + L.ht := by have := hP.pl0; have := hP.ht0; linarith

end POK

/-! ## The output pieces of a layout -/

variable {L}

/-- The left anchor `i`: `(0, Y - 1/5)`, `(aL/5, Y)`, `(0, Y + 1/5)` with `Y = Yq (ar i) 0`. -/
def ancLV (hP : L.POK) (i : Fin L.nA) : VL := Pc'.ancL (L.Yq (L.ar i) 0) (L.aL i) (hP.aL0 i)

/-- The right anchor `i`: `(N - aR/5, Y)`, `(N, Y - 1/5)`, `(N, Y + 1/5)` with
`Y = Yq (ar i) (N - 1)`. -/
def ancRV (hP : L.POK) (i : Fin L.nA) : VL :=
  Pc'.ancR L.N (L.Yq (L.ar i) (L.N - 1)) (L.aR i) (hP.aR0 i)

/-- The short plug in the slot `e` of the bit `b` (the template plug). -/
def plugS (hP : L.POK) (b : Fin L.nB) (e : Fin 2) : VL :=
  Pp.plug (L.pxq b e) L.pl (L.sg b) hP.pl0 (hP.sg0 b)

/-- The tall plug of the bit `b` placed in the slot `e`: leg `pl + ht`, slope `sg b`. -/
def plugT (hP : L.POK) (b : Fin L.nB) (e : Fin 2) : VL :=
  Pp.plug (L.pxq b e) (L.pl + L.ht) (L.sg b) hP.plT0 (hP.sg0 b)

/-- The left triangle of the cut `c` (the template piece). -/
def triL0 (hP : L.POK) (c : Fin L.nC) : VL :=
  Pp.triL (L.XTq (L.cc c - 1)) (L.XTq (L.cc c)) L.N (L.dLq c) (L.fL c) (hP.gapL c) (hP.dL0 c)
    (hP.fL0 c)

/-- The left piece of the cut `c` in the output: the vertex `(XT cc, N + hcut c)` added. -/
def cutLO (hP : L.POK) (c : Fin L.nC) : VL :=
  Pp.cutL (L.XTq (L.cc c - 1)) (L.XTq (L.cc c)) L.N (L.dLq c) (L.fL c) (L.hcut c) (hP.gapL c)
    (hP.dL0 c) (hP.fL0 c) (hP.hcut0 c)

/-- The right triangle of the cut `c` (the template piece). -/
def triR0 (hP : L.POK) (c : Fin L.nC) : VL :=
  Pp.triR (L.XTq (L.cc c)) (L.XTq (L.cc c + 1)) L.N (L.dRq c) (L.fR c) (hP.gapR c) (hP.dR0 c)
    (hP.fR0 c)

/-- The right piece of the cut `c` in the output: the vertex `(XT cc, N + hcut c)` added. -/
def cutRO (hP : L.POK) (c : Fin L.nC) : VL :=
  Pp.cutR (L.XTq (L.cc c)) (L.XTq (L.cc c + 1)) L.N (L.dRq c) (L.fR c) (L.hcut c) (hP.gapR c)
    (hP.dR0 c) (hP.fR0 c) (hP.hcut0 c)

/-- The filler below the grid. -/
def fLowV (hP : L.POK) : VL := Pp.fLow L.N hP.Nq0

/-- The filler right of the grid (the template piece). -/
def fRightV (hP : L.POK) : VL := Pp.fRight L.N hP.Nq0

/-- The filler right of the grid in the output, its corner `(N, N)` raised by `hr`. -/
def fRightO (hP : L.POK) (hr : ℚ) (hr0 : 0 < hr) : VL := Pp.fRightO L.N hr hP.Nq0 hr0

/-- The frame hexagon `frameK w N`. -/
def frameV (hP : L.POK) (w : ℚ) (hw : 17 * (L.N : ℚ) < 12 * w) : VL := Pp.frame w L.N hP.Nq0 hw

/-- The lower filler: the pocket with the vertex `(xb, N + hb)` above its top side. -/
def lowFV (hP : L.POK) (xb hb : ℚ) (hx0 : 0 < xb) (hx1 : xb < 17 * (L.N : ℚ) / 12)
    (hb0 : 0 < hb) : VL :=
  Pp.lowF L.N xb hb hP.Nq0 hx0 hx1 hb0

/-! ## The template pieces as vertex lists

The anchors, the short plugs, the template triangles of the cuts and the two template fillers
are the sets of their vertex lists. -/

theorem set_ancLV (hP : L.POK) (i : Fin L.nA) : (L.ancLV hP i).set = HSet (L.pt.L0 (.ancL i)) := by
  rw [ancLV, ← Pc'.hSet_ancL]
  show _ = HSet (L.pt.g.ancL i)
  unfold Tmpl.ancL
  rw [pt_aL, pt_ar, pt_g, GridPar.tmpl_Y, Y_cast]

theorem set_ancRV (hP : L.POK) (i : Fin L.nA) : (L.ancRV hP i).set = HSet (L.pt.L0 (.ancR i)) := by
  rw [ancRV, ← Pc'.hSet_ancR, Rat.cast_natCast]
  show _ = HSet (L.pt.g.ancR i)
  unfold Tmpl.ancR
  rw [pt_aR, pt_ar, pt_W, pt_g, GridPar.tmpl_Y, Y_cast]

theorem set_plugS (hP : L.POK) (b : Fin L.nB) (e : Fin 2) :
    (L.plugS hP b e).set = HSet (L.pt.L0 (.plug b e)) := by
  rw [plugS, Pp.set_plug]
  show _ = HSet (L.pt.plug b e)
  unfold PT.plug
  rw [pt_px, pt_sg, pt_pl]

theorem set_triL0 (hP : L.POK) (c : Fin L.nC) : (L.triL0 hP c).set = HSet (L.pt.L0 (.triL c)) := by
  rw [triL0, Pp.set_triL (L.XTq (L.cc c - 1)) (L.XTq (L.cc c)) L.N (L.dLq c) (L.fL c) (L.gL c)
    (hP.gapL c) (hP.dL0 c) (hP.fL0 c) rfl]
  show _ = HSet (L.pt.triL c)
  unfold PT.triL
  rw [pt_dL, pt_HQ, pt_gL, pt_fL, pt_cc, XT_cast]

theorem set_triR0 (hP : L.POK) (c : Fin L.nC) : (L.triR0 hP c).set = HSet (L.pt.L0 (.triR c)) := by
  rw [triR0, Pp.set_triR (L.XTq (L.cc c)) (L.XTq (L.cc c + 1)) L.N (L.dRq c) (L.fR c) (L.gR c)
    (hP.gapR c) (hP.dR0 c) (hP.fR0 c) rfl]
  show _ = HSet (L.pt.triR c)
  unfold PT.triR
  rw [pt_dR, pt_HQ, pt_gR, pt_fR, pt_cc, XT_cast]

theorem set_fLowV (hP : L.POK) : (L.fLowV hP).set = HSet (L.pt.L0 .fLow) := by
  rw [fLowV, Pp.set_fLow]
  show _ = HSet L.pt.fLow
  unfold PT.fLow
  rw [pt_NQ]

theorem set_fRightV (hP : L.POK) : (L.fRightV hP).set = HSet (L.pt.L0 .fRight) := by
  rw [fRightV, Pp.set_fRight]
  show _ = HSet L.pt.fRight
  unfold PT.fRight
  rw [pt_NQ]

/-- **The frame of a layout is the set of its vertex list.** -/
theorem hSet_frameV (hP : L.POK) (w : ℚ) (hw : 17 * (L.N : ℚ) < 12 * w) :
    HSet (frameK (w : ℝ) (L.N : ℝ)) = (L.frameV hP w hw).set := by
  rw [frameV, ← Pp.hSet_frame, Rat.cast_natCast]

/-- The pocket of the template is the set of its vertex list. -/
theorem set_pocketV (hP : L.POK) : (Pp.pocket L.N hP.Nq0).set = HSet L.pt.pocket := by
  rw [Pp.set_pocket, PT.pocket_eq, pt_NQ]

/-! ## The template pieces inside the output pieces -/

theorem sub_plugT (hP : L.POK) (b : Fin L.nB) (e : Fin 2) :
    HSet (L.pt.L0 (.plug b e)) ⊆ (L.plugT hP b e).set := by
  rw [← set_plugS hP]
  exact Pp.plug_sub _ _ _ _ _ _ _ (by linarith [hP.ht0])

theorem sub_cutLO (hP : L.POK) (c : Fin L.nC) : HSet (L.pt.L0 (.triL c)) ⊆ (L.cutLO hP c).set := by
  rw [← set_triL0 hP]; exact Pp.triL_sub _ _ _ _ _ _ _ _ _ _

theorem sub_cutRO (hP : L.POK) (c : Fin L.nC) : HSet (L.pt.L0 (.triR c)) ⊆ (L.cutRO hP c).set := by
  rw [← set_triR0 hP]; exact Pp.triR_sub _ _ _ _ _ _ _ _ _ _

theorem sub_fRightO (hP : L.POK) (hr : ℚ) (hr0 : 0 < hr) :
    HSet (L.pt.L0 .fRight) ⊆ (L.fRightO hP hr hr0).set := by
  rw [← set_fRightV hP]; exact Pp.fRight_sub _ _ _ _

/-- **The pocket lies in the lower filler.** -/
theorem close_lowFV (hP : L.POK) (xb hb : ℚ) (hx0 : 0 < xb) (hx1 : xb < 17 * (L.N : ℚ) / 12)
    (hb0 : 0 < hb) : Close L.pt.pocket (L.lowFV hP xb hb hx0 hx1 hb0).rows 0 := by
  refine close_of_sub_set ?_
  rw [← set_pocketV hP]
  exact Pp.pocket_sub _ _ _ _ _ _ _

/-! ## Every template piece other than a cell is close to its output piece -/

/-- The output piece of a template piece other than a cell (`none` for the cells): `tall b e`
says whether the slot `e` of the bit `b` holds the tall plug, and `hr` is the raise of the
corner of `fRight`. -/
def outV (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr) :
    PPc L.pt → Option VL
  | .fLow => some (L.fLowV hP)
  | .fRight => some (L.fRightO hP hr hr0)
  | .cell _ => none
  | .ancL i => some (L.ancLV hP i)
  | .ancR i => some (L.ancRV hP i)
  | .plug b e => some (if tall b e then L.plugT hP b e else L.plugS hP b e)
  | .triL c => some (L.cutLO hP c)
  | .triR c => some (L.cutRO hP c)

theorem outV_isSome (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    {j : PPc L.pt} (hj : ∀ k, j ≠ .cell k) : (L.outV hP tall hr hr0 j).isSome := by
  cases j with
  | cell k => exact absurd rfl (hj k)
  | _ => rfl

/-- **Each template piece other than a cell lies in its output piece.** -/
theorem sub_outV (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    {j : PPc L.pt} {V : VL} (h : L.outV hP tall hr hr0 j = some V) : HSet (L.pt.L0 j) ⊆ V.set := by
  cases j with
  | fLow =>
    obtain rfl := Option.some.inj h
    exact (set_fLowV hP).symm.subset
  | fRight =>
    obtain rfl := Option.some.inj h
    exact sub_fRightO hP hr hr0
  | cell k => exact absurd h (by simp [outV])
  | ancL i =>
    obtain rfl := Option.some.inj h
    exact (set_ancLV hP i).symm.subset
  | ancR i =>
    obtain rfl := Option.some.inj h
    exact (set_ancRV hP i).symm.subset
  | plug b e =>
    obtain rfl := Option.some.inj h
    by_cases ht : tall b e
    · rw [if_pos ht]; exact sub_plugT hP b e
    · rw [if_neg ht]; exact (set_plugS hP b e).symm.subset
  | triL c =>
    obtain rfl := Option.some.inj h
    exact sub_cutLO hP c
  | triR c =>
    obtain rfl := Option.some.inj h
    exact sub_cutRO hP c

/-- **Each template piece other than a cell is close to its output piece** (with margin `0`, so
with every margin `δ ≥ 0`, `Close.mono`). -/
theorem close_outV (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    {j : PPc L.pt} {V : VL} (h : L.outV hP tall hr hr0 j = some V) : Close (L.pt.L0 j) V.rows 0 :=
  close_of_sub_set (sub_outV hP tall hr hr0 h)

/-- `close_outV` with any margin `δ ≥ 0`. -/
theorem close_outV_of_nonneg (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ)
    (hr0 : 0 < hr) {j : PPc L.pt} {V : VL} (h : L.outV hP tall hr hr0 j = some V) {δ : ℝ}
    (hδ : 0 ≤ δ) : Close (L.pt.L0 j) V.rows δ :=
  (close_outV hP tall hr hr0 h).mono hδ

end PLay

end

end Hull.Per
