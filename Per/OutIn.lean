import Per.Lock
import Per.POut
import Per.POutP
import Cham.Yes

/-!
# The output of the perimeter reduction as an input, and the yes-bridge

The pieces of the perimeter output of a rational layout `L : PLay` are indexed by `LPc L.pt`: the
two copies of the frame, the pieces of the upper pocket and the lower filler. Each is a rational
convex vertex list (`PLay.pieceV`): the frame `frameV`, the output cells `ocell true s r` (assumed
good), the other output pieces of the upper pocket as in `PLay.outV`, and the lower filler
`lowBV`. Listed along a bijection `e : Fin n ≃ LPc L.pt` and with a rational budget `B`, they form
an input of the convex problem (`PLay.outIn`).

The lower filler `Pp.lowB` is the reflection of `Pp.lowF` in the line `y = N - 5 w`: it lives in
the frame coordinates of the bottom pocket `pkBot w N` and contains it (`Pp.pkBot_sub_lowB`), so
that it is `Close` to `pkBot w N` as `lock` requires (`PLay.close_lowBV`).

* `yes_per_coords`: under translations, a yes-instance of the perimeter problem whose pieces are
  vertex lists is the same as translations in `P` with disjoint interiors and a hull of small
  perimeter (the perimeter analogue of `Cham.yes_coords` and `Cham.Lay.coords_yes`);
* `PLay.yes_iff`: the same statement for the output, indexed by `LPc L.pt`;
* `PLay.yes_lock`: a yes-instance gives placed regions `placed` with disjoint interiors (`Disj`)
  and the perimeter budget in the form `Budget` consumed by `lock`.
-/

open ConnLean Schoenflies Set MeasureTheory Hull.Cham Matrix

namespace Hull.Per

noncomputable section

deriving instance DecidableEq for LPc
deriving instance Fintype for LPc

/-! ## Yes-instances of the perimeter problem in coordinates -/

/-- The hull of the translated pieces is the plane set of the hull in coordinates. -/
theorem body_trans {d : ConnInstance} {V : Fin d.n → VL} (hV : ∀ i, d.pieces i = (V i).poly)
    {m : Moves d} (ht : ∀ i, (m i).rot 0 = 1 ∧ (m i).rot 1 = 0) :
    body d m = planeSet (convexHull ℝ (⋃ i, Shift (V i).set (toP (m i).trans))) := by
  unfold body
  simp_rw [hV, image_region (ht _)]
  rw [← convexHull_planeSet]
  congr 1
  simp [planeSet, preimage_iUnion]

/-- Under translations, the placed interiors are disjoint iff they are in coordinates. -/
theorem packing_trans {d : ConnInstance} {V : Fin d.n → VL} (hV : ∀ i, d.pieces i = (V i).poly)
    {m : Moves d} (ht : ∀ i, (m i).rot 0 = 1 ∧ (m i).rot 1 = 0) :
    Packing d m ↔ ∀ i j, i ≠ j → Disjoint (interior (Shift (V i).set (toP (m i).trans)))
      (interior (Shift (V j).set (toP (m j).trans))) := by
  unfold Packing
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  rw [hV i, hV j, image_interior (ht i), image_interior (ht j)]
  exact disjoint_planeSet

/-- **Yes-instances of the perimeter problem in coordinates.** -/
theorem yes_per_coords {x : Input .convex} {V : Fin x.data.n → VL}
    (hV : ∀ i, x.data.pieces i = (V i).poly) :
    Yes .translation .perimeter x ↔ 0 ≤ (x.budget : ℝ) ∧ ∃ t : Fin x.data.n → P,
      (∀ i j, i ≠ j → Disjoint (interior (Shift (V i).set (t i)))
        (interior (Shift (V j).set (t j)))) ∧
      Cost.perimeter.measure (planeSet (convexHull ℝ (⋃ i, Shift (V i).set (t i)))) ≤
        ENNReal.ofReal x.budget := by
  unfold Yes
  rw [Rat.cast_nonneg]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨m, hm, hp, hb⟩
    refine ⟨fun i => toP (m i).trans, (packing_trans hV hm).1 hp, ?_⟩
    rwa [body_trans hV hm] at hb
  · rintro ⟨t, hd, hb⟩
    have hm : ∀ i, (Lay.trM (t i)).rot 0 = 1 ∧ (Lay.trM (t i)).rot 1 = 0 :=
      fun i => Lay.trM_rot (t i)
    refine ⟨fun i => Lay.trM (t i), hm, (packing_trans hV hm).2 ?_, ?_⟩
    · simpa only [Lay.toP_trM] using hd
    · rw [body_trans hV hm]
      simpa only [Lay.toP_trM] using hb

/-! ## Hulls of translated vertex lists -/

open scoped Pointwise in
/-- Translation commutes with the convex hull. -/
theorem shift_convexHull (S : Set P) (t : P) :
    Shift (convexHull ℝ S) t = convexHull ℝ (Shift S t) := by
  rw [shift_eq_image, shift_eq_image]
  have e : ∀ K : Set P, (fun x => x + t) '' K = t +ᵥ K := fun K => by
    ext y; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm]
  rw [e, e, convexHull_vadd]

/-- The hull of the translated vertices is the hull of the translated pieces. -/
theorem convexHull_iUnion_shift {ι : Type*} (V : ι → VL) (t : ι → P) :
    convexHull ℝ (⋃ a, Shift (V a).pts (t a)) = convexHull ℝ (⋃ a, Shift (V a).set (t a)) := by
  apply le_antisymm
  · exact convexHull_mono (iUnion_mono fun a => fun y hy => subset_convexHull ℝ _ hy)
  · refine convexHull_min (iUnion_subset fun a => ?_) (convex_convexHull ℝ _)
    rw [VL.set, shift_convexHull]
    exact convexHull_mono (subset_iUnion (fun a => Shift (V a).pts (t a)) a)

/-- Finitely many translated vertex lists have finitely many vertices. -/
theorem finite_iUnion_shift {ι : Type*} [Finite ι] (V : ι → VL) (t : ι → P) :
    (planeSet (⋃ a, Shift (V a).pts (t a))).Finite := by
  refine Set.Finite.preimage toP.injective.injOn (Set.finite_iUnion fun a => ?_)
  rw [shift_eq_image]
  exact (V a).finite_pts.image _

/-- The frame has interior points, e.g. `(-w/2, N - 5 w)`. -/
theorem interior_frameK_nonempty {w N : ℝ} (hN : 0 < N) (hw : 17 * N < 12 * w) :
    (interior (HSet (frameK w N))).Nonempty := by
  have hw0 : 0 < w := by linarith
  refine ⟨![-w / 2, N - 5 * w], mem_interior_frameK ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp only [cons_val_zero, cons_val_one] <;> linarith

/-! ## The lower filler

The lower filler fills the bottom pocket `pkBot w N` (`x ≥ 0`, `y ≥ N - 10 w`,
`12 x + 5 y ≤ 22 N - 50 w`) of the frame coordinates. It is the reflection of `Pp.lowF` in the line
`y = N - 5 w`: the bottom pocket with one more vertex `(xb, N - 10 w - hb)` below its bottom side. -/

namespace Pp

/-- The bottom pocket: `(0, N - 10w)`, `(17N/12, N - 10w)`, `(0, N - 10w + 17N/5)`. -/
def pocketB (w N : ℚ) (hN : 0 < N) : VL where
  L := [((0, N - 10 * w), 1), ((17 * N / 12, N - 10 * w), 4), ((0, N - 10 * w + 17 * N / 5), 7)]
  len := by simp
  ok := by
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simpa using hN

/-- The lower filler: the bottom pocket with the vertex `(xb, N - 10w - hb)` below its bottom
side. -/
def lowB (w N xb hb : ℚ) (hN : 0 < N) (hx0 : 0 < xb) (hx1 : xb < 17 * N / 12) (hb0 : 0 < hb) :
    VL where
  L := [((0, N - 10 * w), 0), ((xb, N - 10 * w - hb), 2), ((17 * N / 12, N - 10 * w), 4),
    ((0, N - 10 * w + 17 * N / 5), 7)]
  len := by simp
  ok := by
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : (0 : ℝ) < xb := by exact_mod_cast hx0
    have h3 : (xb : ℝ) < 17 * N / 12 := by exact_mod_cast hx1
    have h4 : (0 : ℝ) < hb := by exact_mod_cast hb0
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

theorem set_pocketB (w N : ℚ) (hN : 0 < N) :
    (pocketB w N hN).set = HSet (pkBot (w : ℝ) (N : ℝ)) := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [VL.set_tri _ rfl
    (sim_seg _ _ 0 (-1) (10 * (w : ℝ) - N) (17 * (N : ℝ) / 12) (by positivity)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))
    (sim_seg _ _ 12 5 (22 * (N : ℝ) - 50 * w) (17 * (N : ℝ) / 60) (by positivity)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))
    (sim_seg _ _ (-1) 0 0 (17 * (N : ℝ) / 5) (by positivity)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring))]
  exact hSet_congr_mem fun q => by
    simp only [pkBot, List.mem_cons, List.not_mem_nil, or_false]; tauto

theorem pocketB_sub (w N xb hb : ℚ) (hN : 0 < N) (hx0 : 0 < xb) (hx1 : xb < 17 * N / 12)
    (hb0 : 0 < hb) : (pocketB w N hN).set ⊆ (lowB w N xb hb hN hx0 hx1 hb0).set := by
  refine VL.set_subset _ (VL.convex _) fun a ha => ?_
  simp only [pocketB, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact VL.mem_set _ (a := ((0, N - 10 * w), 0)) (by simp [lowB])
  · exact VL.mem_set _ (a := ((17 * N / 12, N - 10 * w), 4)) (by simp [lowB])
  · exact VL.mem_set _ (a := ((0, N - 10 * w + 17 * N / 5), 7)) (by simp [lowB])

/-- **The bottom pocket lies in the lower filler.** -/
theorem pkBot_sub_lowB (w N xb hb : ℚ) (hN : 0 < N) (hx0 : 0 < xb) (hx1 : xb < 17 * N / 12)
    (hb0 : 0 < hb) : HSet (pkBot (w : ℝ) (N : ℝ)) ⊆ (lowB w N xb hb hN hx0 hx1 hb0).set := by
  rw [← set_pocketB w N hN]; exact pocketB_sub w N xb hb hN hx0 hx1 hb0

theorem close_lowB (w N xb hb : ℚ) (hN : 0 < N) (hx0 : 0 < xb) (hx1 : xb < 17 * N / 12)
    (hb0 : 0 < hb) : Close (pkBot (w : ℝ) (N : ℝ)) (lowB w N xb hb hN hx0 hx1 hb0).rows 0 :=
  close_of_sub_set (pkBot_sub_lowB w N xb hb hN hx0 hx1 hb0)

end Pp

namespace PLay

variable {L : PLay}

/-- The lower filler of a layout. -/
def lowBV (hP : L.POK) (w xb hb : ℚ) (hx0 : 0 < xb) (hx1 : xb < 17 * (L.N : ℚ) / 12)
    (hb0 : 0 < hb) : VL :=
  Pp.lowB w L.N xb hb hP.Nq0 hx0 hx1 hb0

/-- **The bottom pocket lies in the lower filler of a layout.** -/
theorem pkBot_sub_lowBV (hP : L.POK) (w xb hb : ℚ) (hx0 : 0 < xb)
    (hx1 : xb < 17 * (L.N : ℚ) / 12) (hb0 : 0 < hb) :
    HSet (pkBot (w : ℝ) (L.N : ℝ)) ⊆ (L.lowBV hP w xb hb hx0 hx1 hb0).set := by
  have := Pp.pkBot_sub_lowB w L.N xb hb hP.Nq0 hx0 hx1 hb0
  rwa [Rat.cast_natCast] at this

/-- The bottom pocket is close to the lower filler (margin `0`; `Close.mono` for larger ones). -/
theorem close_lowBV (hP : L.POK) (w xb hb : ℚ) (hx0 : 0 < xb) (hx1 : xb < 17 * (L.N : ℚ) / 12)
    (hb0 : 0 < hb) : Close (pkBot (w : ℝ) (L.N : ℝ)) (L.lowBV hP w xb hb hx0 hx1 hb0).rows 0 :=
  close_of_sub_set (L.pkBot_sub_lowBV hP w xb hb hx0 hx1 hb0)

end PLay

/-! ## The output pieces -/

namespace PLay

variable {L : PLay}

/-- The output piece of a piece of the upper pocket: the output cell `ocell true s r` for the cell
`(s, r)`, and the piece of `outV` otherwise. -/
def pcV (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    (hg : ∀ s r, s < L.N → r < L.N → (L.ocell true s r).Good) : PPc L.pt → VL
  | .fLow => L.fLowV hP
  | .fRight => L.fRightO hP hr hr0
  | .cell k => (L.ocell true (k 0) (k 1)).toVL (hg _ _ (k 0).isLt (k 1).isLt)
  | .ancL i => L.ancLV hP i
  | .ancR i => L.ancRV hP i
  | .plug b e => if tall b e then L.plugT hP b e else L.plugS hP b e
  | .triL c => L.cutLO hP c
  | .triR c => L.cutRO hP c

/-- **The output pieces**: the frame twice, the output pieces of the upper pocket (`pcV`) and the
lower filler. -/
def pieceV (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr) (w : ℚ)
    (hw : 17 * (L.N : ℚ) < 12 * w) (xb hb : ℚ) (hx0 : 0 < xb) (hx1 : xb < 17 * (L.N : ℚ) / 12)
    (hb0 : 0 < hb) (hg : ∀ s r, s < L.N → r < L.N → (L.ocell true s r).Good) : LPc L.pt → VL
  | .fr1 => L.frameV hP w hw
  | .fr2 => L.frameV hP w hw
  | .pc j => L.pcV hP tall hr hr0 hg j
  | .bot => L.lowBV hP w xb hb hx0 hx1 hb0

variable (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr) (w : ℚ)
  (hw : 17 * (L.N : ℚ) < 12 * w) (xb hb : ℚ) (hx0 : 0 < xb) (hx1 : xb < 17 * (L.N : ℚ) / 12)
  (hb0 : 0 < hb) (hg : ∀ s r, s < L.N → r < L.N → (L.ocell true s r).Good)

/-- A piece of the upper pocket other than a cell is the piece of `outV`, so that `sub_outV`
and `close_outV` apply. -/
theorem pieceV_pc_eq_outV {j : PPc L.pt} (hj : ∀ k, j ≠ .cell k) :
    L.outV hP tall hr hr0 j = some (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc j)) := by
  cases j with
  | cell k => exact absurd rfl (hj k)
  | _ => rfl

/-- The output piece of the cell `k` is the output cell `(k 0, k 1)`. -/
theorem pieceV_cell (k : Cell L.pt.g.D) :
    L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc (.cell k)) =
      (L.ocell true (k 0) (k 1)).toVL (hg _ _ (k 0).isLt (k 1).isLt) := rfl

/-- The output pieces along `e`. -/
def outData {n : ℕ} (e : Fin n ≃ LPc L.pt) (hn : 1 ≤ n) : ConnInstance :=
  ⟨n, hn, fun i => (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (e i)).poly⟩

/-- **The output instance**: the pieces along `e` and the budget `B`. -/
def outIn {n : ℕ} (e : Fin n ≃ LPc L.pt) (hn : 1 ≤ n) (B : ℚ) : Input .convex :=
  ⟨L.outData hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn, fun _ => Lay.convex_poly _, B⟩

/-- There are pieces, so the listing `e` can be taken with `n = Fintype.card (LPc L.pt)`. -/
theorem one_le_card : 1 ≤ Fintype.card (LPc L.pt) := Fintype.card_pos_iff.2 ⟨.fr1⟩

/-- **The bridge.** The output instance is a yes-instance iff `B ≥ 0` and the pieces, indexed by
`LPc L.pt`, can be translated with disjoint interiors and a hull of perimeter at most `B`. -/
theorem yes_iff {n : ℕ} (e : Fin n ≃ LPc L.pt) (hn : 1 ≤ n) (B : ℚ) :
    Yes .translation .perimeter (L.outIn hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn B) ↔
      0 ≤ (B : ℝ) ∧ ∃ t : LPc L.pt → P,
        (∀ a b, a ≠ b →
          Disjoint (interior (Shift (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg a).set (t a)))
            (interior (Shift (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg b).set (t b)))) ∧
        Cost.perimeter.measure (planeSet (convexHull ℝ
          (⋃ a, Shift (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg a).set (t a)))) ≤
          ENNReal.ofReal B := by
  set V := L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg
  rw [yes_per_coords (V := fun i => V (e i)) fun _ => rfl]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t, hd, hb⟩
    refine ⟨fun a => t (e.symm a), fun a b hab => ?_, ?_⟩
    · have := hd (e.symm a) (e.symm b) (e.symm.injective.ne hab)
      simpa only [Equiv.apply_symm_apply] using this
    · have h : (⋃ a, Shift (V a).set (t (e.symm a))) = ⋃ i, Shift (V (e i)).set (t i) := by
        have := e.symm.surjective.iUnion_comp fun i => Shift (V (e i)).set (t i)
        simpa only [Equiv.apply_symm_apply] using this
      rw [h]; exact hb
  · rintro ⟨t, hd, hb⟩
    refine ⟨fun i => t (e i), fun i j hij => hd _ _ (e.injective.ne hij), ?_⟩
    have h : (⋃ i, Shift (V (e i)).set (t (e i))) = ⋃ a, Shift (V a).set (t a) :=
      e.surjective.iUnion_comp fun a => Shift (V a).set (t a)
    exact (congrArg (fun S => Cost.perimeter.measure (planeSet (convexHull ℝ S))) h).trans_le hb

/-- The placed regions of `lock` at the translations `t` are the translated output pieces. -/
theorem hSet_placed (t : LPc L.pt → P) (a : LPc L.pt) :
    HSet (placed (w : ℝ) (L.N : ℝ)
      (fun k => (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc k)).rows)
      (L.lowBV hP w xb hb hx0 hx1 hb0).rows (t .fr1) (t .fr2) (fun k => t (.pc k)) (t .bot) a) =
      Shift (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg a).set (t a) := by
  cases a with
  | fr1 => exact (hSet_shift _ _).trans (by rw [hSet_frameV hP w hw]; rfl)
  | fr2 => exact (hSet_shift _ _).trans (by rw [hSet_frameV hP w hw]; rfl)
  | pc k => exact (hSet_shift _ _).trans (by rw [VL.hSet])
  | bot => exact (hSet_shift _ _).trans (by rw [VL.hSet]; rfl)

/-- **From a yes-instance to the hypotheses of `lock`.** A yes-instance of the output gives the
frames at `f₁`, `f₂`, the pieces of the upper pocket at `t k` and the lower filler at `tB`, with
pairwise disjoint interiors and the perimeter budget `B` in the form `Budget`. -/
theorem yes_lock {n : ℕ} (e : Fin n ≃ LPc L.pt) (hn : 1 ≤ n) (B : ℚ)
    (h : Yes .translation .perimeter (L.outIn hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn B)) :
    ∃ (f₁ f₂ : P) (t : PPc L.pt → P) (tB : P),
      Disj (placed (w : ℝ) (L.N : ℝ)
        (fun k => (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc k)).rows)
        (L.lowBV hP w xb hb hx0 hx1 hb0).rows f₁ f₂ t tB) ∧
      Budget (placed (w : ℝ) (L.N : ℝ)
        (fun k => (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc k)).rows)
        (L.lowBV hP w xb hb hx0 hx1 hb0).rows f₁ f₂ t tB) (B : ℝ) := by
  obtain ⟨hB, t, hd, hper⟩ := (L.yes_iff hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn B).1 h
  set V := L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg
  have hS := L.hSet_placed hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg t
  refine ⟨t .fr1, t .fr2, fun k => t (.pc k), t .bot, fun a b hab => ?_, ?_⟩
  · rw [hS a, hS b]; exact hd a b hab
  have hU : convexHull ℝ (planeSet (⋃ a, Shift (V a).pts (t a))) =
      planeSet (convexHull ℝ (⋃ a, Shift (V a).set (t a))) := by
    rw [convexHull_planeSet, convexHull_iUnion_shift]
  have hsub : ∀ a, Shift (V a).set (t a) ⊆ convexHull ℝ (⋃ a, Shift (V a).set (t a)) := fun a =>
    (subset_iUnion (fun a => Shift (V a).set (t a)) a).trans (subset_convexHull ℝ _)
  refine budget_of_per (finite_iUnion_shift V t) ?_ (fun a => ?_) hB ?_
  · rw [hU, planeSet_interior]
    have hN : (0 : ℝ) < L.N := by exact_mod_cast hP.Nq0
    have hw' : 17 * (L.N : ℝ) < 12 * (w : ℝ) := by exact_mod_cast hw
    obtain ⟨u, hu⟩ := interior_frameK_nonempty hN hw'
    refine ⟨toP.symm (u + t .fr1), ?_⟩
    show toP (toP.symm (u + t .fr1)) ∈ interior (convexHull ℝ (⋃ a, Shift (V a).set (t a)))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    refine interior_mono (hsub .fr1) (mem_interior_shift ?_)
    rw [add_sub_cancel_right]
    rw [hSet_frameV hP w hw] at hu
    exact hu
  · rw [hS a, hU]
    exact preimage_mono (hsub a)
  · rw [hU]
    exact hper

end PLay

end

end Hull.Per
