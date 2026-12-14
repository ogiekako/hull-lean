import Per.SoundD

/-!
# The chain points of a placement lie in the placed pieces

For a placement of the output of `outIn` with the frame locked (`lock`): every chain point of
`chainW` at its actual position `f + ζ0 e + vec e` (`dspOf`) lies in one of the placed pieces, so
the budget bounds the weighted sum of the chain (`chain_W`).

In the coordinates of the left copy of the frame (placed at `f`), each chain point is a listed
vertex of a vertex list moved by the translation of its piece (`GSys.chain_mem`):

* `V1`, `V2`, `V5`, `V6` are vertices of the left copy; `V3`, `V4` are the vertices `(0, N)`,
  `(0, N - 10 w)` of the right copy, at `f + (w + σ, q)`;
* `BF` is the vertex `(xb, N - 10 w - hb)` of the bottom filler (`Pp.lowB`), at `tB`;
* `RF` is the raised corner `(N, N + hr)` of the right filler (`Pp.fRightO`);
* the posts and the tips of the blocks are the roof tips `tip s` of the top cells of the columns
  `0`, `N - 1` and `ctr j` (`PCellG.roof_mem`, `PLay.ocell_top_roof`);
* the two points of cut `j` are the common vertex `(XT (cc j), N + hcut j)` of its two pieces
  (`Pp.cutL`, `Pp.cutR`).

The roof points are moved by `T k = t k - f` (their adjusted lifts in `dspOf` add back to the
lifts). Only the indices that occur in `chainW` are needed (`CI.InChain`, `inChain_chainW`).
-/

namespace Hull.Per

open Hull.Cham Hull.Core Hull.Core.Expand Real ConnLean Schoenflies

noncomputable section

/-! ## Points of shifted pieces -/

/-- A point `z` of `Plane` moved by `f` is the rational point `a` moved by `s`, coordinatewise. -/
theorem toP_add_eq_qp {z : Plane} {f s : P} {a : ℚ × ℚ} (h0 : z 0 + f 0 = (a.1 : ℝ) + s 0)
    (h1 : z 1 + f 1 = (a.2 : ℝ) + s 1) : toP (z + toP.symm f) = qp a + s := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, toP_apply, PiLp.add_apply, toP_symm_apply, Pi.add_apply, qp0]
    exact h0
  · simp only [Fin.mk_one, toP_apply, PiLp.add_apply, toP_symm_apply, Pi.add_apply, qp1]
    exact h1

/-- A listed vertex of a vertex list, moved by `s`, is a point of the shifted rows. -/
theorem mem_shift_vert {V : VL} {a : (ℚ × ℚ) × ℕ} (ha : a ∈ V.L) {z : Plane} {f s : P}
    (h0 : z 0 + f 0 = (a.1.1 : ℝ) + s 0) (h1 : z 1 + f 1 = (a.1.2 : ℝ) + s 1) :
    toP (z + toP.symm f) ∈ HSet (V.rows.shift s) := by
  rw [toP_add_eq_qp h0 h1]
  exact mem_shift_add (by rw [VL.hSet]; exact V.mem_set ha)

/-- A listed vertex of the frame of a layout, moved by `s`, is a point of the shifted frame. -/
theorem mem_shift_frame {L : PLay} (hP : L.POK) {w : ℚ} (hw : 17 * (L.N : ℚ) < 12 * w)
    {a : (ℚ × ℚ) × ℕ} (ha : a ∈ (L.frameV hP w hw).L) {z : Plane} {f s : P}
    (h0 : z 0 + f 0 = (a.1.1 : ℝ) + s 0) (h1 : z 1 + f 1 = (a.1.2 : ℝ) + s 1) :
    toP (z + toP.symm f) ∈ HSet ((frameK (w : ℝ) (L.N : ℝ)).shift s) := by
  rw [toP_add_eq_qp h0 h1]
  exact mem_shift_add (by rw [PLay.hSet_frameV hP w hw]; exact VL.mem_set _ ha)

/-- The tip of a roof is a listed vertex of the cell. -/
theorem PCellG.roof_mem {g : PCellG} {t : ℚ × ℚ} (h : g.roof = some t) : (t, 6) ∈ g.verts := by
  unfold PCellG.verts
  rw [h]
  simp

/-- The roof of a top cell of the output is the tip of its column. -/
theorem PLay.ocell_top_roof (L : PLay) {s : ℕ} (hN : 1 ≤ L.N) :
    (L.ocell true s (L.N - 1)).roof = L.tip s := by
  show (if true = true ∧ L.N - 1 + 1 = L.N then L.tip s else none) = L.tip s
  rw [if_pos ⟨rfl, by omega⟩]

/-! ## The indices of the chain -/

/-- The chain points that occur in `chainW` with `nc` cuts and `nb` blocks: the tips of the blocks
`nc ≤ j < nb`, the cut pieces `j < nc`, and all the others. -/
def CI.InChain (nc nb : ℕ) : CI → Prop
  | .blk j => nc ≤ j ∧ j < nb
  | .cL j => j < nc
  | .cR j => j < nc
  | _ => True

theorem inChain_blkW {θ φ : ℕ → ℝ} {nc nb j : ℕ} (hj : j < nb) :
    ∀ e ∈ blkW θ φ nc j, e.2.2.InChain nc nb := by
  intro e he
  unfold blkW at he
  split_ifs at he with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨not_lt.1 h, hj⟩

theorem inChain_chainW {κ θa θR1 θb : ℝ} {θ φ : ℕ → ℝ} {nc nb : ℕ} :
    ∀ e ∈ chainW κ θa θR1 θb θ φ nc nb, e.2.2.InChain nc nb := by
  intro e he
  simp only [chainW, roofW, blocksW, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.mem_range, List.not_mem_nil, or_false] at he
  rcases he with (rfl | (rfl | ⟨j, hj, h⟩) | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact inChain_blkW hj e h
  all_goals trivial

/-! ## The chain points in the placed pieces -/

namespace GSys

variable {G : GSys} {Pa : LPar}

/-- The tip of the top cell of column `s` is a listed vertex of its output piece. -/
theorem top_tip_mem (hP : (G.play Pa).POK) (tall : Fin (G.play Pa).nB → Fin 2 → Bool) (hr : ℚ)
    (hr0 : 0 < hr) (w : ℚ) (hw : 17 * ((G.play Pa).N : ℚ) < 12 * w) (xb hb : ℚ) (hx0 : 0 < xb)
    (hx1 : xb < 17 * ((G.play Pa).N : ℚ) / 12) (hb0 : 0 < hb)
    (hg : ∀ s r, s < (G.play Pa).N → r < (G.play Pa).N → ((G.play Pa).ocell true s r).Good)
    {s : ℕ} (hs : s < (G.play Pa).N) (hN : (G.play Pa).N - 1 < (G.play Pa).N) {u : ℚ × ℚ}
    (hu : G.tip Pa s = some u) :
    (u, 6) ∈ ((G.play Pa).pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg
      (.pc ((G.play Pa).pcell hs hN))).L := by
  unfold PLay.pcell
  rw [PLay.pieceV_cell, PCellG.toVL_L]
  exact PCellG.roof_mem (((G.play Pa).ocell_top_roof (by omega)).trans hu)

/-- **Every chain point lies in a placed piece.** -/
theorem chain_mem (hP : (G.play Pa).POK) (tall : Fin (G.play Pa).nB → Fin 2 → Bool) (hr : ℚ)
    (hr0 : 0 < hr) (w : ℚ) (hw : 17 * ((G.play Pa).N : ℚ) < 12 * w) (xb hb : ℚ) (hx0 : 0 < xb)
    (hx1 : xb < 17 * ((G.play Pa).N : ℚ) / 12) (hb0 : 0 < hb)
    (hg : ∀ s r, s < (G.play Pa).N → r < (G.play Pa).N → ((G.play Pa).ocell true s r).Good)
    {f₁ f₂ : P} {t : PPc (G.play Pa).pt → P} {tB : P} {f : P} {sg q : ℝ}
    (hf : (f = f₁ ∧ f₂ = f + ![(w : ℝ) + sg, q]) ∨ (f = f₂ ∧ f₁ = f + ![(w : ℝ) + sg, q]))
    {T : PPc (G.play Pa).pt → P} (hT : ∀ j, (∀ b e, j ≠ .plug b e) → T j = t j - f)
    (i : CI) (hi : i.InChain G.cuts.length Pa.m) :
    ∃ a, toP ((G.ζ0 Pa w xb hb hr + ((G.play Pa).dspOf sg q (tB - f) T).vec (12 / 5)) i +
        toP.symm f) ∈
      HSet (placed (w : ℝ) ((G.play Pa).N : ℝ)
        (fun j => ((G.play Pa).pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc j)).rows)
        ((G.play Pa).lowBV hP w xb hb hx0 hx1 hb0).rows f₁ f₂ t tB a) := by
  have hN : (G.play Pa).N = Pa.N := rfl
  have hNm : Pa.N = 12 * Pa.m + 6 := rfl
  -- the two copies of the frame
  obtain ⟨aL, aR, hL, hR⟩ : ∃ aL aR : LPc (G.play Pa).pt,
      placed (w : ℝ) ((G.play Pa).N : ℝ)
        (fun j => ((G.play Pa).pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc j)).rows)
        ((G.play Pa).lowBV hP w xb hb hx0 hx1 hb0).rows f₁ f₂ t tB aL =
          (frameK (w : ℝ) ((G.play Pa).N : ℝ)).shift f ∧
      placed (w : ℝ) ((G.play Pa).N : ℝ)
        (fun j => ((G.play Pa).pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc j)).rows)
        ((G.play Pa).lowBV hP w xb hb hx0 hx1 hb0).rows f₁ f₂ t tB aR =
          (frameK (w : ℝ) ((G.play Pa).N : ℝ)).shift (f + ![(w : ℝ) + sg, q]) := by
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨.fr1, .fr2, by rw [h1]; rfl, by rw [← h2]; rfl⟩
    · exact ⟨.fr2, .fr1, by rw [h1]; rfl, by rw [← h2]; rfl⟩
  cases i with
  | V1 =>
    refine ⟨aL, ?_⟩
    rw [hL]
    refine mem_shift_frame hP hw
      (a := ((-w, ((G.play Pa).N : ℚ) - 17 * (G.play Pa).N / 5), 7))
      (by simp [PLay.frameV, Pp.frame]) ?_ ?_ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, ptc_zero, ptc_one, add_zero, hN]
  | V2 =>
    refine ⟨aL, ?_⟩
    rw [hL]
    refine mem_shift_frame hP hw
      (a := ((-w + 17 * (G.play Pa).N / 12, ((G.play Pa).N : ℚ)), 6))
      (by simp [PLay.frameV, Pp.frame]) ?_ ?_ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, ptc_zero, ptc_one, add_zero, hN]
  | V3 =>
    refine ⟨aR, ?_⟩
    rw [hR]
    refine mem_shift_frame hP hw (a := ((0, ((G.play Pa).N : ℚ)), 5))
      (by simp [PLay.frameV, Pp.frame]) ?_ ?_ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, PLay.dspOf, PiLp.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hN] <;>
    push_cast <;> ring
  | V4 =>
    refine ⟨aR, ?_⟩
    rw [hR]
    refine mem_shift_frame hP hw (a := ((0, ((G.play Pa).N : ℚ) - 10 * w), 3))
      (by simp [PLay.frameV, Pp.frame]) ?_ ?_ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, PLay.dspOf, PiLp.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hN] <;>
    push_cast <;> ring
  | V5 =>
    refine ⟨aL, ?_⟩
    rw [hL]
    refine mem_shift_frame hP hw
      (a := ((-w + 17 * (G.play Pa).N / 12, ((G.play Pa).N : ℚ) - 10 * w), 1))
      (by simp [PLay.frameV, Pp.frame]) ?_ ?_ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, ptc_zero, ptc_one, add_zero, hN]
  | V6 =>
    refine ⟨aL, ?_⟩
    rw [hL]
    refine mem_shift_frame hP hw
      (a := ((-w, ((G.play Pa).N : ℚ) - 10 * w + 17 * (G.play Pa).N / 5), 0))
      (by simp [PLay.frameV, Pp.frame]) ?_ ?_ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, ptc_zero, ptc_one, add_zero, hN]
  | BF =>
    refine ⟨.bot, mem_shift_vert (V := (G.play Pa).lowBV hP w xb hb hx0 hx1 hb0)
      (a := ((xb, ((G.play Pa).N : ℚ) - 10 * w - hb), 2)) (by simp [PLay.lowBV, Pp.lowB])
      ?_ ?_⟩ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, PLay.dspOf, PiLp.add_apply, Pi.sub_apply,
      hN] <;>
    push_cast <;> ring
  | RF =>
    have hTR := hT .fRight (by intro b e h; cases h)
    refine ⟨.pc .fRight, mem_shift_vert
      (a := ((((G.play Pa).N : ℚ), ((G.play Pa).N : ℚ) + hr), 7))
      (by simp [PLay.pieceV, PLay.pcV, PLay.fRightO, Pp.fRightO]) ?_ ?_⟩ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, Dsp.adj, PLay.dspOf, PiLp.add_apply,
      Pi.sub_apply, hTR, hN] <;>
    push_cast <;> ring
  | post1 =>
    have hN1 : (G.play Pa).N - 1 < (G.play Pa).N := by omega
    have hs : 0 < (G.play Pa).N := by omega
    have hTc := hT ((G.play Pa).pcell hs hN1) (by intro b e h; cases h)
    refine ⟨.pc ((G.play Pa).pcell hs hN1), mem_shift_vert
      (top_tip_mem hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg hs hN1
        (u := (1 / 2, (Pa.N : ℚ) + G.h₀ Pa)) (by rw [GSys.tip, if_pos rfl])) ?_ ?_⟩ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, Dsp.adj, PLay.dspOf, PLay.cX, PLay.cY,
      dif_pos (show _ ∧ _ from ⟨hs, hN1⟩), hTc, PiLp.add_apply, Pi.sub_apply] <;>
    push_cast <;> ring
  | post2 =>
    have hN1 : (G.play Pa).N - 1 < (G.play Pa).N := by omega
    have hs := hN1
    have hTc := hT ((G.play Pa).pcell hs hN1) (by intro b e h; cases h)
    refine ⟨.pc ((G.play Pa).pcell hs hN1), mem_shift_vert
      (top_tip_mem hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg hs hN1
        (u := ((Pa.N : ℚ) - 1 / 2, (Pa.N : ℚ) + G.h₀ Pa + G.gPost Pa))
        (by rw [GSys.tip, if_neg (by omega),
          if_pos (show (G.play Pa).N - 1 = Pa.N - 1 from rfl)])) ?_ ?_⟩ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, Dsp.adj, PLay.dspOf, PLay.cX, PLay.cY,
      dif_pos (show _ ∧ _ from ⟨hs, hN1⟩), hTc, PiLp.add_apply, Pi.sub_apply] <;>
    push_cast <;> ring
  | blk j =>
    obtain ⟨hj0, hj1⟩ := hi
    have hN1 : (G.play Pa).N - 1 < (G.play Pa).N := by omega
    have hs : GSys.ctr j < (G.play Pa).N := by unfold GSys.ctr; omega
    have hTc := hT ((G.play Pa).pcell hs hN1) (by intro b e h; cases h)
    have hu : G.tip Pa (GSys.ctr j) = some (G.xC Pa j, (Pa.N : ℚ) + G.h₀ Pa + G.gC Pa j) := by
      have e : GSys.ctr j / 12 = j := by unfold GSys.ctr; omega
      rw [GSys.tip, if_neg (by unfold GSys.ctr; omega), if_neg (by unfold GSys.ctr; omega),
        if_pos (by unfold GSys.ctr; omega), e, GSys.xC, if_neg (by omega)]
      unfold GSys.ctr
      push_cast
      ring_nf
    refine ⟨.pc ((G.play Pa).pcell hs hN1), mem_shift_vert
      (top_tip_mem hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg hs hN1 hu) ?_ ?_⟩ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, Dsp.adj, PLay.dspOf, PLay.cX, PLay.cY,
      dif_pos (show _ ∧ _ from ⟨hs, hN1⟩), hTc, PiLp.add_apply, Pi.sub_apply] <;>
    push_cast <;> ring
  | cL j =>
    have hj : j < G.cuts.length := hi
    have hc : j < (G.play Pa).nC := hi
    have hTc := hT (.triL ⟨j, hc⟩) (by intro b e h; cases h)
    have hv : (((G.play Pa).XTq ((G.play Pa).cc ⟨j, hc⟩),
        ((G.play Pa).N : ℚ) + (G.play Pa).hcut ⟨j, hc⟩), 6) =
        ((G.xC Pa j, (Pa.N : ℚ) + G.h₀ Pa + G.gC Pa j), 6) := by
      rw [GSys.xC, if_pos hj]
      show ((Pa.xq (Pa.N - 1) (GSys.ctr j + 1), (Pa.N : ℚ) + (G.h₀ Pa + G.gC Pa j)), 6) = _
      rw [show GSys.ctr j + 1 = 12 * j + 7 by unfold GSys.ctr; ring, add_assoc]
    refine ⟨.pc (.triL ⟨j, hc⟩), mem_shift_vert
      (a := ((G.xC Pa j, (Pa.N : ℚ) + G.h₀ Pa + G.gC Pa j), 6))
      (by rw [← hv]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)))) ?_ ?_⟩ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, Dsp.adj, PLay.dspOf, PLay.tL,
      dif_pos hc, hTc, PiLp.add_apply, Pi.sub_apply] <;>
    push_cast <;> ring
  | cR j =>
    have hj : j < G.cuts.length := hi
    have hc : j < (G.play Pa).nC := hi
    have hTc := hT (.triR ⟨j, hc⟩) (by intro b e h; cases h)
    have hv : (((G.play Pa).XTq ((G.play Pa).cc ⟨j, hc⟩),
        ((G.play Pa).N : ℚ) + (G.play Pa).hcut ⟨j, hc⟩), 7) =
        ((G.xC Pa j, (Pa.N : ℚ) + G.h₀ Pa + G.gC Pa j), 7) := by
      rw [GSys.xC, if_pos hj]
      show ((Pa.xq (Pa.N - 1) (GSys.ctr j + 1), (Pa.N : ℚ) + (G.h₀ Pa + G.gC Pa j)), 7) = _
      rw [show GSys.ctr j + 1 = 12 * j + 7 by unfold GSys.ctr; ring, add_assoc]
    refine ⟨.pc (.triR ⟨j, hc⟩), mem_shift_vert
      (a := ((G.xC Pa j, (Pa.N : ℚ) + G.h₀ Pa + G.gC Pa j), 7))
      (by rw [← hv]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)))) ?_ ?_⟩ <;>
    simp only [Pi.add_apply, GSys.ζ0, GSys.ζq, Dsp.vec, Dsp.adj, PLay.dspOf, PLay.tR,
      dif_pos hc, hTc, PiLp.add_apply, Pi.sub_apply] <;>
    push_cast <;> ring

end GSys

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {Pa : LPar}

/-- **The chain at the actual points is within the budget.** -/
theorem chain_W (_h : SysPar C k σ αη Pa) (hrp : RoofPar (sys C k σ αη) Pa)
    (hP : ((sys C k σ αη).play Pa).POK)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr) (w : ℚ)
    (hw : 17 * (((sys C k σ αη).play Pa).N : ℚ) < 12 * w) (xb hb : ℚ) (hx0 : 0 < xb)
    (hx1 : xb < 17 * (((sys C k σ αη).play Pa).N : ℚ) / 12) (hb0 : 0 < hb)
    (hg : ∀ s r, s < ((sys C k σ αη).play Pa).N → r < ((sys C k σ αη).play Pa).N →
      (((sys C k σ αη).play Pa).ocell true s r).Good)
    {f₁ f₂ : P} {t : PPc ((sys C k σ αη).play Pa).pt → P} {tB : P} {B : ℝ}
    (hbud : Budget (placed (w : ℝ) (((sys C k σ αη).play Pa).N : ℝ)
      (fun j => (((sys C k σ αη).play Pa).pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg
        (.pc j)).rows)
      (((sys C k σ αη).play Pa).lowBV hP w xb hb hx0 hx1 hb0).rows f₁ f₂ t tB) B)
    {f : P} {sg q : ℝ} (hf : (f = f₁ ∧ f₂ = f + ![(w : ℝ) + sg, q]) ∨
      (f = f₂ ∧ f₁ = f + ![(w : ℝ) + sg, q]))
    {T : PPc ((sys C k σ αη).play Pa).pt → P} (hT : ∀ j, (∀ b e, j ≠ .plug b e) → T j = t j - f)
    (φ : ℕ → ℝ) (hφ : ∀ j < (sys C k σ αη).cuts.length,
      θr (sys C k σ αη) Pa (j + 1) ≤ φ j ∧ φ j ≤ θr (sys C k σ αη) Pa j) :
    twtI (chainW κF (θa Pa) (θR1 Pa) (θb Pa) (θr (sys C k σ αη) Pa) φ (sys C k σ αη).cuts.length Pa.m)
      ((sys C k σ αη).ζ0 Pa w xb hb hr +
        (((sys C k σ αη).play Pa).dspOf sg q (tB - f) T).vec (12 / 5)) ≤ B := by
  set l := chainW κF (θa Pa) (θR1 Pa) (θb Pa) (θr (sys C k σ αη) Pa) φ
    (sys C k σ αη).cuts.length Pa.m with hl
  set ζ := (sys C k σ αη).ζ0 Pa w xb hb hr +
    (((sys C k σ αη).play Pa).dspOf sg q (tB - f) T).vec (12 / 5)
  haveI : Nonempty (Fin l.length) := ⟨⟨0, by simp [hl, chainW]⟩⟩
  have hW := chain_le_W (fun i : Fin l.length => ζ (l.get i).2.2) (hrp.chainOrd hφ) ζ
    (fun e he => by obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he; exact ⟨i, rfl⟩)
  refine hW.trans ?_
  rw [← W_shift _ (toP.symm f)]
  exact hbud _ _ fun i => GSys.chain_mem hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg hf hT _
    (inChain_chainW _ (List.get_mem _ _))

end Sys

end

end Hull.Per
