import Per.TMPCtx
import Per.TMGrid
import Per.TMOutBase

/-!
# ALS reduces to translational convex-hull perimeter minimization, and the full classification

Assembles the polynomial-time reduction `als_hard : Reduces als (problem .translation .perimeter .convex)`:
from an `ALS.Instance` `I`, `pctxOf_tm` computes the context `pctxOf (coreOf I) (qOf I)`,
`ptsAllCT` computes the vertex lists of every output piece in the order of `lpcList`, and `budCT`
computes the rational perimeter budget `BqOf`. The correctness combines `CoreSize.coreOf_correct`
with `Param.core_iff_outIn`.

Plugging `als_hard` into `Hull.classification_of_als_hard` (`Cham/AreaTM.lean`) yields the full
2 × 2 × 2 complexity classification `Hull.classification` from the single external assumption
`square : Reduces etr Cuts.squarePacking` (Abrahamsen–Miltzow–Seiferth).
-/

open ConnLean
open private connToRaw encodeConn_eq_encRawConn from ConnLean.TM2Triangulate

namespace Hull.Per.TM

open Hull.Cham.TM Hull.Core Hull.Core.Expand Hull.Per.Param

/-! ## All output pieces in the order of `lpcList` -/

/-- The vertex lists of all output pieces, in the order of `lpcList`. -/
def ptsAllC (c : PCtx) : List (List (ℚ × ℚ)) :=
  [framePtsC c, framePtsC c, fLowPtsC c, fRightPtsC c] ++
    cellsPtsC c ++ ancLsPtsC c ++ ancRsPtsC c ++ plugsPtsC c ++
    triLsPtsC c ++ triRsPtsC c ++ [lowBPtsC c]

lemma ptsAllCT : PolyTM encPCtx (encList (encList encPt)) ptsAllC := by
  have hc : PolyTM encPCtx encPCtx (fun c => c) := PolyTM.id _
  have hhead : PolyTM encPCtx (encList (encList encPt))
      (fun c => [framePtsC c, framePtsC c, fLowPtsC c, fRightPtsC c]) :=
    consT (framePtsCT hc) (consT (framePtsCT hc)
      (consT (fLowPtsCT hc) (consT (fRightPtsCT hc) (cT []))))
  have htail : PolyTM encPCtx (encList (encList encPt)) (fun c => [lowBPtsC c]) :=
    consT (lowBPtsCT hc) (cT [])
  exact PolyTM.of_eq (fun _ => rfl)
    (appT (appT (appT (appT (appT (appT (appT hhead cellsPtsCatCT) ancLsPtsCT)
      ancRsPtsCatCT) plugsPtsCT) triLsPtsCT) triRsPtsCT) htail)

/-- The output of the perimeter reduction as `(piece count, raw polygons, budget)`. -/
def perOutC (c : PCtx) : ℕ × List RawRatPoly × ℚ :=
  ((ptsAllC c).length, (ptsAllC c).map rawL, budC c)

lemma perOutCT : PolyTM encPCtx encOut perOutC := by
  have hc : PolyTM encPCtx encPCtx (fun c => c) := PolyTM.id _
  have hr : PolyTM (encProd encPCtx (encList encPt)) encRawRatPoly (fun p => rawL p.2) :=
    PolyTM.comp (f := Prod.snd) (g := rawL) PolyTM.snd rawLT
  have hm := mapT (fa := fun c => c) (f := fun _ l => rawL l) (splitEncList splitPt) hc ptsAllCT hr
  exact PolyTM.of_eq (fun _ => rfl)
    (PolyTM.concat (lenT (splitEncList splitPt) ptsAllCT) (PolyTM.concat hm budCT))

/-! ## Agreement with `outInOf` -/

private abbrev paOf (C : Core.Instance) : LPar := lparOf (mOf C (kOf C))

private abbrev gOf (C : Core.Instance) (q : ℕ) : GSys :=
  Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q) (αηOf (BOf (12 * mOf C (kOf C) + 6)))

private abbrev layOf (C : Core.Instance) (q : ℕ) : PLay := (gOf C q).play (paOf C)

private theorem cellsPtsC_eq (C : Core.Instance) (q : ℕ)
    (hP : (layOf C q).POK)
    (hr0 : 0 < (gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
    (hw : 17 * ((layOf C q).N : ℚ) < 12 * (gOf C q).wF (paOf C))
    (hx0 : 0 < (gOf C q).xb (paOf C))
    (hx1 : (gOf C q).xb (paOf C) < 17 * ((layOf C q).N : ℚ) / 12)
    (hb0 : 0 < (gOf C q).hb (paOf C))
    (hg : ∀ s r, s < (layOf C q).N → r < (layOf C q).N → ((layOf C q).ocell true s r).Good) :
    (((List.finRange (layOf C q).N).flatMap fun r =>
        (List.finRange (layOf C q).N).map fun s =>
          LPc.pc (.cell (mkPCell (layOf C q) s r))).map fun a =>
        ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
          hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
          hx0 hx1 hb0 hg a).L.map Prod.fst) =
      cellsPtsC (pctxOf C q) := by
  have hN : (layOf C q).N = (pctxOf C q).N := by
    simp [pctxOf_N, layOf, GSys.play, paOf, LPar.N, lparOf]
  rw [List.map_flatMap]
  have hstep : ∀ (r s : Fin (layOf C q).N),
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg (.pc (.cell (mkPCell (layOf C q) s r)))).L.map Prod.fst =
      ocellPtsC (pctxOf C q) s.val r.val := by
    intro r s
    have h0 : ((mkPCell (layOf C q) s r 0 : Fin _) : ℕ) = s.val := by
      simp [mkPCell]
    have h1 : ((mkPCell (layOf C q) s r 1 : Fin _) : ℕ) = r.val := by
      simp [mkPCell]
    show (((layOf C q).ocell true (mkPCell (layOf C q) s r 0)
      (mkPCell (layOf C q) s r 1)).toVL
        (hg _ _ (mkPCell (layOf C q) s r 0).isLt (mkPCell (layOf C q) s r 1).isLt)).L.map Prod.fst = _
    rw [PCellG.toVL_L, h0, h1]
    exact (ocellPtsC_eq C q s.val r.val).symm
  have hfn :
      ((List.finRange (layOf C q).N).flatMap fun r =>
        ((List.finRange (layOf C q).N).map fun s =>
          LPc.pc (.cell (mkPCell (layOf C q) s r))).map fun a =>
        ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
          hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
          hx0 hx1 hb0 hg a).L.map Prod.fst) =
      (List.finRange (layOf C q).N).flatMap fun r =>
        (List.finRange (layOf C q).N).map fun s => ocellPtsC (pctxOf C q) s.val r.val := by
    congr 1; funext r
    rw [List.map_map]
    congr 1; funext s
    exact hstep r s
  rw [hfn, fin_grid (layOf C q).N (layOf C q).N (fun s r => ocellPtsC (pctxOf C q) s r), hN]
  rfl

private theorem ancRsPtsC_eq (C : Core.Instance) (q : ℕ)
    (hP : (layOf C q).POK)
    (hr0 : 0 < (gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
    (hw : 17 * ((layOf C q).N : ℚ) < 12 * (gOf C q).wF (paOf C))
    (hx0 : 0 < (gOf C q).xb (paOf C))
    (hx1 : (gOf C q).xb (paOf C) < 17 * ((layOf C q).N : ℚ) / 12)
    (hb0 : 0 < (gOf C q).hb (paOf C))
    (hg : ∀ s r, s < (layOf C q).N → r < (layOf C q).N → ((layOf C q).ocell true s r).Good) :
    ((List.finRange (layOf C q).nA).map fun i =>
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg (.pc (.ancR i))).L.map Prod.fst) =
      ancRsPtsC (pctxOf C q) := by
  have h1 : ∀ i : Fin (layOf C q).nA,
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg (.pc (.ancR i))).L.map Prod.fst =
      ancRPtsC (pctxOf C q) i.val := fun i => (ancRPtsC_eq C q hP i).symm
  simp_rw [h1]
  change (List.finRange (layOf C q).nA).map (fun i : Fin (layOf C q).nA => ancRPtsC (pctxOf C q) i.val) = _
  rw [fin_map (layOf C q).nA (ancRPtsC (pctxOf C q))]
  unfold ancRsPtsC
  have hmin : min (pctxOf C q).nSig (pctxOf C q).m = (pctxOf C q).nSig :=
    Nat.min_eq_left (pctxOf_nSig_le_m C q)
  rw [hmin]
  rfl

private theorem per_pcs_pts (C : Core.Instance) (q : ℕ)
    (hP : (layOf C q).POK)
    (hr0 : 0 < (gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
    (hw : 17 * ((layOf C q).N : ℚ) < 12 * (gOf C q).wF (paOf C))
    (hx0 : 0 < (gOf C q).xb (paOf C))
    (hx1 : (gOf C q).xb (paOf C) < 17 * ((layOf C q).N : ℚ) / 12)
    (hb0 : 0 < (gOf C q).hb (paOf C))
    (hg : ∀ s r, s < (layOf C q).N → r < (layOf C q).N → ((layOf C q).ocell true s r).Good) :
    (lpcList (layOf C q)).map (fun a =>
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg a).L.map Prod.fst) =
      ptsAllC (pctxOf C q) := by
  unfold lpcList ptsAllC
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [framePtsC_eq_fr1 C q hP hr0 hw hx0 hx1 hb0 hg,
      framePtsC_eq_fr2 C q hP hr0 hw hx0 hx1 hb0 hg,
      fLowPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg,
      fRightPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg,
      lowBPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg,
      cellsPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg]
  have hL := ancLsPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg
  have hR := ancRsPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg
  have hPl := plugsPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg
  have hTL := triLsPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg
  have hTR := triRsPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg
  simp only [List.map_map, Function.comp_def] at hL hR hPl hTL hTR ⊢
  rw [hL, hR, hTL, hTR]
  have hPl' :
      ((List.finRange (layOf C q).nB).flatMap fun b =>
        (List.finRange 2).map fun e => LPc.pc (.plug b e)).map (fun a =>
        ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
          hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
          hx0 hx1 hb0 hg a).L.map Prod.fst) =
      plugsPtsC (pctxOf C q) := by
    rw [List.map_flatMap]
    simpa only [List.map_map, Function.comp_def] using hPl
  rw [hPl']

/-- The output instance of an `ALS.Instance`. -/
noncomputable def alsOutIn (I : ALS.Instance) : Input .convex :=
  outInOf (CoreSize.coreOf I) (CoreSize.qOf I) (CoreSize.coreOf_WF I) (CoreSize.coreOf_angles I)
    (CoreSize.qOf_ge I).2
    (lpcEquiv (layOf (CoreSize.coreOf I) (CoreSize.qOf I)))
    (one_le_lpcList (layOf (CoreSize.coreOf I) (CoreSize.qOf I)))

/-- **The encodings agree.** -/
theorem encode_alsOutIn (I : ALS.Instance) :
    encode (alsOutIn I) = encOut (perOutC (pctxOf (CoreSize.coreOf I) (CoreSize.qOf I))) := by
  set C := CoreSize.coreOf I
  set q := CoreSize.qOf I
  set L := layOf C q
  have hC := CoreSize.coreOf_WF I
  have hq := (CoreSize.qOf_ge I).2
  set hP := pokOf C q hC hq
  set hr0 := (roofParOf C q hC hq).h₀_add_J_pos
  set hw := hwOf C q hC hq
  set hx0 := (roofParOf C q hC hq).xb_pos
  set hx1 := hx1Of C q hC hq
  set hb0 := (roofParOf C q hC hq).hb_pos
  set hg := ocellGoodOf C q hC hq
  have hp := per_pcs_pts C q hP hr0 hw hx0 hx1 hb0 hg
  show encodeConn (L.outData hP (tall0 L.nB) _ hr0 _ hw _ _ hx0 hx1 hb0 hg
      (lpcEquiv L) (one_le_lpcList L)) ++
      encRat (BqOf C (kOf C) ((1 / 2 : ℚ) ^ q) (αηOf (BOf (12 * mOf C (kOf C) + 6)))
        (lparOf (mOf C (kOf C)))) = _
  rw [encodeConn_eq_encRawConn]
  show encNat (connToRaw _).1 ++ encList encRawRatPoly (connToRaw _).2 ++ _ = _
  rw [Cuts.raw_list, List.append_assoc, ← budC_eq C q]
  have h1 : (connToRaw (L.outData hP (tall0 L.nB) _ hr0 _ hw _ _ hx0 hx1 hb0 hg
      (lpcEquiv L) (one_le_lpcList L))).1 = (ptsAllC (pctxOf C q)).length := by
    show (lpcList L).length = _
    rw [← hp, List.length_map]
  have h2 : (List.ofFn fun i => Cuts.rawPoly ((L.outData hP (tall0 L.nB) _ hr0 _ hw _ _ hx0 hx1 hb0 hg
      (lpcEquiv L) (one_le_lpcList L)).pieces i)) = (ptsAllC (pctxOf C q)).map rawL := by
    simp only [PLay.outData, rawPoly_vl, lpcEquiv_apply]
    rw [ofFn_get_map (lpcList L)
      (fun a => rawL ((L.pieceV hP (tall0 L.nB) _ hr0 _ hw _ _ hx0 hx1 hb0 hg a).L.map Prod.fst)),
      ← hp, List.map_map]
    rfl
  rw [h1, h2]
  rfl

/-! ## The polynomial-time reduction `ALS ≤ HPP^tr[conv]` -/

/-- **ALS reduces to translational convex-hull perimeter minimization in polynomial time.** -/
theorem als_hard : Reduces als (problem .translation .perimeter .convex) := by
  have h0 : PolyTM ALS.code encOut (fun I => perOutC (pctxOf (CoreSize.coreOf I) (CoreSize.qOf I))) :=
    PolyTM.comp (f := fun I => pctxOf (CoreSize.coreOf I) (CoreSize.qOf I)) (g := perOutC) pctxOf_tm perOutCT
  obtain ⟨m⟩ := h0
  refine ⟨⟨alsOutIn, fun I => ?_, ⟨m.toTM2ComputableAux, m.time, fun I => ?_⟩⟩⟩
  · exact (CoreSize.coreOf_correct I).trans
      (core_iff_outIn (CoreSize.coreOf I) (CoreSize.qOf I) (CoreSize.coreOf_WF I)
        (CoreSize.coreOf_angles I) (CoreSize.qOf_ge I).2
        (lpcEquiv (layOf (CoreSize.coreOf I) (CoreSize.qOf I)))
        (one_le_lpcList (layOf (CoreSize.coreOf I) (CoreSize.qOf I))))
  · have e : (problem .translation .perimeter .convex).code (alsOutIn I) =
        encOut (perOutC (pctxOf (CoreSize.coreOf I) (CoreSize.qOf I))) := encode_alsOutIn I
    rw [e]
    exact m.outputsFun I

end Hull.Per.TM

namespace Hull

/-- **The full 2 × 2 × 2 complexity classification of convex-hull packing**, assuming only the
external theorem `square : Reduces etr Cuts.squarePacking` (Abrahamsen–Miltzow–Seiferth). -/
theorem classification (square : Reduces etr Cuts.squarePacking) : Classification :=
  classification_of_als_hard square Per.TM.als_hard

end Hull
