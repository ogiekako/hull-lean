import Cham.TMOutM
import SquareTM

/-!
# ETR-INV reduces to translational convex-hull area minimization

The map `cs ↦ outIn (sys_WF _) (eOf _ _) _` of `Cham/Yes` is correct (`area_correct`) and is
computed by a polynomial-time machine: the context machine `ctxTM` followed by the vertex lists
`ptsAllT` and the budget `budT` (`encode_out` identifies the encodings).
-/

open ConnLean
open private connToRaw encodeConn_eq_encRawConn from ConnLean.TM2Triangulate

namespace Hull.Cham.TM

open Sig Lay

/-- A polygon from its list of vertices. -/
def rawL (l : List (ℚ × ℚ)) : RawRatPoly := (l.length - 3, l)

theorem rawPoly_vl (V : VL) : Cuts.rawPoly V.poly = rawL (V.L.map Prod.fst) := by
  unfold Cuts.rawPoly rawL
  rw [List.length_map]
  refine Prod.ext rfl ?_
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange]
    have := V.length_eq
    show V.m + 3 = V.L.length
    omega
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    show (V.L.getD ((k : ZMod (V.m + 3)).val) (((0 : ℚ), (0 : ℚ)), 0)).1 = _
    have hk : k < V.m + 3 := by simp only [List.length_map, List.length_finRange] at h1; exact h1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk, List.getD_eq_getElem]

theorem ofFn_get_map {α β : Type} (l : List α) (F : α → β) :
    List.ofFn (fun i : Fin l.length => F (l.get i)) = l.map F := by
  apply List.ext_getElem <;> simp

/-- The output as numbers: piece count, polygons and budget. -/
def outC (c : Ctx) : ℕ × List RawRatPoly × ℚ := ((ptsAll c).length, (ptsAll c).map rawL, budC c)

def encOut (o : ℕ × List RawRatPoly × ℚ) : List Bool :=
  encNat o.1 ++ (encList encRawRatPoly o.2.1 ++ encRat o.2.2)

/-- **The encodings agree.** -/
theorem encode_out (cs : List InvConstraint) :
    encode (outIn (sys_WF (nz_ne cs)) (eOf (Sof cs) (nOf cs)) one_le_pcs) = encOut (outC (ctxOf cs)) := by
  have hW : WF (Sof cs) (nOf cs) := sys_WF (nz_ne cs)
  have hp := pcs_pts cs hW
  show encodeConn (outData hW (eOf (Sof cs) (nOf cs)) one_le_pcs) ++ encRat (budQ _ _ _) = _
  rw [encodeConn_eq_encRawConn]
  show encNat (connToRaw _).1 ++ encList encRawRatPoly (connToRaw _).2 ++ _ = _
  rw [Cuts.raw_list, List.append_assoc,
    show budQ (sys (Lay.nz cs)) (B * (Lay.nz cs).length) (τo (sys (Lay.nz cs)) (B * (Lay.nz cs).length)) =
      budC (ctxOf cs) from (budC_eq cs).symm]
  have h1 : (connToRaw (outData hW (eOf (Sof cs) (nOf cs)) one_le_pcs)).1 = (ptsAll (ctxOf cs)).length := by
    show (pcs (Sof cs) (nOf cs)).length = _
    rw [← hp, List.length_map]
  have h2 : (List.ofFn fun i => Cuts.rawPoly ((outData hW (eOf (Sof cs) (nOf cs)) one_le_pcs).pieces i)) =
      (ptsAll (ctxOf cs)).map rawL := by
    simp only [outData, rawPoly_vl, eOf_apply]
    rw [ofFn_get_map (pcs (Sof cs) (nOf cs))
      (fun p => rawL ((outV hW (τo_Sm (n := nOf cs)) τo_pos p).L.map Prod.fst)), ← hp, List.map_map]
    rfl
  rw [h1, h2]
  rfl

lemma rawLT : PolyTM (encList encPt) encRawRatPoly rawL :=
  PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl)
    (PolyTM.concat (subT (lenT splitPt (PolyTM.id _)) (cT 3)) (PolyTM.id _))

lemma outCT : PolyTM encCtx encOut outC := by
  have hc : PolyTM encCtx encCtx (fun c => c) := PolyTM.id _
  have hr : PolyTM (encProd encCtx (encList encPt)) encRawRatPoly (fun p => rawL p.2) :=
    PolyTM.comp (f := Prod.snd) (g := rawL) PolyTM.snd rawLT
  have hm := mapT (fa := fun c => c) (f := fun _ l => rawL l) (splitEncList splitPt) hc ptsAllT hr
  exact PolyTM.of_enc_eq (fun _ => rfl) (fun _ => rfl)
    (PolyTM.concat (lenT (splitEncList splitPt) ptsAllT) (PolyTM.concat hm budT))

/-- **ETR-INV reduces to translational convex-hull area minimization in polynomial time.** -/
theorem area_reduces : Reduces etrInv (problem .translation .area .convex) := by
  have h0 : PolyTM encCs encOut (fun cs => outC (ctxOf cs)) :=
    PolyTM.comp (f := ctxOf) (g := outC) ctxTM outCT
  obtain ⟨m⟩ := h0
  refine ⟨⟨fun cs => outIn (sys_WF (nz_ne cs)) (eOf (Sof cs) (nOf cs)) one_le_pcs,
    fun cs => area_correct cs _ _, ⟨m.toTM2ComputableAux, m.time, fun cs => ?_⟩⟩⟩
  have e : (problem .translation .area .convex).code
      (outIn (sys_WF (nz_ne cs)) (eOf (Sof cs) (nOf cs)) one_le_pcs) = encOut (outC (ctxOf cs)) :=
    encode_out cs
  rw [e]
  exact m.outputsFun cs

end Hull.Cham.TM

namespace Hull

/-- **The classification with the starting points `ETR ≤ ETR-INV` (formalized), `ETR ≤`
unit-square packing (external) and the perimeter reduction left.** -/
theorem classification_of_als_hard
    (square : Reduces etr Cuts.squarePacking)
    (als_hard : Reduces als (problem .translation .perimeter .convex)) :
    Classification :=
  Inv.classification_of_area square Cham.TM.area_reduces als_hard

end Hull
