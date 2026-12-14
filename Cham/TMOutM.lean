import Cham.TMBud

/-!
# The machine for the vertices of all output pieces

`ptsAllT` computes `ptsAll`, the vertex lists of the pieces in the order of `pcs`, from the
context.
-/

namespace Hull.Cham.TM

open ConnLean Sig Lay

section

variable {γ : Type} {eg : γ → List Bool} {c : γ → Ctx}

lemma triSeamCT (hc : PolyTM eg encCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encNat (fun x => triSeamC (c x) (j x)) :=
  PolyTM.of_eq (fun _ => rfl)
    (addT (mulT (cT 12) (addT (lLT hc) (mulT (cT 2) (divT hj (cT 2)))))
      (iteEq (modT hj (cT 2)) 0 (cT 4) (cT 8)))

lemma ancLCT (hc : PolyTM eg encCtx c) {i : γ → ℕ} (hi : PolyTM eg encNat i) :
    PolyTM eg (encList encPt) (fun x => ancLC (c x) (i x)) := by
  have hY := YtCT hc (addT (mulT (cT 3) hi) (cT 3)) (cT 0)
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT (cT 0) (rsubT hY (cT (1 / 5))))
      (consT (catT (rdivT (aLCT hc hi) (cT 5)) hY)
        (consT (catT (cT 0) (raddT hY (cT (1 / 5)))) (cT []))))

lemma ancRCT (hc : PolyTM eg encCtx c) {i : γ → ℕ} (hi : PolyTM eg encNat i) :
    PolyTM eg (encList encPt) (fun x => ancRC (c x) (i x)) := by
  have hY := YtCT hc (addT (mulT (cT 3) hi) (cT 3)) (subT (WT hc) (cT 1))
  have hW := castT (WT hc)
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT (rsubT hW (rdivT (aRCT hc hi) (cT 5))) hY)
      (consT (catT hW (rsubT hY (cT (1 / 5))))
        (consT (catT hW (raddT hY (cT (1 / 5)))) (cT []))))

lemma topLCT (hc : PolyTM eg encCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg (encList encPt) (fun x => topLC (c x) (j x)) := by
  have hX := XqCT hc (subT (HT hc) (cT 1)) (triSeamCT hc hj)
  have he := rdivT (rsubT (cT (1 / 5)) (τT hc)) (gOfCT hc hj)
  have hH := castT (HT hc)
  have hHc := rsubT hH (τT hc)
  have ht := tipTCT hc hj
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT (rsubT hX he) hHc)
      (consT (catT hX (rsubT hH (cT (1 / 5))))
        (consT (catT (raddT hX he) hHc)
          (consT (catT (ptX ht) (raddT hH (ptY ht))) (cT [])))))

end

/-- **The machine for the vertices of all output pieces.** -/
lemma ptsAllT : PolyTM encCtx (encList (encList encPt)) ptsAll := by
  have hc : PolyTM encCtx encCtx (fun c => c) := PolyTM.id _
  have hW := castT (WT hc)
  have hH := castT (HT hc)
  have hT := TbCT hc
  have nil : PolyTM encCtx (encList encPt) (fun _ => []) := cT []
  have base : PolyTM encCtx (encList encPt) baseC :=
    PolyTM.of_eq (fun _ => rfl)
      (consT (catT (cT (-7)) (rnegT hT))
        (consT (catT (rdivT hW (cT 2)) (rsubT (rnegT hT) (rdivT (raddT (rdivT hW (cT 2)) (cT 7)) (cT 5))))
          (consT (catT (raddT hW (cT 7)) (rnegT hT))
            (consT (catT (raddT hW (cT 7)) (cT 0)) (consT (catT (cT (-7)) (cT 0)) nil)))))
  have wl : PolyTM encCtx (encList encPt) wlC :=
    PolyTM.of_eq (fun _ => rfl)
      (consT (catT (cT (-7)) (cT 0)) (consT (catT (cT 0) (cT 0))
        (consT (catT (cT 0) hH) (consT (catT (cT (-7)) (rsubT hH (cT 1))) nil))))
  have wr : PolyTM encCtx (encList encPt) wrC :=
    PolyTM.of_eq (fun _ => rfl)
      (consT (catT hW (cT 0)) (consT (catT (raddT hW (cT 7)) (cT 0))
        (consT (catT (raddT hW (cT 7)) (rsubT hH (cT 1))) (consT (catT hW hH) nil))))
  have inner : PolyTM (encProd encCtx encNat) (encList (encList encPt))
      (fun p => (List.range (cap p.1 p.1.W)).map fun s => (cgC p.1 s p.2).verts.map Prod.fst) := by
    have hc' : PolyTM (encProd encCtx encNat) encCtx (fun p => p.1) := PolyTM.fst
    have hcell : PolyTM (encProd (encProd encCtx encNat) encNat) (encList encPt)
        (fun q => (cgC q.1.1 q.2 q.1.2).verts.map Prod.fst) :=
      cellT (fstT PolyTM.fst) PolyTM.snd (sndT PolyTM.fst)
    exact mapT (fa := fun p => p) (f := fun p s => (cgC p.1 s p.2).verts.map Prod.fst)
      splitEncNat (PolyTM.id _) (rangeCapT hc' (WT hc')) hcell
  have cells : PolyTM encCtx (encList (encList encPt)) cellsC :=
    flatMapT (fa := fun c => c) (f := fun c r =>
        (List.range (cap c c.W)).map fun s => (cgC c s r).verts.map Prod.fst)
      splitEncNat hc (rangeCapT hc (HT hc)) inner
  have hc' : PolyTM (encProd encCtx encNat) encCtx (fun p => p.1) := PolyTM.fst
  have aL := mapT (fa := fun c => c) (f := fun c i => ancLC c i) splitEncNat hc
    (rangeCapT hc (nT' hc)) (ancLCT hc' PolyTM.snd)
  have aR := mapT (fa := fun c => c) (f := fun c i => ancRC c i) splitEncNat hc
    (rangeCapT hc (nT' hc)) (ancRCT hc' PolyTM.snd)
  have tp := mapT (fa := fun c => c) (f := fun c j => topLC c j) splitEncNat hc
    (rangeCapT hc (nTT hc)) (topLCT hc' PolyTM.snd)
  exact PolyTM.of_eq (fun _ => rfl)
    (appT (appT (appT (appT (consT base (consT wl (consT wr (cT [])))) cells) aL) aR) tp)

end Hull.Cham.TM
