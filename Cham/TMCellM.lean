import Cham.TMCell
import Cham.TMGridM

/-!
# The machine for the vertices of an output cell

`cellT` computes the vertices of the cell `(s, r)` of the context, in the order of `CellG.verts`.
-/

namespace Hull.Cham.TM

open ConnLean Sig Lay

/-- A rational point, encoded as the two coordinates in a row. -/
abbrev encPt : ℚ × ℚ → List Bool := encCat encRat encRat

lemma splitPt : HasPolySplitter encPt := HasPolySplitter.append splitEncRat splitEncRat

section

variable {γ : Type} {eg : γ → List Bool}

/-! ## Decisions -/

lemma iteP {α : Type} {ea : α → List Bool} {p : γ → Prop} [DecidablePred p] {u w : γ → α}
    (hp : PolyTM eg encBool (fun x => decide (p x))) (hu : PolyTM eg ea u) (hw : PolyTM eg ea w) :
    PolyTM eg ea (fun x => if p x then u x else w x) :=
  PolyTM.of_eq (fun x => by by_cases h : p x <;> simp [h]) (iteT hp hu hw)

lemma dAnd {p q : γ → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyTM eg encBool (fun x => decide (p x))) (hq : PolyTM eg encBool (fun x => decide (q x))) :
    PolyTM eg encBool (fun x => decide (p x ∧ q x)) :=
  PolyTM.of_eq (fun x => by simp) (andT hp hq)

lemma dOr {p q : γ → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyTM eg encBool (fun x => decide (p x))) (hq : PolyTM eg encBool (fun x => decide (q x))) :
    PolyTM eg encBool (fun x => decide (p x ∨ q x)) :=
  PolyTM.of_eq (fun x => by simp) (orT hp hq)

lemma dNot {p : γ → Prop} [DecidablePred p] (hp : PolyTM eg encBool (fun x => decide (p x))) :
    PolyTM eg encBool (fun x => decide (¬ p x)) :=
  PolyTM.of_eq (fun x => by simp) (notT hp)

lemma dEq {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encBool (fun x => decide (f x = g x)) :=
  PolyTM.of_eq (fun x => by by_cases h : f x = g x <;> simp [h]) (beqT hf hg)

lemma dTrue : PolyTM eg encBool (fun _ => decide (true = true)) := cT true

lemma catT {a b : γ → ℚ} (ha : PolyTM eg encRat a) (hb : PolyTM eg encRat b) :
    PolyTM eg encPt (fun x => (a x, b x)) :=
  PolyTM.of_eq (fun _ => rfl) (PolyTM.comp (pairT ha hb) PolyTM.prod_to_cat)

/-! ## The quantities of a context -/

variable {c : γ → Ctx} {s r : γ → ℕ}

lemma pairedT {n : γ → ℕ} (hn : PolyTM eg encNat n) (hr : PolyTM eg encNat r) :
    PolyTM eg encBool (fun x => decide (paired (n x) (r x))) :=
  PolyTM.of_eq (fun _ => decide_eq_decide.mpr Iff.rfl)
    (dAnd (bleT (cT 2) hr) (dAnd (bleT hr (mulT (cT 3) hn)) (dNot (dEq (modT hr (cT 3)) (cT 1)))))

lemma blkAtT (hc : PolyTM eg encCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encBlkP (fun x => blkAt (c x) (j x)) := getDT splitBlkP blkNone (blT hc) hj

lemma floorCT (hc : PolyTM eg encCtx c) (hs : PolyTM eg encNat s) :
    PolyTM eg (encProd encRat encRat) (fun x => floorC (c x) (s x)) := by
  have hb := blkAtT hc (divT hs (cT 12))
  have hq := modT hs (cT 12)
  have hk := fstT hb
  have hl := fstT (sndT hb)
  have hlen := lenT splitTerm (sndT (sndT hl))
  have z : PolyTM eg (encProd encRat encRat) (fun _ => ((0 : ℚ), (0 : ℚ))) := cT (0, 0)
  have m : PolyTM eg (encProd encRat encRat) (fun _ => (-Mf, (0 : ℚ))) := cT (-Mf, 0)
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEq hk 0
      (iteP (dEq (addT hq hlen) (cT 6)) (pairT (fstT hl) (fstT (sndT hl)))
        (iteP (dAnd (bltT (cT 6) (addT hq hlen)) (bltT hq (cT 6))) m z))
      (iteEq hk 1
        (iteP (dOr (dEq hq (cT 3)) (dOr (dEq hq (cT 4)) (dOr (dEq hq (cT 7)) (dEq hq (cT 8))))) m z)
        (iteEq hk 2 (iteP (dEq hq (cT 6)) m z) z)))

lemma flCT (hc : PolyTM eg encCtx c) (hs : PolyTM eg encNat s) :
    PolyTM eg encRat (fun x => flC (c x) (s x)) := by
  have hf := floorCT hc hs
  have ht := τT hc
  refine PolyTM.of_eq (fun x => ?_)
    (raddT (rmulT (fstT hf) (rmulT ht ht)) (rmulT (sndT hf) (rmulT (rmulT ht ht) (rmulT ht ht))))
  unfold flC; ring

theorem topC_dec (c : Ctx) (s : ℕ) :
    decide (s % 12 = 0 ∨ (((blkAt c (s / 12)).1 = 0 ∨ (blkAt c (s / 12)).1 = 2) ∧ s % 12 = 6)) =
      decide (topC c s ≠ .plain) := by
  rw [decide_eq_decide]
  unfold topC
  split_ifs <;> simp_all

lemma topCT (hc : PolyTM eg encCtx c) (hs : PolyTM eg encNat s) :
    PolyTM eg encBool (fun x => decide (topC (c x) (s x) ≠ .plain)) := by
  have hk := fstT (blkAtT hc (divT hs (cT 12)))
  have hq := modT hs (cT 12)
  exact PolyTM.of_eq (fun x => topC_dec (c x) (s x))
    (dOr (dEq hq (cT 0)) (dAnd (dOr (dEq hk (cT 0)) (dEq hk (cT 2))) (dEq hq (cT 6))))

lemma tipYCT (hc : PolyTM eg encCtx c) (hs : PolyTM eg encNat s) :
    PolyTM eg encRat (fun x => tipYC (c x) (s x)) :=
  rmulT (rmulT (τT hc) (raddT (castT hs) (cT (1 / 2))))
    (rsubT (rsubT (castT (WT hc)) (castT hs)) (cT (1 / 2)))

lemma alphaCT (hc : PolyTM eg encCtx c) : PolyTM eg encRat (fun x => alphaC (c x)) :=
  rdivT (cT 1) (rmulT (cT (10 ^ 9)) (castT (WT hc)))

lemma aLCT (hc : PolyTM eg encCtx c) {a : γ → ℕ} (ha : PolyTM eg encNat a) :
    PolyTM eg encRat (fun x => aLC (c x) (a x)) :=
  rdivT (rmulT (alphaCT hc) (raddT (rmulT (cT 2) (castT (nT' hc))) (castT ha)))
    (rmulT (cT 4) (castT (nT' hc)))

lemma aRCT (hc : PolyTM eg encCtx c) {a : γ → ℕ} (ha : PolyTM eg encNat a) :
    PolyTM eg encRat (fun x => aRC (c x) (a x)) :=
  rdivT (rmulT (alphaCT hc) (raddT (rmulT (cT 3) (castT (nT' hc))) (castT ha)))
    (rmulT (cT 4) (castT (nT' hc)))

lemma delCT (hc : PolyTM eg encCtx c) (hr : PolyTM eg encNat r) (hs : PolyTM eg encNat s) :
    PolyTM eg encRat (fun x => delC (c x) (r x) (s x)) :=
  iteT (fstT (stepCT hc hr hs)) (cT 0) (τT hc)

end

/-! ## Optional points -/

theorem opP_ite {p : Prop} [Decidable p] (a b : Option (ℚ × ℚ)) :
    opP (if p then a else b) = if p then opP a else opP b := apply_ite opP p a b

theorem opP_some (u v : ℚ) : opP (some (u, v)) = (true, u, v) := rfl

theorem opP_none : opP none = stNone := rfl

theorem opP_anc (n r : ℕ) (f : ℕ → ℚ × ℚ) :
    opP ((ancOf n r).map f) =
      if r % 3 = 0 ∧ 3 ≤ r ∧ r ≤ 3 * n then (true, (f (r / 3 - 1)).1, (f (r / 3 - 1)).2)
      else stNone := by
  unfold ancOf; split_ifs <;> rfl

theorem opP_tri (c : Ctx) (s : ℕ) (f : ℕ → ℚ × ℚ) :
    opP ((triOfC c s).map f) =
      if s % 12 = 4 ∧ c.lL ≤ s / 12 ∧ (s / 12 - c.lL) % 2 = 0 ∧ s / 12 - c.lL < c.nT then
        (true, (f (s / 12 - c.lL)).1, (f (s / 12 - c.lL)).2)
      else if s % 12 = 8 ∧ c.lL ≤ s / 12 ∧ (s / 12 - c.lL) % 2 = 0 ∧ s / 12 - c.lL + 1 < c.nT then
        (true, (f (s / 12 - c.lL + 1)).1, (f (s / 12 - c.lL + 1)).2)
      else stNone := by
  unfold triOfC; split_ifs <;> rfl

section

variable {γ : Type} {eg : γ → List Bool} {c : γ → Ctx} {s r : γ → ℕ}

lemma ancCond {n : γ → ℕ} (hn : PolyTM eg encNat n) {r : γ → ℕ} (hr : PolyTM eg encNat r) :
    PolyTM eg encBool (fun x => decide (r x % 3 = 0 ∧ 3 ≤ r x ∧ r x ≤ 3 * n x)) :=
  dAnd (dEq (modT hr (cT 3)) (cT 0)) (dAnd (bleT (cT 3) hr) (bleT hr (mulT (cT 3) hn)))

lemma triCond1 (hc : PolyTM eg encCtx c) {s : γ → ℕ} (hs : PolyTM eg encNat s) :
    PolyTM eg encBool (fun x => decide (s x % 12 = 4 ∧ (c x).lL ≤ s x / 12 ∧
      (s x / 12 - (c x).lL) % 2 = 0 ∧ s x / 12 - (c x).lL < (c x).nT)) :=
  dAnd (dEq (modT hs (cT 12)) (cT 4)) (dAnd (bleT (lLT hc) (divT hs (cT 12)))
    (dAnd (dEq (modT (subT (divT hs (cT 12)) (lLT hc)) (cT 2)) (cT 0))
      (bltT (subT (divT hs (cT 12)) (lLT hc)) (nTT hc))))

lemma triCond2 (hc : PolyTM eg encCtx c) {s : γ → ℕ} (hs : PolyTM eg encNat s) :
    PolyTM eg encBool (fun x => decide (s x % 12 = 8 ∧ (c x).lL ≤ s x / 12 ∧
      (s x / 12 - (c x).lL) % 2 = 0 ∧ s x / 12 - (c x).lL + 1 < (c x).nT)) :=
  dAnd (dEq (modT hs (cT 12)) (cT 8)) (dAnd (bleT (lLT hc) (divT hs (cT 12)))
    (dAnd (dEq (modT (subT (divT hs (cT 12)) (lLT hc)) (cT 2)) (cT 0))
      (bltT (addT (subT (divT hs (cT 12)) (lLT hc)) (cT 1)) (nTT hc))))

/-! ## The sides and cuts of a cell -/

variable (hc : PolyTM eg encCtx c) (hs : PolyTM eg encNat s) (hr : PolyTM eg encNat r)

include hc hs hr

lemma xLT : PolyTM eg encRat (fun x => (cgC (c x) (s x) (r x)).xL) :=
  PolyTM.of_eq (fun _ => rfl)
    (iteP (dAnd (pairedT (nT' hc) hr) (dEq hs (cT 0))) (τT hc) (XqCT hc hr hs))

lemma xRT : PolyTM eg encRat (fun x => (cgC (c x) (s x) (r x)).xR) :=
  PolyTM.of_eq (fun _ => rfl)
    (iteP (dAnd (pairedT (nT' hc) hr) (dEq (addT hs (cT 1)) (WT hc)))
      (rsubT (castT (WT hc)) (τT hc)) (XqCT hc hr (addT hs (cT 1))))

lemma yBT : PolyTM eg encRat (fun x => (cgC (c x) (s x) (r x)).yB) :=
  PolyTM.of_eq (fun _ => rfl)
    (iteP (dEq hr (cT 0)) (rnegT (flCT hc hs)) (YtCT hc hr hs))

lemma yTT : PolyTM eg encRat (fun x => (cgC (c x) (s x) (r x)).yT) :=
  PolyTM.of_eq (fun _ => rfl)
    (iteP (dEq (addT hr (cT 1)) (HT hc)) (rsubT (castT (HT hc)) (τT hc))
      (YtCT hc (addT hr (cT 1)) hs))

lemma swT : PolyTM eg encStP (fun x => opP (cgC (c x) (s x) (r x)).sw) := by
  have ha := subT (divT hr (cT 3)) (cT 1)
  have hd := delCT hc hr hs
  refine PolyTM.of_eq (fun x => ?_)
    (iteP (dAnd (bleT (cT 1) hr) (bleT (cT 1) hs))
      (someT (raddT (XqCT hc (subT hr (cT 1)) hs) (rdivT hd (lamCT hc hr hs)))
        (raddT (YtCT hc hr (subT hs (cT 1))) hd))
      (iteP (dEq hs (cT 0))
        (iteP (ancCond (nT' hc) hr)
          (someT (rdivT (aLCT hc ha) (cT 5))
            (rsubT (raddT (YtCT hc hr (cT 0)) (cT (1 / 5))) (rdivT (τT hc) (aLCT hc ha))))
          noneT)
        noneT))
  simp only [cgC, opP_ite, opP_anc, opP_some, opP_none]

lemma seT : PolyTM eg encStP (fun x => opP (cgC (c x) (s x) (r x)).se) := by
  have ha := subT (divT hr (cT 3)) (cT 1)
  refine PolyTM.of_eq (fun x => ?_)
    (iteP (dEq (addT hs (cT 1)) (WT hc))
      (iteP (ancCond (nT' hc) hr)
        (someT (rsubT (castT (WT hc)) (rdivT (aRCT hc ha) (cT 5)))
          (rsubT (raddT (YtCT hc hr (subT (WT hc) (cT 1))) (cT (1 / 5))) (rdivT (τT hc) (aRCT hc ha))))
        noneT)
      noneT)
  simp only [cgC, opP_ite, opP_anc, opP_none]

lemma neT : PolyTM eg encStP (fun x => opP (cgC (c x) (s x) (r x)).ne) := by
  have hr1 := addT hr (cT 1)
  have hs1 := addT hs (cT 1)
  have ha := subT (divT hr1 (cT 3)) (cT 1)
  have hd := delCT hc hr1 hs1
  have hH1 := subT (HT hc) (cT 1)
  have hX := XqCT hc hH1 hs1
  have hj1 := subT (divT hs1 (cT 12)) (lLT hc)
  have hj2 := addT hj1 (cT 1)
  have hcut : PolyTM eg encRat (fun x => 1 / 5 - (c x).τ) := rsubT (cT (1 / 5)) (τT hc)
  have hHf := rsubT (castT (HT hc)) (cT (1 / 5))
  refine PolyTM.of_eq (fun x => ?_)
    (iteP (dAnd (bltT hr1 (HT hc)) (bltT hs1 (WT hc)))
      (someT (rsubT (YtCT hc hr1 hs1) hd) (rsubT (XqCT hc hr1 hs1) (rdivT hd (lamCT hc hr1 hs1))))
      (iteP (dEq hs1 (WT hc))
        (iteP (ancCond (nT' hc) hr1)
          (someT (raddT (rsubT (YtCT hc hr1 (subT (WT hc) (cT 1))) (cT (1 / 5)))
              (rdivT (τT hc) (aRCT hc ha)))
            (rsubT (castT (WT hc)) (rdivT (aRCT hc ha) (cT 5))))
          noneT)
        (iteP (dEq hr1 (HT hc))
          (iteP (triCond1 hc hs1)
            (someT hHf (rsubT hX (rdivT hcut (gOfCT hc hj1))))
            (iteP (triCond2 hc hs1)
              (someT hHf (rsubT hX (rdivT hcut (gOfCT hc hj2))))
              noneT))
          noneT)))
  simp only [cgC, opP_ite, opP_anc, opP_tri, opP_some, opP_none]

lemma nwT : PolyTM eg encStP (fun x => opP (cgC (c x) (s x) (r x)).nw) := by
  have hr1 := addT hr (cT 1)
  have ha := subT (divT hr1 (cT 3)) (cT 1)
  have hH1 := subT (HT hc) (cT 1)
  have hX := XqCT hc hH1 hs
  have hj1 := subT (divT hs (cT 12)) (lLT hc)
  have hj2 := addT hj1 (cT 1)
  have hcut : PolyTM eg encRat (fun x => 1 / 5 - (c x).τ) := rsubT (cT (1 / 5)) (τT hc)
  have hHf := rsubT (castT (HT hc)) (cT (1 / 5))
  refine PolyTM.of_eq (fun x => ?_)
    (iteP (dEq hs (cT 0))
      (iteP (ancCond (nT' hc) hr1)
        (someT (rdivT (aLCT hc ha) (cT 5))
          (raddT (rsubT (YtCT hc hr1 (cT 0)) (cT (1 / 5))) (rdivT (τT hc) (aLCT hc ha))))
        noneT)
      (iteP (dEq hr1 (HT hc))
        (iteP (triCond1 hc hs)
          (someT (raddT hX (rdivT hcut (gOfCT hc hj1))) hHf)
          (iteP (triCond2 hc hs)
            (someT (raddT hX (rdivT hcut (gOfCT hc hj2))) hHf)
            noneT))
        noneT))
  simp only [cgC, opP_ite, opP_anc, opP_tri, opP_none]

lemma roofT : PolyTM eg encStP (fun x => opP (cgC (c x) (s x) (r x)).roof) := by
  refine PolyTM.of_eq (fun x => ?_)
    (iteP (dAnd dTrue (dAnd (dEq (addT hr (cT 1)) (HT hc)) (topCT hc hs)))
      (someT (raddT (castT hs) (cT (1 / 2))) (raddT (castT (HT hc)) (tipYCT hc hs)))
      noneT)
  simp only [cgC, opP_ite, opP_some, opP_none]

omit hc hs hr in
lemma ptsOT {xL xR yB yT : γ → ℚ} {sw se ne nw rf : γ → StP}
    (hxL : PolyTM eg encRat xL) (hxR : PolyTM eg encRat xR) (hyB : PolyTM eg encRat yB)
    (hyT : PolyTM eg encRat yT) (hsw : PolyTM eg encStP sw) (hse : PolyTM eg encStP se)
    (hne : PolyTM eg encStP ne) (hnw : PolyTM eg encStP nw) (hrf : PolyTM eg encStP rf) :
    PolyTM eg (encList encPt)
      (fun x => ptsO (xL x) (xR x) (yB x) (yT x) (sw x) (se x) (ne x) (nw x) (rf x)) := by
  have p : ∀ {a b : γ → ℚ}, PolyTM eg encRat a → PolyTM eg encRat b →
      PolyTM eg encPt (fun x => (a x, b x)) := fun ha hb => catT ha hb
  have nil : PolyTM eg (encList encPt) (fun _ => []) := cT []
  have l1 : ∀ {a : γ → ℚ × ℚ}, PolyTM eg encPt a → PolyTM eg (encList encPt) (fun x => [a x]) :=
    fun ha => consT ha nil
  have l2 : ∀ {a b : γ → ℚ × ℚ}, PolyTM eg encPt a → PolyTM eg encPt b →
      PolyTM eg (encList encPt) (fun x => [a x, b x]) := fun ha hb => consT ha (l1 hb)
  have l3 : ∀ {a b d : γ → ℚ × ℚ}, PolyTM eg encPt a → PolyTM eg encPt b → PolyTM eg encPt d →
      PolyTM eg (encList encPt) (fun x => [a x, b x, d x]) := fun ha hb hd => consT ha (l2 hb hd)
  have f1 := fun {g : γ → StP} (h : PolyTM eg encStP g) => fstT (sndT h)
  have f2 := fun {g : γ → StP} (h : PolyTM eg encStP g) => sndT (sndT h)
  exact appT (iteT (fstT hsw) (l2 (p hxL (f2 hsw)) (p (f1 hsw) hyB)) (l1 (p hxL hyB)))
    (appT (iteT (fstT hse) (l2 (p (f1 hse) hyB) (p hxR (f2 hse))) (l1 (p hxR hyB)))
      (iteT (fstT hrf) (l3 (p hxR hyT) (p (f1 hrf) (f2 hrf)) (p hxL hyT))
        (appT (iteT (fstT hne) (l2 (p hxR (f1 hne)) (p (f2 hne) hyT)) (l1 (p hxR hyT)))
          (iteT (fstT hnw) (l2 (p (f1 hnw) hyT) (p hxL (f2 hnw))) (l1 (p hxL hyT))))))

/-- **The vertices of the cell `(s, r)`.** -/
lemma cellT : PolyTM eg (encList encPt) (fun x => (cgC (c x) (s x) (r x)).verts.map Prod.fst) :=
  PolyTM.of_eq (fun _ => (verts_pts _).symm)
    (ptsOT (xLT hc hs hr) (xRT hc hs hr) (yBT hc hs hr) (yTT hc hs hr) (swT hc hs hr)
      (seT hc hs hr) (neT hc hs hr) (nwT hc hs hr) (roofT hc hs hr))

end

end Hull.Cham.TM
