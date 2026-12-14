import Cham.TMGrid

/-!
# Machines for the grid of a context

Each lemma takes machines for the context and the indices on an environment `γ` and gives a
machine for the value. Loops run over `List.range (cap c m)`, whose length is bounded by the
length of the context.
-/

namespace Hull.Cham.TM

open ConnLean Sig Lay

lemma splitStP : HasPolySplitter encStP := HasPolySplitter.prod (HasPolySplitter.prod splitEncRat)

theorem pl_len_le (c : Ctx) : c.pl.length ≤ (encCtx c).length := by
  have h := encList_length_ge encRat c.pl
  simp only [encCtx, Ctx.toP, encProd_length]
  omega

section

variable {γ : Type} {eg : γ → List Bool} {c : γ → Ctx}

lemma someT {a b : γ → ℚ} (ha : PolyTM eg encRat a) (hb : PolyTM eg encRat b) :
    PolyTM eg encStP (fun x => (true, a x, b x)) := pairT (cT true) (pairT ha hb)

lemma noneT : PolyTM eg encStP (fun _ => stNone) := cT stNone

lemma minT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => min (f x) (g x)) :=
  PolyTM.of_eq (fun x => by
      by_cases h : f x ≤ g x
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)])
    (iteT (bleT hf hg) hf hg)

lemma capT (hc : PolyTM eg encCtx c) {m : γ → ℕ} (hm : PolyTM eg encNat m) :
    PolyTM eg encNat (fun x => cap (c x) (m x)) :=
  PolyTM.of_eq (fun x => by
      unfold cap
      by_cases h : m x ≤ (c x).pl.length
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)])
    (iteT (bleT hm (lenT splitEncRat (plT hc))) hm (lenT splitEncRat (plT hc)))

lemma rangeCapT (hc : PolyTM eg encCtx c) {m : γ → ℕ} (hm : PolyTM eg encNat m) :
    PolyTM eg (encList encNat) (fun x => List.range (cap (c x) (m x))) := by
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hc
  exact PolyTM.listRange (capT hc hm) Q (fun x =>
    le_trans (min_le_right _ _) (le_trans (pl_len_le _) (hQ x)))

lemma parCT (hc : PolyTM eg encCtx c) {k : γ → ℕ} (hk : PolyTM eg encNat k) :
    PolyTM eg encRat (fun x => parC (c x) (k x)) := getDT splitEncRat 0 (plT hc) hk

lemma gOfCT (hc : PolyTM eg encCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encRat (fun x => gOfC (c x) (j x)) :=
  raddT (cT 1) (rdivT (raddT (castT hj) (cT 1)) (rmulT (cT 5) (raddT (castT (nTT hc)) (cT 1))))

lemma sCoCT (hc : PolyTM eg encCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encRat (fun x => sCoC (c x) (j x)) :=
  rsubT (rsubT (castT (WT hc)) (rmulT (cT 24) (castT hj))) (cT (17 / 2))

lemma linStepPT {ts : γ → List (ℕ × ℚ)} {q r : γ → ℕ} (hts : PolyTM eg (encList encTerm) ts)
    (hq : PolyTM eg encNat q) (hr : PolyTM eg encNat r) :
    PolyTM eg encStP (fun x => linStepP (ts x) (q x) (r x)) := by
  have hlen := lenT splitTerm hts
  have hp := getDT splitTerm ((0 : ℕ), (0 : ℚ)) hts (subT (addT hq hlen) (cT 7))
  have hneg := rltT (sndT hp) (cT 0)
  have c1 := andT (bltT (cT 6) (addT hq hlen)) (bleT hq (cT 6))
  have c2 := beqT hr (addT (addT (mulT (cT 3) (fstT hp)) (cT 2)) (iteT hneg (cT 0) (cT 1)))
  have hv := iteT hneg (rnegT (sndT hp)) (rdivT (sndT hp) (cT 2))
  refine PolyTM.of_eq (fun x => ?_) (iteT c1 (iteT c2 (someT hv (cT 0)) noneT) noneT)
  unfold linStepP
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

lemma pStepPT {gP gQ cc : γ → ℚ} {rs ts q r : γ → ℕ} {σ : γ → Bool}
    (hgP : PolyTM eg encRat gP) (hgQ : PolyTM eg encRat gQ) (hcc : PolyTM eg encRat cc)
    (hrs : PolyTM eg encNat rs) (hts : PolyTM eg encNat ts) (hσ : PolyTM eg encBool σ)
    (hq : PolyTM eg encNat q) (hr : PolyTM eg encNat r) :
    PolyTM eg encStP (fun x => pStepP (gP x) (gQ x) (cc x) (rs x) (ts x) (σ x) (q x) (r x)) := by
  have k : PolyTM eg encRat (fun _ => kk) := cT kk
  have a3 := iteT hσ
    (someT (rmulT k (rsubT (cT dd) hgP)) (rmulT (rnegT k) hcc))
    (someT (rdivT (rmulT k (raddT hgP (cT dd))) (cT 2)) (rdivT (rmulT k hcc) (cT 2)))
  have a7 := iteT hσ
    (someT (rdivT (rmulT k (raddT hgQ (cT DD))) (cT 2)) (rdivT (rmulT k hcc) (cT 2)))
    (someT (rmulT k (rsubT (cT DD) hgQ)) (rmulT (rnegT k) hcc))
  have b3 := beqT hr (addT (addT (mulT (cT 3) hrs) (cT 2)) (iteT hσ (cT 0) (cT 1)))
  have b4 := beqT hr (addT (mulT (cT 3) hrs) (cT 4))
  have b7 := beqT hr (addT (addT (mulT (cT 3) hts) (cT 2)) (iteT hσ (cT 1) (cT 0)))
  have b8 := beqT hr (addT (mulT (cT 3) hts) (cT 4))
  have m := iteEq hq 3 (iteT b3 a3 noneT)
    (iteEq hq 4 (iteT b4 (someT (rmulT (rmulT (cT 2) hgP) k) (cT 0)) noneT)
      (iteEq hq 7 (iteT b7 a7 noneT)
        (iteEq hq 8 (iteT b8 (someT (rmulT (rmulT (cT 2) hgQ) k) (cT 0)) noneT)
          noneT)))
  refine PolyTM.of_eq (fun x => ?_) m
  unfold pStepP
  simp only [beq_iff_eq]

lemma bStepPT {ts q r : γ → ℕ} {σ : γ → Bool} (hts : PolyTM eg encNat ts) (hσ : PolyTM eg encBool σ)
    (hq : PolyTM eg encNat q) (hr : PolyTM eg encNat r) :
    PolyTM eg encStP (fun x => bStepP (ts x) (σ x) (q x) (r x)) := by
  have a := iteT hσ (someT (cT (kk * DD)) (cT (9 * kk / 2)))
    (someT (cT (kk * DD / 2)) (cT (-(9 * kk / 4))))
  have b := beqT hr (addT (addT (mulT (cT 3) hts) (cT 2)) (iteT hσ (cT 0) (cT 1)))
  refine PolyTM.of_eq (fun x => ?_) (iteEq hq 6 (iteT b a noneT) noneT)
  unfold bStepP
  simp only [beq_iff_eq]

lemma stepCT (hc : PolyTM eg encCtx c) {r s : γ → ℕ} (hr : PolyTM eg encNat r)
    (hs : PolyTM eg encNat s) : PolyTM eg encStP (fun x => stepC (c x) (r x) (s x)) := by
  have hj := divT (subT hs (cT 1)) (cT 12)
  have hb := getDT splitBlkP blkNone (blT hc) hj
  have hq := subT hs (mulT (cT 12) hj)
  have hg := fstT hb
  have hl := linStepPT (sndT (sndT (fstT (sndT hb)))) hq hr
  have hjl := subT hj (lLT hc)
  have hp := pStepPT (gOfCT hc hjl) (gOfCT hc (addT hjl (cT 1))) (sCoCT hc hj)
    (fstT (sndT (sndT hb))) (fstT (sndT (sndT (sndT hb)))) (sndT (sndT (sndT (sndT hb)))) hq hr
  have hbb := bStepPT (fstT (sndT (sndT (sndT hb)))) (sndT (sndT (sndT (sndT hb)))) hq hr
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEq hs 0 noneT (iteEq hg 0 hl (iteEq hg 1 hp (iteEq hg 2 hbb noneT))))

lemma lamCT (hc : PolyTM eg encCtx c) {r s : γ → ℕ} (hr : PolyTM eg encNat r)
    (hs : PolyTM eg encNat s) : PolyTM eg encRat (fun x => lamC (c x) (r x) (s x)) := by
  have hst := stepCT hc hr hs
  have hu : PolyTM eg encRat (fun x => lamUC (c x) (r x) (s x)) :=
    raddT (cT 3) (rdivT (castT (addT (mulT (subT hr (cT 1)) (subT (WT hc) (cT 1))) hs))
      (castT (addT (mulT (subT (HT hc) (cT 1)) (subT (WT hc) (cT 1))) (cT 1))))
  exact PolyTM.of_eq (fun _ => rfl)
    (iteT (fstT hst) (raddT (fstT (sndT hst)) (rmulT (sndT (sndT hst)) (τT hc))) hu)

lemma rkXCT (hc : PolyTM eg encCtx c) {a s : γ → ℕ} (ha : PolyTM eg encNat a)
    (hs : PolyTM eg encNat s) : PolyTM eg encNat (fun x => rkXC (c x) (a x) (s x)) :=
  PolyTM.of_eq (fun _ => rfl)
    (iteEq ha 0 (addT (mulT (subT (HT hc) (cT 1)) (subT (WT hc) (cT 1))) hs)
      (addT (mulT (subT ha (cT 1)) (subT (WT hc) (cT 1))) hs))

lemma rkYCT (hc : PolyTM eg encCtx c) {a r : γ → ℕ} (ha : PolyTM eg encNat a)
    (hr : PolyTM eg encNat r) : PolyTM eg encNat (fun x => rkYC (c x) (a x) (r x)) :=
  PolyTM.of_eq (fun _ => rfl)
    (iteEq ha 0 (addT (addT (mulT (subT (HT hc) (cT 1)) (subT (WT hc) (cT 1))) (subT (WT hc) (cT 1))) hr)
      (addT (mulT (subT hr (cT 1)) (subT (WT hc) (cT 1))) ha))

end

/-! ## Seams -/

abbrev encCRS : Ctx × ℕ × ℕ → List Bool := encProd encCtx (encProd encNat encNat)

section

variable {γ : Type} {eg : γ → List Bool} {c : γ → Ctx}

lemma XqCT (hc : PolyTM eg encCtx c) {r s : γ → ℕ} (hr : PolyTM eg encNat r)
    (hs : PolyTM eg encNat s) : PolyTM eg encRat (fun x => XqC (c x) (r x) (s x)) := by
  -- the terms, on `((c, r, s), a)`
  have he : PolyTM (encProd encCRS encNat) encRat (fun p =>
      (if p.2 = 0 then (1 : ℚ) else -1) * parC p.1.1 (rkXC p.1.1 p.2 p.1.2.2)) := by
    have hc' : PolyTM (encProd encCRS encNat) encCtx (fun p => p.1.1) := fstT PolyTM.fst
    have ha : PolyTM (encProd encCRS encNat) encNat (fun p => p.2) := PolyTM.snd
    have hs' : PolyTM (encProd encCRS encNat) encNat (fun p => p.1.2.2) := sndT (sndT PolyTM.fst)
    exact rmulT (iteEq ha 0 (cT 1) (cT (-1))) (parCT hc' (rkXCT hc' ha hs'))
  have hrng := rangeCapT hc (minT (HT hc) (addT hr (cT 1)))
  have hsum := rsumT (mapT (fa := fun x => (c x, r x, s x))
    (f := fun e a => (if a = 0 then (1 : ℚ) else -1) * parC e.1 (rkXC e.1 a e.2.2))
    splitEncNat (pairT hc (pairT hr hs)) hrng he)
  have hcond := andT (bltT (cT 0) hs) (bltT hs (WT hc))
  refine PolyTM.of_eq (fun x => ?_) (raddT (castT hs) (iteT hcond hsum (cT 0)))
  unfold XqC
  simp only [Bool.and_eq_true, decide_eq_true_eq]

lemma YtCT (hc : PolyTM eg encCtx c) {r s : γ → ℕ} (hr : PolyTM eg encNat r)
    (hs : PolyTM eg encNat s) : PolyTM eg encRat (fun x => YtC (c x) (r x) (s x)) := by
  have he : PolyTM (encProd encCRS encNat) encRat (fun p =>
      (if p.2 = 0 then (1 : ℚ) else -lamC p.1.1 p.1.2.1 p.2) * parC p.1.1 (rkYC p.1.1 p.2 p.1.2.1)) := by
    have hc' : PolyTM (encProd encCRS encNat) encCtx (fun p => p.1.1) := fstT PolyTM.fst
    have ha : PolyTM (encProd encCRS encNat) encNat (fun p => p.2) := PolyTM.snd
    have hr' : PolyTM (encProd encCRS encNat) encNat (fun p => p.1.2.1) := fstT (sndT PolyTM.fst)
    exact rmulT (iteEq ha 0 (cT 1) (rnegT (lamCT hc' hr' ha))) (parCT hc' (rkYCT hc' ha hr'))
  have hrng := rangeCapT hc (minT (WT hc) (addT hs (cT 1)))
  have hsum := rsumT (mapT (fa := fun x => (c x, r x, s x))
    (f := fun e a => (if a = 0 then (1 : ℚ) else -lamC e.1 e.2.1 a) * parC e.1 (rkYC e.1 a e.2.1))
    splitEncNat (pairT hc (pairT hr hs)) hrng he)
  have hcond := andT (bltT (cT 0) hr) (bltT hr (HT hc))
  refine PolyTM.of_eq (fun x => ?_) (raddT (castT hr) (iteT hcond hsum (cT 0)))
  unfold YtC
  simp only [Bool.and_eq_true, decide_eq_true_eq]

end

end Hull.Cham.TM
