import Per.TMPCtxDef
import Cham.TMBase

/-!
# Polynomial-time Turing machines for the perimeter grid and output cells

From the precomputed context `PCtx` (`Per/TMPCtxDef.lean`), this file builds polynomial-time
Turing machines for:

* `stepC` / `stepCT`: the designated junction flag and slope `(L.des r s, L.lam r s)`;
* `XqC` / `XqCT`: the closed-form horizontal seam `L.Xq r s`;
* `YqC` / `YqCT`: the vertical seam `L.Yq r s`;
* `floC` / `floCT` and `tipC` / `tipCT`: column floors `L.flo s` and roof tips `L.tip s`;
* `ocellPtsC` / `ocellPtsCT` and `cellsPtsC` / `cellsPtsCT`: the vertex lists of the output grid
  cells `(L.ocell true s r).verts.map Prod.fst` (using `encProd encRat encRat` for points `ℚ × ℚ`);
* `ancRPtsC` / `ancRPtsCT`: the vertex list of the right anchor `i`, using `YqC c (3 * i + 3) (c.N - 1)`.

All agreement theorems hold unconditionally for every core instance `C` and every `q : ℕ`.
-/

namespace Hull.Per.TM

open ConnLean Hull.Cham.TM Hull.Core Hull.Core.Expand Hull.Per.Param

/-! ## Private encodings and combinators -/

private abbrev encPt : ℚ × ℚ → List Bool := encProd encRat encRat
private abbrev StP := Bool × ℚ × ℚ
private abbrev encStP : StP → List Bool := encProd encBool (encProd encRat encRat)
private abbrev StSl := Bool × Bool × ℚ
private abbrev encStSl : StSl → List Bool := encProd encBool (encProd encBool encRat)

section Comb

variable {γ α : Type} {eg : γ → List Bool} {ea : α → List Bool}

private lemma iteP {p : γ → Prop} [DecidablePred p] {u w : γ → α}
    (hp : PolyTM eg encBool (fun x => decide (p x))) (hu : PolyTM eg ea u) (hw : PolyTM eg ea w) :
    PolyTM eg ea (fun x => if p x then u x else w x) :=
  PolyTM.of_eq (fun x => by by_cases h : p x <;> simp [h]) (iteT hp hu hw)

private lemma dAnd {p q : γ → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyTM eg encBool (fun x => decide (p x))) (hq : PolyTM eg encBool (fun x => decide (q x))) :
    PolyTM eg encBool (fun x => decide (p x ∧ q x)) :=
  PolyTM.of_eq (fun x => by simp) (andT hp hq)

private lemma dNot {p : γ → Prop} [DecidablePred p]
    (hp : PolyTM eg encBool (fun x => decide (p x))) :
    PolyTM eg encBool (fun x => decide (¬ p x)) :=
  PolyTM.of_eq (fun x => by simp) (notT hp)

private lemma dEq {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encBool (fun x => decide (f x = g x)) :=
  PolyTM.of_eq (fun x => by by_cases h : f x = g x <;> simp [h]) (beqT hf hg)

private lemma minT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => min (f x) (g x)) :=
  PolyTM.of_eq (fun x => by
      by_cases h : f x ≤ g x
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)])
    (iteT (bleT hf hg) hf hg)

private lemma maxZeroT {f : γ → ℚ} (hf : PolyTM eg encRat f) :
    PolyTM eg encRat (fun x => max (0 : ℚ) (f x)) :=
  PolyTM.of_eq (fun x => by
      by_cases h : f x < 0
      · simp [h, max_eq_left h.le]
      · simp [h, max_eq_right (not_lt.mp h)])
    (iteT (rltT hf (cT 0)) (cT 0) hf)

private lemma pSomeT {a b : γ → ℚ} (ha : PolyTM eg encRat a) (hb : PolyTM eg encRat b) :
    PolyTM eg encStP (fun x => (true, a x, b x)) :=
  pairT (cT true) (pairT ha hb)

private lemma pNoneT : PolyTM eg encStP (fun _ => (false, (0 : ℚ), (0 : ℚ))) :=
  cT (false, (0 : ℚ), (0 : ℚ))

private lemma slSomeT {b : γ → Bool} {y : γ → ℚ} (hb : PolyTM eg encBool b) (hy : PolyTM eg encRat y) :
    PolyTM eg encStSl (fun x => (true, b x, y x)) :=
  pairT (cT true) (pairT hb hy)

private lemma slNoneT : PolyTM eg encStSl (fun _ => (false, false, (0 : ℚ))) :=
  cT (false, false, (0 : ℚ))

private lemma rangeNT {c : γ → PCtx} (hc : PolyTM eg encPCtx c) :
    PolyTM eg (encList encNat) (fun x => List.range (c x).N) := by
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hc
  exact PolyTM.listRange (pctx_NT hc) (Polynomial.C 12 * Q + Polynomial.C 6) fun x => by
    have h1 := N_le_encPCtx (c x)
    have h2 := hQ x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega

end Comb

/-! ## 1. Designated junctions and slopes (`stepC`) -/

/-- Undesignated junction slope from `PCtx`. -/
def lamUC (c : PCtx) (r s : ℕ) : ℚ :=
  2 ^ 13 + 2 ^ 13 * ((r * c.N + s : ℕ) : ℚ) / ((c.N * c.N + c.N + 1 : ℕ) : ℚ)

/-- Designated junction flag and slope `(L.des r s, L.lam r s)` from `PCtx`. -/
def stepC (c : PCtx) (r s : ℕ) : Bool × ℚ :=
  let dflt : Bool × ℚ := (false, lamUC c r s)
  if s = 0 then dflt
  else
    let j := (s - 1) / 12
    let ctr := 12 * j + 6
    if j < c.nO then
      let cu := c.cuts.getD j (0, 0, 0)
      let d := 1 / (100 * ((c.nC : ℚ) + 1))
      if s + 1 = ctr ∧ r = 3 * cu.1 + 2 then
        (true, (11 / 4 + (j : ℚ) * d) / (1 / 4 + c.αη * (cu.1 : ℚ)))
      else if s = ctr ∧ r = 3 * cu.1 + 3 then
        (true, (7 / 4 + 3 * (j : ℚ) * d / 2) / (1 / 4 + c.αη * (cu.1 : ℚ)))
      else if s = ctr + 1 ∧ r = 3 * cu.2.1 + 3 then
        (true, (1 / 2) / (1 / 4 + c.αη * (cu.2.1 : ℚ)))
      else if s = ctr + 2 ∧ r = 3 * cu.2.2 + 2 then
        (true, (7 / 2 + (j : ℚ) * d) / (1 / 4 + c.αη * (cu.2.2 : ℚ)))
      else dflt
    else
      let idx := j - c.nO
      if idx < c.tests.length then
        let T := c.tests.getD idx ([], 0, 0)
        let len := T.1.length
        if ctr - len < s ∧ s ≤ ctr then
          let k := s - (ctr - len) - 1
          if k < len then
            let t := T.1.getD k (0, 0, 0)
            let sr := if t.2.1 < 0 then 3 * t.1 + 2 else 3 * t.1 + 3
            if r = sr then (true, t.2.2 / (1 / 4 + c.αη * (t.1 : ℚ))) else dflt
          else dflt
        else dflt
      else dflt

section StepTM

variable {γ : Type} {eg : γ → List Bool}

private lemma lamUC_on {c : γ → PCtx} {r s : γ → ℕ}
    (hc : PolyTM eg encPCtx c) (hr : PolyTM eg encNat r) (hs : PolyTM eg encNat s) :
    PolyTM eg encRat (fun x => lamUC (c x) (r x) (s x)) := by
  have hN := pctx_NT hc
  have hnum := castT (addT (mulT hr hN) hs)
  have hden := castT (addT (addT (mulT hN hN) hN) (cT 1))
  exact PolyTM.of_eq (fun _ => rfl)
    (raddT (cT (2 ^ 13)) (rdivT (rmulT (cT (2 ^ 13)) hnum) hden))

private lemma stepC_on {c : γ → PCtx} {r s : γ → ℕ}
    (hc : PolyTM eg encPCtx c) (hr : PolyTM eg encNat r) (hs : PolyTM eg encNat s) :
    PolyTM eg (encProd encBool encRat) (fun x => stepC (c x) (r x) (s x)) := by
  have hdflt : PolyTM eg (encProd encBool encRat) (fun x => (false, lamUC (c x) (r x) (s x))) :=
    pairT (cT false) (lamUC_on hc hr hs)
  have hj := divT (subT hs (cT 1)) (cT 12)
  have hctr := addT (mulT (cT 12) hj) (cT 6)
  have hnO := pctx_nOT hc
  have hαη := pctx_αηT hc
  -- Cut branch
  have hcu := getDT splitGCutP (0, 0, 0) (pctx_cutsT hc) hj
  have hu := fstT hcu
  have hz := fstT (sndT hcu)
  have hv := sndT (sndT hcu)
  have hd : PolyTM eg encRat (fun x => 1 / (100 * (((c x).nC : ℚ) + 1))) :=
    rdivT (cT 1) (rmulT (cT 100) (raddT (castT (pctx_nCT hc)) (cT 1)))
  have hαu := raddT (cT (1 / 4)) (rmulT hαη (castT hu))
  have hαz := raddT (cT (1 / 4)) (rmulT hαη (castT hz))
  have hαv := raddT (cT (1 / 4)) (rmulT hαη (castT hv))
  have hc1 := dAnd (dEq (addT hs (cT 1)) hctr) (dEq hr (addT (mulT (cT 3) hu) (cT 2)))
  have hc2 := dAnd (dEq hs hctr) (dEq hr (addT (mulT (cT 3) hu) (cT 3)))
  have hc3 := dAnd (dEq hs (addT hctr (cT 1))) (dEq hr (addT (mulT (cT 3) hz) (cT 3)))
  have hc4 := dAnd (dEq hs (addT hctr (cT 2))) (dEq hr (addT (mulT (cT 3) hv) (cT 2)))
  have htrue : PolyTM eg encBool (fun _ => true) := cT true
  have hv1 := pairT htrue (rdivT (raddT (cT (11 / 4)) (rmulT (castT hj) hd)) hαu)
  have hv2 := pairT htrue
    (rdivT (raddT (cT (7 / 4)) (rdivT (rmulT (rmulT (cT 3) (castT hj)) hd) (cT 2))) hαu)
  have hv3 := pairT htrue (rdivT (cT (1 / 2)) hαz)
  have hv4 := pairT htrue (rdivT (raddT (cT (7 / 2)) (rmulT (castT hj) hd)) hαv)
  have hcut := iteP hc1 hv1 (iteP hc2 hv2 (iteP hc3 hv3 (iteP hc4 hv4 hdflt)))
  -- Test branch
  have hidx := subT hj hnO
  have htests := pctx_testsT hc
  have hT := getDT splitGTestP ([], 0, 0) htests hidx
  have hterms := fstT hT
  have hlen := lenT splitGTermP hterms
  have hk := subT (subT hs (subT hctr hlen)) (cT 1)
  have ht := getDT splitGTermP (0, 0, 0) hterms hk
  have hta := fstT ht
  have htc := fstT (sndT ht)
  have htθ := sndT (sndT ht)
  have hsr := iteP (rltT htc (cT 0))
    (addT (mulT (cT 3) hta) (cT 2)) (addT (mulT (cT 3) hta) (cT 3))
  have hvT := pairT htrue (rdivT htθ (raddT (cT (1 / 4)) (rmulT hαη (castT hta))))
  have htest :=
    iteP (bltT hidx (lenT splitGTestP htests))
      (iteP (dAnd (bltT (subT hctr hlen) hs) (bleT hs hctr))
        (iteP (bltT hk hlen)
          (iteP (dEq hr hsr) hvT hdflt)
          hdflt)
        hdflt)
      hdflt
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEq hs 0 hdflt (iteP (bltT hj hnO) hcut htest))

end StepTM

/-- Polynomial-time machine for `stepC`. -/
lemma stepCT :
    PolyTM (encProd encPCtx (encProd encNat encNat)) (encProd encBool encRat)
      (fun p => stepC p.1 p.2.1 p.2.2) :=
  stepC_on PolyTM.fst (fstT PolyTM.snd) (sndT PolyTM.snd)

/-- `stepC (pctxOf C q) r s` agrees with `(L.des r s, L.lam r s)`. -/
theorem stepC_eq (C : Core.Instance) (q r s : ℕ) :
    let L := (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))
    stepC (pctxOf C q) r s = (L.des r s, L.lam r s) := by
  intro L
  set k := kOf C
  set m := mOf C k
  set σ : ℚ := (1 / 2 : ℚ) ^ q
  set αη := αηOf (BOf (12 * m + 6))
  set Pa := lparOf m
  set G := Sys.sys C k σ αη
  have hlamU : lamUC (pctxOf C q) r s = Pa.lamU r s := by
    unfold lamUC LPar.lamU
    simp [Pa, lparOf, LPar.N, m, k]
  unfold stepC
  dsimp only
  rw [hlamU]
  show (if s = 0 then (false, Pa.lamU r s) else _) =
    ((G.stepAt r s).isSome, (G.stepAt r s).getD (Pa.lamU r s))
  unfold GSys.stepAt GSys.stepInfo
  by_cases hs0 : s = 0
  · simp [hs0]
  · simp only [hs0, ↓reduceIte]
    set j := (s - 1) / 12
    have hcuts_len : (pctxOf C q).nO = G.cuts.length := by
      simp [pctxOf_nO, G, Sys.sys, Sys.length_cuts]
    by_cases hj : j < G.cuts.length
    · have hj' : j < (pctxOf C q).nO := hcuts_len ▸ hj
      have hget_c : (pctxOf C q).cuts.getD j (0, 0, 0) = gcutP (G.cuts[j]'hj) := by
        change (G.cuts.map gcutP).getD j (0, 0, 0) = gcutP (G.cuts[j]'hj)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      simp only [hj, hj', ↓reduceIte, hget_c, List.getElem?_eq_getElem hj, GSys.cutInfo, GSys.ctr,
        gcutP]
      have hnC : (pctxOf C q).nC = G.n := rfl
      have hαη : (pctxOf C q).αη = αη := rfl
      rw [hnC, hαη]
      split_ifs <;> rfl
    · have hj' : ¬ j < (pctxOf C q).nO := hcuts_len ▸ hj
      simp only [hj, hj', ↓reduceIte]
      set idx := j - G.cuts.length
      have hidx : j - (pctxOf C q).nO = idx := by rw [hcuts_len]
      have htests_len : (pctxOf C q).tests.length = G.tests.length := by
        simp [pctxOf, G, k, m, σ, αη]
      rw [hidx, htests_len]
      by_cases hi : idx < G.tests.length
      · have hget_t : (pctxOf C q).tests.getD idx ([], 0, 0) = gtestP G.n (G.tests[idx]'hi) := by
          change (G.tests.map (gtestP G.n)).getD idx ([], 0, 0) = gtestP G.n (G.tests[idx]'hi)
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
        simp only [hi, ↓reduceIte, hget_t, List.getElem?_eq_getElem hi, GSys.testInfo, GSys.ctr]
        set T := G.tests[idx]'hi
        have hlen : (gtestP G.n T).1.length = T.terms.length := by simp [gtestP]
        rw [hlen]
        by_cases hband : 12 * j + 6 - T.terms.length < s ∧ s ≤ 12 * j + 6
        · simp only [hband]
          set kk := s - (12 * j + 6 - T.terms.length) - 1
          by_cases hkk : kk < T.terms.length
          · have hget_k : (gtestP G.n T).1.getD kk (0, 0, 0) =
                ((T.terms[kk]'hkk).1, (T.terms[kk]'hkk).2.1, (T.terms[kk]'hkk).2.2.val G.n) := by
              simp only [gtestP, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hkk, Option.map_some, Option.getD_some]
            simp only [hkk, ↓reduceIte, hget_k, List.getElem?_eq_getElem hkk, GSys.stepRow]
            have hαη : (pctxOf C q).αη = αη := rfl
            rw [hαη]
            split_ifs <;> rfl
          · simp only [hkk, ↓reduceIte, List.getElem?_eq_none (not_lt.mp hkk)]
            rfl
        · simp only [hband, ↓reduceIte]
          rfl
      · simp only [hi, ↓reduceIte, List.getElem?_eq_none (not_lt.mp hi)]
        rfl

/-! ## 2. Horizontal seams (`XqC`) -/

/-- Closed-form horizontal seam `L.Xq r s`. -/
def XqC (c : PCtx) (r s : ℕ) : ℚ :=
  if s = 0 then 0
  else if c.N ≤ s then (c.N : ℚ)
  else (s : ℚ) + (s : ℚ) * ((s : ℚ) - (c.N : ℚ)) * c.η - ((min r (c.N - 1) : ℕ) : ℚ) * c.ρl

private lemma XqC_on {γ : Type} {eg : γ → List Bool} {c : γ → PCtx} {r s : γ → ℕ}
    (hc : PolyTM eg encPCtx c) (hr : PolyTM eg encNat r) (hs : PolyTM eg encNat s) :
    PolyTM eg encRat (fun x => XqC (c x) (r x) (s x)) := by
  have hN := pctx_NT hc
  have hNq := castT hN
  have hsq := castT hs
  have hmin := castT (minT hr (subT hN (cT 1)))
  have hbody := rsubT (raddT hsq (rmulT (rmulT hsq (rsubT hsq hNq)) (pctx_ηT hc)))
    (rmulT hmin (pctx_ρlT hc))
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEq hs 0 (cT 0) (iteP (bleT hN hs) hNq hbody))

/-- Polynomial-time machine for `XqC`. -/
lemma XqCT :
    PolyTM (encProd encPCtx (encProd encNat encNat)) encRat (fun p => XqC p.1 p.2.1 p.2.2) :=
  XqC_on PolyTM.fst (fstT PolyTM.snd) (sndT PolyTM.snd)

private theorem sum_w_eq (N : ℕ) (η : ℚ) (s : ℕ) :
    ∑ j ∈ Finset.range s, (1 + (2 * (j : ℚ) - ((N : ℚ) - 1)) * η) =
      (s : ℚ) + (s : ℚ) * ((s : ℚ) - (N : ℚ)) * η := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- `XqC (pctxOf C q) r s` agrees with `L.Xq r s`. -/
theorem XqC_eq (C : Core.Instance) (q r s : ℕ) :
    let L := (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))
    XqC (pctxOf C q) r s = L.Xq r s := by
  intro L
  unfold XqC PLay.Xq
  have hN : (pctxOf C q).N = L.N := by simp [L, GSys.play, LPar.N, lparOf]
  have hη : (pctxOf C q).η = (lparOf (mOf C (kOf C))).η := rfl
  have hρl : (pctxOf C q).ρl = (lparOf (mOf C (kOf C))).ρl := rfl
  rw [hN]
  split_ifs with h1 h2
  · rfl
  · rfl
  · change (s : ℚ) + (s : ℚ) * ((s : ℚ) - (L.N : ℚ)) * (pctxOf C q).η -
        ((min r (L.N - 1) : ℕ) : ℚ) * (pctxOf C q).ρl =
      ∑ j ∈ Finset.range s, (lparOf (mOf C (kOf C))).w j -
        ∑ _i ∈ Finset.Ioc 0 (min r (L.N - 1)), (lparOf (mOf C (kOf C))).ρl
    rw [hη, hρl]
    have hw : ∑ j ∈ Finset.range s, (lparOf (mOf C (kOf C))).w j =
        (s : ℚ) + (s : ℚ) * ((s : ℚ) - (L.N : ℚ)) * (lparOf (mOf C (kOf C))).η := by
      simpa [LPar.w, L, GSys.play] using sum_w_eq L.N (lparOf (mOf C (kOf C))).η s
    have hρ : ∑ _i ∈ Finset.Ioc 0 (min r (L.N - 1)), (lparOf (mOf C (kOf C))).ρl =
        ((min r (L.N - 1) : ℕ) : ℚ) * (lparOf (mOf C (kOf C))).ρl := by
      simp [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    rw [hw, hρ]

/-! ## 3. Vertical seams (`YqC`) -/

/-- Vertical seam `L.Yq r s` from `PCtx`. -/
def YqC (c : PCtx) (r s : ℕ) : ℚ :=
  if r = 0 then 0
  else if c.N ≤ r then (c.N : ℚ)
  else (r : ℚ) - c.ρl * ((List.range (min s (c.N - 1))).map fun j => (stepC c r (j + 1)).2).sum

private lemma YqC_on {γ : Type} {eg : γ → List Bool} {c : γ → PCtx} {r s : γ → ℕ}
    (hc : PolyTM eg encPCtx c) (hr : PolyTM eg encNat r) (hs : PolyTM eg encNat s) :
    PolyTM eg encRat (fun x => YqC (c x) (r x) (s x)) := by
  have hN := pctx_NT hc
  have hmin := minT hs (subT hN (cT 1))
  have hrng : PolyTM eg (encList encNat) (fun x => List.range (min (s x) ((c x).N - 1))) := by
    obtain ⟨Q, hQ⟩ := PolyTM.output_poly hc
    exact PolyTM.listRange hmin (Polynomial.C 12 * Q + Polynomial.C 6) fun x => by
      have h1 := N_le_encPCtx (c x)
      have h2 := hQ x
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      omega
  have hstep : PolyTM (encProd (encProd encPCtx encNat) encNat) encRat
      (fun p => (stepC p.1.1 p.1.2 (p.2 + 1)).2) :=
    sndT (stepC_on (fstT PolyTM.fst) (sndT PolyTM.fst) (addT PolyTM.snd (cT 1)))
  have hsum := rsumT (mapT (fa := fun x => (c x, r x))
    (f := fun e j => (stepC e.1 e.2 (j + 1)).2) splitEncNat (pairT hc hr) hrng hstep)
  have hbody := rsubT (castT hr) (rmulT (pctx_ρlT hc) hsum)
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEq hr 0 (cT 0) (iteP (bleT hN hr) (castT hN) hbody))

/-- Polynomial-time machine for `YqC`. -/
lemma YqCT :
    PolyTM (encProd encPCtx (encProd encNat encNat)) encRat (fun p => YqC p.1 p.2.1 p.2.2) :=
  YqC_on PolyTM.fst (fstT PolyTM.snd) (sndT PolyTM.snd)

private theorem sum_Ioc_eq_list_range (f : ℕ → ℚ) (ρ : ℚ) (k : ℕ) :
    ∑ j ∈ Finset.Ioc 0 k, f j * ρ = ρ * ((List.range k).map fun j => f (j + 1)).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), ih, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    ring

/-- `YqC (pctxOf C q) r s` agrees with `L.Yq r s`. -/
theorem YqC_eq (C : Core.Instance) (q r s : ℕ) :
    let L := (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))
    YqC (pctxOf C q) r s = L.Yq r s := by
  intro L
  unfold YqC PLay.Yq
  have hN : (pctxOf C q).N = L.N := by simp [L, GSys.play, LPar.N, lparOf]
  rw [hN]
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hstep : ∀ j, (stepC (pctxOf C q) r (j + 1)).2 = L.lam r (j + 1) := fun j => by
      have := stepC_eq C q r (j + 1)
      exact congrArg Prod.snd this
    have hmap : ((List.range (min s (L.N - 1))).map fun j => (stepC (pctxOf C q) r (j + 1)).2) =
        ((List.range (min s (L.N - 1))).map fun j => L.lam r (j + 1)) :=
      List.map_congr_left fun j _ => hstep j
    rw [hmap]
    have hρ : (pctxOf C q).ρl = (lparOf (mOf C (kOf C))).ρl := rfl
    rw [hρ]
    have hsum := sum_Ioc_eq_list_range (L.lam r) (lparOf (mOf C (kOf C))).ρl (min s (L.N - 1))
    exact congrArg ((r : ℚ) - ·) hsum.symm

/-! ## 4. Floors, roof tips, lookups, cut slopes, and output cells -/

/-- Column floor `L.flo s` from `PCtx` (with `F = 26`). -/
def floC (c : PCtx) (s : ℕ) : ℚ :=
  c.ε *
    if s = 0 then 0
    else
      let j := (s - 1) / 12
      let ctr := 12 * j + 6
      if j < c.nO then
        if ctr ≤ s + 1 ∧ s ≤ ctr + 2 then -26 else 0
      else
        let idx := j - c.nO
        if idx < c.tests.length then
          let T := c.tests.getD idx ([], 0, 0)
          let len := T.1.length
          if len = 0 then (if s = ctr then max (0 : ℚ) (T.2.2 * T.2.1) else 0)
          else if s = ctr - len then T.2.2 * T.2.1
          else if ctr - len < s ∧ s < ctr then -(T.2.2 * 26)
          else 0
        else 0

private lemma floC_on {γ : Type} {eg : γ → List Bool} {c : γ → PCtx} {s : γ → ℕ}
    (hc : PolyTM eg encPCtx c) (hs : PolyTM eg encNat s) :
    PolyTM eg encRat (fun x => floC (c x) (s x)) := by
  have hj := divT (subT hs (cT 1)) (cT 12)
  have hctr := addT (mulT (cT 12) hj) (cT 6)
  have hnO := pctx_nOT hc
  have hcut : PolyTM eg encRat
      (fun x => if 12 * ((s x - 1) / 12) + 6 ≤ s x + 1 ∧ s x ≤ 12 * ((s x - 1) / 12) + 6 + 2
        then (-26 : ℚ) else 0) :=
    iteP (dAnd (bleT hctr (addT hs (cT 1))) (bleT hs (addT hctr (cT 2)))) (cT (-26)) (cT 0)
  have hidx := subT hj hnO
  have htests := pctx_testsT hc
  have hT := getDT splitGTestP ([], 0, 0) htests hidx
  have hlen := lenT splitGTermP (fstT hT)
  have hc0 := fstT (sndT hT)
  have hγ := sndT (sndT hT)
  have hγc0 := rmulT hγ hc0
  have htest :=
    iteP (bltT hidx (lenT splitGTestP htests))
      (iteEq hlen 0
        (iteP (dEq hs hctr) (maxZeroT hγc0) (cT 0))
        (iteP (dEq hs (subT hctr hlen)) hγc0
          (iteP (dAnd (bltT (subT hctr hlen) hs) (bltT hs hctr))
            (rnegT (rmulT hγ (cT 26))) (cT 0))))
      (cT 0)
  exact PolyTM.of_eq (fun _ => rfl)
    (rmulT (pctx_εT hc) (iteEq hs 0 (cT 0) (iteP (bltT hj hnO) hcut htest)))

/-- Polynomial-time machine for `floC`. -/
lemma floCT : PolyTM (encProd encPCtx encNat) encRat (fun p => floC p.1 p.2) :=
  floC_on PolyTM.fst PolyTM.snd

/-- `floC (pctxOf C q) s` agrees with `L.flo s`. -/
theorem floC_eq (C : Core.Instance) (q s : ℕ) :
    let L := (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))
    floC (pctxOf C q) s = L.flo s := by
  intro L
  set k := kOf C
  set m := mOf C k
  set G := Sys.sys C k ((1 / 2 : ℚ) ^ q) (αηOf (BOf (12 * m + 6)))
  unfold floC
  change (lparOf m).ε * _ = (lparOf m).ε * G.flo (lparOf m).F s
  congr 1
  have hF : (lparOf m).F = 26 := rfl
  rw [hF]
  unfold GSys.flo
  by_cases hs0 : s = 0
  · simp [hs0]
  · simp only [hs0, ↓reduceIte]
    set j := (s - 1) / 12
    have hcuts_len : (pctxOf C q).nO = G.cuts.length := by
      simp [pctxOf_nO, G, Sys.sys, Sys.length_cuts]
    by_cases hj : j < G.cuts.length
    · have hj' : j < (pctxOf C q).nO := hcuts_len ▸ hj
      simp only [hj, hj', ↓reduceIte, GSys.cutFloor, GSys.ctr]
      rfl
    · have hj' : ¬ j < (pctxOf C q).nO := hcuts_len ▸ hj
      simp only [hj, hj', ↓reduceIte]
      set idx := j - G.cuts.length
      have hidx : j - (pctxOf C q).nO = idx := by rw [hcuts_len]
      have htests_len : (pctxOf C q).tests.length = G.tests.length := by
        simp [pctxOf, G, k, m]
      rw [hidx, htests_len]
      by_cases hi : idx < G.tests.length
      · have hget_t : (pctxOf C q).tests.getD idx ([], 0, 0) = gtestP G.n (G.tests[idx]'hi) := by
          change (G.tests.map (gtestP G.n)).getD idx ([], 0, 0) = gtestP G.n (G.tests[idx]'hi)
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
        simp only [hi, ↓reduceIte, hget_t, List.getElem?_eq_getElem hi, GSys.testFloor, GSys.ctr,
          gtestP, List.length_map]
        rfl
      · simp only [hi, ↓reduceIte, List.getElem?_eq_none (not_lt.mp hi)]

/-- Roof tip `L.tip s` from `PCtx`. -/
def tipC (c : PCtx) (s : ℕ) : Option (ℚ × ℚ) :=
  if s = 0 then some (1 / 2, (c.N : ℚ) + c.h0)
  else if s = c.N - 1 then some ((c.N : ℚ) - 1 / 2, (c.N : ℚ) + c.h0 + c.gPost)
  else if s % 12 = 6 ∧ c.nO ≤ s / 12 ∧ s / 12 < c.m then
    some ((s : ℚ) + 1 / 2, (c.N : ℚ) + c.h0 + c.gCL.getD (s / 12) 0)
  else none

/-- Polynomial-time machine for `tipC`. -/
lemma tipCT :
    PolyTM (encProd encPCtx encNat) (encOption encPt) (fun p => tipC p.1 p.2) := by
  have hc : PolyTM (encProd encPCtx encNat) encPCtx Prod.fst := PolyTM.fst
  have hs : PolyTM (encProd encPCtx encNat) encNat Prod.snd := PolyTM.snd
  have hN := pctx_NT hc
  have hNq := castT hN
  have hh0 := pctx_h0T hc
  have hq := divT hs (cT 12)
  have hgC := getDT splitEncRat 0 (pctx_gCLT hc) hq
  have hhalf : PolyTM (encProd encPCtx encNat) encRat (fun _ => (1 / 2 : ℚ)) := cT (1 / 2)
  have hp0 := someT (pairT hhalf (raddT hNq hh0))
  have hp1 := someT (pairT (rsubT hNq hhalf) (raddT (raddT hNq hh0) (pctx_gPostT hc)))
  have hp2 := someT (pairT (raddT (castT hs) hhalf) (raddT (raddT hNq hh0) hgC))
  have hcond := dAnd (dEq (modT hs (cT 12)) (cT 6))
    (dAnd (bleT (pctx_nOT hc) hq) (bltT hq (pctx_mT hc)))
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEq hs 0 hp0 (iteP (dEq hs (subT hN (cT 1))) hp1 (iteP hcond hp2 (cT none))))

/-- `tipC (pctxOf C q) s` agrees with `L.tip s`. -/
theorem tipC_eq (C : Core.Instance) (q s : ℕ) :
    let L := (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))
    tipC (pctxOf C q) s = L.tip s := by
  intro L
  unfold tipC
  change _ = (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).tip (lparOf (mOf C (kOf C))) s
  unfold GSys.tip
  have hN : (pctxOf C q).N = (lparOf (mOf C (kOf C))).N := by simp [LPar.N, lparOf]
  have hm : (pctxOf C q).m = (lparOf (mOf C (kOf C))).m := by simp [lparOf]
  have hnO : (pctxOf C q).nO = (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).cuts.length := by
    simp [Sys.sys, Sys.length_cuts]
  rw [hN, hm, hnO]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · have hlt : s / 12 < mOf C (kOf C) := h3.2.2
    rw [pctxOf_gC_getD C q (s / 12) hlt]
    rfl
  · rfl

/-! ### Cut slopes and depths -/

private def edcC (t : ℚ) : ℚ := (1 - 6 * t ^ 2 + t ^ 4) / (1 + t ^ 2) ^ 2
private def edsC (t : ℚ) : ℚ := 4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2

private def gLC (c : PCtx) (j : ℕ) : ℚ :=
  let d := 1 / (100 * ((c.nC : ℚ) + 1))
  let ta := c.tInL.getD j 0
  ((3 / 4 + 2 * (j : ℚ) * d) / 8 + edsC ta) / edcC ta

private def fLC (c : PCtx) (j : ℕ) : ℚ :=
  let d := 1 / (100 * ((c.nC : ℚ) + 1))
  let ta := c.tInL.getD j 0
  ((11 / 4 + (j : ℚ) * d) / 8 - edsC ta) / edcC ta

private def gRC (c : PCtx) (j : ℕ) : ℚ :=
  let d := 1 / (100 * ((c.nC : ℚ) + 1))
  let tb := c.tInL.getD (j + 1) 0
  ((3 / 4 + (2 * (j : ℚ) + 1) * d) / 8 - edsC tb) / edcC tb

private def fRC (c : PCtx) (j : ℕ) : ℚ :=
  let d := 1 / (100 * ((c.nC : ℚ) + 1))
  let tb := c.tInL.getD (j + 1) 0
  (7 / 2 + (j : ℚ) * d) / (8 * edcC tb) - gRC c j

private def odLC (c : PCtx) (j : ℕ) : ℚ :=
  gLC c j * (XqC c (c.N - 1) (12 * j + 7) - XqC c (c.N - 1) (12 * j + 6))

private def odRC (c : PCtx) (j : ℕ) : ℚ :=
  gRC c j * (XqC c (c.N - 1) (12 * j + 8) - XqC c (c.N - 1) (12 * j + 7))

private theorem tIn_eq_cutT_of_le (G : GSys) (D : ℚ) {k : ℕ} (hk : k ≤ G.cuts.length) :
    G.tIn D k = cutT G.σ k := by
  cases k with
  | zero => rfl
  | succ j =>
    have hj : j < G.cuts.length := Nat.lt_of_succ_le hk
    simp [GSys.tIn, hj]

private theorem pctxOf_tIn_cutT (C : Core.Instance) (q k : ℕ) (hk : k ≤ nO C) :
    (pctxOf C q).tInL.getD k 0 = cutT ((1 / 2 : ℚ) ^ q) k := by
  have hm : k ≤ mOf C (kOf C) := by unfold mOf; omega
  rw [pctxOf_tIn_getD C q k hm]
  exact tIn_eq_cutT_of_le _ _ (by simp [Sys.sys, Sys.length_cuts, hk])

/-! ### Lookup identities -/

private theorem find?_finRange_unique {n : ℕ} {p : Fin n → Bool} {i : Fin n}
    (hi : p i = true) (huniq : ∀ j : Fin n, p j = true → j = i) :
    (List.finRange n).find? p = some i := by
  cases h : (List.finRange n).find? p with
  | none =>
    have := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp [hi] at this
  | some j =>
    have hj := List.find?_some h
    rw [huniq j hj]

private theorem find?_product_unique {n m : ℕ} {p : Fin n × Fin m → Bool} {x : Fin n × Fin m}
    (hx : p x = true) (huniq : ∀ y : Fin n × Fin m, p y = true → y = x) :
    (List.finRange n ×ˢ List.finRange m).find? p = some x := by
  cases h : (List.finRange n ×ˢ List.finRange m).find? p with
  | none =>
    have := List.find?_eq_none.mp h x
      (List.mem_product.mpr ⟨List.mem_finRange x.1, List.mem_finRange x.2⟩)
    simp [hx] at this
  | some y =>
    have hy := List.find?_some h
    rw [huniq y hy]

private def oAncC (nA r : ℕ) : Option ℕ :=
  if r % 3 = 0 ∧ 3 ≤ r ∧ r / 3 - 1 < nA then some (r / 3 - 1) else none

private def oSlotC (nO nB s : ℕ) : Option (ℕ × ℕ) :=
  if s % 12 = 5 ∧ nO ≤ s / 12 ∧ s / 12 - nO < 2 * nB then
    some ((s / 12 - nO) / 2, (s / 12 - nO) % 2)
  else none

private def oCutC (nO k : ℕ) : Option ℕ :=
  if k % 12 = 7 ∧ k / 12 < nO then some (k / 12) else none

private def oCut1C (nO s : ℕ) : Option ℕ :=
  if s % 12 = 8 ∧ s / 12 < nO then some (s / 12) else none

private theorem oAnc_eq_oAncC (G : GSys) (P : LPar) (r : ℕ) :
    ((G.play P).oAnc r).map Fin.val = oAncC G.nS r := by
  unfold PLay.oAnc oAncC
  by_cases h : r % 3 = 0 ∧ 3 ≤ r ∧ r / 3 - 1 < G.nS
  · rw [if_pos h]
    let i0 : Fin (G.play P).nA := ⟨r / 3 - 1, h.2.2⟩
    have hf := find?_finRange_unique (p := fun i : Fin (G.play P).nA => decide ((G.play P).ar i = r))
      (i := i0) (by simp [GSys.play, i0]; omega) (fun j hj => by
        simp only [decide_eq_true_eq, GSys.play] at hj
        exact Fin.ext (by show j.val = r / 3 - 1; omega))
    rw [hf]; rfl
  · rw [if_neg h]
    have hnone : (List.finRange (G.play P).nA).find?
        (fun i => decide ((G.play P).ar i = r)) = none := by
      rw [List.find?_eq_none]
      intro i _
      simp only [decide_eq_true_eq, GSys.play]
      have hi : i.val < G.nS := i.isLt
      omega
    rw [hnone]; rfl

private theorem oSlot_eq_oSlotC (G : GSys) (P : LPar) (s : ℕ) :
    ((G.play P).oSlot s).map (fun be => (be.1.val, be.2.val)) = oSlotC G.cuts.length G.nBit s := by
  unfold PLay.oSlot oSlotC
  by_cases h : s % 12 = 5 ∧ G.cuts.length ≤ s / 12 ∧ s / 12 - G.cuts.length < 2 * G.nBit
  · rw [if_pos h]
    let q := s / 12 - G.cuts.length
    let x0 : Fin (G.play P).nB × Fin 2 := (⟨q / 2, by show q / 2 < G.nBit; omega⟩, ⟨q % 2, by omega⟩)
    have hf := find?_product_unique
      (p := fun be : Fin (G.play P).nB × Fin 2 => decide ((G.play P).sc be.1 be.2 = s))
      (x := x0)
      (by simp only [decide_eq_true_eq, GSys.play, GSys.ctr, x0]; omega)
      (fun y hy => by
        simp only [decide_eq_true_eq, GSys.play, GSys.ctr] at hy
        have hy2 := y.2.isLt
        exact Prod.ext (Fin.ext (by show y.1.val = q / 2; omega))
          (Fin.ext (by show y.2.val = q % 2; omega)))
    rw [hf]; rfl
  · rw [if_neg h]
    have hnone : (List.finRange (G.play P).nB ×ˢ List.finRange 2).find?
        (fun be => decide ((G.play P).sc be.1 be.2 = s)) = none := by
      rw [List.find?_eq_none]
      intro y _
      simp only [decide_eq_true_eq, GSys.play, GSys.ctr]
      have h1 : y.1.val < G.nBit := y.1.isLt
      have h2 := y.2.isLt
      change ¬ (12 * (G.cuts.length + 2 * y.1.val + y.2.val) + 6 - 1 = s)
      omega
    rw [hnone]; rfl

private theorem oCut_eq_oCutC (G : GSys) (P : LPar) (k : ℕ) :
    ((G.play P).oCut k).map Fin.val = oCutC G.cuts.length k := by
  unfold PLay.oCut oCutC
  by_cases h : k % 12 = 7 ∧ k / 12 < G.cuts.length
  · rw [if_pos h]
    let c0 : Fin (G.play P).nC := ⟨k / 12, h.2⟩
    have hf := find?_finRange_unique (p := fun c : Fin (G.play P).nC => decide ((G.play P).cc c = k))
      (i := c0) (by simp [GSys.play, GSys.ctr, c0]; omega) (fun j hj => by
        simp only [decide_eq_true_eq, GSys.play, GSys.ctr] at hj
        exact Fin.ext (by show j.val = k / 12; omega))
    rw [hf]; rfl
  · rw [if_neg h]
    have hnone : (List.finRange (G.play P).nC).find?
        (fun c => decide ((G.play P).cc c = k)) = none := by
      rw [List.find?_eq_none]
      intro c _
      simp only [decide_eq_true_eq, GSys.play, GSys.ctr]
      have hc : c.val < G.cuts.length := c.isLt
      change ¬ (12 * c.val + 6 + 1 = k)
      omega
    rw [hnone]; rfl

private theorem oCut1_eq_oCut1C (G : GSys) (P : LPar) (s : ℕ) :
    ((G.play P).oCut1 s).map Fin.val = oCut1C G.cuts.length s := by
  unfold PLay.oCut1 oCut1C
  by_cases h : s % 12 = 8 ∧ s / 12 < G.cuts.length
  · rw [if_pos h]
    let c0 : Fin (G.play P).nC := ⟨s / 12, h.2⟩
    have hf := find?_finRange_unique
      (p := fun c : Fin (G.play P).nC => decide ((G.play P).cc c + 1 = s))
      (i := c0) (by simp [GSys.play, GSys.ctr, c0]; omega) (fun j hj => by
        simp only [decide_eq_true_eq, GSys.play, GSys.ctr] at hj
        exact Fin.ext (by show j.val = s / 12; omega))
    rw [hf]; rfl
  · rw [if_neg h]
    have hnone : (List.finRange (G.play P).nC).find?
        (fun c => decide ((G.play P).cc c + 1 = s)) = none := by
      rw [List.find?_eq_none]
      intro c _
      simp only [decide_eq_true_eq, GSys.play, GSys.ctr]
      have hc : c.val < G.cuts.length := c.isLt
      change ¬ (12 * c.val + 6 + 1 + 1 = s)
      omega
    rw [hnone]; rfl

/-! ### Output cell from `PCtx` -/

private def aLC (c : PCtx) (i : ℕ) : ℚ := c.δa * (1 + (i : ℚ))
private def aRC (c : PCtx) (i : ℕ) : ℚ := c.δa * (1 + (c.nSig : ℚ) + (i : ℚ))
private def pairedC (c : PCtx) (r : ℕ) : Bool := decide (2 ≤ r ∧ r < 3 * c.nSig + 2 ∧ r % 3 ≠ 1)
private def delC (c : PCtx) (r s : ℕ) : ℚ := if (stepC c r s).1 then 0 else c.p

/-- The output cell `(s, r)` computed from `PCtx`. -/
def ocellC (c : PCtx) (s r : ℕ) : PCellG where
  xL := if pairedC c r ∧ s = 0 then c.p else XqC c r s
  xR := if pairedC c r ∧ s + 1 = c.N then (c.N : ℚ) - c.p else XqC c r (s + 1)
  yB := if r = 0 then -floC c s else YqC c r s
  yT := YqC c (r + 1) s
  sw := if 1 ≤ r ∧ 1 ≤ s then
      some (XqC c (r - 1) s + delC c r s / (stepC c r s).2, YqC c r (s - 1) + delC c r s)
    else if s = 0 then
      (oAncC c.nSig r).map fun i => (aLC c i / 5, YqC c r 0 + 1 / 5 - c.p / aLC c i)
    else none
  se := if s + 1 = c.N then
      (oAncC c.nSig r).map fun i => ((c.N : ℚ) - aRC c i / 5, YqC c r s + 1 / 5 - c.p / aRC c i)
    else if r = 0 then
      (oSlotC c.nO c.nB s).map fun be =>
        let sh := if be.2 = 1 then c.ε * 16 else 0
        let sg := 3 + (be.1 : ℚ) / ((c.nB : ℚ) + 1)
        (XqC c 0 (s + 1) - (c.pl + sh + floC c s) / sg, c.pl + sh)
    else none
  ne := if r + 1 < c.N ∧ s + 1 < c.N then
      some (YqC c (r + 1) (s + 1) - delC c (r + 1) (s + 1),
        XqC c (r + 1) (s + 1) - delC c (r + 1) (s + 1) / (stepC c (r + 1) (s + 1)).2)
    else if s + 1 = c.N then
      (oAncC c.nSig (r + 1)).map fun i =>
        (YqC c (r + 1) s - 1 / 5 + c.p / aRC c i, (c.N : ℚ) - aRC c i / 5)
    else if r + 1 = c.N then
      (oCutC c.nO (s + 2)).map fun j =>
        ((c.N : ℚ) - odLC c j, XqC c (c.N - 1) (12 * j + 6) - odLC c j / fLC c j)
    else none
  nw := if s = 0 then
      (oAncC c.nSig (r + 1)).map fun i => (aLC c i / 5, YqC c (r + 1) 0 - 1 / 5 + c.p / aLC c i)
    else if r + 1 = c.N then
      (oCut1C c.nO s).map fun j =>
        (XqC c (c.N - 1) (12 * j + 8) + odRC c j / fRC c j, (c.N : ℚ) - odRC c j)
    else none
  roof := if r + 1 = c.N then tipC c s else none
  slant := if r + 1 = c.N then
      match oCutC c.nO (s + 1) with
      | some j => some (true, (c.N : ℚ) - odLC c j)
      | none => (oCutC c.nO s).map fun j => (false, (c.N : ℚ) - odRC c j)
    else none

private theorem option_map_fin {α : Type} {n : ℕ} {o : Option (Fin n)} {o' : Option ℕ}
    (ho : o.map Fin.val = o') (f : ℕ → α) :
    o.map (fun i => f i.val) = o'.map f := by
  rw [← ho, Option.map_map]; rfl

private theorem option_map_fin_lt {α : Type} {n : ℕ} {o : Option (Fin n)} {o' : Option ℕ}
    (ho : o.map Fin.val = o') (f : Fin n → α) (g : ℕ → α) (hfg : ∀ i : Fin n, f i = g i.val) :
    o.map f = o'.map g := by
  rw [← ho, Option.map_map]
  cases o with
  | none => rfl
  | some i => simp [hfg i]

private theorem gLC_eq (C : Core.Instance) (q : ℕ)
    (j : Fin ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).nC) :
    gLC (pctxOf C q) j.val =
      ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
        (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).gL j := by
  have hj : j.val ≤ nO C := by
    have := j.isLt
    simp only [GSys.play, Sys.sys, Sys.length_cuts] at this
    omega
  unfold gLC
  rw [pctxOf_tIn_cutT C q j.val hj]
  rfl

private theorem fLC_eq (C : Core.Instance) (q : ℕ)
    (j : Fin ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).nC) :
    fLC (pctxOf C q) j.val =
      ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
        (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).fL j := by
  have hj : j.val ≤ nO C := by
    have := j.isLt
    simp only [GSys.play, Sys.sys, Sys.length_cuts] at this
    omega
  unfold fLC
  rw [pctxOf_tIn_cutT C q j.val hj]
  rfl

private theorem gRC_eq (C : Core.Instance) (q : ℕ)
    (j : Fin ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).nC) :
    gRC (pctxOf C q) j.val =
      ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
        (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).gR j := by
  have hj : j.val + 1 ≤ nO C := by
    have := j.isLt
    simp only [GSys.play, Sys.sys, Sys.length_cuts] at this
    omega
  unfold gRC
  rw [pctxOf_tIn_cutT C q (j.val + 1) hj]
  rfl

private theorem fRC_eq (C : Core.Instance) (q : ℕ)
    (j : Fin ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).nC) :
    fRC (pctxOf C q) j.val =
      ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
        (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).fR j := by
  have hj : j.val + 1 ≤ nO C := by
    have := j.isLt
    simp only [GSys.play, Sys.sys, Sys.length_cuts] at this
    omega
  unfold fRC
  rw [pctxOf_tIn_cutT C q (j.val + 1) hj, gRC_eq C q j]
  rfl

private theorem odLC_eq (C : Core.Instance) (q : ℕ)
    (j : Fin ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).nC) :
    odLC (pctxOf C q) j.val =
      ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
        (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).odL j := by
  unfold odLC PLay.odL PLay.XTq
  have hN : (pctxOf C q).N = ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).N := by
    simp [GSys.play, LPar.N, lparOf]
  rw [gLC_eq C q j, XqC_eq, XqC_eq, hN]
  rfl

private theorem odRC_eq (C : Core.Instance) (q : ℕ)
    (j : Fin ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).nC) :
    odRC (pctxOf C q) j.val =
      ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
        (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).odR j := by
  unfold odRC PLay.odR PLay.XTq
  have hN : (pctxOf C q).N = ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).N := by
    simp [GSys.play, LPar.N, lparOf]
  rw [gRC_eq C q j, XqC_eq, XqC_eq, hN]
  rfl

/-- `ocellC (pctxOf C q) s r` agrees with `L.ocell true s r`. -/
theorem ocellC_eq (C : Core.Instance) (q s r : ℕ) :
    let L := (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))
    ocellC (pctxOf C q) s r = L.ocell true s r := by
  intro L
  set G := Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q) (αηOf (BOf (12 * mOf C (kOf C) + 6)))
  set Pa := lparOf (mOf C (kOf C))
  have hN : (pctxOf C q).N = L.N := by simp [L, GSys.play, LPar.N, lparOf]
  have hnO : (pctxOf C q).nO = G.cuts.length := by simp [G, Sys.sys, Sys.length_cuts]
  have hpair : pairedC (pctxOf C q) r = L.paired r := rfl
  have hdel : ∀ r' s', delC (pctxOf C q) r' s' = L.odel true r' s' := fun r' s' => by
    unfold delC PLay.odel PLay.opc
    have hs := congrArg Prod.fst (stepC_eq C q r' s')
    rw [hs]; rfl
  have hlam : ∀ r' s', (stepC (pctxOf C q) r' s').2 = L.lam r' s' := fun r' s' =>
    congrArg Prod.snd (stepC_eq C q r' s')
  have hanc : ∀ r', oAncC (pctxOf C q).nSig r' = (L.oAnc r').map Fin.val := fun r' =>
    (oAnc_eq_oAncC G Pa r').symm
  have hslot : oSlotC (pctxOf C q).nO (pctxOf C q).nB s =
      (L.oSlot s).map (fun be => (be.1.val, be.2.val)) := by
    rw [hnO]; exact (oSlot_eq_oSlotC G Pa s).symm
  have hcut : ∀ k, oCutC (pctxOf C q).nO k = (L.oCut k).map Fin.val := fun k => by
    rw [hnO]; exact (oCut_eq_oCutC G Pa k).symm
  have hcut1 : oCut1C (pctxOf C q).nO s = (L.oCut1 s).map Fin.val := by
    rw [hnO]; exact (oCut1_eq_oCut1C G Pa s).symm
  cases L_eq : L.ocell true s r
  unfold ocellC
  rw [← L_eq]
  unfold PLay.ocell
  congr 1
  · -- xL
    simp only [hpair, XqC_eq]; rfl
  · -- xR
    simp only [hpair, hN, XqC_eq]; rfl
  · -- yB
    simp only [floC_eq, YqC_eq]; rfl
  · -- yT
    exact YqC_eq C q (r + 1) s
  · -- sw
    split_ifs with h1 h2
    · rw [XqC_eq, YqC_eq, hdel, hlam]
    · exact (option_map_fin (hanc r).symm _).symm.trans (by
        congr 1; funext i; rw [YqC_eq]; rfl)
    · rfl
  · -- se
    rw [hN]
    split_ifs with h1 h2
    · exact (option_map_fin (hanc r).symm _).symm.trans (by
        congr 1; funext i; rw [YqC_eq]; rfl)
    · rw [hslot, Option.map_map]
      congr 1
      funext be
      simp only [Function.comp_apply, XqC_eq, floC_eq]
      have he : (be.2.val = 1) ↔ (be.2 = 1) := by
        constructor
        · intro h; exact Fin.ext h
        · intro h; exact congrArg Fin.val h
      simp only [he]; rfl
    · rfl
  · -- ne
    rw [hN]
    split_ifs with h1 h2 h3
    · rw [YqC_eq, XqC_eq, hdel, hlam]
    · exact (option_map_fin (hanc (r + 1)).symm _).symm.trans (by
        congr 1; funext i; rw [YqC_eq]; rfl)
    · exact (option_map_fin_lt (hcut (s + 2)).symm _ _ fun j => by
        rw [odLC_eq C q j, fLC_eq C q j, XqC_eq]
        rfl).symm
    · rfl
  · -- nw
    rw [hN]
    split_ifs with h1 h2
    · exact (option_map_fin (hanc (r + 1)).symm _).symm.trans (by
        congr 1; funext i; rw [YqC_eq]; rfl)
    · exact (option_map_fin_lt hcut1.symm _ _ fun j => by
        rw [odRC_eq C q j, fRC_eq C q j, XqC_eq]
        rfl).symm
    · rfl
  · -- roof
    rw [hN]
    simp only [true_and]
    split_ifs with h1
    · exact tipC_eq C q s
    · rfl
  · -- slant
    rw [hN]
    split_ifs with h1
    · rw [hcut (s + 1)]
      cases hc1 : L.oCut (s + 1) with
      | some j =>
        simp only [Option.map_some, odLC_eq C q j]
        rfl
      | none =>
        simp only [Option.map_none]
        exact (option_map_fin_lt (hcut s).symm _ _ fun j => by
          rw [odRC_eq C q j]).symm
    · rfl

/-! ### Cell vertices and TM -/

private def opP : Option (ℚ × ℚ) → StP
  | none => (false, 0, 0)
  | some p => (true, p.1, p.2)

private def opSl : Option (Bool × ℚ) → StSl
  | none => (false, false, 0)
  | some s => (true, s.1, s.2)

private theorem opP_ite {p : Prop} [Decidable p] (a b : Option (ℚ × ℚ)) :
    opP (if p then a else b) = if p then opP a else opP b := apply_ite opP p a b

private theorem opSl_ite {p : Prop} [Decidable p] (a b : Option (Bool × ℚ)) :
    opSl (if p then a else b) = if p then opSl a else opSl b := apply_ite opSl p a b

private theorem opP_some (u v : ℚ) : opP (some (u, v)) = (true, u, v) := rfl
private theorem opP_none : opP none = (false, 0, 0) := rfl

private theorem opP_anc (nA r : ℕ) (f : ℕ → ℚ × ℚ) :
    opP ((oAncC nA r).map f) =
      if r % 3 = 0 ∧ 3 ≤ r ∧ r / 3 - 1 < nA then (true, (f (r / 3 - 1)).1, (f (r / 3 - 1)).2)
      else (false, 0, 0) := by
  unfold oAncC; split_ifs <;> rfl

private theorem opP_slot (nO nB s : ℕ) (f : ℕ × ℕ → ℚ × ℚ) :
    opP ((oSlotC nO nB s).map f) =
      if s % 12 = 5 ∧ nO ≤ s / 12 ∧ s / 12 - nO < 2 * nB then
        let q := s / 12 - nO
        (true, (f (q / 2, q % 2)).1, (f (q / 2, q % 2)).2)
      else (false, 0, 0) := by
  unfold oSlotC; split_ifs <;> rfl

private theorem opP_cut (nO k : ℕ) (f : ℕ → ℚ × ℚ) :
    opP ((oCutC nO k).map f) =
      if k % 12 = 7 ∧ k / 12 < nO then (true, (f (k / 12)).1, (f (k / 12)).2)
      else (false, 0, 0) := by
  unfold oCutC; split_ifs <;> rfl

private theorem opP_cut1 (nO s : ℕ) (f : ℕ → ℚ × ℚ) :
    opP ((oCut1C nO s).map f) =
      if s % 12 = 8 ∧ s / 12 < nO then (true, (f (s / 12)).1, (f (s / 12)).2)
      else (false, 0, 0) := by
  unfold oCut1C; split_ifs <;> rfl

private def ptsPCell (xL xR yB yT : ℚ) (sw se ne nw rf : StP) (sl : StSl) : List (ℚ × ℚ) :=
  (if sw.1 then [(xL, sw.2.2), (sw.2.1, yB)] else [(xL, yB)]) ++
  ((if se.1 then [(se.2.1, yB), (xR, se.2.2)] else [(xR, yB)]) ++
  (if rf.1 then [(xR, yT), (rf.2.1, rf.2.2), (xL, yT)] else
    if sl.1 then
      if sl.2.1 then [(xR, yT), (xL, sl.2.2)] else [(xR, sl.2.2), (xL, yT)]
    else
      (if ne.1 then [(xR, ne.2.1), (ne.2.2, yT)] else [(xR, yT)]) ++
      (if nw.1 then [(nw.2.1, yT), (xL, nw.2.2)] else [(xL, yT)])))

private theorem verts_ptsPCell (g : PCellG) :
    g.verts.map Prod.fst =
      ptsPCell g.xL g.xR g.yB g.yT (opP g.sw) (opP g.se) (opP g.ne) (opP g.nw)
        (opP g.roof) (opSl g.slant) := by
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩
  cases sw <;> cases se <;> cases roof with
  | some t => rfl
  | none =>
    cases slant with
    | none => cases ne <;> cases nw <;> rfl
    | some sl => rcases sl with ⟨_ | _, y⟩ <;> rfl

/-- The vertex list of the output cell `(s, r)` from `PCtx`. -/
def ocellPtsC (c : PCtx) (s r : ℕ) : List (ℚ × ℚ) := (ocellC c s r).verts.map Prod.fst

/-- The vertex lists of all `N × N` output cells from `PCtx`. -/
def cellsPtsC (c : PCtx) : List (List (ℚ × ℚ)) :=
  (List.range c.N).flatMap fun r => (List.range c.N).map fun s => ocellPtsC c s r

section CellTM

variable {γ : Type} {eg : γ → List Bool} {c : γ → PCtx}

private lemma edcC_on {t : γ → ℚ} (ht : PolyTM eg encRat t) :
    PolyTM eg encRat (fun x => edcC (t x)) := by
  have ht2 := rmulT ht ht
  have ht4 := rmulT ht2 ht2
  have hden := raddT (cT 1) ht2
  refine PolyTM.of_eq (fun x => ?_)
    (rdivT (raddT (rsubT (cT 1) (rmulT (cT 6) ht2)) ht4) (rmulT hden hden))
  unfold edcC; ring

private lemma edsC_on {t : γ → ℚ} (ht : PolyTM eg encRat t) :
    PolyTM eg encRat (fun x => edsC (t x)) := by
  have ht2 := rmulT ht ht
  have hden := raddT (cT 1) ht2
  refine PolyTM.of_eq (fun x => ?_)
    (rdivT (rmulT (rmulT (cT 4) ht) (rsubT (cT 1) ht2)) (rmulT hden hden))
  unfold edsC; ring

private lemma dltC_on (hc : PolyTM eg encPCtx c) :
    PolyTM eg encRat (fun x => 1 / (100 * (((c x).nC : ℚ) + 1))) :=
  rdivT (cT 1) (rmulT (cT 100) (raddT (castT (pctx_nCT hc)) (cT 1)))

private lemma gLC_on (hc : PolyTM eg encPCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encRat (fun x => gLC (c x) (j x)) := by
  have hd := dltC_on hc
  have hta := getDT splitEncRat 0 (pctx_tInLT hc) hj
  exact PolyTM.of_eq (fun _ => rfl)
    (rdivT (raddT (rdivT (raddT (cT (3 / 4)) (rmulT (rmulT (cT 2) (castT hj)) hd)) (cT 8))
      (edsC_on hta)) (edcC_on hta))

private lemma fLC_on (hc : PolyTM eg encPCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encRat (fun x => fLC (c x) (j x)) := by
  have hd := dltC_on hc
  have hta := getDT splitEncRat 0 (pctx_tInLT hc) hj
  exact PolyTM.of_eq (fun _ => rfl)
    (rdivT (rsubT (rdivT (raddT (cT (11 / 4)) (rmulT (castT hj) hd)) (cT 8))
      (edsC_on hta)) (edcC_on hta))

private lemma gRC_on (hc : PolyTM eg encPCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encRat (fun x => gRC (c x) (j x)) := by
  have hd := dltC_on hc
  have htb := getDT splitEncRat 0 (pctx_tInLT hc) (addT hj (cT 1))
  exact PolyTM.of_eq (fun _ => rfl)
    (rdivT (rsubT (rdivT (raddT (cT (3 / 4))
      (rmulT (raddT (rmulT (cT 2) (castT hj)) (cT 1)) hd)) (cT 8))
      (edsC_on htb)) (edcC_on htb))

private lemma fRC_on (hc : PolyTM eg encPCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encRat (fun x => fRC (c x) (j x)) := by
  have hd := dltC_on hc
  have htb := getDT splitEncRat 0 (pctx_tInLT hc) (addT hj (cT 1))
  exact PolyTM.of_eq (fun _ => rfl)
    (rsubT (rdivT (raddT (cT (7 / 2)) (rmulT (castT hj) hd))
      (rmulT (cT 8) (edcC_on htb))) (gRC_on hc hj))

private lemma odLC_on (hc : PolyTM eg encPCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encRat (fun x => odLC (c x) (j x)) := by
  have hN1 := subT (pctx_NT hc) (cT 1)
  have h12 := mulT (cT 12) hj
  exact PolyTM.of_eq (fun _ => rfl)
    (rmulT (gLC_on hc hj)
      (rsubT (XqC_on hc hN1 (addT h12 (cT 7))) (XqC_on hc hN1 (addT h12 (cT 6)))))

private lemma odRC_on (hc : PolyTM eg encPCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encRat (fun x => odRC (c x) (j x)) := by
  have hN1 := subT (pctx_NT hc) (cT 1)
  have h12 := mulT (cT 12) hj
  exact PolyTM.of_eq (fun _ => rfl)
    (rmulT (gRC_on hc hj)
      (rsubT (XqC_on hc hN1 (addT h12 (cT 8))) (XqC_on hc hN1 (addT h12 (cT 7)))))

private lemma aLC_on (hc : PolyTM eg encPCtx c) {i : γ → ℕ} (hi : PolyTM eg encNat i) :
    PolyTM eg encRat (fun x => aLC (c x) (i x)) :=
  PolyTM.of_eq (fun _ => rfl) (rmulT (pctx_δaT hc) (raddT (cT 1) (castT hi)))

private lemma aRC_on (hc : PolyTM eg encPCtx c) {i : γ → ℕ} (hi : PolyTM eg encNat i) :
    PolyTM eg encRat (fun x => aRC (c x) (i x)) :=
  PolyTM.of_eq (fun _ => rfl)
    (rmulT (pctx_δaT hc) (raddT (raddT (cT 1) (castT (pctx_nSigT hc))) (castT hi)))

private lemma pairedC_on (hc : PolyTM eg encPCtx c) {r : γ → ℕ} (hr : PolyTM eg encNat r) :
    PolyTM eg encBool (fun x => pairedC (c x) (r x)) :=
  PolyTM.of_eq (fun _ => rfl)
    (dAnd (bleT (cT 2) hr)
      (dAnd (bltT hr (addT (mulT (cT 3) (pctx_nSigT hc)) (cT 2)))
        (dNot (dEq (modT hr (cT 3)) (cT 1)))))

private lemma delC_on (hc : PolyTM eg encPCtx c) {r s : γ → ℕ}
    (hr : PolyTM eg encNat r) (hs : PolyTM eg encNat s) :
    PolyTM eg encRat (fun x => delC (c x) (r x) (s x)) :=
  PolyTM.of_eq (fun _ => rfl) (iteT (fstT (stepC_on hc hr hs)) (cT 0) (pctx_pT hc))

private lemma ancCond (hc : PolyTM eg encPCtx c) {r : γ → ℕ} (hr : PolyTM eg encNat r) :
    PolyTM eg encBool (fun x => decide (r x % 3 = 0 ∧ 3 ≤ r x ∧ r x / 3 - 1 < (c x).nSig)) :=
  dAnd (dEq (modT hr (cT 3)) (cT 0))
    (dAnd (bleT (cT 3) hr) (bltT (subT (divT hr (cT 3)) (cT 1)) (pctx_nSigT hc)))

private lemma slotCond (hc : PolyTM eg encPCtx c) {s : γ → ℕ} (hs : PolyTM eg encNat s) :
    PolyTM eg encBool
      (fun x => decide (s x % 12 = 5 ∧ (c x).nO ≤ s x / 12 ∧ s x / 12 - (c x).nO < 2 * (c x).nB)) :=
  dAnd (dEq (modT hs (cT 12)) (cT 5))
    (dAnd (bleT (pctx_nOT hc) (divT hs (cT 12)))
      (bltT (subT (divT hs (cT 12)) (pctx_nOT hc)) (mulT (cT 2) (pctx_nBT hc))))

private lemma cutCond (hc : PolyTM eg encPCtx c) {k : γ → ℕ} (hk : PolyTM eg encNat k) :
    PolyTM eg encBool (fun x => decide (k x % 12 = 7 ∧ k x / 12 < (c x).nO)) :=
  dAnd (dEq (modT hk (cT 12)) (cT 7)) (bltT (divT hk (cT 12)) (pctx_nOT hc))

private lemma cut1Cond (hc : PolyTM eg encPCtx c) {s : γ → ℕ} (hs : PolyTM eg encNat s) :
    PolyTM eg encBool (fun x => decide (s x % 12 = 8 ∧ s x / 12 < (c x).nO)) :=
  dAnd (dEq (modT hs (cT 12)) (cT 8)) (bltT (divT hs (cT 12)) (pctx_nOT hc))

private lemma ptsPCell_on {xL xR yB yT : γ → ℚ} {sw se ne nw rf : γ → StP} {sl : γ → StSl}
    (hxL : PolyTM eg encRat xL) (hxR : PolyTM eg encRat xR) (hyB : PolyTM eg encRat yB)
    (hyT : PolyTM eg encRat yT) (hsw : PolyTM eg encStP sw) (hse : PolyTM eg encStP se)
    (hne : PolyTM eg encStP ne) (hnw : PolyTM eg encStP nw) (hrf : PolyTM eg encStP rf)
    (hsl : PolyTM eg encStSl sl) :
    PolyTM eg (encList encPt)
      (fun x => ptsPCell (xL x) (xR x) (yB x) (yT x) (sw x) (se x) (ne x) (nw x) (rf x) (sl x)) := by
  have p : ∀ {a b : γ → ℚ}, PolyTM eg encRat a → PolyTM eg encRat b →
      PolyTM eg encPt (fun x => (a x, b x)) := fun ha hb => pairT ha hb
  have nil : PolyTM eg (encList encPt) (fun _ => []) := cT []
  have l1 : ∀ {a : γ → ℚ × ℚ}, PolyTM eg encPt a → PolyTM eg (encList encPt) (fun x => [a x]) :=
    fun ha => consT ha nil
  have l2 : ∀ {a b : γ → ℚ × ℚ}, PolyTM eg encPt a → PolyTM eg encPt b →
      PolyTM eg (encList encPt) (fun x => [a x, b x]) := fun ha hb => consT ha (l1 hb)
  have l3 : ∀ {a b d : γ → ℚ × ℚ}, PolyTM eg encPt a → PolyTM eg encPt b → PolyTM eg encPt d →
      PolyTM eg (encList encPt) (fun x => [a x, b x, d x]) := fun ha hb hd => consT ha (l2 hb hd)
  have f1 := fun {g : γ → StP} (h : PolyTM eg encStP g) => fstT (sndT h)
  have f2 := fun {g : γ → StP} (h : PolyTM eg encStP g) => sndT (sndT h)
  have slB := fstT (sndT hsl)
  have slY := sndT (sndT hsl)
  exact PolyTM.of_eq (fun _ => rfl)
    (appT (iteT (fstT hsw) (l2 (p hxL (f2 hsw)) (p (f1 hsw) hyB)) (l1 (p hxL hyB)))
      (appT (iteT (fstT hse) (l2 (p (f1 hse) hyB) (p hxR (f2 hse))) (l1 (p hxR hyB)))
        (iteT (fstT hrf) (l3 (p hxR hyT) (p (f1 hrf) (f2 hrf)) (p hxL hyT))
          (iteT (fstT hsl)
            (iteT slB (l2 (p hxR hyT) (p hxL slY)) (l2 (p hxR slY) (p hxL hyT)))
            (appT (iteT (fstT hne) (l2 (p hxR (f1 hne)) (p (f2 hne) hyT)) (l1 (p hxR hyT)))
              (iteT (fstT hnw) (l2 (p (f1 hnw) hyT) (p hxL (f2 hnw))) (l1 (p hxL hyT))))))))

private lemma ocellPtsC_on (hc : PolyTM eg encPCtx c) {s r : γ → ℕ}
    (hs : PolyTM eg encNat s) (hr : PolyTM eg encNat r) :
    PolyTM eg (encList encPt) (fun x => ocellPtsC (c x) (s x) (r x)) := by
  have hN := pctx_NT hc
  have hNq := castT hN
  have hp := pctx_pT hc
  have hpair := pairedC_on hc hr
  have hr1 := addT hr (cT 1)
  have hs1 := addT hs (cT 1)
  have hs2 := addT hs (cT 2)
  have hN1 := subT hN (cT 1)
  have hxL : PolyTM eg encRat (fun x => (ocellC (c x) (s x) (r x)).xL) :=
    PolyTM.of_eq (fun _ => rfl)
      (iteP (dAnd (PolyTM.of_eq (fun x => by simp) hpair) (dEq hs (cT 0))) hp (XqC_on hc hr hs))
  have hxR : PolyTM eg encRat (fun x => (ocellC (c x) (s x) (r x)).xR) :=
    PolyTM.of_eq (fun _ => rfl)
      (iteP (dAnd (PolyTM.of_eq (fun x => by simp) hpair) (dEq hs1 hN))
        (rsubT hNq hp) (XqC_on hc hr hs1))
  have hyB : PolyTM eg encRat (fun x => (ocellC (c x) (s x) (r x)).yB) :=
    PolyTM.of_eq (fun _ => rfl)
      (iteEq hr 0 (rnegT (floC_on hc hs)) (YqC_on hc hr hs))
  have hyT : PolyTM eg encRat (fun x => (ocellC (c x) (s x) (r x)).yT) :=
    YqC_on hc hr1 hs
  -- sw
  have ha0 := subT (divT hr (cT 3)) (cT 1)
  have ha1 := subT (divT hr1 (cT 3)) (cT 1)
  have hdel := delC_on hc hr hs
  have hsw : PolyTM eg encStP (fun x => opP (ocellC (c x) (s x) (r x)).sw) := by
    refine PolyTM.of_eq (fun x => ?_)
      (iteP (dAnd (bleT (cT 1) hr) (bleT (cT 1) hs))
        (pSomeT (raddT (XqC_on hc (subT hr (cT 1)) hs) (rdivT hdel (sndT (stepC_on hc hr hs))))
          (raddT (YqC_on hc hr (subT hs (cT 1))) hdel))
        (iteEq hs 0
          (iteP (ancCond hc hr)
            (pSomeT (rdivT (aLC_on hc ha0) (cT 5))
              (rsubT (raddT (YqC_on hc hr (cT 0)) (cT (1 / 5))) (rdivT hp (aLC_on hc ha0))))
            pNoneT)
          pNoneT))
    simp only [ocellC, opP_ite, opP_anc, opP_some, opP_none]
  -- se
  have hqS := subT (divT hs (cT 12)) (pctx_nOT hc)
  have hbS := divT hqS (cT 2)
  have heS := modT hqS (cT 2)
  have hshS := iteEq heS 1 (rmulT (pctx_εT hc) (cT 16)) (cT 0)
  have hsgS := raddT (cT 3) (rdivT (castT hbS) (raddT (castT (pctx_nBT hc)) (cT 1)))
  have hplsh := raddT (pctx_plT hc) hshS
  have hse : PolyTM eg encStP (fun x => opP (ocellC (c x) (s x) (r x)).se) := by
    refine PolyTM.of_eq (fun x => ?_)
      (iteP (dEq hs1 hN)
        (iteP (ancCond hc hr)
          (pSomeT (rsubT hNq (rdivT (aRC_on hc ha0) (cT 5)))
            (rsubT (raddT (YqC_on hc hr hs) (cT (1 / 5))) (rdivT hp (aRC_on hc ha0))))
          pNoneT)
        (iteEq hr 0
          (iteP (slotCond hc hs)
            (pSomeT (rsubT (XqC_on hc (cT 0) hs1) (rdivT (raddT hplsh (floC_on hc hs)) hsgS)) hplsh)
            pNoneT)
          pNoneT))
    simp only [ocellC, opP_ite, opP_anc, opP_slot, opP_none]
  -- ne
  have hdel11 := delC_on hc hr1 hs1
  have hjne := divT hs2 (cT 12)
  have hne : PolyTM eg encStP (fun x => opP (ocellC (c x) (s x) (r x)).ne) := by
    refine PolyTM.of_eq (fun x => ?_)
      (iteP (dAnd (bltT hr1 hN) (bltT hs1 hN))
        (pSomeT (rsubT (YqC_on hc hr1 hs1) hdel11)
          (rsubT (XqC_on hc hr1 hs1) (rdivT hdel11 (sndT (stepC_on hc hr1 hs1)))))
        (iteP (dEq hs1 hN)
          (iteP (ancCond hc hr1)
            (pSomeT (raddT (rsubT (YqC_on hc hr1 hs) (cT (1 / 5))) (rdivT hp (aRC_on hc ha1)))
              (rsubT hNq (rdivT (aRC_on hc ha1) (cT 5))))
            pNoneT)
          (iteP (dEq hr1 hN)
            (iteP (cutCond hc hs2)
              (pSomeT (rsubT hNq (odLC_on hc hjne))
                (rsubT (XqC_on hc hN1 (addT (mulT (cT 12) hjne) (cT 6)))
                  (rdivT (odLC_on hc hjne) (fLC_on hc hjne))))
              pNoneT)
            pNoneT)))
    simp only [ocellC, opP_ite, opP_anc, opP_cut, opP_some, opP_none]
  -- nw
  have hjnw := divT hs (cT 12)
  have hnw : PolyTM eg encStP (fun x => opP (ocellC (c x) (s x) (r x)).nw) := by
    refine PolyTM.of_eq (fun x => ?_)
      (iteEq hs 0
        (iteP (ancCond hc hr1)
          (pSomeT (rdivT (aLC_on hc ha1) (cT 5))
            (raddT (rsubT (YqC_on hc hr1 (cT 0)) (cT (1 / 5))) (rdivT hp (aLC_on hc ha1))))
          pNoneT)
        (iteP (dEq hr1 hN)
          (iteP (cut1Cond hc hs)
            (pSomeT
              (raddT (XqC_on hc hN1 (addT (mulT (cT 12) hjnw) (cT 8)))
                (rdivT (odRC_on hc hjnw) (fRC_on hc hjnw)))
              (rsubT hNq (odRC_on hc hjnw)))
            pNoneT)
          pNoneT))
    simp only [ocellC, opP_ite, opP_anc, opP_cut1, opP_none]
  -- roof
  have hh0 := pctx_h0T hc
  have hqT := divT hs (cT 12)
  have hgC := getDT splitEncRat 0 (pctx_gCLT hc) hqT
  have htipCond := dAnd (dEq (modT hs (cT 12)) (cT 6))
    (dAnd (bleT (pctx_nOT hc) hqT) (bltT hqT (pctx_mT hc)))
  have hrf : PolyTM eg encStP (fun x => opP (ocellC (c x) (s x) (r x)).roof) := by
    refine PolyTM.of_eq (fun x => ?_)
      (iteP (dEq hr1 hN)
        (iteEq hs 0 (pSomeT (cT (1 / 2)) (raddT hNq hh0))
          (iteP (dEq hs hN1)
            (pSomeT (rsubT hNq (cT (1 / 2))) (raddT (raddT hNq hh0) (pctx_gPostT hc)))
            (iteP htipCond
              (pSomeT (raddT (castT hs) (cT (1 / 2))) (raddT (raddT hNq hh0) hgC))
              pNoneT)))
        pNoneT)
    simp only [ocellC, tipC, opP_ite, opP_some, opP_none]
  -- slant
  have hjs1 := divT hs1 (cT 12)
  have hjs0 := divT hs (cT 12)
  have hsl : PolyTM eg encStSl (fun x => opSl (ocellC (c x) (s x) (r x)).slant) := by
    refine PolyTM.of_eq (fun x => ?_)
      (iteP (dEq hr1 hN)
        (iteP (cutCond hc hs1)
          (slSomeT (cT true) (rsubT hNq (odLC_on hc hjs1)))
          (iteP (cutCond hc hs)
            (slSomeT (cT false) (rsubT hNq (odRC_on hc hjs0)))
            slNoneT))
        slNoneT)
    simp only [ocellC, opSl_ite, oCutC]
    split_ifs <;> rfl
  exact PolyTM.of_eq (fun x => (verts_ptsPCell (ocellC (c x) (s x) (r x))).symm)
    (ptsPCell_on hxL hxR hyB hyT hsw hse hne hnw hrf hsl)

end CellTM

/-- Polynomial-time machine for `ocellPtsC`. -/
lemma ocellPtsCT :
    PolyTM (encProd encPCtx (encProd encNat encNat)) (encList encPt)
      (fun p => ocellPtsC p.1 p.2.1 p.2.2) :=
  ocellPtsC_on PolyTM.fst (fstT PolyTM.snd) (sndT PolyTM.snd)

/-- `ocellPtsC (pctxOf C q) s r` agrees with `(L.ocell true s r).verts.map Prod.fst`. -/
theorem ocellPtsC_eq (C : Core.Instance) (q s r : ℕ) :
    let L := (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))
    ocellPtsC (pctxOf C q) s r = (L.ocell true s r).verts.map Prod.fst := by
  intro L
  unfold ocellPtsC
  rw [ocellC_eq C q s r]

/-- Polynomial-time machine for `cellsPtsC`. -/
lemma cellsPtsCT : PolyTM encPCtx (encList (encList encPt)) cellsPtsC := by
  have hc : PolyTM encPCtx encPCtx (fun c => c) := PolyTM.id _
  have inner : PolyTM (encProd encPCtx encNat) (encList (encList encPt))
      (fun p => (List.range p.1.N).map fun s => ocellPtsC p.1 s p.2) := by
    have hc' : PolyTM (encProd encPCtx encNat) encPCtx Prod.fst := PolyTM.fst
    have hcell : PolyTM (encProd (encProd encPCtx encNat) encNat) (encList encPt)
        (fun q => ocellPtsC q.1.1 q.2 q.1.2) :=
      ocellPtsC_on (fstT PolyTM.fst) PolyTM.snd (sndT PolyTM.fst)
    exact mapT (fa := fun p => p) (f := fun p s => ocellPtsC p.1 s p.2)
      splitEncNat (PolyTM.id _) (rangeNT hc') hcell
  exact PolyTM.of_eq (fun _ => rfl)
    (flatMapT (fa := fun c => c) (f := fun c r => (List.range c.N).map fun s => ocellPtsC c s r)
      splitEncNat hc (rangeNT hc) inner)

/-! ## 5. Right anchor vertices (`ancRPtsC`) -/

/-- The vertex list of the right anchor `i` from `PCtx`. -/
def ancRPtsC (c : PCtx) (i : ℕ) : List (ℚ × ℚ) :=
  let Y := YqC c (3 * i + 3) (c.N - 1)
  let a := c.δa * (1 + (c.nSig : ℚ) + (i : ℚ))
  [((c.N : ℚ) - a / 5, Y), ((c.N : ℚ), Y - 1 / 5), ((c.N : ℚ), Y + 1 / 5)]

/-- Polynomial-time machine for `ancRPtsC`. -/
lemma ancRPtsCT :
    PolyTM (encProd encPCtx encNat) (encList encPt) (fun p => ancRPtsC p.1 p.2) := by
  have hc : PolyTM (encProd encPCtx encNat) encPCtx Prod.fst := PolyTM.fst
  have hi : PolyTM (encProd encPCtx encNat) encNat Prod.snd := PolyTM.snd
  have hN := pctx_NT hc
  have hNq := castT hN
  have hY := YqC_on hc (addT (mulT (cT 3) hi) (cT 3)) (subT hN (cT 1))
  have ha := aRC_on hc hi
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (pairT (rsubT hNq (rdivT ha (cT 5))) hY)
      (consT (pairT hNq (rsubT hY (cT (1 / 5))))
        (consT (pairT hNq (raddT hY (cT (1 / 5)))) (cT []))))

/-- `ancRPtsC (pctxOf C q) i.val` agrees with `(L.ancRV hP i).L.map Prod.fst`. -/
theorem ancRPtsC_eq (C : Core.Instance) (q : ℕ)
    (hP : ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).POK)
    (i : Fin ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).nA) :
    ancRPtsC (pctxOf C q) i.val =
      (((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
        (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).ancRV hP i).L.map
        Prod.fst := by
  unfold ancRPtsC PLay.ancRV Hull.Cham.Pc'.ancR
  have hN : (pctxOf C q).N = ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).N := by
    simp [GSys.play, LPar.N, lparOf]
  rw [YqC_eq, hN]
  rfl

/-- All right anchor vertex lists, capped at `min c.nSig c.m`. -/
def ancRsPtsC (c : PCtx) : List (List (ℚ × ℚ)) :=
  (List.range (min c.nSig c.m)).map (ancRPtsC c)

/-- Polynomial-time machine for `ancRsPtsC` (with `encProd encRat encRat` points). -/
lemma ancRsPtsCT : PolyTM encPCtx (encList (encList encPt)) ancRsPtsC := by
  have hc : PolyTM encPCtx encPCtx (fun c => c) := PolyTM.id _
  have hrng : PolyTM encPCtx (encList encNat) (fun c => List.range (min c.nSig c.m)) :=
    PolyTM.listRange (minT (pctx_nSigT hc) (pctx_mT hc)) Polynomial.X fun c => by
      simp only [Polynomial.eval_X]
      exact (min_le_right _ _).trans (m_le_encPCtx c)
  exact PolyTM.of_eq (fun _ => rfl)
    (mapT (fa := fun c => c) (f := fun c i => ancRPtsC c i) splitEncNat hc hrng ancRPtsCT)

private lemma listPtProdToCatT :
    PolyTM (encList encPt) (encList (encCat encRat encRat)) (fun l => l) := by
  have hpt : PolyTM encPt (encCat encRat encRat) (fun p => p) := PolyTM.prod_to_cat
  have hm := map0T (HasPolySplitter.prod splitEncRat) (fun p : ℚ × ℚ => p) (PolyTM.id _) hpt
  exact PolyTM.of_eq (fun l => by simp) hm

private lemma listListPtProdToCatT :
    PolyTM (encList (encList encPt)) (encList (encList (encCat encRat encRat))) (fun ls => ls) := by
  have hsp : HasPolySplitter (encList encPt) := splitEncList (HasPolySplitter.prod splitEncRat)
  have hm := map0T hsp (fun l : List (ℚ × ℚ) => l) (PolyTM.id _) listPtProdToCatT
  exact PolyTM.of_eq (fun ls => by simp) hm

/-- Polynomial-time machine for `cellsPtsC`, using `encCat encRat encRat` (`Hull.Cham.TM.encPt`). -/
lemma cellsPtsCatCT :
    PolyTM encPCtx (encList (encList (encCat encRat encRat))) cellsPtsC :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (f := cellsPtsC) (g := fun ls => ls) cellsPtsCT listListPtProdToCatT)

/-- Polynomial-time machine for `ancRsPtsC`, using `encCat encRat encRat` (`Hull.Cham.TM.encPt`). -/
lemma ancRsPtsCatCT :
    PolyTM encPCtx (encList (encList (encCat encRat encRat))) ancRsPtsC :=
  PolyTM.of_eq (fun _ => rfl)
    (PolyTM.comp (f := ancRsPtsC) (g := fun ls => ls) ancRsPtsCT listListPtProdToCatT)

end Hull.Per.TM
