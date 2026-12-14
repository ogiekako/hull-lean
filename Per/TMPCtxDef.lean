import Per.Param
import Per.CoreSize
import Per.TMCore

/-!
# Context for the polynomial-time Turing machine of the perimeter reduction

`PCtx` bundles all data computed from a core instance `(C, q)` that are needed by the grid, cell,
piece and budget machines (`Per/TMPCtx`, `Per/TMGrid`, `Per/TMOutBase`, `Per/PerTM`):

* natural counts `nB, nSig, nC` (`nO = cuts.length`, `m = gCL.length`, `N = 12 * m + 6`);
* rational parameters `σ, αη, η, ρl, δa, p, D, ε, pl, G0, kPowInv` (`(1/2)^k`) and roof values
  `gPost, J, wF, h0, xb, hb`;
* precomputed tables `tests` (each term storing its evaluated code `TCode.val nC tc`), `cuts`,
  `tInL` (`[tIn 0, …, tIn m]`), and `gCL` (`[gC 0, …, gC (m - 1)]`).

Because `m = gCL.length`, `nO = cuts.length`, and `N = 12 * m + 6`, all loop bounds (`m`, `N`,
`nO`, `min nSig m`, `min nB m`) are unconditionally bounded linearly by `(encPCtx c).length`.
-/

namespace Hull.Per.TM

open ConnLean Hull.Cham.TM Hull.Core Hull.Core.Expand Hull.Per.Param

/-! ## Compact test and cut representations -/

/-- A term of a geometric test with its evaluated `TCode.val`: `(signal, coef, θval)`. -/
abbrev GTermP := ℕ × ℚ × ℚ

/-- A geometric test with evaluated codes: `(terms, c0, γ)`. -/
abbrev GTestP := List GTermP × ℚ × ℚ

/-- A cut `(u, z, v)`. -/
abbrev GCutP := ℕ × ℕ × ℕ

abbrev encGTermP : GTermP → List Bool := encProd encNat (encProd encRat encRat)
abbrev encGTestP : GTestP → List Bool := encProd (encList encGTermP) (encProd encRat encRat)
abbrev encGCutP : GCutP → List Bool := encProd encNat (encProd encNat encNat)

lemma splitGTermP : HasPolySplitter encGTermP :=
  HasPolySplitter.prod (HasPolySplitter.prod splitEncRat)
lemma splitGTestP : HasPolySplitter encGTestP :=
  HasPolySplitter.prod (HasPolySplitter.prod splitEncRat)
lemma splitGCutP : HasPolySplitter encGCutP :=
  HasPolySplitter.prod (HasPolySplitter.prod splitEncNat)

def gtestP (n : ℕ) (T : GTest) : GTestP :=
  (T.terms.map fun t => (t.1, t.2.1, t.2.2.val n), T.c0, T.γ)

def gcutP (c : GCut) : GCutP := (c.u, c.z, c.v)

/-! ## The context structure -/

/-- **The context of the perimeter output.** -/
structure PCtx where
  nB : ℕ
  nSig : ℕ
  nC : ℕ
  σ : ℚ
  αη : ℚ
  η : ℚ
  ρl : ℚ
  δa : ℚ
  p : ℚ
  D : ℚ
  ε : ℚ
  pl : ℚ
  G0 : ℚ
  kPowInv : ℚ
  gPost : ℚ
  J : ℚ
  wF : ℚ
  h0 : ℚ
  xb : ℚ
  hb : ℚ
  tests : List GTestP
  cuts : List GCutP
  tInL : List ℚ
  gCL : List ℚ

namespace PCtx

def m (c : PCtx) : ℕ := c.gCL.length
def N (c : PCtx) : ℕ := 12 * c.m + 6
def nO (c : PCtx) : ℕ := c.cuts.length

/-- Flatten `PCtx` into nested products for `encPCtx`. -/
abbrev RawN := ℕ × ℕ × ℕ
abbrev RawR1 := ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ
abbrev RawR2 := ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ
abbrev RawL := List GTestP × List GCutP × List ℚ × List ℚ
abbrev Raw := RawN × RawR1 × RawR2 × RawL

def toRaw (c : PCtx) : Raw :=
  ((c.nB, c.nSig, c.nC),
   (c.σ, c.αη, c.η, c.ρl, c.δa, c.p, c.D, c.ε, c.pl),
   (c.G0, c.kPowInv, c.gPost, c.J, c.wF, c.h0, c.xb, c.hb),
   (c.tests, c.cuts, c.tInL, c.gCL))

def ofRaw (r : Raw) : PCtx where
  nB := r.1.1
  nSig := r.1.2.1
  nC := r.1.2.2
  σ := r.2.1.1
  αη := r.2.1.2.1
  η := r.2.1.2.2.1
  ρl := r.2.1.2.2.2.1
  δa := r.2.1.2.2.2.2.1
  p := r.2.1.2.2.2.2.2.1
  D := r.2.1.2.2.2.2.2.2.1
  ε := r.2.1.2.2.2.2.2.2.2.1
  pl := r.2.1.2.2.2.2.2.2.2.2
  G0 := r.2.2.1.1
  kPowInv := r.2.2.1.2.1
  gPost := r.2.2.1.2.2.1
  J := r.2.2.1.2.2.2.1
  wF := r.2.2.1.2.2.2.2.1
  h0 := r.2.2.1.2.2.2.2.2.1
  xb := r.2.2.1.2.2.2.2.2.2.1
  hb := r.2.2.1.2.2.2.2.2.2.2
  tests := r.2.2.2.1
  cuts := r.2.2.2.2.1
  tInL := r.2.2.2.2.2.1
  gCL := r.2.2.2.2.2.2

@[simp] theorem ofRaw_toRaw (c : PCtx) : ofRaw (toRaw c) = c := by cases c; rfl
@[simp] theorem toRaw_ofRaw (r : Raw) : toRaw (ofRaw r) = r := rfl

end PCtx

abbrev encRawN : PCtx.RawN → List Bool := encProd encNat (encProd encNat encNat)
abbrev encRawR1 : PCtx.RawR1 → List Bool :=
  encProd encRat (encProd encRat (encProd encRat (encProd encRat
    (encProd encRat (encProd encRat (encProd encRat (encProd encRat encRat)))))))
abbrev encRawR2 : PCtx.RawR2 → List Bool :=
  encProd encRat (encProd encRat (encProd encRat (encProd encRat
    (encProd encRat (encProd encRat (encProd encRat encRat))))))
abbrev encRawL : PCtx.RawL → List Bool :=
  encProd (encList encGTestP) (encProd (encList encGCutP) (encProd (encList encRat) (encList encRat)))
abbrev encRawPCtx : PCtx.Raw → List Bool :=
  encProd encRawN (encProd encRawR1 (encProd encRawR2 encRawL))

def encPCtx (c : PCtx) : List Bool := encRawPCtx c.toRaw

lemma splitRawN : HasPolySplitter encRawN :=
  HasPolySplitter.prod (HasPolySplitter.prod splitEncNat)
lemma splitRawR1 : HasPolySplitter encRawR1 :=
  HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod
    (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod
      splitEncRat)))))))
lemma splitRawR2 : HasPolySplitter encRawR2 :=
  HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod
    (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod splitEncRat))))))
lemma splitRawL : HasPolySplitter encRawL :=
  HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod (splitEncList splitEncRat)))
lemma splitRawPCtx : HasPolySplitter encRawPCtx :=
  HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod splitRawL))
lemma splitPCtx : HasPolySplitter encPCtx :=
  HasPolySplitter.of_map PCtx.toRaw (fun _ => rfl) splitRawPCtx

/-! ## Unconditional length bounds -/

lemma list_len_le_encList {α : Type} {e : α → List Bool} (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList]
  | cons a t ih => simp only [encList, List.length_cons, List.length_append]; omega

lemma m_le_encPCtx (c : PCtx) : c.m ≤ (encPCtx c).length := by
  have h := list_len_le_encList (e := encRat) c.gCL
  simp only [encPCtx, encRawPCtx, encRawL, PCtx.toRaw, encProd_length] at h ⊢
  unfold PCtx.m; omega

lemma nO_le_encPCtx (c : PCtx) : c.nO ≤ (encPCtx c).length := by
  have h := list_len_le_encList (e := encGCutP) c.cuts
  simp only [encPCtx, encRawPCtx, encRawL, PCtx.toRaw, encProd_length] at h ⊢
  unfold PCtx.nO; omega

lemma N_le_encPCtx (c : PCtx) : c.N ≤ 12 * (encPCtx c).length + 6 := by
  have := m_le_encPCtx c; unfold PCtx.N; omega

/-! ## Field accessors as `PolyTM` -/

section Accessors

variable {γ : Type} {eg : γ → List Bool} {c : γ → PCtx}

private lemma toRawT (hc : PolyTM eg encPCtx c) : PolyTM eg encRawPCtx (fun x => (c x).toRaw) := by
  obtain ⟨m⟩ := hc; exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩

lemma ofRawT {f : γ → PCtx.Raw} (hf : PolyTM eg encRawPCtx f) :
    PolyTM eg encPCtx (fun x => PCtx.ofRaw (f x)) :=
  PolyTM_of_out (g := PCtx.toRaw) (fun _ => rfl) hf

lemma pctx_nBT (hc : PolyTM eg encPCtx c) : PolyTM eg encNat (fun x => (c x).nB) :=
  fstT (fstT (toRawT hc))
lemma pctx_nSigT (hc : PolyTM eg encPCtx c) : PolyTM eg encNat (fun x => (c x).nSig) :=
  fstT (sndT (fstT (toRawT hc)))
lemma pctx_nCT (hc : PolyTM eg encPCtx c) : PolyTM eg encNat (fun x => (c x).nC) :=
  sndT (sndT (fstT (toRawT hc)))

private lemma r1T (hc : PolyTM eg encPCtx c) : PolyTM eg encRawR1 (fun x => (c x).toRaw.2.1) :=
  fstT (sndT (toRawT hc))
private lemma r2T (hc : PolyTM eg encPCtx c) : PolyTM eg encRawR2 (fun x => (c x).toRaw.2.2.1) :=
  fstT (sndT (sndT (toRawT hc)))
private lemma lT (hc : PolyTM eg encPCtx c) : PolyTM eg encRawL (fun x => (c x).toRaw.2.2.2) :=
  sndT (sndT (sndT (toRawT hc)))

lemma pctx_σT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).σ) := fstT (r1T hc)
lemma pctx_αηT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).αη) := fstT (sndT (r1T hc))
lemma pctx_ηT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).η) := fstT (sndT (sndT (r1T hc)))
lemma pctx_ρlT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).ρl) := fstT (sndT (sndT (sndT (r1T hc))))
lemma pctx_δaT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).δa) := fstT (sndT (sndT (sndT (sndT (r1T hc)))))
lemma pctx_pT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).p) := fstT (sndT (sndT (sndT (sndT (sndT (r1T hc))))))
lemma pctx_DT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).D) := fstT (sndT (sndT (sndT (sndT (sndT (sndT (r1T hc)))))))
lemma pctx_εT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).ε) := fstT (sndT (sndT (sndT (sndT (sndT (sndT (sndT (r1T hc))))))))
lemma pctx_plT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).pl) := sndT (sndT (sndT (sndT (sndT (sndT (sndT (sndT (r1T hc))))))))

lemma pctx_G0T (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).G0) := fstT (r2T hc)
lemma pctx_kPowInvT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).kPowInv) := fstT (sndT (r2T hc))
lemma pctx_gPostT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).gPost) := fstT (sndT (sndT (r2T hc)))
lemma pctx_JT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).J) := fstT (sndT (sndT (sndT (r2T hc))))
lemma pctx_wFT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).wF) := fstT (sndT (sndT (sndT (sndT (r2T hc)))))
lemma pctx_h0T (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).h0) := fstT (sndT (sndT (sndT (sndT (sndT (r2T hc))))))
lemma pctx_xbT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).xb) := fstT (sndT (sndT (sndT (sndT (sndT (sndT (r2T hc)))))))
lemma pctx_hbT (hc : PolyTM eg encPCtx c) : PolyTM eg encRat (fun x => (c x).hb) := sndT (sndT (sndT (sndT (sndT (sndT (sndT (r2T hc)))))))

lemma pctx_testsT (hc : PolyTM eg encPCtx c) : PolyTM eg (encList encGTestP) (fun x => (c x).tests) := fstT (lT hc)
lemma pctx_cutsT (hc : PolyTM eg encPCtx c) : PolyTM eg (encList encGCutP) (fun x => (c x).cuts) := fstT (sndT (lT hc))
lemma pctx_tInLT (hc : PolyTM eg encPCtx c) : PolyTM eg (encList encRat) (fun x => (c x).tInL) := fstT (sndT (sndT (lT hc)))
lemma pctx_gCLT (hc : PolyTM eg encPCtx c) : PolyTM eg (encList encRat) (fun x => (c x).gCL) := sndT (sndT (sndT (lT hc)))

lemma pctx_mT (hc : PolyTM eg encPCtx c) : PolyTM eg encNat (fun x => (c x).m) :=
  lenT splitEncRat (pctx_gCLT hc)
lemma pctx_NT (hc : PolyTM eg encPCtx c) : PolyTM eg encNat (fun x => (c x).N) :=
  addT (mulT (cT 12) (pctx_mT hc)) (cT 6)
lemma pctx_nOT (hc : PolyTM eg encPCtx c) : PolyTM eg encNat (fun x => (c x).nO) :=
  lenT splitGCutP (pctx_cutsT hc)

end Accessors

/-! ## The context of a core instance `(C, q)` -/

/-- **The context of `(C, q)`**, matching `Per/Param.lean`. -/
def pctxOf (C : Core.Instance) (q : ℕ) : PCtx :=
  let k := kOf C
  let m := mOf C k
  let N := 12 * m + 6
  let B := BOf N
  let σ : ℚ := (1 / 2 : ℚ) ^ q
  let αη := αηOf B
  let Pa := lparOf m
  let G := Sys.sys C k σ αη
  { nB := nB C
    nSig := Sys.nSig C k
    nC := Sys.nC C k
    σ := σ
    αη := αη
    η := Pa.η
    ρl := Pa.ρl
    δa := Pa.δa
    p := Pa.p
    D := Pa.D
    ε := Pa.ε
    pl := Pa.pl
    G0 := C.2.2
    kPowInv := (1 / 2 : ℚ) ^ k
    gPost := G.gPost Pa
    J := G.J Pa
    wF := G.wF Pa
    h0 := G.h₀ Pa
    xb := G.xb Pa
    hb := G.hb Pa
    tests := G.tests.map (gtestP G.n)
    cuts := G.cuts.map gcutP
    tInL := (List.range (m + 1)).map (G.tIn Pa.D)
    gCL := (List.range m).map (G.gC Pa) }

@[simp] theorem pctxOf_m (C : Core.Instance) (q : ℕ) : (pctxOf C q).m = mOf C (kOf C) := by
  simp [pctxOf, PCtx.m]

@[simp] theorem pctxOf_N (C : Core.Instance) (q : ℕ) : (pctxOf C q).N = 12 * mOf C (kOf C) + 6 := by
  simp [PCtx.N]

@[simp] theorem pctxOf_nO (C : Core.Instance) (q : ℕ) : (pctxOf C q).nO = nO C := by
  simp only [pctxOf, PCtx.nO, List.length_map, Sys.sys, Sys.length_cuts]

theorem pctxOf_tIn_getD (C : Core.Instance) (q j : ℕ) (hj : j ≤ mOf C (kOf C)) :
    (pctxOf C q).tInL.getD j 0 =
      (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q) (αηOf (BOf (12 * mOf C (kOf C) + 6)))).tIn
        (lparOf (mOf C (kOf C))).D j := by
  simp only [pctxOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hj), Option.map_some, Option.getD_some]

theorem pctxOf_gC_getD (C : Core.Instance) (q j : ℕ) (hj : j < mOf C (kOf C)) :
    (pctxOf C q).gCL.getD j 0 =
      (Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q) (αηOf (BOf (12 * mOf C (kOf C) + 6)))).gC
        (lparOf (mOf C (kOf C))) j := by
  simp only [pctxOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

theorem pctxOf_nB_le_m (C : Core.Instance) (q : ℕ) : (pctxOf C q).nB ≤ (pctxOf C q).m := by
  simp only [pctxOf, PCtx.m, List.length_map, List.length_range, mOf, Sys.length_tests]
  omega

theorem pctxOf_nSig_le_m (C : Core.Instance) (q : ℕ) : (pctxOf C q).nSig ≤ (pctxOf C q).m := by
  simp only [pctxOf, PCtx.m, List.length_map, List.length_range, mOf]
  omega

end Hull.Per.TM
