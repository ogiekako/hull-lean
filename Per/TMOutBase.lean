import Per.TMPCtxDef
import Cham.AreaTM

/-!
# Base output pieces, piece enumeration, and budget for the perimeter TM

On the context `PCtx` (`Per/TMPCtxDef.lean`), this file provides:

1. an explicit duplicate-free listing `lpcList L` of all pieces `LPc L.pt` of a rational layout
   `L : PLay`, together with the bijection `lpcEquiv L : Fin (lpcList L).length ≃ LPc L.pt` and
   `one_le_lpcList L : 1 ≤ (lpcList L).length`;
2. the closed-form seam function `xqClosed`, its agreement `xqClosed_eq` with `PLay.Xq` at
   `pctxOf C q`, and its polynomial-time machine `xqClosedT`;
3. vertex lists and polynomial-time machines for all output pieces other than the grid cells and
   right anchors (`framePtsC`, `fLowPtsC`, `fRightPtsC`, `ancLPtsC`/`ancLsPtsC`,
   `plugPtsC`/`plugsPtsC`, `triLPtsC`/`triLsPtsC`, `triRPtsC`/`triRsPtsC`, `lowBPtsC`), together
   with equality lemmas matching `(PLay.pieceV ...).L.map Prod.fst` at `pctxOf C q`;
4. the rational budget `budC`, its machine `budCT`, and `budC_eq` matching `Param.BqOf`.
-/

namespace Hull.Per.TM

open ConnLean Hull.Core Hull.Core.Expand Hull.Per Hull.Per.Param
open Hull.Cham.TM hiding budC budC_eq

/-! ## Enumeration and bijection for `LPc L.pt` -/

/-- The cell in column `s` and row `r` of a rational layout `L`. -/
noncomputable def mkPCell (L : PLay) (s r : Fin L.N) : Hull.Cham.Cell L.pt.g.D :=
  fun i => ⟨if (i : ℕ) = 0 then s else r, by
    fin_cases i
    · exact s.2
    · exact r.2⟩

theorem mkPCell_inj {L : PLay} {s s' r r' : Fin L.N}
    (h : mkPCell L s r = mkPCell L s' r') : s = s' ∧ r = r' := by
  have h0 := congrArg (fun k => ((k 0 : Fin _) : ℕ)) h
  have h1 := congrArg (fun k => ((k 1 : Fin _) : ℕ)) h
  exact ⟨Fin.ext h0, Fin.ext h1⟩

theorem mkPCell_eta {L : PLay} (k : Hull.Cham.Cell L.pt.g.D) : mkPCell L (k 0) (k 1) = k := by
  funext i; fin_cases i <;> rfl

/-- **Explicit listing of all pieces of `LPc L.pt` in output order.** -/
noncomputable def lpcList (L : PLay) : List (LPc L.pt) :=
  [.fr1, .fr2, .pc .fLow, .pc .fRight] ++
  ((List.finRange L.N).flatMap fun r =>
    (List.finRange L.N).map fun s =>
      LPc.pc (.cell (mkPCell L s r))) ++
  ((List.finRange L.nA).map fun i => LPc.pc (.ancL i)) ++
  ((List.finRange L.nA).map fun i => LPc.pc (.ancR i)) ++
  ((List.finRange L.nB).flatMap fun b =>
    (List.finRange 2).map fun e => LPc.pc (.plug b e)) ++
  ((List.finRange L.nC).map fun c => LPc.pc (.triL c)) ++
  ((List.finRange L.nC).map fun c => LPc.pc (.triR c)) ++
  [.bot]

theorem mem_lpcList (L : PLay) (a : LPc L.pt) : a ∈ lpcList L := by
  cases a with
  | fr1 | fr2 | bot => simp [lpcList]
  | pc k =>
    cases k with
    | fLow | fRight => simp [lpcList]
    | cell c =>
      rw [← mkPCell_eta c]
      simp only [lpcList, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨c 1, List.mem_finRange _, c 0, List.mem_finRange _, rfl⟩))))))
    | ancL i => simp [lpcList]; exact List.mem_finRange _
    | ancR i => simp [lpcList]; exact List.mem_finRange _
    | plug b e =>
      simp only [lpcList, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr
        ⟨b, List.mem_finRange _, e, List.mem_finRange _, rfl⟩)))
    | triL c => simp [lpcList]; exact List.mem_finRange _
    | triR c => simp [lpcList]; exact List.mem_finRange _

theorem lpcList_nodup (L : PLay) : (lpcList L).Nodup := by
  have hcell : ((List.finRange L.N).flatMap fun r =>
      (List.finRange L.N).map fun s => (LPc.pc (.cell (mkPCell L s r)) : LPc L.pt)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => (nodup_fin _).map (fun s s' h =>
      (mkPCell_inj (PPc.cell.inj (LPc.pc.inj h))).1), ?_⟩
    refine (nodup_fin _).imp (fun {r r'} hne => ?_)
    rw [Function.onFun, List.disjoint_left]
    intro a ha ha'
    simp only [List.mem_map] at ha ha'
    obtain ⟨s, _, rfl⟩ := ha
    obtain ⟨s', _, he⟩ := ha'
    exact hne (mkPCell_inj (PPc.cell.inj (LPc.pc.inj he))).2.symm
  have hplug : ((List.finRange L.nB).flatMap fun b =>
      (List.finRange 2).map fun e => (LPc.pc (.plug b e) : LPc L.pt)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => (nodup_fin _).map (fun e e' h => (PPc.plug.inj (LPc.pc.inj h)).2), ?_⟩
    refine (nodup_fin _).imp (fun {b b'} hne => ?_)
    rw [Function.onFun, List.disjoint_left]
    intro a ha ha'
    simp only [List.mem_map] at ha ha'
    obtain ⟨e, _, rfl⟩ := ha
    obtain ⟨e', _, he⟩ := ha'
    exact hne (PPc.plug.inj (LPc.pc.inj he)).1.symm
  have hm : ∀ {m : ℕ} {f : Fin m → LPc L.pt}, Function.Injective f →
      ((List.finRange m).map f).Nodup :=
    fun hf => (nodup_fin _).map hf
  simp only [lpcList, List.nodup_append]
  refine ⟨⟨⟨⟨⟨⟨⟨by simp, hcell, ?_⟩,
    hm (fun _ _ h => PPc.ancL.inj (LPc.pc.inj h)), ?_⟩,
    hm (fun _ _ h => PPc.ancR.inj (LPc.pc.inj h)), ?_⟩,
    hplug, ?_⟩,
    hm (fun _ _ h => PPc.triL.inj (LPc.pc.inj h)), ?_⟩,
    hm (fun _ _ h => PPc.triR.inj (LPc.pc.inj h)), ?_⟩,
    by simp, ?_⟩
  · intro a ha b hb heq; subst heq
    obtain ⟨_, _, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    simp at ha
  · intro a ha b hb heq; subst heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    simp [List.mem_flatMap] at ha
  · intro a ha b hb heq; subst heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    simp [List.mem_flatMap] at ha
  · intro a ha b hb heq; subst heq
    obtain ⟨_, _, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    simp [List.mem_flatMap] at ha
  · intro a ha b hb heq; subst heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    simp [List.mem_flatMap] at ha
  · intro a ha b hb heq; subst heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    simp [List.mem_flatMap] at ha
  · intro a ha b hb heq; subst heq
    simp only [List.mem_singleton] at hb; subst hb
    simp [List.mem_flatMap] at ha

/-- **Bijection between `Fin (lpcList L).length` and `LPc L.pt`.** -/
noncomputable def lpcEquiv (L : PLay) : Fin (lpcList L).length ≃ LPc L.pt :=
  List.Nodup.getEquivOfForallMemList _ (lpcList_nodup L) (mem_lpcList L)

theorem lpcEquiv_apply (L : PLay) (i : Fin (lpcList L).length) :
    lpcEquiv L i = (lpcList L).get i := rfl

theorem one_le_lpcList (L : PLay) : 1 ≤ (lpcList L).length := by
  simp [lpcList]

/-! ## Closed-form `Xq` helper -/

/-- Closed-form computation of `PLay.Xq r s` from a context `PCtx`. -/
def xqClosed (c : PCtx) (r s : ℕ) : ℚ :=
  if s = 0 then 0
  else if c.N ≤ s then c.N
  else (s : ℚ) + (s : ℚ) * ((s : ℚ) - c.N) * c.η - ((min r (c.N - 1) : ℕ) : ℚ) * c.ρl

private theorem sum_w_eq (Pa : LPar) : ∀ s : ℕ,
    ∑ j ∈ Finset.range s, Pa.w j = (s : ℚ) + (s : ℚ) * ((s : ℚ) - Pa.N) * Pa.η
  | 0 => by simp
  | s + 1 => by
    rw [Finset.sum_range_succ, sum_w_eq Pa s]
    unfold LPar.w
    push_cast
    ring

theorem xqClosed_eq_xq (C : Core.Instance) (q r s : ℕ) :
    xqClosed (pctxOf C q) r s = (lparOf (mOf C (kOf C))).xq r s := by
  unfold xqClosed LPar.xq
  have hN : (pctxOf C q).N = (lparOf (mOf C (kOf C))).N := by simp [pctxOf_N, lparOf_N]
  rw [hN]
  split_ifs with h0 hle
  · rfl
  · rfl
  · rw [sum_w_eq]
    simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, pctxOf]

theorem xqClosed_eq (C : Core.Instance) (q r s : ℕ) :
    xqClosed (pctxOf C q) r s =
      ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
        (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).Xq r s := by
  rw [xqClosed_eq_xq C q r s]
  rfl

section BasicCombinators

variable {γ : Type} {eg : γ → List Bool}

private lemma minT {a b : γ → ℕ} (ha : PolyTM eg encNat a) (hb : PolyTM eg encNat b) :
    PolyTM eg encNat (fun x => min (a x) (b x)) :=
  PolyTM.of_eq (fun x => by simp [min_def]) (iteP (bleT ha hb) ha hb)

private lemma edcT {t : γ → ℚ} (ht : PolyTM eg encRat t) :
    PolyTM eg encRat (fun x => edc (t x)) := by
  have t2 := rmulT ht ht
  have t4 := rmulT t2 t2
  have d := raddT (cT 1) t2
  have d2 := rmulT d d
  refine PolyTM.of_eq (fun x => ?_) (rdivT (raddT (rsubT (cT 1) (rmulT (cT 6) t2)) t4) d2)
  unfold edc; ring

private lemma edsT {t : γ → ℚ} (ht : PolyTM eg encRat t) :
    PolyTM eg encRat (fun x => eds (t x)) := by
  have t2 := rmulT ht ht
  have d := raddT (cT 1) t2
  have d2 := rmulT d d
  refine PolyTM.of_eq (fun x => ?_) (rdivT (rmulT (rmulT (cT 4) ht) (rsubT (cT 1) t2)) d2)
  unfold eds; ring

private lemma eq4T {t : γ → ℚ} (ht : PolyTM eg encRat t) :
    PolyTM eg encPt (fun x => GSys.eq4 (t x)) :=
  PolyTM.of_eq (fun _ => rfl) (catT (edcT ht) (edsT ht))

private lemma psubT {a b : γ → ℚ × ℚ} (ha : PolyTM eg encPt a) (hb : PolyTM eg encPt b) :
    PolyTM eg encPt (fun x => a x - b x) :=
  PolyTM.of_eq (fun _ => rfl) (catT (rsubT (ptX ha) (ptX hb)) (rsubT (ptY ha) (ptY hb)))

private lemma dqT {a b : γ → ℚ × ℚ} (ha : PolyTM eg encPt a) (hb : PolyTM eg encPt b) :
    PolyTM eg encRat (fun x => GSys.dq (a x) (b x)) :=
  PolyTM.of_eq (fun _ => rfl) (raddT (rmulT (ptX ha) (ptX hb)) (rmulT (ptY ha) (ptY hb)))

private lemma dltT {n : γ → ℕ} (hn : PolyTM eg encNat n) :
    PolyTM eg encRat (fun x => dlt (n x)) :=
  PolyTM.of_eq (fun _ => rfl) (rdivT (cT 1) (rmulT (cT 100) (raddT (castT hn) (cT 1))))

private lemma cgLT {n p : γ → ℕ} {ta : γ → ℚ}
    (hn : PolyTM eg encNat n) (hp : PolyTM eg encNat p) (hta : PolyTM eg encRat ta) :
    PolyTM eg encRat (fun x => cgL (n x) (p x) (ta x)) := by
  have hccu := raddT (cT (3 / 4)) (rmulT (rmulT (cT 2) (castT hp)) (dltT hn))
  exact PolyTM.of_eq (fun _ => rfl) (rdivT (raddT (rdivT hccu (cT 8)) (edsT hta)) (edcT hta))

private lemma cfLT {n p : γ → ℕ} {ta : γ → ℚ}
    (hn : PolyTM eg encNat n) (hp : PolyTM eg encNat p) (hta : PolyTM eg encRat ta) :
    PolyTM eg encRat (fun x => cfL (n x) (p x) (ta x)) := by
  have hck1 := raddT (cT (11 / 4)) (rmulT (castT hp) (dltT hn))
  exact PolyTM.of_eq (fun _ => rfl) (rdivT (rsubT (rdivT hck1 (cT 8)) (edsT hta)) (edcT hta))

private lemma cgRT {n p : γ → ℕ} {tb : γ → ℚ}
    (hn : PolyTM eg encNat n) (hp : PolyTM eg encNat p) (htb : PolyTM eg encRat tb) :
    PolyTM eg encRat (fun x => cgR (n x) (p x) (tb x)) := by
  have hccv := raddT (cT (3 / 4))
    (rmulT (raddT (rmulT (cT 2) (castT hp)) (cT 1)) (dltT hn))
  exact PolyTM.of_eq (fun _ => rfl) (rdivT (rsubT (rdivT hccv (cT 8)) (edsT htb)) (edcT htb))

private lemma cfRT {n p : γ → ℕ} {tb : γ → ℚ}
    (hn : PolyTM eg encNat n) (hp : PolyTM eg encNat p) (htb : PolyTM eg encRat tb) :
    PolyTM eg encRat (fun x => cfR (n x) (p x) (tb x)) := by
  have hck4 := raddT (cT (7 / 2)) (rmulT (castT hp) (dltT hn))
  exact PolyTM.of_eq (fun _ => rfl)
    (rsubT (rdivT hck4 (rmulT (cT 8) (edcT htb))) (cgRT hn hp htb))

lemma xqClosedCT {c : γ → PCtx} {r s : γ → ℕ}
    (hc : PolyTM eg encPCtx c) (hr : PolyTM eg encNat r) (hs : PolyTM eg encNat s) :
    PolyTM eg encRat (fun x => xqClosed (c x) (r x) (s x)) := by
  have hN := pctx_NT hc
  have hNq := castT hN
  have hsq := castT hs
  have hmin := castT (minT hr (subT hN (cT 1)))
  have hbody := rsubT (raddT hsq (rmulT (rmulT hsq (rsubT hsq hNq)) (pctx_ηT hc)))
    (rmulT hmin (pctx_ρlT hc))
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEq hs 0 (cT 0) (iteP (bleT hN hs) hNq hbody))

end BasicCombinators

lemma xqClosedT : PolyTM (encProd encPCtx (encProd encNat encNat)) encRat
    (fun p => xqClosed p.1 p.2.1 p.2.2) :=
  xqClosedCT PolyTM.fst (fstT PolyTM.snd) (sndT PolyTM.snd)

/-! ## Output piece vertex lists (all pieces except cells and right anchors) -/

/-- Vertices of the frame hexagon (`Pp.frame`). -/
def framePtsC (c : PCtx) : List (ℚ × ℚ) :=
  [(-c.wF, (c.N : ℚ) - 10 * c.wF + 17 * (c.N : ℚ) / 5),
   (-c.wF + 17 * (c.N : ℚ) / 12, (c.N : ℚ) - 10 * c.wF),
   (0, (c.N : ℚ) - 10 * c.wF),
   (0, (c.N : ℚ)),
   (-c.wF + 17 * (c.N : ℚ) / 12, (c.N : ℚ)),
   (-c.wF, (c.N : ℚ) - 17 * (c.N : ℚ) / 5)]

/-- Vertices of the lower pocket filler `fLow` (`Pp.fLow`). -/
def fLowPtsC (c : PCtx) : List (ℚ × ℚ) :=
  [(0, -(12 * (c.N : ℚ) / 5)), ((c.N : ℚ), 0), (0, 0)]

/-- Vertices of the right pocket filler `fRight` (`Pp.fRightO`). -/
def fRightPtsC (c : PCtx) : List (ℚ × ℚ) :=
  [((c.N : ℚ), 0), (17 * (c.N : ℚ) / 12, (c.N : ℚ)), ((c.N : ℚ), (c.N : ℚ) + (c.h0 + c.J))]

/-- Vertices of the left anchor `i` (`Pc'.ancL`). -/
def ancLPtsC (c : PCtx) (i : ℕ) : List (ℚ × ℚ) :=
  let Y : ℚ := 3 * (i : ℚ) + 3
  let a : ℚ := c.δa * (1 + (i : ℚ))
  [(0, Y - 1 / 5), (a / 5, Y), (0, Y + 1 / 5)]

/-- Vertices of the plug in slot `e` of bit `b` (`Pp.plug`, tall for `e = 0`, short for `e ≠ 0`). -/
def plugPtsC (c : PCtx) (b e : ℕ) : List (ℚ × ℚ) :=
  let px : ℚ := xqClosed c 0 (12 * (c.nO + 2 * b + e) + 6)
  let leg : ℚ := if e = 0 then c.pl + c.ε * 16 else c.pl
  let sg : ℚ := 3 + (b : ℚ) / ((c.nB : ℚ) + 1)
  [(px - leg / sg, 0), (px, 0), (px, leg)]

/-- Vertices of the left cut piece `j` (`Pp.cutL`). -/
def triLPtsC (c : PCtx) (j : ℕ) : List (ℚ × ℚ) :=
  let X0 : ℚ := xqClosed c (c.N - 1) (12 * j + 6)
  let X1 : ℚ := xqClosed c (c.N - 1) (12 * j + 7)
  let ta : ℚ := c.tInL.getD j 0
  let gL : ℚ := cgL c.nC j ta
  let fL : ℚ := cfL c.nC j ta
  let dL : ℚ := gL * (X1 - X0)
  let hk : ℚ := c.h0 + c.gCL.getD j 0
  [(X0 - dL / fL, (c.N : ℚ)), (X0, (c.N : ℚ) - dL), (X1, (c.N : ℚ)), (X1, (c.N : ℚ) + hk)]

/-- Vertices of the right cut piece `j` (`Pp.cutR`). -/
def triRPtsC (c : PCtx) (j : ℕ) : List (ℚ × ℚ) :=
  let X1 : ℚ := xqClosed c (c.N - 1) (12 * j + 7)
  let X2 : ℚ := xqClosed c (c.N - 1) (12 * j + 8)
  let tb : ℚ := c.tInL.getD (j + 1) 0
  let gR : ℚ := cgR c.nC j tb
  let fR : ℚ := cfR c.nC j tb
  let dR : ℚ := gR * (X2 - X1)
  let hk : ℚ := c.h0 + c.gCL.getD j 0
  [(X1, (c.N : ℚ)), (X2, (c.N : ℚ) - dR), (X2 + dR / fR, (c.N : ℚ)), (X1, (c.N : ℚ) + hk)]

/-- Vertices of the bottom filler `bot` (`Pp.lowB`). -/
def lowBPtsC (c : PCtx) : List (ℚ × ℚ) :=
  [(0, (c.N : ℚ) - 10 * c.wF),
   (c.xb, (c.N : ℚ) - 10 * c.wF - c.hb),
   (17 * (c.N : ℚ) / 12, (c.N : ℚ) - 10 * c.wF),
   (0, (c.N : ℚ) - 10 * c.wF + 17 * (c.N : ℚ) / 5)]

/-- All left anchor vertex lists, capped at `min c.nSig c.m`. -/
def ancLsPtsC (c : PCtx) : List (List (ℚ × ℚ)) :=
  (List.range (min c.nSig c.m)).map (ancLPtsC c)

/-- All plug vertex lists (`e = 0, 1` per bit), capped at `min c.nB c.m`. -/
def plugsPtsC (c : PCtx) : List (List (ℚ × ℚ)) :=
  (List.range (min c.nB c.m)).flatMap fun b => [plugPtsC c b 0, plugPtsC c b 1]

/-- All left cut piece vertex lists. -/
def triLsPtsC (c : PCtx) : List (List (ℚ × ℚ)) :=
  (List.range c.nO).map (triLPtsC c)

/-- All right cut piece vertex lists. -/
def triRsPtsC (c : PCtx) : List (List (ℚ × ℚ)) :=
  (List.range c.nO).map (triRPtsC c)

/-! ## Polynomial-time machines for the output piece vertex lists -/

section PieceMachines

variable {γ : Type} {eg : γ → List Bool} {c : γ → PCtx}

lemma framePtsCT (hc : PolyTM eg encPCtx c) :
    PolyTM eg (encList encPt) (fun x => framePtsC (c x)) := by
  have hN := castT (pctx_NT hc)
  have hw := pctx_wFT hc
  have hnw := rnegT hw
  have h10 := rsubT hN (rmulT (cT 10) hw)
  have h17_5 := rdivT (rmulT (cT 17) hN) (cT 5)
  have h17_12 := rdivT (rmulT (cT 17) hN) (cT 12)
  have hx := raddT hnw h17_12
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT hnw (raddT h10 h17_5))
      (consT (catT hx h10)
        (consT (catT (cT 0) h10)
          (consT (catT (cT 0) hN)
            (consT (catT hx hN)
              (consT (catT hnw (rsubT hN h17_5)) (cT [])))))))

lemma fLowPtsCT (hc : PolyTM eg encPCtx c) :
    PolyTM eg (encList encPt) (fun x => fLowPtsC (c x)) := by
  have hN := castT (pctx_NT hc)
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT (cT 0) (rnegT (rdivT (rmulT (cT 12) hN) (cT 5))))
      (consT (catT hN (cT 0))
        (consT (catT (cT 0) (cT 0)) (cT []))))

lemma fRightPtsCT (hc : PolyTM eg encPCtx c) :
    PolyTM eg (encList encPt) (fun x => fRightPtsC (c x)) := by
  have hN := castT (pctx_NT hc)
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT hN (cT 0))
      (consT (catT (rdivT (rmulT (cT 17) hN) (cT 12)) hN)
        (consT (catT hN (raddT hN (raddT (pctx_h0T hc) (pctx_JT hc)))) (cT []))))

lemma ancLPtsCT (hc : PolyTM eg encPCtx c) {i : γ → ℕ} (hi : PolyTM eg encNat i) :
    PolyTM eg (encList encPt) (fun x => ancLPtsC (c x) (i x)) := by
  have hiq := castT hi
  have hY := raddT (rmulT (cT 3) hiq) (cT 3)
  have ha := rmulT (pctx_δaT hc) (raddT (cT 1) hiq)
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT (cT 0) (rsubT hY (cT (1 / 5))))
      (consT (catT (rdivT ha (cT 5)) hY)
        (consT (catT (cT 0) (raddT hY (cT (1 / 5)))) (cT []))))

lemma plugPtsCT (hc : PolyTM eg encPCtx c) {b e : γ → ℕ}
    (hb : PolyTM eg encNat b) (he : PolyTM eg encNat e) :
    PolyTM eg (encList encPt) (fun x => plugPtsC (c x) (b x) (e x)) := by
  have hcol := addT (mulT (cT 12) (addT (addT (pctx_nOT hc) (mulT (cT 2) hb)) he)) (cT 6)
  have hpx := xqClosedCT hc (cT 0) hcol
  have hleg := iteEq he 0 (raddT (pctx_plT hc) (rmulT (pctx_εT hc) (cT 16))) (pctx_plT hc)
  have hsg := raddT (cT 3) (rdivT (castT hb) (raddT (castT (pctx_nBT hc)) (cT 1)))
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT (rsubT hpx (rdivT hleg hsg)) (cT 0))
      (consT (catT hpx (cT 0))
        (consT (catT hpx hleg) (cT []))))

lemma triLPtsCT (hc : PolyTM eg encPCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg (encList encPt) (fun x => triLPtsC (c x) (j x)) := by
  have hN := pctx_NT hc
  have hN1 := subT hN (cT 1)
  have hNq := castT hN
  have h12j := mulT (cT 12) hj
  have hX0 := xqClosedCT hc hN1 (addT h12j (cT 6))
  have hX1 := xqClosedCT hc hN1 (addT h12j (cT 7))
  have hta := getDT splitEncRat 0 (pctx_tInLT hc) hj
  have hgL := cgLT (pctx_nCT hc) hj hta
  have hfL := cfLT (pctx_nCT hc) hj hta
  have hdL := rmulT hgL (rsubT hX1 hX0)
  have hhk := raddT (pctx_h0T hc) (getDT splitEncRat 0 (pctx_gCLT hc) hj)
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT (rsubT hX0 (rdivT hdL hfL)) hNq)
      (consT (catT hX0 (rsubT hNq hdL))
        (consT (catT hX1 hNq)
          (consT (catT hX1 (raddT hNq hhk)) (cT [])))))

lemma triRPtsCT (hc : PolyTM eg encPCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg (encList encPt) (fun x => triRPtsC (c x) (j x)) := by
  have hN := pctx_NT hc
  have hN1 := subT hN (cT 1)
  have hNq := castT hN
  have h12j := mulT (cT 12) hj
  have hX1 := xqClosedCT hc hN1 (addT h12j (cT 7))
  have hX2 := xqClosedCT hc hN1 (addT h12j (cT 8))
  have htb := getDT splitEncRat 0 (pctx_tInLT hc) (addT hj (cT 1))
  have hgR := cgRT (pctx_nCT hc) hj htb
  have hfR := cfRT (pctx_nCT hc) hj htb
  have hdR := rmulT hgR (rsubT hX2 hX1)
  have hhk := raddT (pctx_h0T hc) (getDT splitEncRat 0 (pctx_gCLT hc) hj)
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT hX1 hNq)
      (consT (catT hX2 (rsubT hNq hdR))
        (consT (catT (raddT hX2 (rdivT hdR hfR)) hNq)
          (consT (catT hX1 (raddT hNq hhk)) (cT [])))))

lemma lowBPtsCT (hc : PolyTM eg encPCtx c) :
    PolyTM eg (encList encPt) (fun x => lowBPtsC (c x)) := by
  have hN := castT (pctx_NT hc)
  have h10 := rsubT hN (rmulT (cT 10) (pctx_wFT hc))
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (catT (cT 0) h10)
      (consT (catT (pctx_xbT hc) (rsubT h10 (pctx_hbT hc)))
        (consT (catT (rdivT (rmulT (cT 17) hN) (cT 12)) h10)
          (consT (catT (cT 0) (raddT h10 (rdivT (rmulT (cT 17) hN) (cT 5)))) (cT [])))))

end PieceMachines

lemma ancLsPtsCT : PolyTM encPCtx (encList (encList encPt)) ancLsPtsC := by
  have hc : PolyTM encPCtx encPCtx (fun c => c) := PolyTM.id _
  have hr := PolyTM.listRange (minT (pctx_nSigT hc) (pctx_mT hc)) Polynomial.X (fun c => by
    have := m_le_encPCtx c
    simp only [Polynomial.eval_X]
    omega)
  exact mapT splitEncNat ancLPtsC hc hr (ancLPtsCT PolyTM.fst PolyTM.snd)

lemma plugsPtsCT : PolyTM encPCtx (encList (encList encPt)) plugsPtsC := by
  have hc : PolyTM encPCtx encPCtx (fun c => c) := PolyTM.id _
  have hr := PolyTM.listRange (minT (pctx_nBT hc) (pctx_mT hc)) Polynomial.X (fun c => by
    have := m_le_encPCtx c
    simp only [Polynomial.eval_X]
    omega)
  have hf : PolyTM (encProd encPCtx encNat) (encList (encList encPt))
      (fun p => [plugPtsC p.1 p.2 0, plugPtsC p.1 p.2 1]) :=
    consT (plugPtsCT PolyTM.fst PolyTM.snd (cT 0))
      (consT (plugPtsCT PolyTM.fst PolyTM.snd (cT 1)) (cT []))
  exact flatMapT splitEncNat (fun c b => [plugPtsC c b 0, plugPtsC c b 1]) hc hr hf

lemma triLsPtsCT : PolyTM encPCtx (encList (encList encPt)) triLsPtsC := by
  have hc : PolyTM encPCtx encPCtx (fun c => c) := PolyTM.id _
  have hr := PolyTM.listRange (pctx_nOT hc) Polynomial.X (fun c => by
    simpa using nO_le_encPCtx c)
  exact mapT splitEncNat triLPtsC hc hr (triLPtsCT PolyTM.fst PolyTM.snd)

lemma triRsPtsCT : PolyTM encPCtx (encList (encList encPt)) triRsPtsC := by
  have hc : PolyTM encPCtx encPCtx (fun c => c) := PolyTM.id _
  have hr := PolyTM.listRange (pctx_nOT hc) Polynomial.X (fun c => by
    simpa using nO_le_encPCtx c)
  exact mapT splitEncNat triRPtsC hc hr (triRPtsCT PolyTM.fst PolyTM.snd)

/-! ## Agreement with `PLay.pieceV` at `pctxOf C q` -/

section PieceAgreement

private theorem tIn_eq_cutT (G : GSys) (D : ℚ) :
    ∀ j, j ≤ G.cuts.length → G.tIn D j = cutT G.σ j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [GSys.tIn]
    rw [if_pos (Nat.lt_of_succ_le hj)]

private abbrev paOf (C : Core.Instance) : LPar := lparOf (mOf C (kOf C))
private abbrev gOf (C : Core.Instance) (q : ℕ) : GSys :=
  Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q) (αηOf (BOf (12 * mOf C (kOf C) + 6)))
private abbrev layOf (C : Core.Instance) (q : ℕ) : PLay := (gOf C q).play (paOf C)

variable (C : Core.Instance) (q : ℕ)

variable (hP : (layOf C q).POK)
  (hr0 : 0 < (gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
  (hw : 17 * ((layOf C q).N : ℚ) < 12 * (gOf C q).wF (paOf C))
  (hx0 : 0 < (gOf C q).xb (paOf C))
  (hx1 : (gOf C q).xb (paOf C) < 17 * ((layOf C q).N : ℚ) / 12)
  (hb0 : 0 < (gOf C q).hb (paOf C))
  (hg : ∀ s r, s < (layOf C q).N → r < (layOf C q).N → ((layOf C q).ocell true s r).Good)

theorem framePtsC_eq_fr1 :
    ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
      hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
      hx0 hx1 hb0 hg .fr1).L.map Prod.fst =
    framePtsC (pctxOf C q) := by
  unfold framePtsC; rw [pctxOf_N]; rfl

theorem framePtsC_eq_fr2 :
    ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
      hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
      hx0 hx1 hb0 hg .fr2).L.map Prod.fst =
    framePtsC (pctxOf C q) := by
  unfold framePtsC; rw [pctxOf_N]; rfl

theorem fLowPtsC_eq :
    ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
      hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
      hx0 hx1 hb0 hg (.pc .fLow)).L.map Prod.fst =
    fLowPtsC (pctxOf C q) := by
  unfold fLowPtsC; rw [pctxOf_N]; rfl

theorem fRightPtsC_eq :
    ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
      hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
      hx0 hx1 hb0 hg (.pc .fRight)).L.map Prod.fst =
    fRightPtsC (pctxOf C q) := by
  unfold fRightPtsC; rw [pctxOf_N]; rfl

theorem lowBPtsC_eq :
    ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
      hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
      hx0 hx1 hb0 hg .bot).L.map Prod.fst =
    lowBPtsC (pctxOf C q) := by
  unfold lowBPtsC; rw [pctxOf_N]; rfl

theorem ancLPtsC_eq (i : Fin (layOf C q).nA) :
    ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
      hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
      hx0 hx1 hb0 hg (.pc (.ancL i))).L.map Prod.fst =
    ancLPtsC (pctxOf C q) i.val := by
  have hi : i.val < Sys.nSig C (kOf C) := i.2
  have hlt : 3 * i.val + 3 < (layOf C q).N := by
    change 3 * i.val + 3 < 12 * mOf C (kOf C) + 6
    unfold mOf; omega
  have hY : (layOf C q).Yq ((layOf C q).ar i) 0 = 3 * (i.val : ℚ) + 3 := by
    unfold PLay.Yq
    change (if 3 * i.val + 3 = 0 then (0 : ℚ)
      else if (layOf C q).N ≤ 3 * i.val + 3 then ((layOf C q).N : ℚ)
      else ((3 * i.val + 3 : ℕ) : ℚ) - ∑ j ∈ Finset.Ioc 0 (min 0 ((layOf C q).N - 1)), _) = _
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [Nat.zero_min, Finset.Ioc_eq_empty_of_le (le_refl 0), Finset.sum_empty, sub_zero]
    push_cast; ring
  simp only [PLay.pieceV, PLay.pcV, PLay.ancLV, Hull.Cham.Pc'.ancL, List.map_cons, List.map_nil,
    hY, ancLPtsC]
  rfl

theorem ancLsPtsC_eq :
    ((List.finRange (layOf C q).nA).map fun i =>
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg (.pc (.ancL i))).L.map Prod.fst) =
    ancLsPtsC (pctxOf C q) := by
  have h1 : ∀ i : Fin (layOf C q).nA,
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg (.pc (.ancL i))).L.map Prod.fst =
      ancLPtsC (pctxOf C q) i.val :=
    ancLPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg
  simp_rw [h1]
  change (List.finRange (layOf C q).nA).map (fun i : Fin (layOf C q).nA => ancLPtsC (pctxOf C q) i.val) = _
  rw [fin_map (layOf C q).nA (ancLPtsC (pctxOf C q))]
  unfold ancLsPtsC
  rw [Nat.min_eq_left (pctxOf_nSig_le_m C q)]
  rfl

theorem plugPtsC_eq (b : Fin (layOf C q).nB) (e : Fin 2) :
    ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
      hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
      hx0 hx1 hb0 hg (.pc (.plug b e))).L.map Prod.fst =
    plugPtsC (pctxOf C q) b.val e.val := by
  have hpx : (layOf C q).pxq b e =
      xqClosed (pctxOf C q) 0 (12 * ((pctxOf C q).nO + 2 * b.val + e.val) + 6) := by
    rw [xqClosed_eq C q]
    unfold PLay.pxq
    congr 1
    change GSys.ctr ((gOf C q).cuts.length + 2 * b.val + e.val) - 1 + 1 =
      12 * ((pctxOf C q).nO + 2 * b.val + e.val) + 6
    rw [pctxOf_nO]
    have hcl : (gOf C q).cuts.length = nO C := Sys.length_cuts C (kOf C)
    rw [hcl]
    unfold GSys.ctr; omega
  have hsg : (layOf C q).sg b = 3 + (b.val : ℚ) / (((pctxOf C q).nB : ℚ) + 1) := rfl
  have hpl : (layOf C q).pl = (pctxOf C q).pl := rfl
  have hht : (layOf C q).ht = (pctxOf C q).ε * 16 := rfl
  by_cases he : e = 0
  · subst he
    dsimp only [PLay.pieceV, PLay.pcV, plugPtsC]
    rw [if_pos (by simp [tall0]), if_pos (Fin.val_zero 2)]
    dsimp only [PLay.plugT, Pp.plug, List.map_cons, List.map_nil]
    rw [hpx, hsg, hpl, hht]
  · have hne : e.val ≠ 0 := fun h => he (Fin.ext h)
    dsimp only [PLay.pieceV, PLay.pcV, plugPtsC]
    rw [if_neg (by simp [tall0, he]), if_neg hne]
    dsimp only [PLay.plugS, Pp.plug, List.map_cons, List.map_nil]
    rw [hpx, hsg, hpl]

theorem plugsPtsC_eq :
    ((List.finRange (layOf C q).nB).flatMap fun b =>
      (List.finRange 2).map fun e =>
        ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
          hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
          hx0 hx1 hb0 hg (.pc (.plug b e))).L.map Prod.fst) =
    plugsPtsC (pctxOf C q) := by
  have h1 : ∀ (b : Fin (layOf C q).nB) (e : Fin 2),
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg (.pc (.plug b e))).L.map Prod.fst =
      plugPtsC (pctxOf C q) b.val e.val :=
    plugPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg
  simp_rw [h1]
  have h2 : ∀ b : Fin (layOf C q).nB,
      (List.finRange 2).map (fun e : Fin 2 => plugPtsC (pctxOf C q) b.val e.val) =
      [plugPtsC (pctxOf C q) b.val 0, plugPtsC (pctxOf C q) b.val 1] := by
    intro b; rfl
  simp_rw [h2]
  change (List.finRange (layOf C q).nB).flatMap
    (fun b : Fin (layOf C q).nB => [plugPtsC (pctxOf C q) b.val 0, plugPtsC (pctxOf C q) b.val 1]) = _
  rw [fin_flatMap (layOf C q).nB (fun b => [plugPtsC (pctxOf C q) b 0, plugPtsC (pctxOf C q) b 1])]
  unfold plugsPtsC
  rw [Nat.min_eq_left (pctxOf_nB_le_m C q)]
  rfl

theorem triLPtsC_eq (j : Fin (layOf C q).nC) :
    ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
      hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
      hx0 hx1 hb0 hg (.pc (.triL j))).L.map Prod.fst =
    triLPtsC (pctxOf C q) j.val := by
  have hjc : j.val < (gOf C q).cuts.length := j.2
  have hcl : (gOf C q).cuts.length = nO C := Sys.length_cuts C (kOf C)
  have hjm : j.val < mOf C (kOf C) := by unfold mOf; omega
  have hN : (layOf C q).N = (pctxOf C q).N := by simp [pctxOf_N, layOf, GSys.play, paOf, lparOf_N]
  have hta : (pctxOf C q).tInL.getD j.val 0 = cutT (gOf C q).σ j.val := by
    rw [pctxOf_tIn_getD C q j.val hjm.le, tIn_eq_cutT (gOf C q) (paOf C).D j.val hjc.le]
  have hgC : (pctxOf C q).gCL.getD j.val 0 = (gOf C q).gC (paOf C) j.val :=
    pctxOf_gC_getD C q j.val hjm
  have hX0 : (layOf C q).XTq ((layOf C q).cc j - 1) =
      xqClosed (pctxOf C q) ((pctxOf C q).N - 1) (12 * j.val + 6) := by
    rw [xqClosed_eq C q]; unfold PLay.XTq; rw [hN]; rfl
  have hX1 : (layOf C q).XTq ((layOf C q).cc j) =
      xqClosed (pctxOf C q) ((pctxOf C q).N - 1) (12 * j.val + 7) := by
    rw [xqClosed_eq C q]; unfold PLay.XTq; rw [hN]; rfl
  have hgL : (layOf C q).gL j = cgL (pctxOf C q).nC j.val ((pctxOf C q).tInL.getD j.val 0) := by
    rw [hta]; rfl
  have hfL : (layOf C q).fL j = cfL (pctxOf C q).nC j.val ((pctxOf C q).tInL.getD j.val 0) := by
    rw [hta]; rfl
  have hdL : (layOf C q).dLq j =
      cgL (pctxOf C q).nC j.val ((pctxOf C q).tInL.getD j.val 0) *
        (xqClosed (pctxOf C q) ((pctxOf C q).N - 1) (12 * j.val + 7) -
         xqClosed (pctxOf C q) ((pctxOf C q).N - 1) (12 * j.val + 6)) := by
    unfold PLay.dLq; rw [hgL, hX0, hX1]
  have hhk : (layOf C q).hcut j = (pctxOf C q).h0 + (pctxOf C q).gCL.getD j.val 0 := by
    rw [hgC]; rfl
  simp only [PLay.pieceV, PLay.pcV, PLay.cutLO, Pp.cutL, List.map_cons, List.map_nil,
    triLPtsC, hX0, hX1, hdL, hfL, hhk, hN]

theorem triLsPtsC_eq :
    ((List.finRange (layOf C q).nC).map fun j =>
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg (.pc (.triL j))).L.map Prod.fst) =
    triLsPtsC (pctxOf C q) := by
  have h1 : ∀ j : Fin (layOf C q).nC,
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg (.pc (.triL j))).L.map Prod.fst =
      triLPtsC (pctxOf C q) j.val :=
    triLPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg
  simp_rw [h1]
  change (List.finRange (layOf C q).nC).map (fun j : Fin (layOf C q).nC => triLPtsC (pctxOf C q) j.val) = _
  rw [fin_map (layOf C q).nC (triLPtsC (pctxOf C q))]
  unfold triLsPtsC
  rw [pctxOf_nO]
  have hcl : (layOf C q).nC = nO C := Sys.length_cuts C (kOf C)
  rw [hcl]

theorem triRPtsC_eq (j : Fin (layOf C q).nC) :
    ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
      hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
      hx0 hx1 hb0 hg (.pc (.triR j))).L.map Prod.fst =
    triRPtsC (pctxOf C q) j.val := by
  have hjc : j.val < (gOf C q).cuts.length := j.2
  have hcl : (gOf C q).cuts.length = nO C := Sys.length_cuts C (kOf C)
  have hjm : j.val < mOf C (kOf C) := by unfold mOf; omega
  have hN : (layOf C q).N = (pctxOf C q).N := by simp [pctxOf_N, layOf, GSys.play, paOf, lparOf_N]
  have htb : (pctxOf C q).tInL.getD (j.val + 1) 0 = cutT (gOf C q).σ (j.val + 1) := by
    rw [pctxOf_tIn_getD C q (j.val + 1) (by omega), tIn_eq_cutT (gOf C q) (paOf C).D (j.val + 1) hjc]
  have hgC : (pctxOf C q).gCL.getD j.val 0 = (gOf C q).gC (paOf C) j.val :=
    pctxOf_gC_getD C q j.val hjm
  have hX1 : (layOf C q).XTq ((layOf C q).cc j) =
      xqClosed (pctxOf C q) ((pctxOf C q).N - 1) (12 * j.val + 7) := by
    rw [xqClosed_eq C q]; unfold PLay.XTq; rw [hN]; rfl
  have hX2 : (layOf C q).XTq ((layOf C q).cc j + 1) =
      xqClosed (pctxOf C q) ((pctxOf C q).N - 1) (12 * j.val + 8) := by
    rw [xqClosed_eq C q]; unfold PLay.XTq; rw [hN]; rfl
  have hgR : (layOf C q).gR j = cgR (pctxOf C q).nC j.val ((pctxOf C q).tInL.getD (j.val + 1) 0) := by
    rw [htb]; rfl
  have hfR : (layOf C q).fR j = cfR (pctxOf C q).nC j.val ((pctxOf C q).tInL.getD (j.val + 1) 0) := by
    rw [htb]; rfl
  have hdR : (layOf C q).dRq j =
      cgR (pctxOf C q).nC j.val ((pctxOf C q).tInL.getD (j.val + 1) 0) *
        (xqClosed (pctxOf C q) ((pctxOf C q).N - 1) (12 * j.val + 8) -
         xqClosed (pctxOf C q) ((pctxOf C q).N - 1) (12 * j.val + 7)) := by
    unfold PLay.dRq; rw [hgR, hX1, hX2]
  have hhk : (layOf C q).hcut j = (pctxOf C q).h0 + (pctxOf C q).gCL.getD j.val 0 := by
    rw [hgC]; rfl
  simp only [PLay.pieceV, PLay.pcV, PLay.cutRO, Pp.cutR, List.map_cons, List.map_nil,
    triRPtsC, hX1, hX2, hdR, hfR, hhk, hN]

theorem triRsPtsC_eq :
    ((List.finRange (layOf C q).nC).map fun j =>
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg (.pc (.triR j))).L.map Prod.fst) =
    triRsPtsC (pctxOf C q) := by
  have h1 : ∀ j : Fin (layOf C q).nC,
      ((layOf C q).pieceV hP (tall0 (layOf C q).nB) ((gOf C q).h₀ (paOf C) + (gOf C q).J (paOf C))
        hr0 ((gOf C q).wF (paOf C)) hw ((gOf C q).xb (paOf C)) ((gOf C q).hb (paOf C))
        hx0 hx1 hb0 hg (.pc (.triR j))).L.map Prod.fst =
      triRPtsC (pctxOf C q) j.val :=
    triRPtsC_eq C q hP hr0 hw hx0 hx1 hb0 hg
  simp_rw [h1]
  change (List.finRange (layOf C q).nC).map (fun j : Fin (layOf C q).nC => triRPtsC (pctxOf C q) j.val) = _
  rw [fin_map (layOf C q).nC (triRPtsC (pctxOf C q))]
  unfold triRsPtsC
  rw [pctxOf_nO]
  have hcl : (layOf C q).nC = nO C := Sys.length_cuts C (kOf C)
  rw [hcl]

end PieceAgreement

/-! ## The nominal perimeter and the budget -/

/-- Abscissa of the corner of block `j` computed from `PCtx`. -/
def xCC (c : PCtx) (j : ℕ) : ℚ :=
  if j < c.nO then xqClosed c (c.N - 1) (12 * j + 7) else 12 * (j : ℚ) + 13 / 2

/-- Nominal perimeter `GSys.P0q` computed from `PCtx`. -/
def P0qC (c : PCtx) : ℚ :=
  let Nq : ℚ := (c.N : ℚ)
  let eκ : ℚ × ℚ := (5 / 13, 12 / 13)
  let ea := GSys.eq4 (21 * c.p / 80)
  let eb := GSys.eq4 (c.p / 4)
  let eR := GSys.eq4 (-(c.p / 8))
  let eθ := fun j => GSys.eq4 (c.tInL.getD j 0)
  let zV1 : ℚ × ℚ := (-c.wF, Nq - 17 * Nq / 5)
  let zV2 : ℚ × ℚ := (-c.wF + 17 * Nq / 12, Nq)
  let zV3 : ℚ × ℚ := (c.wF, Nq)
  let zV4 : ℚ × ℚ := (c.wF, Nq - 10 * c.wF)
  let zV5 : ℚ × ℚ := (-c.wF + 17 * Nq / 12, Nq - 10 * c.wF)
  let zV6 : ℚ × ℚ := (-c.wF, Nq - 10 * c.wF + 17 * Nq / 5)
  let zBF : ℚ × ℚ := (c.xb, Nq - 10 * c.wF - c.hb)
  let zRF : ℚ × ℚ := (Nq, Nq + (c.h0 + c.J))
  let zPost1 : ℚ × ℚ := (1 / 2, Nq + c.h0)
  let zPost2 : ℚ × ℚ := (Nq - 1 / 2, Nq + c.h0 + c.gPost)
  let blkSum : ℚ := ((List.range c.m).map fun j =>
    GSys.dq (eθ j - eθ (j + 1)) (xCC c j, Nq + c.h0 + c.gCL.getD j 0)).sum
  GSys.dq (eκ - ea) zV2 + GSys.dq (ea - eθ 0) zPost1 + blkSum +
    GSys.dq (eθ c.m - eR) zPost2 + GSys.dq (eR - (eb.1, -eb.2)) zRF +
    GSys.dq ((eb.1, -eb.2) - (0, -1)) zV3 + GSys.dq ((0, -1) - (-eb.1, -eb.2)) zV4 +
    GSys.dq ((-eb.1, -eb.2) - (-ea.1, ea.2)) zBF + GSys.dq ((-ea.1, ea.2) - (-eκ.1, eκ.2)) zV5 +
    GSys.dq ((-eκ.1, eκ.2) - (0, 1)) zV6 + GSys.dq ((0, 1) - eκ) zV1

/-- **The perimeter budget computed from `PCtx`.** -/
def budC (c : PCtx) : ℚ := P0qC c + 8 * c.ε * c.kPowInv * c.G0

private theorem sum_finset_range_eq_list (f : ℕ → ℚ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, f j = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, sum_finset_range_eq_list f n]

theorem P0qC_eq (C : Core.Instance) (q : ℕ) :
    let Pa := lparOf (mOf C (kOf C))
    let G := Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q) (αηOf (BOf (12 * mOf C (kOf C) + 6)))
    P0qC (pctxOf C q) = G.P0q Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) := by
  intro Pa G
  have hcl : G.cuts.length = nO C := Sys.length_cuts C (kOf C)
  have hxC : ∀ j : ℕ, xCC (pctxOf C q) j = G.xC Pa j := by
    intro j
    unfold xCC GSys.xC
    rw [pctxOf_nO, pctxOf_N, hcl, xqClosed_eq_xq C q]
    rfl
  have ht0 : (pctxOf C q).tInL.getD 0 0 = G.tIn Pa.D 0 :=
    pctxOf_tIn_getD C q 0 (Nat.zero_le _)
  have htm : (pctxOf C q).tInL.getD (pctxOf C q).m 0 = G.tIn Pa.D Pa.m := by
    rw [pctxOf_m]; exact pctxOf_tIn_getD C q (mOf C (kOf C)) (le_refl _)
  have hsum :
      ((List.range (pctxOf C q).m).map fun j =>
        GSys.dq (GSys.eq4 ((pctxOf C q).tInL.getD j 0) - GSys.eq4 ((pctxOf C q).tInL.getD (j + 1) 0))
          (xCC (pctxOf C q) j, ((pctxOf C q).N : ℚ) + (pctxOf C q).h0 + (pctxOf C q).gCL.getD j 0)).sum =
      ∑ j ∈ Finset.range Pa.m,
        GSys.dq (GSys.eq4 (G.tIn Pa.D j) - GSys.eq4 (G.tIn Pa.D (j + 1)))
          (G.ζq Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) (.blk j)) := by
    rw [sum_finset_range_eq_list, pctxOf_m]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hjm : j < mOf C (kOf C) := List.mem_range.1 hj
    rw [pctxOf_N, pctxOf_tIn_getD C q j hjm.le, pctxOf_tIn_getD C q (j + 1) hjm,
      pctxOf_gC_getD C q j hjm, hxC j]
    rfl
  dsimp only [P0qC, GSys.P0q, GSys.ζq]
  rw [ht0, htm, hsum, pctxOf_N]
  rfl

theorem budC_eq (C : Core.Instance) (q : ℕ) :
    budC (pctxOf C q) =
      Param.BqOf C (kOf C) ((1 / 2 : ℚ) ^ q)
        (αηOf (BOf (12 * mOf C (kOf C) + 6))) (lparOf (mOf C (kOf C))) := by
  unfold budC Param.BqOf
  rw [P0qC_eq C q]
  rfl

private lemma xCCT {γ : Type} {eg : γ → List Bool} {c : γ → PCtx} {j : γ → ℕ}
    (hc : PolyTM eg encPCtx c) (hj : PolyTM eg encNat j) :
    PolyTM eg encRat (fun x => xCC (c x) (j x)) :=
  PolyTM.of_eq (fun _ => rfl)
    (iteP (bltT hj (pctx_nOT hc))
      (xqClosedCT hc (subT (pctx_NT hc) (cT 1)) (addT (mulT (cT 12) hj) (cT 7)))
      (raddT (rmulT (cT 12) (castT hj)) (cT (13 / 2))))

private lemma P0qCT : PolyTM encPCtx encRat P0qC := by
  have hc : PolyTM encPCtx encPCtx (fun c => c) := PolyTM.id _
  have hN := castT (pctx_NT hc)
  have hw := pctx_wFT hc
  have hnw := rnegT hw
  have h10 := rsubT hN (rmulT (cT 10) hw)
  have h17_5 := rdivT (rmulT (cT 17) hN) (cT 5)
  have h17_12 := rdivT (rmulT (cT 17) hN) (cT 12)
  have heκ : PolyTM encPCtx encPt (fun _ => ((5 / 13 : ℚ), (12 / 13 : ℚ))) :=
    catT (cT (5 / 13)) (cT (12 / 13))
  have hea := eq4T (rdivT (rmulT (cT 21) (pctx_pT hc)) (cT 80))
  have heb := eq4T (rdivT (pctx_pT hc) (cT 4))
  have heR := eq4T (rnegT (rdivT (pctx_pT hc) (cT 8)))
  have heθ0 := eq4T (getDT splitEncRat 0 (pctx_tInLT hc) (cT 0))
  have heθm := eq4T (getDT splitEncRat 0 (pctx_tInLT hc) (pctx_mT hc))
  have heb_m := catT (ptX heb) (rnegT (ptY heb))
  have heb_mm := catT (rnegT (ptX heb)) (rnegT (ptY heb))
  have hea_mp := catT (rnegT (ptX hea)) (ptY hea)
  have heκ_mp := catT (rnegT (ptX heκ)) (ptY heκ)
  have he0m1 : PolyTM encPCtx encPt (fun _ => ((0 : ℚ), (-1 : ℚ))) := catT (cT 0) (cT (-1))
  have he01 : PolyTM encPCtx encPt (fun _ => ((0 : ℚ), (1 : ℚ))) := catT (cT 0) (cT 1)
  have hzV1 := catT hnw (rsubT hN h17_5)
  have hzV2 := catT (raddT hnw h17_12) hN
  have hzV3 := catT hw hN
  have hzV4 := catT hw h10
  have hzV5 := catT (raddT hnw h17_12) h10
  have hzV6 := catT hnw (raddT h10 h17_5)
  have hzBF := catT (pctx_xbT hc) (rsubT h10 (pctx_hbT hc))
  have hzRF := catT hN (raddT hN (raddT (pctx_h0T hc) (pctx_JT hc)))
  have hzP1 := catT (cT (1 / 2)) (raddT hN (pctx_h0T hc))
  have hzP2 := catT (rsubT hN (cT (1 / 2))) (raddT (raddT hN (pctx_h0T hc)) (pctx_gPostT hc))
  have hr := PolyTM.listRange (pctx_mT hc) Polynomial.X (fun c => by simpa using m_le_encPCtx c)
  have hterm : PolyTM (encProd encPCtx encNat) encRat
      (fun p => GSys.dq (GSys.eq4 (p.1.tInL.getD p.2 0) - GSys.eq4 (p.1.tInL.getD (p.2 + 1) 0))
        (xCC p.1 p.2, (p.1.N : ℚ) + p.1.h0 + p.1.gCL.getD p.2 0)) := by
    have hc' : PolyTM (encProd encPCtx encNat) encPCtx (fun p => p.1) := PolyTM.fst
    have hj : PolyTM (encProd encPCtx encNat) encNat (fun p => p.2) := PolyTM.snd
    have ht1 := eq4T (getDT splitEncRat 0 (pctx_tInLT hc') hj)
    have ht2 := eq4T (getDT splitEncRat 0 (pctx_tInLT hc') (addT hj (cT 1)))
    have hz := catT (xCCT hc' hj)
      (raddT (raddT (castT (pctx_NT hc')) (pctx_h0T hc')) (getDT splitEncRat 0 (pctx_gCLT hc') hj))
    exact dqT (psubT ht1 ht2) hz
  have hblk := rsumT (mapT splitEncNat
    (fun c j => GSys.dq (GSys.eq4 (c.tInL.getD j 0) - GSys.eq4 (c.tInL.getD (j + 1) 0))
      (xCC c j, (c.N : ℚ) + c.h0 + c.gCL.getD j 0))
    hc hr hterm)
  exact PolyTM.of_eq (fun _ => rfl)
    (raddT (raddT (raddT (raddT (raddT (raddT (raddT (raddT (raddT (raddT
      (dqT (psubT heκ hea) hzV2)
      (dqT (psubT hea heθ0) hzP1))
      hblk)
      (dqT (psubT heθm heR) hzP2))
      (dqT (psubT heR heb_m) hzRF))
      (dqT (psubT heb_m he0m1) hzV3))
      (dqT (psubT he0m1 heb_mm) hzV4))
      (dqT (psubT heb_mm hea_mp) hzBF))
      (dqT (psubT hea_mp heκ_mp) hzV5))
      (dqT (psubT heκ_mp he01) hzV6))
      (dqT (psubT he01 heκ) hzV1))

/-- **The polynomial-time Turing machine computing the perimeter budget from `PCtx`.** -/
lemma budCT : PolyTM encPCtx encRat budC := by
  have hc : PolyTM encPCtx encPCtx (fun c => c) := PolyTM.id _
  exact PolyTM.of_eq (fun _ => rfl)
    (raddT P0qCT (rmulT (rmulT (rmulT (cT 8) (pctx_εT hc)) (pctx_kPowInvT hc)) (pctx_G0T hc)))

end Hull.Per.TM
