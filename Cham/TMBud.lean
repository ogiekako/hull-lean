import Cham.TMOut

/-!
# The budget from the context

The rational budget `budQ` as a function `budC` of the context (`budC_eq`) and its machine
(`budT`). The trapezoid sum runs over the indices of the chain of nominal points.
-/

namespace Hull.Cham.TM

open ConnLean Sig Lay

/-! ## The trapezoid sum by indices -/

def trapT (p q : ℚ × ℚ) : ℚ := (q.1 - p.1) * (p.2 + q.2) / 2

theorem trapQ_eq : ∀ l : List (ℚ × ℚ),
    trapQ l = ((List.range (l.length - 1)).map
      (fun i => trapT (l.getD i (0, 0)) (l.getD (i + 1) (0, 0)))).sum
  | [] => by simp [trapQ]
  | [_] => by simp [trapQ]
  | p :: q :: rest => by
    rw [trapQ, trapQ_eq (q :: rest)]
    simp only [List.length_cons, Nat.add_sub_cancel, List.range_succ_eq_map, List.map_cons,
      List.sum_cons, List.map_map, Function.comp_def, List.getD_cons_succ, List.getD_cons_zero]
    rfl

/-! ## The chain of nominal points -/

theorem chn0q_eq (S : Sys) (τ : ℚ) : ∀ m j, chn0q S τ m j =
    (List.range m).flatMap (fun i => rp0q S τ (12 * (j + i)) :: blk0q S τ (j + i)) ++
      [rp0q S τ (12 * (j + m))]
  | 0, j => by simp [chn0q]
  | m + 1, j => by
    have e : ∀ i, j + 1 + i = j + (i + 1) := fun i => by omega
    rw [chn0q, chn0q_eq S τ m (j + 1), List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [e, Nat.add_zero, List.cons_append, List.append_assoc, Nat.succ_eq_add_one]

def rp0qC (c : Ctx) (s : ℕ) : ℚ × ℚ := ((s : ℚ) + 1 / 2, tipYC c s)

def blk0qC (c : Ctx) (j : ℕ) : List (ℚ × ℚ) :=
  if (blkAt c j).1 = 1 then [tipTC c (j - c.lL + 1)]
  else if (blkAt c j).1 = 3 then [] else [rp0qC c (12 * j + 6)]

theorem blk0qC_eq (cs : List InvConstraint) (j : ℕ) :
    blk0qC (ctxOf cs) j = blk0q (Sof cs) (τo (Sof cs) (nOf cs)) j := by
  unfold blk0qC blk0q
  rw [blkAt_eq]
  rcases (blocks (Sof cs))[j]? with _ | b
  · simp [blkNone]
  · cases b <;> simp [blkP] <;> rfl

def chnC (c : Ctx) : List (ℚ × ℚ) :=
  (List.range c.bl.length).flatMap (fun j => rp0qC c (12 * j) :: blk0qC c j) ++
    [rp0qC c (12 * c.bl.length)]

theorem chnC_eq (cs : List InvConstraint) :
    chnC (ctxOf cs) = chn0q (Sof cs) (τo (Sof cs) (nOf cs)) (nB (Sof cs)) 0 := by
  rw [chn0q_eq]
  have hl : (ctxOf cs).bl.length = nB (Sof cs) := by simp [ctxOf, nB]
  unfold chnC
  rw [hl]
  simp only [Nat.zero_add, blk0qC_eq]
  rfl

def I0C (c : Ctx) : ℚ := trapQ ((0, 0) :: chnC c ++ [((c.W : ℚ), 0)])

/-- **The budget from the context.** -/
def budC (c : Ctx) : ℚ :=
  (c.W + 14) * TbC c + (c.W + 14) ^ 2 / 20 + 7 * (2 * c.H - 1) + c.W * c.H + I0C c

theorem budC_eq (cs : List InvConstraint) :
    budC (ctxOf cs) = budQ (Sof cs) (nOf cs) (τo (Sof cs) (nOf cs)) := by
  unfold budC I0C budQ I0q
  rw [chnC_eq]
  rfl

/-! ## Machines -/

section

variable {γ : Type} {eg : γ → List Bool} {c : γ → Ctx}

lemma ptX {p : γ → ℚ × ℚ} (h : PolyTM eg encPt p) : PolyTM eg encRat (fun x => (p x).1) :=
  PolyTM.comp (f := p) (g := Prod.fst) h (PolyTM.fst_cat splitEncRat)

lemma ptY {p : γ → ℚ × ℚ} (h : PolyTM eg encPt p) : PolyTM eg encRat (fun x => (p x).2) :=
  PolyTM.comp (f := p) (g := Prod.snd) h (PolyTM.snd_cat splitEncRat)

lemma postT {j : γ → ℕ} (hj : PolyTM eg encNat j) : PolyTM eg encRat (fun x => post (j x)) :=
  raddT (cT (1 / 2)) (rmulT (cT 12) (castT hj))

lemma fqCT (hc : PolyTM eg encCtx c) {u : γ → ℚ} (hu : PolyTM eg encRat u) :
    PolyTM eg encRat (fun x => fqC (c x) (u x)) :=
  rmulT (rmulT (τT hc) hu) (rsubT (castT (WT hc)) hu)

lemma tipTCT (hc : PolyTM eg encCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg encPt (fun x => tipTC (c x) (j x)) := by
  have hb := addT (lLT hc) (mulT (cT 2) (divT hj (cT 2)))
  have hp := postT hb
  have hpD := raddT hp (cT DD)
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEq (modT hj (cT 2)) 0
      (catT (raddT hp (cT dd))
        (raddT (fqCT hc hp) (rmulT (rmulT (τT hc) (rsubT (rsubT (castT (WT hc)) (rmulT (cT 2) hp))
          (cT DD))) (cT dd))))
      (catT hpD (fqCT hc hpD)))

lemma rp0qCT (hc : PolyTM eg encCtx c) {s : γ → ℕ} (hs : PolyTM eg encNat s) :
    PolyTM eg encPt (fun x => rp0qC (c x) (s x)) :=
  catT (raddT (castT hs) (cT (1 / 2))) (tipYCT hc hs)

lemma blk0qCT (hc : PolyTM eg encCtx c) {j : γ → ℕ} (hj : PolyTM eg encNat j) :
    PolyTM eg (encList encPt) (fun x => blk0qC (c x) (j x)) := by
  have hk := fstT (blkAtT hc hj)
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEq hk 1 (consT (tipTCT hc (addT (subT hj (lLT hc)) (cT 1))) (cT []))
      (iteEq hk 3 (cT []) (consT (rp0qCT hc (addT (mulT (cT 12) hj) (cT 6))) (cT []))))

end

theorem bl_len_le (c : Ctx) : c.bl.length ≤ (encCtx c).length := by
  have h := encList_length_ge encBlkP c.bl
  simp only [encCtx, Ctx.toP, encProd_length]
  omega

lemma chnCT : PolyTM encCtx (encList encPt) chnC := by
  have hc : PolyTM encCtx encCtx (fun c => c) := PolyTM.id _
  have hn := lenT splitBlkP (blT hc)
  have hr := PolyTM.listRange hn Polynomial.X (fun c => by simpa using bl_len_le c)
  have hf : PolyTM (encProd encCtx encNat) (encList encPt)
      (fun p => rp0qC p.1 (12 * p.2) :: blk0qC p.1 p.2) := by
    have hc' : PolyTM (encProd encCtx encNat) encCtx (fun p => p.1) := PolyTM.fst
    exact consT (rp0qCT hc' (mulT (cT 12) PolyTM.snd)) (blk0qCT hc' PolyTM.snd)
  exact appT (flatMapT (fa := fun c => c) (f := fun c j => rp0qC c (12 * j) :: blk0qC c j)
      splitEncNat hc hr hf)
    (consT (rp0qCT hc (mulT (cT 12) hn)) (cT []))

lemma trapT' {γ : Type} {eg : γ → List Bool} {l : γ → List (ℚ × ℚ)}
    (hl : PolyTM eg (encList encPt) l) : PolyTM eg encRat (fun x => trapQ (l x)) := by
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hl
  have hn := subT (lenT splitPt hl) (cT 1)
  have hr := PolyTM.listRange hn Q (fun x => by
    have := encList_length_ge encPt (l x)
    have := hQ x
    omega)
  have hf : PolyTM (encProd (encList encPt) encNat) encRat
      (fun p => trapT (p.1.getD p.2 (0, 0)) (p.1.getD (p.2 + 1) (0, 0))) := by
    have a := getDT splitPt (0, 0) PolyTM.fst PolyTM.snd
    have b := getDT splitPt (0, 0) PolyTM.fst (addT PolyTM.snd (cT 1))
    exact rdivT (rmulT (rsubT (ptX b) (ptX a)) (raddT (ptY a) (ptY b))) (cT 2)
  refine PolyTM.of_eq (fun x => (trapQ_eq (l x)).symm) ?_
  exact rsumT (mapT (fa := l) (f := fun l i => trapT (l.getD i (0, 0)) (l.getD (i + 1) (0, 0)))
    splitEncNat hl hr hf)

lemma TbCT {γ : Type} {eg : γ → List Bool} {c : γ → Ctx} (hc : PolyTM eg encCtx c) :
    PolyTM eg encRat (fun x => TbC (c x)) := by
  have h := rmulT (raddT (castT (WT hc)) (cT 1)) (raddT (castT (HT hc)) (cT 1))
  refine PolyTM.of_eq (fun x => ?_) (rmulT (cT (10 ^ 9)) (rmulT h h))
  unfold TbC; ring

/-- **The machine for the budget.** -/
lemma budT : PolyTM encCtx encRat budC := by
  have hc : PolyTM encCtx encCtx (fun c => c) := PolyTM.id _
  have hW := castT (WT hc)
  have hH := castT (HT hc)
  have hl : PolyTM encCtx (encList encPt) (fun c => (0, 0) :: chnC c ++ [((c.W : ℚ), 0)]) :=
    consT (cT (0, 0)) (appT chnCT (consT (catT hW (cT 0)) (cT [])))
  have hW14 := raddT hW (cT 14)
  refine PolyTM.of_eq (fun c => ?_)
    (raddT (raddT (raddT (raddT (rmulT hW14 (TbCT hc)) (rdivT (rmulT hW14 hW14) (cT 20)))
      (rmulT (cT 7) (rsubT (rmulT (cT 2) hH) (cT 1)))) (rmulT hW hH)) (trapT' hl))
  unfold budC I0C; ring

end Hull.Cham.TM
