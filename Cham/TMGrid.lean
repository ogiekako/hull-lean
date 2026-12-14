import Cham.TMLay

/-!
# The grid of an instance from its context

Total versions of the designated diagonals (`stepC`), the slopes (`lamC`), the parameters (`parC`)
and the seams (`XqC`, `YtC`) on a context, equal to the definitions of `Cham.Lay` at `ctxOf cs`.
The ranges of the sums are capped by the length of the table of parameters, so that the machines
loop polynomially often in the length of the context.
-/

namespace Hull.Cham.TM

open ConnLean Sig Lay Finset

/-- A designated diagonal as `(present, λ₀, λ₁)`. -/
abbrev StP := Bool × ℚ × ℚ
abbrev encStP : StP → List Bool := encProd encBool (encProd encRat encRat)

def stNone : StP := (false, 0, 0)

def stP : Option StepD → StP
  | none => stNone
  | some st => (true, st.lam0, st.lam1)

/-! ## Diagonals -/

def linStepP (ts : List (ℕ × ℚ)) (q r : ℕ) : StP :=
  if 6 < q + ts.length ∧ q ≤ 6 then
    if r = 3 * (ts.getD (q + ts.length - 7) (0, 0)).1 + 2 +
        (if (ts.getD (q + ts.length - 7) (0, 0)).2 < 0 then 0 else 1) then
      (true, if (ts.getD (q + ts.length - 7) (0, 0)).2 < 0 then -(ts.getD (q + ts.length - 7) (0, 0)).2
        else (ts.getD (q + ts.length - 7) (0, 0)).2 / 2, 0)
    else stNone
  else stNone

theorem linStep_eq (ts : List (ℕ × ℚ)) (q r : ℕ) : stP (linStep ts q r) = linStepP ts q r := by
  unfold linStep linStepP
  by_cases h1 : 6 < q + ts.length ∧ q ≤ 6
  · rw [dif_pos h1, if_pos h1]
    have hg : ts.getD (q + ts.length - 7) (0, 0) = ts[q + ts.length - 7]'(by omega) :=
      List.getD_eq_getElem _ _ _
    rw [hg]
    dsimp only
    split_ifs <;> simp [stP]
  · rw [dif_neg h1, if_neg h1]; rfl

def pStepP (gP gQ c : ℚ) (rs ts : ℕ) (σ : Bool) (q r : ℕ) : StP :=
  if q = 3 then
    if r = 3 * rs + 2 + (if σ then 0 else 1) then
      (if σ then (true, kk * (dd - gP), -kk * c) else (true, kk * (gP + dd) / 2, kk * c / 2))
    else stNone
  else if q = 4 then
    if r = 3 * rs + 4 then (true, 2 * gP * kk, 0) else stNone
  else if q = 7 then
    if r = 3 * ts + 2 + (if σ then 1 else 0) then
      (if σ then (true, kk * (gQ + DD) / 2, kk * c / 2) else (true, kk * (DD - gQ), -kk * c))
    else stNone
  else if q = 8 then
    if r = 3 * ts + 4 then (true, 2 * gQ * kk, 0) else stNone
  else stNone

theorem pStep_eq (S : Sys) (j rs ts : ℕ) (σ : Bool) (q r : ℕ) :
    stP (pStep S j rs ts σ q r) =
      pStepP (gOf S (j - S.lin.length)) (gOf S (j - S.lin.length + 1)) (sCo S j) rs ts σ q r := by
  unfold pStep pStepP
  split_ifs <;> cases σ <;> simp_all [stP]

def bStepP (ts : ℕ) (σ : Bool) (q r : ℕ) : StP :=
  if q = 6 then
    if r = 3 * ts + 2 + (if σ then 0 else 1) then
      (if σ then (true, kk * DD, 9 * kk / 2) else (true, kk * DD / 2, -(9 * kk / 4)))
    else stNone
  else stNone

theorem bStep_eq (ts : ℕ) (σ : Bool) (q r : ℕ) : stP (bStep ts σ q r) = bStepP ts σ q r := by
  unfold bStep bStepP
  split_ifs <;> cases σ <;> simp_all [stP]

def gOfC (c : Ctx) (jt : ℕ) : ℚ := 1 + ((jt : ℚ) + 1) / (5 * ((c.nT : ℚ) + 1))
def sCoC (c : Ctx) (j : ℕ) : ℚ := (c.W : ℚ) - 24 * j - 17 / 2

/-- **The designated diagonal at `(r, s)`.** -/
def stepC (c : Ctx) (r s : ℕ) : StP :=
  if s = 0 then stNone else
  if (c.bl.getD ((s - 1) / 12) blkNone).1 = 0 then
    linStepP (c.bl.getD ((s - 1) / 12) blkNone).2.1.2.2 (s - 12 * ((s - 1) / 12)) r
  else if (c.bl.getD ((s - 1) / 12) blkNone).1 = 1 then
    pStepP (gOfC c ((s - 1) / 12 - c.lL)) (gOfC c ((s - 1) / 12 - c.lL + 1)) (sCoC c ((s - 1) / 12))
      (c.bl.getD ((s - 1) / 12) blkNone).2.2.1 (c.bl.getD ((s - 1) / 12) blkNone).2.2.2.1
      (c.bl.getD ((s - 1) / 12) blkNone).2.2.2.2 (s - 12 * ((s - 1) / 12)) r
  else if (c.bl.getD ((s - 1) / 12) blkNone).1 = 2 then
    bStepP (c.bl.getD ((s - 1) / 12) blkNone).2.2.2.1 (c.bl.getD ((s - 1) / 12) blkNone).2.2.2.2
      (s - 12 * ((s - 1) / 12)) r
  else stNone

theorem getD_blk (S : Sys) (j : ℕ) :
    ((blocks S).map blkP).getD j blkNone =
      match (blocks S)[j]? with
      | some b => blkP b
      | none => blkNone := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (blocks S)[j]? <;> rfl

theorem gOfC_eq (cs : List InvConstraint) (jt : ℕ) : gOfC (ctxOf cs) jt = gOf (Sof cs) jt := by
  unfold gOfC gOf ctxOf; push_cast; rfl

theorem sCoC_eq (cs : List InvConstraint) (j : ℕ) : sCoC (ctxOf cs) j = sCo (Sof cs) j := rfl

theorem stepC_eq (cs : List InvConstraint) (r s : ℕ) :
    stepC (ctxOf cs) r s = stP (step (Sof cs) r s) := by
  unfold stepC step
  by_cases hs : s = 0
  · simp [hs, stP]
  · rw [if_neg hs, if_neg hs]
    have e := getD_blk (Sof cs) ((s - 1) / 12)
    simp only [ctxOf] at e ⊢
    rw [e]
    rcases (blocks (Sof cs))[(s - 1) / 12]? with _ | b
    · simp [blkNone, stP]
    · cases b with
      | lin l => simp [blkP, linP, linStep_eq]
      | fP rs ts σ =>
        simp only [blkP]
        rw [pStep_eq, ← gOfC_eq, ← gOfC_eq, ← sCoC_eq]
        rfl
      | fB rr ts σ => simp [blkP, bStep_eq]

/-! ## Slopes, parameters and seams -/

def lamUC (c : Ctx) (r s : ℕ) : ℚ :=
  3 + (((r - 1) * (c.W - 1) + s : ℕ) : ℚ) / ((c.H - 1) * (c.W - 1) + 1 : ℕ)

/-- **The slope at `(r, s)` at the scale of the context.** -/
def lamC (c : Ctx) (r s : ℕ) : ℚ :=
  if (stepC c r s).1 then (stepC c r s).2.1 + (stepC c r s).2.2 * c.τ else lamUC c r s

theorem lamC_eq (cs : List InvConstraint) (r s : ℕ) :
    lamC (ctxOf cs) r s = lamt (Sof cs) (nOf cs) (τo (Sof cs) (nOf cs)) r s := by
  unfold lamC lamt lamT
  rw [stepC_eq]
  rcases step (Sof cs) r s with _ | st
  · simp [stP, stNone, lamUC, lamU, ctxOf]
  · simp [stP, ctxOf]

def parC (c : Ctx) (k : ℕ) : ℚ := c.pl.getD k 0

theorem parC_eq (cs : List InvConstraint) {k : ℕ} (hk : k < (W (Sof cs) + 1) * (H (nOf cs) + 1)) :
    parC (ctxOf cs) k = par (Sof cs) (nOf cs) k := by
  unfold parC ctxOf
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- A count capped by the table of parameters. -/
def cap (c : Ctx) (m : ℕ) : ℕ := min m c.pl.length

theorem cap_eq (cs : List InvConstraint) {m : ℕ} (hm : m ≤ (W (Sof cs) + 1) * (H (nOf cs) + 1)) :
    cap (ctxOf cs) m = m := by
  unfold cap ctxOf; simp [hm]

def rkXC (c : Ctx) (a s : ℕ) : ℕ := if a = 0 then (c.H - 1) * (c.W - 1) + s else (a - 1) * (c.W - 1) + s
def rkYC (c : Ctx) (a r : ℕ) : ℕ :=
  if a = 0 then (c.H - 1) * (c.W - 1) + (c.W - 1) + r else (r - 1) * (c.W - 1) + a

/-- **The seam `X r s`.** -/
def XqC (c : Ctx) (r s : ℕ) : ℚ :=
  s + if 0 < s ∧ s < c.W then
    ((List.range (cap c (min c.H (r + 1)))).map fun a =>
      (if a = 0 then (1 : ℚ) else -1) * parC c (rkXC c a s)).sum
  else 0

/-- **The seam `Y r s`** for the slopes of the context. -/
def YtC (c : Ctx) (r s : ℕ) : ℚ :=
  r + if 0 < r ∧ r < c.H then
    ((List.range (cap c (min c.W (s + 1)))).map fun a =>
      (if a = 0 then (1 : ℚ) else -lamC c r a) * parC c (rkYC c a r)).sum
  else 0

theorem sum_range_list {M : Type} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range m, f i = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem sum_le_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (m r : ℕ) :
    ∑ a ∈ Finset.range m, (if a ≤ r then f a else 0) = ∑ a ∈ Finset.range (min m (r + 1)), f a := by
  rw [← Finset.sum_filter]
  congr 1
  ext a; simp [Finset.mem_filter]

theorem Xq_list (S : Sys) (n r s : ℕ) :
    Xq S n r s = s + if 0 < s ∧ s < W S then
      ((List.range (min (H n) (r + 1))).map fun a => aX (a, s) * par S n (rkX S n (a, s))).sum
    else 0 := by
  unfold Xq Par
  rw [Finset.sum_product]
  congr 1
  have : ∀ a ∈ Finset.range (H n),
      (∑ y ∈ (Finset.range (W S)).filter (fun j => 0 < j),
        if (a, y).2 = s ∧ (a, y).1 ≤ r then aX (a, y) * par S n (rkX S n (a, y)) else 0) =
      if 0 < s ∧ s < W S then (if a ≤ r then aX (a, s) * par S n (rkX S n (a, s)) else 0) else 0 := by
    intro a _
    simp only [ite_and]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [Finset.sum_congr rfl this]
  by_cases h : 0 < s ∧ s < W S
  · simp only [if_pos h]
    rw [sum_le_range (fun a => aX (a, s) * par S n (rkX S n (a, s))), sum_range_list]
  · simp [h]

theorem Yq_list (S : Sys) (n : ℕ) (lam : ℕ → ℕ → ℚ) (r s : ℕ) :
    Yq S n lam r s = r + if 0 < r ∧ r < H n then
      ((List.range (min (W S) (s + 1))).map fun a => aY lam (a, r) * par S n (rkY S n (a, r))).sum
    else 0 := by
  unfold Yq Par
  rw [Finset.sum_product]
  congr 1
  have : ∀ a ∈ Finset.range (W S),
      (∑ y ∈ (Finset.range (H n)).filter (fun j => 0 < j),
        if (a, y).2 = r ∧ (a, y).1 ≤ s then aY lam (a, y) * par S n (rkY S n (a, y)) else 0) =
      if 0 < r ∧ r < H n then (if a ≤ s then aY lam (a, r) * par S n (rkY S n (a, r)) else 0) else 0 := by
    intro a _
    simp only [ite_and]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [Finset.sum_congr rfl this]
  by_cases h : 0 < r ∧ r < H n
  · simp only [if_pos h]
    rw [sum_le_range (fun a => aY lam (a, r) * par S n (rkY S n (a, r))), sum_range_list]
  · simp [h]

theorem H_le_K (cs : List InvConstraint) : H (nOf cs) ≤ (W (Sof cs) + 1) * (H (nOf cs) + 1) := by
  nlinarith

theorem W_le_K (cs : List InvConstraint) : W (Sof cs) ≤ (W (Sof cs) + 1) * (H (nOf cs) + 1) := by
  nlinarith

theorem XqC_eq (cs : List InvConstraint) (r s : ℕ) :
    XqC (ctxOf cs) r s = Xq (Sof cs) (nOf cs) r s := by
  rw [Xq_list]
  unfold XqC
  have hW : (ctxOf cs).W = W (Sof cs) := rfl
  have hH : (ctxOf cs).H = H (nOf cs) := rfl
  rw [hW, hH]
  congr 1
  split_ifs with h
  · rw [cap_eq cs (le_trans (min_le_left _ _) (H_le_K cs))]
    congr 1
    apply List.map_congr_left
    intro a ha
    rw [List.mem_range] at ha
    have ha' : a < H (nOf cs) := lt_of_lt_of_le ha (min_le_left _ _)
    unfold aX rkX
    rw [parC_eq cs]
    · unfold rkXC rkL; simp only [hW, hH]
    · unfold rkXC; simp only [hW, hH]
      have hW1 : 1 ≤ W (Sof cs) := by unfold W; omega
      split_ifs
      · have : (H (nOf cs) - 1) * (W (Sof cs) - 1) ≤ H (nOf cs) * W (Sof cs) :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
        nlinarith
      · have : (a - 1) * (W (Sof cs) - 1) ≤ H (nOf cs) * W (Sof cs) :=
          Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
        nlinarith
  · rfl

theorem YtC_eq (cs : List InvConstraint) (r s : ℕ) :
    YtC (ctxOf cs) r s = Yt (Sof cs) (nOf cs) (τo (Sof cs) (nOf cs)) r s := by
  unfold Yt
  rw [Yq_list]
  unfold YtC
  have hW : (ctxOf cs).W = W (Sof cs) := rfl
  have hH : (ctxOf cs).H = H (nOf cs) := rfl
  rw [hW, hH]
  congr 1
  split_ifs with h
  · rw [cap_eq cs (le_trans (min_le_left _ _) (W_le_K cs))]
    congr 1
    apply List.map_congr_left
    intro a ha
    rw [List.mem_range] at ha
    have ha' : a < W (Sof cs) := lt_of_lt_of_le ha (min_le_left _ _)
    unfold aY rkY
    rw [parC_eq cs]
    · unfold rkYC rkL; simp only [hW, hH, lamC_eq]
    · unfold rkYC; simp only [hW, hH]
      have hW1 : 1 ≤ W (Sof cs) := by unfold W; omega
      split_ifs
      · have : (H (nOf cs) - 1) * (W (Sof cs) - 1) ≤ (H (nOf cs) - 1) * W (Sof cs) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have e : (H (nOf cs) - 1) * W (Sof cs) + W (Sof cs) = H (nOf cs) * W (Sof cs) := by
          have : 1 ≤ H (nOf cs) := by unfold H; omega
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel this]
        nlinarith
      · have : (r - 1) * (W (Sof cs) - 1) ≤ H (nOf cs) * W (Sof cs) :=
          Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
        nlinarith
  · rfl

end Hull.Cham.TM
