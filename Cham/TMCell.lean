import Cham.TMGrid
import Cham.Cells

/-!
# The output cells from the context

The cell `(s, r)` of the output (`cg` at `τ = hc = τo`, with roofs) as a function `cgC` of the
context, equal to `cg` at `ctxOf cs` (`cgC_eq`), and its vertices `ptsO` in a form with the
optional cuts as `(present, x, y)`.
-/

namespace Hull.Cham.TM

open ConnLean Sig Lay

/-- The block of index `j`. -/
def blkAt (c : Ctx) (j : ℕ) : BlkP := c.bl.getD j blkNone

theorem blkAt_eq (cs : List InvConstraint) (j : ℕ) :
    blkAt (ctxOf cs) j =
      match (blocks (Sof cs))[j]? with
      | some b => blkP b
      | none => blkNone := getD_blk _ _

/-- The floor of column `s`. -/
def floorC (c : Ctx) (s : ℕ) : ℚ × ℚ :=
  if (blkAt c (s / 12)).1 = 0 then
    if s % 12 + (blkAt c (s / 12)).2.1.2.2.length = 6 then
      ((blkAt c (s / 12)).2.1.1, (blkAt c (s / 12)).2.1.2.1)
    else if 6 < s % 12 + (blkAt c (s / 12)).2.1.2.2.length ∧ s % 12 < 6 then (-Mf, 0) else (0, 0)
  else if (blkAt c (s / 12)).1 = 1 then
    (if s % 12 = 3 ∨ s % 12 = 4 ∨ s % 12 = 7 ∨ s % 12 = 8 then (-Mf, 0) else (0, 0))
  else if (blkAt c (s / 12)).1 = 2 then (if s % 12 = 6 then (-Mf, 0) else (0, 0))
  else (0, 0)

theorem floorC_eq (cs : List InvConstraint) (s : ℕ) : floorC (ctxOf cs) s = Lay.floor (Sof cs) s := by
  unfold floorC Lay.floor
  dsimp only
  rw [blkAt_eq]
  rcases (blocks (Sof cs))[s / 12]? with _ | b
  · simp [blkNone]
  · cases b with
    | lin l => simp [blkP, linP]; rfl
    | fP => simp [blkP]
    | fB => simp [blkP]

def flC (c : Ctx) (s : ℕ) : ℚ := (floorC c s).1 * c.τ ^ 2 + (floorC c s).2 * c.τ ^ 4

theorem flC_eq (cs : List InvConstraint) (s : ℕ) :
    flC (ctxOf cs) s = fl (Sof cs) (τo (Sof cs) (nOf cs)) s := by
  unfold flC fl; rw [floorC_eq]; rfl

/-- The kind of the top cell of column `s`. -/
def topC (c : Ctx) (s : ℕ) : Top :=
  if s % 12 = 0 then .post else
  if (blkAt c (s / 12)).1 = 0 ∨ (blkAt c (s / 12)).1 = 2 then (if s % 12 = 6 then .out else .plain)
  else .plain

theorem topC_eq (cs : List InvConstraint) (s : ℕ) : topC (ctxOf cs) s = Lay.top (Sof cs) s := by
  unfold topC Lay.top
  rw [blkAt_eq]
  by_cases h0 : s % 12 = 0
  · simp [h0]
  · rcases (blocks (Sof cs))[s / 12]? with _ | b
    · simp [h0, blkNone]
    · cases b <;> simp [h0, blkP]

def tipYC (c : Ctx) (s : ℕ) : ℚ := c.τ * (s + 1 / 2) * (c.W - s - 1 / 2)

theorem tipYC_eq (cs : List InvConstraint) (s : ℕ) :
    tipYC (ctxOf cs) s = tipY (Sof cs) (τo (Sof cs) (nOf cs)) s := rfl

def alphaC (c : Ctx) : ℚ := 1 / (10 ^ 9 * c.W)
def aLC (c : Ctx) (a : ℕ) : ℚ := alphaC c * (2 * c.n + a) / (4 * c.n)
def aRC (c : Ctx) (a : ℕ) : ℚ := alphaC c * (3 * c.n + a) / (4 * c.n)

theorem aLC_eq (cs : List InvConstraint) (a : ℕ) : aLC (ctxOf cs) a = aL (Sof cs) (nOf cs) a := rfl
theorem aRC_eq (cs : List InvConstraint) (a : ℕ) : aRC (ctxOf cs) a = aR (Sof cs) (nOf cs) a := rfl

def triOfC (c : Ctx) (s : ℕ) : Option ℕ :=
  if s % 12 = 4 ∧ c.lL ≤ s / 12 ∧ (s / 12 - c.lL) % 2 = 0 ∧ s / 12 - c.lL < c.nT then
    some (s / 12 - c.lL)
  else if s % 12 = 8 ∧ c.lL ≤ s / 12 ∧ (s / 12 - c.lL) % 2 = 0 ∧ s / 12 - c.lL + 1 < c.nT then
    some (s / 12 - c.lL + 1)
  else none

theorem triOfC_eq (cs : List InvConstraint) (s : ℕ) : triOfC (ctxOf cs) s = triOf (Sof cs) s := rfl

def delC (c : Ctx) (r s : ℕ) : ℚ := if (stepC c r s).1 then 0 else c.τ

theorem delC_eq (cs : List InvConstraint) (r s : ℕ) :
    delC (ctxOf cs) r s = del (Sof cs) (τo (Sof cs) (nOf cs)) r s := by
  unfold delC del; rw [stepC_eq]
  rcases step (Sof cs) r s with _ | st <;> rfl

/-- **The output cell `(s, r)` from the context.** -/
def cgC (c : Ctx) (s r : ℕ) : CellG where
  xL := if paired c.n r ∧ s = 0 then c.τ else XqC c r s
  xR := if paired c.n r ∧ s + 1 = c.W then c.W - c.τ else XqC c r (s + 1)
  yB := if r = 0 then -flC c s else YtC c r s
  yT := if r + 1 = c.H then c.H - c.τ else YtC c (r + 1) s
  sw := if 1 ≤ r ∧ 1 ≤ s then
      some (XqC c (r - 1) s + delC c r s / lamC c r s, YtC c r (s - 1) + delC c r s)
    else if s = 0 then
      (ancOf c.n r).map fun a => (aLC c a / 5, YtC c r 0 + 1 / 5 - c.τ / aLC c a)
    else none
  se := if s + 1 = c.W then
      (ancOf c.n r).map fun a => (c.W - aRC c a / 5, YtC c r (c.W - 1) + 1 / 5 - c.τ / aRC c a)
    else none
  ne := if r + 1 < c.H ∧ s + 1 < c.W then
      some (YtC c (r + 1) (s + 1) - delC c (r + 1) (s + 1),
        XqC c (r + 1) (s + 1) - delC c (r + 1) (s + 1) / lamC c (r + 1) (s + 1))
    else if s + 1 = c.W then
      (ancOf c.n (r + 1)).map fun a =>
        (YtC c (r + 1) (c.W - 1) - 1 / 5 + c.τ / aRC c a, c.W - aRC c a / 5)
    else if r + 1 = c.H then
      (triOfC c (s + 1)).map fun j => (c.H - 1 / 5, XqC c (c.H - 1) (s + 1) - (1 / 5 - c.τ) / gOfC c j)
    else none
  nw := if s = 0 then
      (ancOf c.n (r + 1)).map fun a => (aLC c a / 5, YtC c (r + 1) 0 - 1 / 5 + c.τ / aLC c a)
    else if r + 1 = c.H then
      (triOfC c s).map fun j => (XqC c (c.H - 1) s + (1 / 5 - c.τ) / gOfC c j, c.H - 1 / 5)
    else none
  roof := if true = true ∧ r + 1 = c.H ∧ topC c s ≠ .plain then some (s + 1 / 2, c.H + tipYC c s)
    else none

theorem cgC_eq (cs : List InvConstraint) (s r : ℕ) :
    cgC (ctxOf cs) s r =
      cg (Sof cs) (nOf cs) (τo (Sof cs) (nOf cs)) (τo (Sof cs) (nOf cs)) true s r := by
  unfold cgC cg
  rw [topC_eq]
  simp only [XqC_eq, YtC_eq, lamC_eq, delC_eq, flC_eq, aLC_eq, aRC_eq, tipYC_eq, gOfC_eq, triOfC_eq]
  rfl

/-! ## The vertices -/

/-- An optional point as `(present, x, y)`. -/
def opP : Option (ℚ × ℚ) → StP
  | none => stNone
  | some p => (true, p.1, p.2)

/-- The vertices of a cell from its sides and its optional cuts. -/
def ptsO (xL xR yB yT : ℚ) (sw se ne nw rf : StP) : List (ℚ × ℚ) :=
  (if sw.1 then [(xL, sw.2.2), (sw.2.1, yB)] else [(xL, yB)]) ++
  ((if se.1 then [(se.2.1, yB), (xR, se.2.2)] else [(xR, yB)]) ++
  (if rf.1 then [(xR, yT), (rf.2.1, rf.2.2), (xL, yT)] else
    (if ne.1 then [(xR, ne.2.1), (ne.2.2, yT)] else [(xR, yT)]) ++
    (if nw.1 then [(nw.2.1, yT), (xL, nw.2.2)] else [(xL, yT)])))

theorem verts_pts (g : CellG) :
    g.verts.map Prod.fst =
      ptsO g.xL g.xR g.yB g.yT (opP g.sw) (opP g.se) (opP g.ne) (opP g.nw) (opP g.roof) := by
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩
  cases sw <;> cases se <;> cases roof <;> cases ne <;> cases nw <;> rfl

end Hull.Cham.TM
