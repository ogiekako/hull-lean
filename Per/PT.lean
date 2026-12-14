import Per.Grid

/-!
# The template of the perimeter reduction (upper pocket)

Coordinates are local to the upper pocket: the grid is `[0, N] × [0, N]` (`N = g.W = g.H`), the
pocket is the triangle `x ≥ 0`, `y ≤ N`, `12 x - 5 y ≤ 12 N` with vertices `(0, N)`, `(A, N)`,
`(0, N - m A)` for `m = 12/5`, `A = 17 N / 12` (`sec:alsframe`, shifted up by `N`).

* The two fillers below and right of the grid have their hypotenuses on the pocket's hypotenuse.
* The grid is a `Cham.Tmpl` without top triangles: staggered seams, junction cuts and side anchors.
* A plug of bit `b` sits in the bottom right corner of the cell `(sc b e, 0)` (`e : Fin 2`):
  the right triangle with vertical leg `pl` along the cell's right side and hypotenuse of slope
  `sg b` (one slope per bit, unlike the manuscript's common slope `10`). The leg is chosen tiny, so
  that the plugs can be dropped in the area count of the rigidity argument.
* A cut `c` has its central seam before column `cc c` in the top row. The left triangle has its
  apex on the seam before column `cc c - 1`, an inner side of slope `gL c` up to the top of the
  central seam and an outer side of slope `-fL c`; the right one is its mirror image with `gR c`,
  `fR c` (`sec:alsgrid`, "Cut blocks").
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

/-- The data of the template. -/
structure PT where
  g : Tmpl
  nB : ℕ
  sc : Fin nB → Fin 2 → ℕ
  sg : Fin nB → ℝ
  pl : ℝ
  nC : ℕ
  cc : Fin nC → ℕ
  gL : Fin nC → ℝ
  gR : Fin nC → ℝ
  fL : Fin nC → ℝ
  fR : Fin nC → ℝ

namespace PT

variable (π : PT)

/-- The side of the grid. -/
def N : ℝ := π.g.W

/-- The seams of the top row. -/
def XT (s : ℕ) : ℝ := π.g.X (π.g.H - 1) s

/-! ## Plugs -/

/-- The right side of the cell carrying the slot `e` of bit `b`. -/
def px (b : Fin π.nB) (e : Fin 2) : ℝ := π.g.X 0 (π.sc b e + 1)

/-- The slot: the cell keeps `sg x - y ≤ sg px - pl`. -/
def slot (b : Fin π.nB) (e : Fin 2) : P × ℝ := (![π.sg b, -1], π.sg b * π.px b e - π.pl)

/-- The plug in the slot `e` of bit `b`. -/
def plug (b : Fin π.nB) (e : Fin 2) : RRep :=
  [(![0, -1], 0), (![1, 0], π.px b e), (![-π.sg b, 1], -(π.sg b * π.px b e) + π.pl)]

/-! ## Cut triangles -/

/-- The depths of the two triangles of a cut. -/
def dL (c : Fin π.nC) : ℝ := π.gL c * (π.XT (π.cc c) - π.XT (π.cc c - 1))
def dR (c : Fin π.nC) : ℝ := π.gR c * (π.XT (π.cc c + 1) - π.XT (π.cc c))

/-- The heights of the top of the grid. -/
def H : ℝ := π.g.H

/-- The cell below the inner side of the left triangle keeps `y ≤` that side. -/
def cutLi (c : Fin π.nC) : P × ℝ :=
  (![-π.gL c, 1], π.H - π.dL c - π.gL c * π.XT (π.cc c - 1))
/-- The cell below the outer side of the left triangle. -/
def cutLo (c : Fin π.nC) : P × ℝ :=
  (![π.fL c, 1], π.H - π.dL c + π.fL c * π.XT (π.cc c - 1))
def cutRi (c : Fin π.nC) : P × ℝ :=
  (![π.gR c, 1], π.H - π.dR c + π.gR c * π.XT (π.cc c + 1))
def cutRo (c : Fin π.nC) : P × ℝ :=
  (![-π.fR c, 1], π.H - π.dR c - π.fR c * π.XT (π.cc c + 1))

def triL (c : Fin π.nC) : RRep :=
  [(![0, 1], π.H), (![π.gL c, -1], π.gL c * π.XT (π.cc c - 1) - π.H + π.dL c),
    (![-π.fL c, -1], -(π.fL c * π.XT (π.cc c - 1)) - π.H + π.dL c)]

def triR (c : Fin π.nC) : RRep :=
  [(![0, 1], π.H), (![-π.gR c, -1], -(π.gR c * π.XT (π.cc c + 1)) - π.H + π.dR c),
    (![π.fR c, -1], π.fR c * π.XT (π.cc c + 1) - π.H + π.dR c)]

/-! ## Cells -/

/-- The cuts of plugs and cut triangles in the cell `(s, r)`. -/
def extraP (s r : ℕ) : RRep :=
  (List.finRange π.nB).flatMap (fun b => (List.finRange 2).flatMap (fun e =>
    if r = 0 ∧ π.sc b e = s then [π.slot b e] else [])) ++
  (List.finRange π.nC).flatMap (fun c =>
    (if r + 1 = π.g.H ∧ π.cc c = s + 2 then [π.cutLo c] else []) ++
    ((if r + 1 = π.g.H ∧ π.cc c = s + 1 then [π.cutLi c] else []) ++
    ((if r + 1 = π.g.H ∧ π.cc c = s then [π.cutRi c] else []) ++
    (if r + 1 = π.g.H ∧ π.cc c + 1 = s then [π.cutRo c] else []))))

def cell (s r : ℕ) : RRep := π.g.cell s r ++ π.extraP s r

/-! ## Fillers and the pocket -/

/-- The filler below the grid: `x ≥ 0`, `y ≤ 0`, `12 x - 5 y ≤ 12 N`. -/
def fLow : RRep := [(![-1, 0], 0), (![0, 1], 0), (![12, -5], 12 * π.N)]

/-- The filler right of the grid: `x ≥ N`, `y ≤ N`, `12 x - 5 y ≤ 12 N`. -/
def fRight : RRep := [(![-1, 0], -π.N), (![0, 1], π.N), (![12, -5], 12 * π.N)]

/-- The pocket. -/
def pocket : RRep := [(![-1, 0], 0), (![0, 1], π.N), (![12, -5], 12 * π.N)]

end PT

/-- The pieces of the upper pocket. -/
inductive PPc (π : PT) where
  | fLow
  | fRight
  | cell (k : Cell π.g.D)
  | ancL (i : Fin π.g.nA)
  | ancR (i : Fin π.g.nA)
  | plug (b : Fin π.nB) (e : Fin 2)
  | triL (c : Fin π.nC)
  | triR (c : Fin π.nC)
  deriving DecidableEq, Fintype

namespace PT

variable (π : PT)

/-- The half-plane representations of the template pieces. -/
def L0 : PPc π → RRep
  | .fLow => π.fLow
  | .fRight => π.fRight
  | .cell k => π.cell (k 0) (k 1)
  | .ancL i => π.g.ancL i
  | .ancR i => π.g.ancR i
  | .plug b e => π.plug b e
  | .triL c => π.triL c
  | .triR c => π.triR c

variable {π}

/-! ## Membership -/

theorem mem_plug {b : Fin π.nB} {e : Fin 2} {y : P} : y ∈ HSet (π.plug b e) ↔
    0 ≤ y 1 ∧ y 0 ≤ π.px b e ∧ y 1 ≤ π.sg b * (y 0 - π.px b e) + π.pl := by
  simp only [HSet, plug, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem mem_triL {c : Fin π.nC} {y : P} : y ∈ HSet (π.triL c) ↔
    y 1 ≤ π.H ∧ π.H - π.dL c + π.gL c * (y 0 - π.XT (π.cc c - 1)) ≤ y 1 ∧
      π.H - π.dL c - π.fL c * (y 0 - π.XT (π.cc c - 1)) ≤ y 1 := by
  simp only [HSet, triL, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem mem_triR {c : Fin π.nC} {y : P} : y ∈ HSet (π.triR c) ↔
    y 1 ≤ π.H ∧ π.H - π.dR c - π.gR c * (y 0 - π.XT (π.cc c + 1)) ≤ y 1 ∧
      π.H - π.dR c + π.fR c * (y 0 - π.XT (π.cc c + 1)) ≤ y 1 := by
  simp only [HSet, triR, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem mem_fLow {y : P} : y ∈ HSet π.fLow ↔ 0 ≤ y 0 ∧ y 1 ≤ 0 ∧ 12 * y 0 - 5 * y 1 ≤ 12 * π.N := by
  simp only [HSet, fLow, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem mem_fRight {y : P} :
    y ∈ HSet π.fRight ↔ π.N ≤ y 0 ∧ y 1 ≤ π.N ∧ 12 * y 0 - 5 * y 1 ≤ 12 * π.N := by
  simp only [HSet, fRight, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem mem_pocket {y : P} :
    y ∈ HSet π.pocket ↔ 0 ≤ y 0 ∧ y 1 ≤ π.N ∧ 12 * y 0 - 5 * y 1 ≤ 12 * π.N := by
  simp only [HSet, pocket, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem mem_extraP_iff {s r : ℕ} {q : P × ℝ} : q ∈ π.extraP s r ↔
    (∃ b e, r = 0 ∧ π.sc b e = s ∧ q = π.slot b e) ∨
    (∃ c, (r + 1 = π.g.H ∧ π.cc c = s + 2 ∧ q = π.cutLo c) ∨
      (r + 1 = π.g.H ∧ π.cc c = s + 1 ∧ q = π.cutLi c) ∨
      (r + 1 = π.g.H ∧ π.cc c = s ∧ q = π.cutRi c) ∨
      (r + 1 = π.g.H ∧ π.cc c + 1 = s ∧ q = π.cutRo c)) := by
  simp only [extraP, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_ite_nil_right, List.mem_singleton, and_assoc]

theorem mem_cell {s r : ℕ} {y : P} :
    y ∈ HSet (π.cell s r) ↔ y ∈ HSet (π.g.cell s r) ∧ y ∈ HSet (π.extraP s r) := by
  rw [cell, Tmpl.hSet_append]; rfl

end PT

end

end Hull.Per
