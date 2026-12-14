import Per.GridMk

/-!
# The rational layout of the perimeter output

`PLay` collects the rational data from which both the template `PT` of the rigidity argument and
the output pieces are built (`PERIM-C.md` §2):

* the grid: side `N`, bottom widths `w`, runs `l` and slopes `lam` at the junctions (the seams are
  those of `GridPar`, computed in `ℚ`), the designated junctions `des` (the others are recessed by
  `p` in the output), the anchors and the rows `paired` with side clearance `p`;
* the floors `flo` (the bottom edge of the cell `(s, 0)` is at `-flo s`) and the tips `tip`
  (the top cell of column `s` carries a roof up to `tip s`);
* the plugs: slot columns `sc`, slopes `sg`, leg `pl`, the raise `sh` of each slot line and the
  extra height `ht` of the tall plug of each bit;
* the cuts: central seams `cc`, slopes `gL gR fL fR` and the corner heights `hcut` above the rim.

The template uses the same seams and slopes (`PERIM-C.md` §2, "型板の傾き").
-/

namespace Hull.Per

open Finset

/-- The rational layout. -/
structure PLay where
  N : ℕ
  w : ℕ → ℚ
  l : ℕ → ℕ → ℚ
  lam : ℕ → ℕ → ℚ
  des : ℕ → ℕ → Bool
  nA : ℕ
  ar : Fin nA → ℕ
  aL : Fin nA → ℚ
  aR : Fin nA → ℚ
  paired : ℕ → Bool
  flo : ℕ → ℚ
  tip : ℕ → Option (ℚ × ℚ)
  nB : ℕ
  sc : Fin nB → Fin 2 → ℕ
  sg : Fin nB → ℚ
  pl : ℚ
  sh : Fin nB → Fin 2 → ℚ
  ht : ℚ
  nC : ℕ
  cc : Fin nC → ℕ
  gL : Fin nC → ℚ
  gR : Fin nC → ℚ
  fL : Fin nC → ℚ
  fR : Fin nC → ℚ
  hcut : Fin nC → ℚ
  p : ℚ

namespace PLay

variable (L : PLay)

/-! ## Seams in `ℚ` -/

/-- The abscissa of the seam before column `s` in row `r` (as `GridPar.X`). -/
def Xq (r s : ℕ) : ℚ :=
  if s = 0 then 0
  else if L.N ≤ s then L.N
  else ∑ j ∈ range s, L.w j - ∑ i ∈ Ioc 0 (min r (L.N - 1)), L.l i s

/-- The height of the seam below row `r` in column `s` (as `GridPar.Y`). -/
def Yq (r s : ℕ) : ℚ :=
  if r = 0 then 0
  else if L.N ≤ r then L.N
  else r - ∑ j ∈ Ioc 0 (min s (L.N - 1)), L.lam r j * L.l r j

/-- The real grid parameters. -/
noncomputable def grid : GridPar where
  n := L.N
  w j := L.w j
  l r s := L.l r s
  lam r s := L.lam r s
  nA := L.nA
  ar := L.ar
  aL i := L.aL i
  aR i := L.aR i

@[simp] theorem grid_n : L.grid.n = L.N := rfl

theorem X_cast (r s : ℕ) : L.grid.X r s = L.Xq r s := by
  unfold GridPar.X Xq
  simp only [grid_n]
  split_ifs <;> simp [grid]

theorem Y_cast (r s : ℕ) : L.grid.Y r s = L.Yq r s := by
  unfold GridPar.Y Yq
  simp only [grid_n]
  split_ifs <;> simp [grid]

/-- The template of the rigidity argument. -/
noncomputable def pt : PT where
  g := L.grid.tmpl
  nB := L.nB
  sc := L.sc
  sg b := L.sg b
  pl := L.pl
  nC := L.nC
  cc := L.cc
  gL c := L.gL c
  gR c := L.gR c
  fL c := L.fL c
  fR c := L.fR c

@[simp] theorem pt_g : L.pt.g = L.grid.tmpl := rfl
@[simp] theorem pt_N : L.pt.N = L.N := rfl

/-- The seams of the top row. -/
def XTq (s : ℕ) : ℚ := L.Xq (L.N - 1) s

theorem XT_cast (s : ℕ) : L.pt.XT s = L.XTq s := by
  unfold PT.XT XTq
  rw [pt_g, GridPar.tmpl_X, GridPar.tmpl_H, X_cast]
  rfl

end PLay

end Hull.Per
