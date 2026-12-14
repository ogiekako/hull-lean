import Per.PLay
import Per.Roof

/-!
# The layout of the perimeter grid

The geometric system `GSys` is what the grid computes (`PERIM-C.md` §2): signals `0, …, nS - 1`
carried by row pairs with amplitude factors `α a`, linear *tests* `γ (∑ c u + c₀) ≤ 0` and
*cuts*. Signal `a` uses rows `3a + 2` (displacement `+ε α_a u_a`) and `3a + 3` (`-ε α_a u_a`).

Blocks of twelve columns, block `j` with center column `12 j + 6`, carry first the cuts, then the
tests, then nothing. A test with terms on increasing signals `a₁ < … < a_ℓ` starts in column
`c - ℓ` and steps one column right per term, at the junction of row `3a + 2` (negative
coefficient, slope `γ |c| / α_a`) or `3a + 3` (positive coefficient, slope `γ c / (2 α_a)`); its
tip is the top of the center column `c`. A cut with signals `u < z < v` and central seam before
column `cc = c + 1` starts in column `cc - 3` and steps into `cc - 2, …, cc + 1` with the four
support values of its two triangles (`eq:fourvals`).

The roof (`sec:alsframe`): after the first post the direction is `e(0)`; the parameter of the roof
direction drops at each block corner, by tangent subtraction of `σ` at a cut (so that every cut has
the angle `4 arctan σ`) and by `D / (4 γ)` at a test block of scale `γ` (`D / 4` at an unused
block).
-/

namespace Hull.Per

/-- The step factors `θ` (the slope of a designated junction is `θ / α_a`), coded so that distinct
codes have values at least `dlt n` apart (`TCode.val_gap`):

* `ord e j`: an ordinary test, `16 κ (1 + j / (2 (n + 1)))` with `κ = 2^e / 4`; `j = 0` for the bit
  tests, `j = i + 1` for the ordinary test `i`;
* `jn e q`, `jz e`: the join tests, `512 · 2^e · (3/4 + q Δ)` (the terms `c_u`, `c_v`) and
  `512 · 2^e` (the term `z`);
* `cz`, `c1 p`, `c2 p`, `c4 p`: the four columns of cut `p`: `1/2`, `k₂/2`, `k₁`, `k₄`. -/
inductive TCode
  | ord (e : Fin 4) (j : ℕ)
  | jn (e : Fin 2) (q : ℕ)
  | jz (e : Fin 2)
  | cz
  | c1 (p : ℕ)
  | c2 (p : ℕ)
  | c4 (p : ℕ)
  deriving DecidableEq

/-- The grid spacing of the cut factors. -/
def dlt (n : ℕ) : ℚ := 1 / (100 * (n + 1))

namespace TCode

/-- The value of a code. -/
def val (n : ℕ) : TCode → ℚ
  | ord e j => 4 * 2 ^ (e : ℕ) * (1 + j / (2 * (n + 1)))
  | jn e q => 512 * 2 ^ (e : ℕ) * (3 / 4 + q * dlt n)
  | jz e => 512 * 2 ^ (e : ℕ)
  | cz => 1 / 2
  | c1 p => 7 / 4 + 3 * p * dlt n / 2
  | c2 p => 11 / 4 + p * dlt n
  | c4 p => 7 / 2 + p * dlt n

end TCode

/-- `k₁` of cut `p`. -/
def ck1 (n p : ℕ) : ℚ := (TCode.c2 p).val n
/-- `c_u` of cut `p`: `t₂ = c_u u`. -/
def ccu (n p : ℕ) : ℚ := 3 / 4 + 2 * p * dlt n
/-- `c_v` of cut `p`: `t₃ = c_v v`. -/
def ccv (n p : ℕ) : ℚ := 3 / 4 + (2 * p + 1) * dlt n
/-- `k₄` of cut `p`. -/
def ck4 (n p : ℕ) : ℚ := (TCode.c4 p).val n

/-- A test `γ (∑ c · u_a + c₀) ≤ 0`, with the code of each term; a bit test also names its plug
`(bit, slot)`. -/
structure GTest where
  terms : List (ℕ × ℚ × TCode)
  c0 : ℚ
  γ : ℚ
  slot : Option (ℕ × Fin 2)

/-- A cut: the signals `u < z < v`. Cut `p` has the step factors `k₁ = ck1 n p`, `c_u = ccu n p`,
`c_v = ccv n p`, `k₄ = ck4 n p` (`t₁ = -k₁ u`, `t₂ = c_u u`, `t₃ = c_v v`, `t₄ - t₃ = -k₄ v`); the
slopes of its two triangles are derived from them and the roof directions (`cfL` …). -/
structure GCut where
  u : ℕ
  z : ℕ
  v : ℕ

/-- The geometric system: signals with amplitudes, the cuts (all with angle parameter `σ`) and the
tests; `n` bounds the indices of the codes. -/
structure GSys where
  nS : ℕ
  α : ℕ → ℚ
  σ : ℚ
  n : ℕ
  cuts : List GCut
  /-- The tests; the first `2 nBit` are the bit tests, test `2 b + e` using slot `e` of bit `b`. -/
  tests : List GTest
  nBit : ℕ
  /-- the scale of the bit tests -/
  γbit : ℚ

/-- The roof parameter entering cut `c`: tangent subtraction of `σ` per cut, from `0`. -/
def cutT (σ : ℚ) : ℕ → ℚ
  | 0 => 0
  | c + 1 => (cutT σ c - σ) / (1 + cutT σ c * σ)

/-- The outer slope of the left triangle of cut `p`, for the incoming direction `a = e(ta)`:
`k₁ = 8 (a_y + f₋ a_x)`. -/
def cfL (n p : ℕ) (ta : ℚ) : ℚ := (ck1 n p / 8 - eds ta) / edc ta
/-- The inner slope of the left triangle: `c_u = 8 (g₋ a_x - a_y)`. -/
def cgL (n p : ℕ) (ta : ℚ) : ℚ := (ccu n p / 8 + eds ta) / edc ta
/-- The inner slope of the right triangle, for the outgoing direction `b = e(tb)`:
`c_v = 8 (b_y + g₊ b_x)`. -/
def cgR (n p : ℕ) (tb : ℚ) : ℚ := (ccv n p / 8 - eds tb) / edc tb
/-- The outer slope of the right triangle: `k₄ = 8 b_x (f₊ + g₊)`. -/
def cfR (n p : ℕ) (tb : ℚ) : ℚ := ck4 n p / (8 * edc tb) - cgR n p tb

namespace GSys

variable (G : GSys)

/-! ## Blocks and steps -/

/-- The number of blocks in use. -/
def nBlk : ℕ := G.cuts.length + G.tests.length

/-- The center column of block `j`. -/
def ctr (j : ℕ) : ℕ := 12 * j + 6

/-- The junction row of a term `(a, c)`. -/
def stepRow (a : ℕ) (c : ℚ) : ℕ := if c < 0 then 3 * a + 2 else 3 * a + 3

/-- The factor of a step for the coefficient `c` in a test of scale `γ` is `γ κ(c)`. -/
def kap (c : ℚ) : ℚ := if c < 0 then -c else c / 2

/-- The designated step of a test with center column `c` at the junction `(r, s)`, if any: its
signal and its code. -/
def testInfo (T : GTest) (c r s : ℕ) : Option (ℕ × TCode) :=
  if c - T.terms.length < s ∧ s ≤ c then
    match T.terms[s - (c - T.terms.length) - 1]? with
    | some t => if r = stepRow t.1 t.2.1 then some (t.1, t.2.2) else none
    | none => none
  else none

/-- The designated step of cut `C` number `p` with center column `c` at the junction `(r, s)`,
if any: its signal and its code. -/
def cutInfo (C : GCut) (p c r s : ℕ) : Option (ℕ × TCode) :=
  if s + 1 = c ∧ r = 3 * C.u + 2 then some (C.u, .c2 p)
  else if s = c ∧ r = 3 * C.u + 3 then some (C.u, .c1 p)
  else if s = c + 1 ∧ r = 3 * C.z + 3 then some (C.z, .cz)
  else if s = c + 2 ∧ r = 3 * C.v + 2 then some (C.v, .c4 p)
  else none

/-- The designated step at the junction `(r, s)`, if any. Block `j < #cuts` is cut `j`, block
`#cuts + i` is test `i`. -/
def stepInfo (r s : ℕ) : Option (ℕ × TCode) :=
  if s = 0 then none else
    if (s - 1) / 12 < G.cuts.length then
      match G.cuts[(s - 1) / 12]? with
      | some C => cutInfo C ((s - 1) / 12) (ctr ((s - 1) / 12)) r s
      | none => none
    else
      match G.tests[(s - 1) / 12 - G.cuts.length]? with
      | some T => testInfo T (ctr ((s - 1) / 12)) r s
      | none => none

/-- The slope of the designated step at `(r, s)`, if any. -/
def stepAt (r s : ℕ) : Option ℚ := (G.stepInfo r s).map fun i => i.2.val G.n / G.α i.1

/-! ## Floors -/

/-- The floor of column `s` of a test block with center `c`, in units of `ε`; `F` is the floor of
the intermediate columns in units of `γ ε`. -/
def testFloor (T : GTest) (c s : ℕ) (F : ℚ) : ℚ :=
  if T.terms.length = 0 then (if s = c then max 0 (T.γ * T.c0) else 0)
  else if s = c - T.terms.length then T.γ * T.c0
  else if c - T.terms.length < s ∧ s < c then -(T.γ * F)
  else 0

/-- The floor of column `s` of a cut block with center `c`, in units of `ε`. -/
def cutFloor (c s : ℕ) (F : ℚ) : ℚ := if c ≤ s + 1 ∧ s ≤ c + 2 then -F else 0

/-- The floors of all columns, in units of `ε`. Column `s ≥ 1` lies in block `(s - 1) / 12`. -/
def flo (F : ℚ) (s : ℕ) : ℚ :=
  if s = 0 then 0 else
    if (s - 1) / 12 < G.cuts.length then cutFloor (ctr ((s - 1) / 12)) s F
    else match G.tests[(s - 1) / 12 - G.cuts.length]? with
      | some T => testFloor T (ctr ((s - 1) / 12)) s F
      | none => 0

/-! ## The roof -/

/-- The scale of block `j`: `γ` of its test, `1` otherwise. -/
def γB (j : ℕ) : ℚ :=
  if j < G.cuts.length then 1
  else match G.tests[j - G.cuts.length]? with
    | some T => T.γ
    | none => 1

/-- The roof parameter entering block `j`. -/
def tIn (D : ℚ) : ℕ → ℚ
  | 0 => 0
  | j + 1 => if j < G.cuts.length then cutT G.σ (j + 1) else tIn D j - D / (4 * G.γB j)

end GSys

/-- The slope of the roof direction `e(t)`. -/
def slope (t : ℚ) : ℚ := eds t / edc t

/-- The parameters of the layout. -/
structure LPar where
  /-- the side of the grid is `N = 12 m + 6` -/
  m : ℕ
  /-- the width perturbation -/
  η : ℚ
  /-- the horizontal run at every junction -/
  ρl : ℚ
  /-- the scale of the anchor slopes -/
  δa : ℚ
  /-- the side clearance, the recess, and the roof scale -/
  p : ℚ
  /-- the turn of an ordinary block -/
  D : ℚ
  /-- the physical scale of the signals -/
  ε : ℚ
  /-- the depth of the intermediate floors, in units of `γ ε` -/
  F : ℚ
  /-- the leg of the plugs -/
  pl : ℚ

namespace LPar

variable (P : LPar)

/-- The side of the grid. -/
def N : ℕ := 12 * P.m + 6

/-- The bottom widths. -/
def w (s : ℕ) : ℚ := 1 + (2 * s - ((P.N : ℚ) - 1)) * P.η

/-- The seams before the columns (as `PLay.Xq`). -/
def xq (r s : ℕ) : ℚ :=
  if s = 0 then 0
  else if P.N ≤ s then P.N
  else ∑ j ∈ Finset.range s, P.w j - ∑ _i ∈ Finset.Ioc 0 (min r (P.N - 1)), P.ρl

/-- The slope of an undesignated junction, distinct for each junction, in `[2^13, 2^14)`. -/
def lamU (r s : ℕ) : ℚ := 2 ^ 13 + 2 ^ 13 * ((r * P.N + s : ℕ) : ℚ) / ((P.N * P.N + P.N + 1 : ℕ) : ℚ)

/-- `A = 17 N / 12`, the horizontal extent of the frame cuts. -/
def A : ℚ := 17 * (P.N : ℚ) / 12

/-- The slopes of the first and the reflected last chain directions. -/
def a₀ : ℚ := slope (21 * P.p / 80)
def b₀ : ℚ := slope (P.p / 4)

end LPar

namespace GSys

variable (G : GSys) (P : LPar)

/-- The abscissa of the corner of block `j`. -/
def xC (j : ℕ) : ℚ := if j < G.cuts.length then P.xq (P.N - 1) (12 * j + 7) else 12 * j + 13 / 2

/-- The heights of the corners above the first post: `g j` at the corner of block `j`. -/
def gC : ℕ → ℚ
  | 0 => slope (G.tIn P.D 0) * (G.xC P 0 - 1 / 2)
  | j + 1 => gC j + slope (G.tIn P.D (j + 1)) * (G.xC P (j + 1) - G.xC P j)

/-- The height of the last post above the first. -/
def gPost : ℚ := G.gC P (P.m - 1) + slope (G.tIn P.D P.m) * ((P.N : ℚ) - 1 / 2 - G.xC P (P.m - 1))

/-- The rise `J` from the first post to the right filler. -/
def J : ℚ := G.gPost P + slope (-(P.p / 8)) * (1 / 2)

/-- The frame width `w`, closing the chain `a₀ (w - A + 1/2) + J = b₀ (w - N)`. -/
def wF : ℚ := (P.a₀ * (P.A - 1 / 2) - G.J P - P.b₀ * P.N) / (P.a₀ - P.b₀)

/-- The height of the first post above the rim. -/
def h₀ : ℚ := P.a₀ * (G.wF P - P.A + 1 / 2)

/-- The tips: the posts and the corners of the test and unused blocks. -/
def tip (s : ℕ) : Option (ℚ × ℚ) :=
  if s = 0 then some (1 / 2, P.N + G.h₀ P)
  else if s = P.N - 1 then some (P.N - 1 / 2, P.N + G.h₀ P + G.gPost P)
  else if s % 12 = 6 ∧ G.cuts.length ≤ s / 12 ∧ s / 12 < P.m then
    some (s + 1 / 2, P.N + G.h₀ P + G.gC P (s / 12))
  else none

/-- The rational layout of the output. -/
def play : PLay where
  N := P.N
  w := P.w
  l _ _ := P.ρl
  lam r s := (G.stepAt r s).getD (P.lamU r s)
  des r s := (G.stepAt r s).isSome
  nA := G.nS
  ar a := 3 * a + 3
  aL a := P.δa * (1 + a)
  aR a := P.δa * (1 + G.nS + a)
  paired r := decide (2 ≤ r ∧ r < 3 * G.nS + 2 ∧ r % 3 ≠ 1)
  flo s := P.ε * G.flo P.F s
  tip := G.tip P
  nB := G.nBit
  sc b e := ctr (G.cuts.length + 2 * b + e) - 1
  sg b := 3 + (b : ℚ) / (G.nBit + 1)
  pl := P.pl
  sh _ e := if e = 1 then P.ε * G.γbit else 0
  ht := P.ε * G.γbit
  nC := G.cuts.length
  cc c := ctr c + 1
  gL c := cgL G.n c (cutT G.σ c)
  gR c := cgR G.n c (cutT G.σ (c + 1))
  fL c := cfL G.n c (cutT G.σ c)
  fR c := cfR G.n c (cutT G.σ (c + 1))
  hcut c := G.h₀ P + G.gC P c
  p := P.p

end GSys

end Hull.Per
