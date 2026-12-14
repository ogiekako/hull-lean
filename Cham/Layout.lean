import Cham.Signals

/-!
# The layout of the area reduction

Rows, columns, designated diagonals and column floors of `sec:small` and `sec:contacts`, with rows
and columns counted from `0`.

* `n` signals, `H = 3 n + 4` rows. Row `3a + 2` carries `u_a`, row `3a + 3` carries `-u_a`, all
  other rows carry zero. The junction rows of signal `a` (between rows `r - 1` and `r`) are
  `3a + 2 + bd` with `bd = 0, 1, 2`; there the lower-minus-upper horizontal difference is `-u`,
  `2u`, `-u`.
* One block of `12` columns per linear test, four per `F`-test (`P`-block and balance block for
  `σ = 1`, then for `σ = -1`); `W = 12 m + 1`. Column `12 j + q` is local column `q + 1` of block
  `j`; posts are the columns `12 j`.
* A designated diagonal at the junction `(r, s)` (rows `r - 1, r`, columns `s - 1, s`) adds
  `c u_a` to the path: at `bd = 0` with `λ = -c` (`c < 0`), at `bd = 1` with `λ = c / 2`, at
  `bd = 2` with `λ = 2 g k` (it adds `-2 g k u_a`). The slopes are affine in the scale `τ`:
  `λ = λ₀ + λ₁ τ`; the zero tiling uses `λ₀`.

The prototype `research/paper-checks/cham_lean_layout.py` builds the same layout.
-/

namespace Hull.Cham.Lay

open Sig

/-- The blocks: a linear test, the `P`-block of an `F`-test and its balance block. `σ = true`
stands for `σ = 1`. -/
inductive Blk
  | lin (l : LinT)
  | fP (r t : ℕ) (σ : Bool)
  | fB (r t : ℕ) (σ : Bool)

/-- The blocks of a signal system. -/
def blocks (S : Sys) : List Blk :=
  S.lin.map .lin ++ S.fs.flatMap fun f =>
    [.fP f.1 f.2 true, .fB f.1 f.2 true, .fP f.1 f.2 false, .fB f.1 f.2 false]

def nB (S : Sys) : ℕ := (blocks S).length

/-- Width and height of the grid. -/
def W (S : Sys) : ℕ := 12 * nB S + 1

def H (n : ℕ) : ℕ := 3 * n + 4

/-- `d = 7/2`, `D = 15/2`, `k = d D / (d + D)`. -/
def dd : ℚ := 7 / 2
def DD : ℚ := 15 / 2
def kk : ℚ := 105 / 44

/-- The `M` of the floors `-M ε`. -/
def Mf : ℚ := 100000

/-- The post abscissae `1/2 + 12 j`. -/
def post (j : ℕ) : ℚ := 1 / 2 + 12 * j

/-- Number of top triangles. -/
def nT (S : Sys) : ℕ := 4 * S.fs.length

/-- The slope `g` of the top triangle `jt`, in `(1, 6/5)`. -/
def gOf (S : Sys) (jt : ℕ) : ℚ := 1 + (jt + 1) / (5 * (nT S + 1))

/-- A designated diagonal: signal, boundary (`0, 1, 2`) and `λ = λ₀ + λ₁ τ`. -/
structure StepD where
  a : ℕ
  bd : ℕ
  lam0 : ℚ
  lam1 : ℚ

/-- The coefficient `W - 2 p - D` of `τ` in the slope `s = τ (W - 2p - D)` of block `j`. -/
def sCo (S : Sys) (j : ℕ) : ℚ := (W S : ℚ) - 24 * j - 17 / 2

/-- The diagonal of a linear test with terms `ts` at local junction `q`. -/
def linStep (ts : List (ℕ × ℚ)) (q r : ℕ) : Option StepD :=
  if h : 6 < q + ts.length ∧ q ≤ 6 then
    let p := ts[q + ts.length - 7]'(by omega)
    let bd := if p.2 < 0 then 0 else 1
    if r = 3 * p.1 + 2 + bd then
      some ⟨p.1, bd, if p.2 < 0 then -p.2 else p.2 / 2, 0⟩
    else none
  else none

/-- The diagonals of the `P`-block `j` (first top triangle `jt = j - |lin|`). -/
def pStep (S : Sys) (j : ℕ) (rs ts : ℕ) (σ : Bool) (q r : ℕ) : Option StepD :=
  let gP := gOf S (j - S.lin.length)
  let gQ := gOf S (j - S.lin.length + 1)
  let c := sCo S j
  if q = 3 then
    let bd := if σ then 0 else 1
    if r = 3 * rs + 2 + bd then
      some (if σ then ⟨rs, 0, kk * (dd - gP), -kk * c⟩ else ⟨rs, 1, kk * (gP + dd) / 2, kk * c / 2⟩)
    else none
  else if q = 4 then
    if r = 3 * rs + 4 then some ⟨rs, 2, 2 * gP * kk, 0⟩ else none
  else if q = 7 then
    let bd := if σ then 1 else 0
    if r = 3 * ts + 2 + bd then
      some (if σ then ⟨ts, 1, kk * (gQ + DD) / 2, kk * c / 2⟩ else ⟨ts, 0, kk * (DD - gQ), -kk * c⟩)
    else none
  else if q = 8 then
    if r = 3 * ts + 4 then some ⟨ts, 2, 2 * gQ * kk, 0⟩ else none
  else none

/-- The diagonal of a balance block. -/
def bStep (ts : ℕ) (σ : Bool) (q r : ℕ) : Option StepD :=
  if q = 6 then
    let bd := if σ then 0 else 1
    if r = 3 * ts + 2 + bd then
      some (if σ then ⟨ts, 0, kk * DD, 9 * kk / 2⟩ else ⟨ts, 1, kk * DD / 2, -(9 * kk / 4)⟩)
    else none
  else none

/-- The designated diagonal at the junction `(r, s)`, if any. -/
def step (S : Sys) (r s : ℕ) : Option StepD :=
  if s = 0 then none else
  let j := (s - 1) / 12
  let q := s - 12 * j
  match (blocks S)[j]? with
  | some (.lin l) => linStep l.terms q r
  | some (.fP rs ts σ) => pStep S j rs ts σ q r
  | some (.fB _ ts σ) => bStep ts σ q r
  | none => none

/-- The slope of an undesignated junction, distinct for each junction, in `(3, 4)`. -/
def lamU (S : Sys) (n r s : ℕ) : ℚ :=
  3 + (((r - 1) * (W S - 1) + s : ℕ) : ℚ) / ((H n - 1) * (W S - 1) + 1 : ℕ)

/-- The slopes `λ₀` of the zero tiling. -/
def lam0 (S : Sys) (n r s : ℕ) : ℚ :=
  match step S r s with
  | some st => st.lam0
  | none => lamU S n r s

/-- The slopes at scale `τ`. -/
def lamT (S : Sys) (n r s : ℕ) (τ : ℚ) : ℚ :=
  match step S r s with
  | some st => st.lam0 + st.lam1 * τ
  | none => lamU S n r s

/-! ## Column floors and top kinds -/

/-- The floor of a column as `(a, b)` for `a τ² + b τ⁴`; the bottom edge of the first cell is at
`-(a τ² + b τ⁴)`. -/
def floor (S : Sys) (s : ℕ) : ℚ × ℚ :=
  let j := s / 12
  let q := s % 12
  match (blocks S)[j]? with
  | some (.lin l) =>
    let ℓ := l.terms.length
    if q + ℓ = 6 then (l.c1, l.c2) else if 6 < q + ℓ ∧ q < 6 then (-Mf, 0) else (0, 0)
  | some (.fP _ _ _) => if q = 3 ∨ q = 4 ∨ q = 7 ∨ q = 8 then (-Mf, 0) else (0, 0)
  | some (.fB _ _ _) => if q = 6 then (-Mf, 0) else (0, 0)
  | none => (0, 0)

/-- The kind of the top cell of a column. -/
inductive Top
  | post
  | out
  | plain
  deriving DecidableEq

def top (S : Sys) (s : ℕ) : Top :=
  if s % 12 = 0 then .post else
  match (blocks S)[s / 12]? with
  | some (.lin _) => if s % 12 = 6 then .out else .plain
  | some (.fB _ _ _) => if s % 12 = 6 then .out else .plain
  | _ => .plain

/-! ## Top triangles and anchors -/

/-- The top triangle `jt` of the `F`-test `i = jt / 4`: its block, column seam, slope, and
whether it supports `P` (`jt` even) or `Q`. -/
def triBlock (S : Sys) (jt : ℕ) : ℕ := S.lin.length + 2 * (jt / 2)

def triSeam (S : Sys) (jt : ℕ) : ℕ := 12 * triBlock S jt + (if jt % 2 = 0 then 4 else 8)

/-- The anchor slopes `a ∈ [α/2, α)`, `α = (10⁹ W)⁻¹`, distinct for the `2n` anchors. -/
def alpha (S : Sys) : ℚ := 1 / (10 ^ 9 * W S)

def aL (S : Sys) (n a : ℕ) : ℚ := alpha S * (2 * n + a) / (4 * n)

def aR (S : Sys) (n a : ℕ) : ℚ := alpha S * (3 * n + a) / (4 * n)

/-- The depth of the base. -/
def Tb (S : Sys) (n : ℕ) : ℚ := 10 ^ 9 * ((W S + 1) * (H n + 1)) ^ 2

end Hull.Cham.Lay
