import Per.SoundA
import Per.Place
import Per.OutIn

/-!
# The displacement record of a placement of the perimeter output

For a placement of the output of `outIn` (Per/OutIn.lean) after the frame lock (`lock`,
Per/Lock.lean): the left frame at `f`, the right frame at `f + (w + σ, q)`, the pieces of the upper
pocket at `f + T k` (non-plug pieces: `T k = t k - f`), the bottom filler at `f + fB`. The record
`dspOf` of the displacements of the chain points (`Dsp`, Per/Acct.lean) is relative to `f`, with
lifts adjusted by `Δ = q - (12/5) σ`:

* the posts and the tips are the top cells of the columns `0`, `N - 1` and `ctr j`;
* the right filler, the two triangles of each cut;
* the bottom filler, in its outward coordinates (`xB`, `yB = q + (12/5) σ - fB 1`).

The adjusted coordinates of the cells are those of `PPlace.ineqsAdj` (`Y - Δ`).
-/

namespace Hull.Per

open Hull.Cham Hull.Core Hull.Core.Expand Real ConnLean Schoenflies

noncomputable section

namespace PLay

variable (L : PLay)

/-- The horizontal translation of cell `(s, r)` (`0` outside the grid), as `PPlace.X`. -/
def cX (T : PPc L.pt → P) (s r : ℕ) : ℝ := if h : s < L.N ∧ r < L.N then T (L.pcell h.1 h.2) 0 else 0

/-- The vertical translation of cell `(s, r)` (`0` outside the grid), as `PPlace.Y`. -/
def cY (T : PPc L.pt → P) (s r : ℕ) : ℝ := if h : s < L.N ∧ r < L.N then T (L.pcell h.1 h.2) 1 else 0

/-- The translation of the left triangle of cut `j` (`0` if there is no such cut). -/
def tL (T : PPc L.pt → P) (j : ℕ) (i : Fin 2) : ℝ :=
  if h : j < L.nC then T (.triL ⟨j, h⟩) i else 0

/-- The translation of the right triangle of cut `j` (`0` if there is no such cut). -/
def tR (T : PPc L.pt → P) (j : ℕ) (i : Fin 2) : ℝ :=
  if h : j < L.nC then T (.triR ⟨j, h⟩) i else 0

/-- **The displacement record of a placement.** -/
def dspOf (σ q : ℝ) (fB : P) (T : PPc L.pt → P) : Dsp where
  σ := σ
  q := q
  xB := fB 0
  yB := q + 12 / 5 * σ - fB 1
  rf := T .fRight 0
  yRF := T .fRight 1 - (q - 12 / 5 * σ)
  X0 := L.cX T 0 (L.N - 1)
  Y0 := L.cY T 0 (L.N - 1) - (q - 12 / 5 * σ)
  X1 := L.cX T (L.N - 1) (L.N - 1)
  Y1 := L.cY T (L.N - 1) (L.N - 1) - (q - 12 / 5 * σ)
  x j := L.cX T (GSys.ctr j) (L.N - 1)
  y j := L.cY T (GSys.ctr j) (L.N - 1) - (q - 12 / 5 * σ)
  xL j := L.tL T j 0
  yL j := L.tL T j 1 - (q - 12 / 5 * σ)
  xR j := L.tR T j 0
  yR j := L.tR T j 1 - (q - 12 / 5 * σ)

end PLay

end

end Hull.Per
