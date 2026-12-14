import Per.CCell
import Per.OutIn
import Per.PFloor

/-!
# The data of the intended placement of the perimeter output (completeness)

A placement of the output pieces of a rational layout `L : PLay` (Per/OutIn.lean) is given by the
data `CData`: the horizontal displacement `X r` of row `r`, the height `V r s` of the cell
`(s, r)`, and the translations `tL c`, `tR c` of the two triangles of cut `c`. The intended
translations `CData.tpl` put the cell `(s, r)` at `(X r, V r s)`, the anchors on the cuts of their
upper cells, the cut triangles at `tL`, `tR`, the right frame at `(w, 0)`, everything else at `0`.

The conditions `CPar` on the data are those met by the path values at a solution (Per/CPathS):
the displacements vanish on the unpaired rows and are small, the heights increase along the
columns, the first row sits on its floors `pfl`, every junction respects its step, the slots hold
their plugs and the triangles rest on their supports.
-/

namespace Hull.Per

open Hull.Cham Hull.Cham.Lay Set Matrix

noncomputable section

namespace PLay

variable {L : PLay}

/-- The data of a placement. -/
structure CData (L : PLay) where
  X : ℕ → ℝ
  V : ℕ → ℕ → ℝ
  tL : Fin L.nC → P
  tR : Fin L.nC → P

namespace CData

variable (D : CData L)

/-- The translation of a piece of the upper pocket. -/
def tp : PPc L.pt → P
  | .fLow => 0
  | .fRight => 0
  | .cell k => ![D.X (k 1), D.V (k 1) (k 0)]
  | .ancL i => ![0, D.V (L.ar i) 0 + D.X (L.ar i) / L.aL i]
  | .ancR i => ![0, D.V (L.ar i) (L.N - 1) - D.X (L.ar i) / L.aR i]
  | .plug _ _ => 0
  | .triL c => D.tL c
  | .triR c => D.tR c

/-- **The intended translations.** -/
def tpl (w : ℚ) : LPc L.pt → P
  | .fr1 => 0
  | .fr2 => ![(w : ℝ), 0]
  | .pc k => D.tp k
  | .bot => 0

/-- **The conditions on the data.** -/
structure CPar (tall : Fin L.nB → Fin 2 → Bool) (ξ ν τ : ℝ) (wm : ℚ) : Prop where
  X_un : ∀ r, L.paired r = false → D.X r = 0
  /-- the first row is not displaced -/
  X0 : D.X 0 = 0
  X_bd : ∀ r, |D.X r| ≤ ξ
  V_bd : ∀ r s, |D.V r s| ≤ ν
  V_mono : ∀ r s, D.V r s ≤ D.V (r + 1) s
  V0 : ∀ s, D.V 0 s = (L.pfl tall s : ℝ)
  /-- the junction `(r + 1, s + 1)`: the diagonal neighbours meet up to the recess -/
  jn : ∀ r s, r + 1 < L.N → s + 1 < L.N →
    D.V r s + (L.lam (r + 1) (s + 1) : ℝ) * (D.X r - D.X (r + 1)) ≤
      D.V (r + 1) (s + 1) + 2 * (L.odel true (r + 1) (s + 1) : ℝ)
  /-- the two rows of an anchor are displaced oppositely -/
  anc : ∀ i, D.X (L.ar i - 1) + D.X (L.ar i) = 0
  slot : ∀ b e, 0 ≤ L.sh b e + L.flo (L.sc b e)
  triL : ∀ c, D.V (L.N - 1) (L.cc c - 2) ≤ D.tL c 1 + (L.fL c : ℝ) * D.tL c 0 ∧
    D.V (L.N - 1) (L.cc c - 1) ≤ D.tL c 1 - (L.gL c : ℝ) * D.tL c 0
  triR : ∀ c, D.V (L.N - 1) (L.cc c) ≤ D.tR c 1 + (L.gR c : ℝ) * D.tR c 0 ∧
    D.V (L.N - 1) (L.cc c + 1) ≤ D.tR c 1 - (L.fR c : ℝ) * D.tR c 0
  tLx : ∀ c, D.tL c 0 ≤ 0
  tRx : ∀ c, 0 ≤ D.tR c 0
  t_bd : ∀ c, |D.tL c 0| ≤ τ ∧ |D.tL c 1| ≤ τ ∧ |D.tR c 0| ≤ τ ∧ |D.tR c 1| ≤ τ
  ξp : ξ ≤ L.p
  ν1 : ν ≤ 1 / 100
  τ0 : 0 ≤ τ
  τ1 : τ ≤ 1 / 100
  /-- the stagger of the rows exceeds the displacements -/
  ξw : 2 * ξ ≤ wm
  tip : ∀ s t, L.tip s = some t → t.2 ≤ (L.N : ℚ) + 1 / 40
  hcut : ∀ c, L.hcut c ≤ 1 / 40
  ht : L.ht ≤ L.pl / 4

end CData

end PLay

end

end Hull.Per
