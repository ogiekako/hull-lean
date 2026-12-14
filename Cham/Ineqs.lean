import Cham.ContactsT

/-!
# The contact inequalities as real numbers

The soundness argument after the contacts is algebra on the displacements. `Ineqs` collects them:
`X s r, Y s r` for the cell `(s, r)` (zero outside the grid), the wall displacements `(l, e_L)`,
`(r', e_R)`, the anchors `(u, v)` and the top pieces `(x_T, y_T)`, with every contact inequality of
`Cham/Contacts*` and the bound `δ` on all displacements. `Plc.ineqs` builds it from a placement.
-/

namespace Hull.Cham.Lay

open Sig

variable {S : Sys} {n : ℕ}

/-- **The contact inequalities**, at scale `τ` with displacements at most `δ`. -/
structure Ineqs (S : Sys) (n : ℕ) (τ : ℚ) (δ : ℝ) where
  X : ℕ → ℕ → ℝ
  Y : ℕ → ℕ → ℝ
  l : ℝ
  eL : ℝ
  rr : ℝ
  eR : ℝ
  uL : ℕ → ℝ
  vL : ℕ → ℝ
  uR : ℕ → ℝ
  vR : ℕ → ℝ
  xT : ℕ → ℝ
  yT : ℕ → ℝ
  row : ∀ s r, s + 1 < W S → r < H n → X s r ≤ X (s + 1) r
  col : ∀ s r, s < W S → r + 1 < H n → Y s r ≤ Y s (r + 1)
  diag : ∀ s r, s + 1 < W S → r + 1 < H n → (step S (r + 1) (s + 1)).isSome →
    (lamt S n τ (r + 1) (s + 1) : ℝ) * X s r + Y s r ≤
      (lamt S n τ (r + 1) (s + 1) : ℝ) * X (s + 1) (r + 1) + Y (s + 1) (r + 1)
  floor : ∀ s, s < W S → (fl S τ s : ℝ) ≤ Y s 0
  eL0 : 0 ≤ eL
  eR0 : 0 ≤ eR
  wl : ∀ r, r < H n → ¬ paired n r → l ≤ X 0 r
  wr : ∀ r, r < H n → ¬ paired n r → X (W S - 1) r ≤ rr
  aLw : ∀ i, i < n → l ≤ uL i
  aLu : ∀ i, i < n →
    uL i + (aL S n i : ℝ) * vL i ≤ X 0 (3 * i + 3) + (aL S n i : ℝ) * Y 0 (3 * i + 3)
  aLl : ∀ i, i < n →
    uL i - (aL S n i : ℝ) * vL i ≤ X 0 (3 * i + 2) - (aL S n i : ℝ) * Y 0 (3 * i + 2)
  aRw : ∀ i, i < n → uR i ≤ rr
  aRu : ∀ i, i < n → X (W S - 1) (3 * i + 3) - (aR S n i : ℝ) * Y (W S - 1) (3 * i + 3) ≤
    uR i - (aR S n i : ℝ) * vR i
  aRl : ∀ i, i < n → X (W S - 1) (3 * i + 2) + (aR S n i : ℝ) * Y (W S - 1) (3 * i + 2) ≤
    uR i + (aR S n i : ℝ) * vR i
  topl : ∀ j, j < nT S → (gOf S j : ℝ) * X (triSeam S j - 1) (H n - 1) +
    Y (triSeam S j - 1) (H n - 1) ≤ (gOf S j : ℝ) * xT j + yT j
  topr : ∀ j, j < nT S → (gOf S j : ℝ) * xT j - yT j ≤
    (gOf S j : ℝ) * X (triSeam S j) (H n - 1) - Y (triSeam S j) (H n - 1)
  sX : ∀ s r, |X s r| ≤ δ
  sY : ∀ s r, |Y s r| ≤ δ
  sl : |l| ≤ δ
  sr : |rr| ≤ δ
  seL : |eL| ≤ δ
  seR : |eR| ≤ δ
  sxT : ∀ j, |xT j| ≤ δ
  syT : ∀ j, |yT j| ≤ δ

variable {hW : WF S n} {τ : ℚ} {hs : Sm S τ τ} {hτ : 0 < τ} {δ : ℝ}

namespace Plc

/-- The displacement of the cell `(s, r)`, and zero outside the grid. -/
noncomputable def cX (pl : Plc hW hs hτ δ) (c : Fin 2) (s r : ℕ) : ℝ :=
  if h : s < W S ∧ r < H n then pl.t (.cell (cc s r h.1 h.2)) c else 0

theorem cX_eq (pl : Plc hW hs hτ δ) (c : Fin 2) {s r : ℕ} (hs : s < W S) (hr : r < H n) :
    pl.cX c s r = pl.t (.cell (cc s r hs hr)) c := by
  rw [cX, dif_pos ⟨hs, hr⟩]

noncomputable def aX (pl : Plc hW hs hτ δ) (L : Bool) (c : Fin 2) (i : ℕ) : ℝ :=
  if h : i < n then pl.t (if L then .ancL ⟨i, h⟩ else .ancR ⟨i, h⟩) c else 0

noncomputable def tX (pl : Plc hW hs hτ δ) (c : Fin 2) (j : ℕ) : ℝ :=
  if h : j < nT S then pl.t (.top ⟨j, h⟩) c else 0

theorem abs_cX (pl : Plc hW hs hτ δ) (hδ : 0 ≤ δ) (c : Fin 2) (s r : ℕ) : |pl.cX c s r| ≤ δ := by
  unfold cX; split_ifs
  · exact pl.small _ _
  · simpa using hδ

theorem abs_aX (pl : Plc hW hs hτ δ) (hδ : 0 ≤ δ) (L : Bool) (c : Fin 2) (i : ℕ) :
    |pl.aX L c i| ≤ δ := by
  unfold aX; split_ifs <;> first | exact pl.small _ _ | simpa using hδ

theorem abs_tX (pl : Plc hW hs hτ δ) (hδ : 0 ≤ δ) (c : Fin 2) (j : ℕ) : |pl.tX c j| ≤ δ := by
  unfold tX; split_ifs
  · exact pl.small _ _
  · simpa using hδ

/-- **The contact inequalities of a placement.** -/
noncomputable def ineqs (pl : Plc hW hs hτ δ) (hδ0 : 0 ≤ δ) (hδ : 6 * δ < 1 / 2000)
    (hδp : ∀ r s, 1 ≤ r → r < H n → 1 ≤ s → s < W S → 120 * δ < par S n (rkL S r s))
    (hδa : ∀ i, i < n → 2400 * δ < aL S n i ∧ 2400 * δ < aR S n i) : Ineqs S n τ δ where
  X := pl.cX 0
  Y := pl.cX 1
  l := pl.t .wl 0
  eL := pl.t .wl 1
  rr := pl.t .wr 0
  eR := pl.t .wr 1
  uL := pl.aX true 0
  vL := pl.aX true 1
  uR := pl.aX false 0
  vR := pl.aX false 1
  xT := pl.tX 0
  yT := pl.tX 1
  row s r h1 h2 := by
    rw [pl.cX_eq 0 (by omega) h2, pl.cX_eq 0 h1 h2]; exact pl.row_le h1 h2 (by linarith)
  col s r h1 h2 := by
    rw [pl.cX_eq 1 h1 (by omega), pl.cX_eq 1 h1 h2]; exact pl.col_le h1 h2 (by linarith)
  diag s r h1 h2 h3 := by
    rw [pl.cX_eq 0 (by omega) (by omega), pl.cX_eq 1 (by omega) (by omega), pl.cX_eq 0 h1 h2,
      pl.cX_eq 1 h1 h2]
    exact pl.diag_le h1 h2 h3 (hδp _ _ (by omega) h2 (by omega) h1)
  floor s h := by rw [pl.cX_eq 1 h H_pos]; exact pl.base_floor h hδ
  eL0 := pl.wl_base (by linarith)
  eR0 := pl.wr_base (by linarith)
  wl r h hp := by rw [pl.cX_eq 0 W_posN h]; exact pl.wl_row h hp (by linarith)
  wr r h hp := by
    rw [pl.cX_eq 0 Wm1_lt h]; exact pl.wr_row (s := W S - 1) Wm1_add h hp (by linarith)
  aLw i h := by
    simp only [aX, dif_pos h, if_true]; exact pl.ancL_wall ⟨i, h⟩ (hδa i h).1
  aLu i h := by
    simp only [aX, dif_pos h, if_true]
    rw [pl.cX_eq 0 W_posN (up_lt ⟨i, h⟩), pl.cX_eq 1 W_posN (up_lt ⟨i, h⟩)]
    exact pl.ancL_up ⟨i, h⟩ (hδa i h).1
  aLl i h := by
    simp only [aX, dif_pos h, if_true]
    rw [pl.cX_eq 0 W_posN (lo_lt ⟨i, h⟩), pl.cX_eq 1 W_posN (lo_lt ⟨i, h⟩)]
    exact pl.ancL_lo ⟨i, h⟩ (hδa i h).1
  aRw i h := by
    simp only [aX, dif_pos h, Bool.false_eq_true, if_false]; exact pl.ancR_wall ⟨i, h⟩ (hδa i h).2
  aRu i h := by
    simp only [aX, dif_pos h, Bool.false_eq_true, if_false]
    rw [pl.cX_eq 0 Wm1_lt (up_lt ⟨i, h⟩), pl.cX_eq 1 Wm1_lt (up_lt ⟨i, h⟩)]
    exact pl.ancR_up ⟨i, h⟩ (hδa i h).2
  aRl i h := by
    simp only [aX, dif_pos h, Bool.false_eq_true, if_false]
    rw [pl.cX_eq 0 Wm1_lt (lo_lt ⟨i, h⟩), pl.cX_eq 1 Wm1_lt (lo_lt ⟨i, h⟩)]
    exact pl.ancR_lo ⟨i, h⟩ (hδa i h).2
  topl j h := by
    simp only [tX, dif_pos h]
    rw [pl.cX_eq 0 (tl_lt ⟨j, h⟩) Hm1_lt, pl.cX_eq 1 (tl_lt ⟨j, h⟩) Hm1_lt]
    exact pl.top_l ⟨j, h⟩ (by linarith)
  topr j h := by
    simp only [tX, dif_pos h]
    rw [pl.cX_eq 0 (tri_lt h) Hm1_lt, pl.cX_eq 1 (tri_lt h) Hm1_lt]
    exact pl.top_r ⟨j, h⟩ (by linarith)
  sX := pl.abs_cX hδ0 0
  sY := pl.abs_cX hδ0 1
  sl := pl.small _ _
  sr := pl.small _ _
  seL := pl.small _ _
  seR := pl.small _ _
  sxT := pl.abs_tX hδ0 0
  syT := pl.abs_tX hδ0 1

end Plc

end Hull.Cham.Lay
