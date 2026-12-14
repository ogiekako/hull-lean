import Cham.Ineqs

/-!
# Reading the signals (`sec:pay`, first paragraph)

Put `U = |l| + |r'|`, `Z = Y(0, H-1) + Y(W-1, H-1)` and `B = U + α Z`. Read the signal `u_a` from the
first column of the lower row of the pair `(3a + 2, 3a + 3)`. The anchors and the monotone rows give
that every cell's horizontal displacement differs from its ideal value `u_a`, `-u_a` or `0` by at
most `2B`.
-/

namespace Hull.Cham.Lay

open Sig

variable {S : Sys} {n : ℕ}

theorem floor_post (hW : WF S n) {s : ℕ} (h : s % 12 = 0) : floor S s = (0, 0) := by
  unfold floor
  simp only [h]
  rcases hb : (blocks S)[s / 12]? with _ | b
  · rfl
  · rcases b with l | ⟨r, t, σ⟩ | ⟨r, t, σ⟩
    · obtain ⟨-, hl⟩ := blocks_lin hb
      have := hW.len l hl
      simp only
      rw [if_neg (by omega), if_neg (by omega)]
    · simp
    · simp

theorem fl_post (hW : WF S n) {τ : ℚ} {s : ℕ} (h : s % 12 = 0) : fl S τ s = 0 := by
  unfold fl; rw [floor_post hW h]; ring

theorem Wm1_mod : (W S - 1) % 12 = 0 := by unfold W; omega

/-- The ideal horizontal displacement of row `r` for the signals `u`. -/
noncomputable def xs (n : ℕ) (u : ℕ → ℝ) (r : ℕ) : ℝ :=
  if paired n r then (if r % 3 = 2 then u (r / 3) else -u (r / 3 - 1)) else 0

theorem xs_lo {u : ℕ → ℝ} {a : ℕ} (ha : a < n) : xs n u (3 * a + 2) = u a := by
  unfold xs; rw [if_pos (by unfold paired; omega), if_pos (by omega)]; congr 1; omega

theorem xs_hi {u : ℕ → ℝ} {a : ℕ} (ha : a < n) : xs n u (3 * a + 3) = -u a := by
  unfold xs; rw [if_pos (by unfold paired; omega), if_neg (by omega)]; congr 2; omega

theorem xs_un {u : ℕ → ℝ} {r : ℕ} (h : ¬ paired n r) : xs n u r = 0 := by
  unfold xs; rw [if_neg h]

variable {τ : ℚ} {δ : ℝ}

namespace Ineqs

variable (I : Ineqs S n τ δ)

def U : ℝ := |I.l| + |I.rr|

def Z : ℝ := I.Y 0 (H n - 1) + I.Y (W S - 1) (H n - 1)

def B : ℝ := I.U + (alpha S : ℝ) * I.Z

/-- The signals read from the first column. -/
def u (a : ℕ) : ℝ := I.X 0 (3 * a + 2)

theorem row_mono {s s' r : ℕ} (hs : s ≤ s') (hs' : s' < W S) (hr : r < H n) : I.X s r ≤ I.X s' r := by
  induction s', hs using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (I.row k r hs' hr)

theorem col_mono {s r r' : ℕ} (hr : r ≤ r') (hs : s < W S) (hr' : r' < H n) : I.Y s r ≤ I.Y s r' := by
  induction r', hr using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (I.col s k hs hr')

variable {I}

theorem Y_edge (hW : WF S n) {s r : ℕ} (hs : s % 12 = 0) (hsW : s < W S) (hr : r < H n) :
    0 ≤ I.Y s r ∧ I.Y s r ≤ I.Y s (H n - 1) := by
  have h0 := I.floor s hsW
  rw [fl_post hW hs] at h0
  push_cast at h0
  exact ⟨h0.trans (I.col_mono (Nat.zero_le _) hsW hr), I.col_mono (by omega) hsW (by omega)⟩

theorem Z_nonneg (hW : WF S n) : 0 ≤ I.Z := by
  have h1 := (Y_edge (I := I) hW (s := 0) (r := H n - 1) (by norm_num) W_posN Hm1_lt).1
  have h2 := (Y_edge (I := I) hW (s := W S - 1) (r := H n - 1) Wm1_mod Wm1_lt Hm1_lt).1
  unfold Z; linarith

theorem B_ge_U (hW : WF S n) : I.U ≤ I.B := by
  have := Z_nonneg (I := I) hW
  have hα : (0 : ℝ) ≤ alpha S := by exact_mod_cast (alpha_pos (S := S)).le
  unfold B; nlinarith

theorem U_nonneg : 0 ≤ I.U := by unfold U; positivity

/-- **Reading**: every horizontal displacement is within `2B` of its ideal value. -/
theorem read (hW : WF S n) {s r : ℕ} (hs : s < W S) (hr : r < H n) :
    |I.X s r - xs n I.u r| ≤ 2 * I.B := by
  have hBU := B_ge_U (I := I) hW
  have hZ := Z_nonneg (I := I) hW
  have hα : (0 : ℝ) ≤ alpha S := by exact_mod_cast (alpha_pos (S := S)).le
  have hl := le_abs_self I.l
  have hl' := neg_abs_le I.l
  have hrr := le_abs_self I.rr
  have hrr' := neg_abs_le I.rr
  have hB : I.B = |I.l| + |I.rr| + (alpha S : ℝ) * I.Z := rfl
  have hαZ : 0 ≤ (alpha S : ℝ) * I.Z := mul_nonneg hα hZ
  by_cases hp : paired n r
  · -- the pair of `r`
    obtain ⟨a, ha, hra⟩ : ∃ a, a < n ∧ (r = 3 * a + 2 ∨ r = 3 * a + 3) := by
      unfold paired at hp
      rcases Nat.lt_or_ge (r % 3) 1 with h | h
      · exact ⟨r / 3 - 1, by omega, Or.inr (by omega)⟩
      · exact ⟨r / 3, by omega, Or.inl (by omega)⟩
    have h2 : 3 * a + 2 < H n := by unfold H; omega
    have h3 : 3 * a + 3 < H n := by unfold H; omega
    -- the four corners of the pair
    have hA := I.row_mono (r := 3 * a + 2) (Nat.zero_le s) hs h2
    have hA' := I.row_mono (r := 3 * a + 2) (show s ≤ W S - 1 by omega) Wm1_lt h2
    have hB0 := I.row_mono (r := 3 * a + 3) (Nat.zero_le s) hs h3
    have hB1 := I.row_mono (r := 3 * a + 3) (show s ≤ W S - 1 by omega) Wm1_lt h3
    have hAA := I.row_mono (r := 3 * a + 2) (Nat.zero_le (W S - 1)) Wm1_lt h2
    have hBB := I.row_mono (r := 3 * a + 3) (Nat.zero_le (W S - 1)) Wm1_lt h3
    -- the vertical displacements of the end columns
    obtain ⟨y02, y02'⟩ := Y_edge (I := I) hW (s := 0) (by norm_num) W_posN h2
    obtain ⟨y03, y03'⟩ := Y_edge (I := I) hW (s := 0) (by norm_num) W_posN h3
    obtain ⟨yW2, yW2'⟩ := Y_edge (I := I) hW (s := W S - 1) Wm1_mod Wm1_lt h2
    obtain ⟨yW3, yW3'⟩ := Y_edge (I := I) hW (s := W S - 1) Wm1_mod Wm1_lt h3
    have c0 := I.col_mono (s := 0) (show 3 * a + 2 ≤ 3 * a + 3 by omega) W_posN h3
    have cW := I.col_mono (s := W S - 1) (show 3 * a + 2 ≤ 3 * a + 3 by omega) Wm1_lt h3
    have hZd : I.Z = I.Y 0 (H n - 1) + I.Y (W S - 1) (H n - 1) := rfl
    -- the anchors
    have aL1 := aL_mem hW ha
    have aR1 := aR_mem hW ha
    have hαL : (aL S n a : ℝ) ≤ alpha S := by exact_mod_cast (by linarith : aL S n a ≤ alpha S)
    have hαR : (aR S n a : ℝ) ≤ alpha S := by exact_mod_cast (by linarith : aR S n a ≤ alpha S)
    have hL0 : (0 : ℝ) ≤ aL S n a := by exact_mod_cast (aL_pos hW ha).le
    have hR0 : (0 : ℝ) ≤ aR S n a := by exact_mod_cast (aR_pos hW ha).le
    have k1 : (aL S n a : ℝ) * (I.Y 0 (3 * a + 3) - I.Y 0 (3 * a + 2)) ≤ alpha S * I.Z :=
      mul_le_mul hαL (by linarith) (by linarith) hα
    have k2 : (aR S n a : ℝ) * (I.Y (W S - 1) (3 * a + 3) - I.Y (W S - 1) (3 * a + 2)) ≤
        alpha S * I.Z := mul_le_mul hαR (by linarith) (by linarith) hα
    have e1 := I.aLu a ha
    have e2 := I.aLl a ha
    have e3 := I.aLw a ha
    have e4 := I.aRu a ha
    have e5 := I.aRl a ha
    have e6 := I.aRw a ha
    have hu : I.u a = I.X 0 (3 * a + 2) := rfl
    -- the sums of the two rows at both ends
    have lo : 2 * I.l - alpha S * I.Z ≤ I.X 0 (3 * a + 2) + I.X 0 (3 * a + 3) := by
      nlinarith
    have hi : I.X (W S - 1) (3 * a + 2) + I.X (W S - 1) (3 * a + 3) ≤ 2 * I.rr + alpha S * I.Z := by
      nlinarith
    rcases hra with rfl | rfl
    · rw [xs_lo ha, abs_le]; constructor <;> linarith
    · rw [xs_hi ha, abs_le]; constructor <;> linarith
  · rw [xs_un hp]
    have h1 := I.wl r hr hp
    have h2 := I.wr r hr hp
    have h3 := I.row_mono (r := r) (Nat.zero_le s) hs hr
    have h4 := I.row_mono (r := r) (show s ≤ W S - 1 by omega) Wm1_lt hr
    rw [sub_zero, abs_le]; constructor <;> linarith

end Ineqs

end Hull.Cham.Lay
