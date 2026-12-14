import Cham.Read

/-!
# Vertical paths

The ideal path value `Vp r s` of the cell `(s, r)` for the signals `u` starts at the floor of the
column and is raised at every designated junction `(r, s)` to the value of the lower-left cell plus
`λ` times the lower-minus-upper ideal horizontal difference. Every actual vertical displacement is
at least its ideal path value minus `(s mod 12) · 76 B`: designated junctions only occur at local
columns `1, …, 8` of a block, and each one costs `2 · 19 · 2B`.
-/

namespace Hull.Cham.Lay

open Sig

variable {S : Sys} {n : ℕ}

/-- The ideal path values, row by row. -/
noncomputable def Vp (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, s => fl S τ s
  | r + 1, s =>
    if (step S (r + 1) s).isSome then
      max (Vp S n τ u r s) (Vp S n τ u r (s - 1) +
        (lamt S n τ (r + 1) s : ℝ) * (xs n u r - xs n u (r + 1)))
    else Vp S n τ u r s

theorem linStep_q {ts : List (ℕ × ℚ)} {q r : ℕ} (h : (linStep ts q r).isSome) : q ≤ 6 := by
  unfold linStep at h
  split_ifs at h with h1
  · exact h1.2
  · simp at h

theorem pStep_q {j rs ts : ℕ} {σ : Bool} {q r : ℕ} (h : (pStep S j rs ts σ q r).isSome) :
    q ≤ 8 := by
  unfold pStep at h
  simp only at h
  split_ifs at h <;> first | omega | simp at h

theorem bStep_q {ts : ℕ} {σ : Bool} {q r : ℕ} (h : (bStep ts σ q r).isSome) : q ≤ 8 := by
  unfold bStep at h
  split_ifs at h <;> first | omega | simp at h

/-- Designated junctions are at local columns `1, …, 8`. -/
theorem step_mod {r s : ℕ} (h : (step S r s).isSome) : 1 ≤ s % 12 ∧ s % 12 ≤ 8 := by
  unfold step at h
  split_ifs at h with h0
  · simp at h
  · simp only at h
    have hq : 1 ≤ s - 12 * ((s - 1) / 12) ∧ s - 12 * ((s - 1) / 12) ≤ 12 := by omega
    have key : s - 12 * ((s - 1) / 12) ≤ 8 := by
      revert h
      rcases (blocks S)[(s - 1) / 12]? with _ | b
      · simp
      · rcases b with l | ⟨rs, ts, σ⟩ | ⟨rs, ts, σ⟩
        · intro h; exact (linStep_q h).trans (by norm_num)
        · intro h; exact pStep_q h
        · intro h; exact bStep_q h
    omega

variable {τ : ℚ} {δ : ℝ}

namespace Ineqs

variable {I : Ineqs S n τ δ}

/-- The error of the path bound in column `s`. -/
noncomputable def pe (I : Ineqs S n τ δ) (s : ℕ) : ℝ := (s % 12 : ℕ) * (76 * I.B)

/-- **Paths**: `Y ≥ Vp - (s mod 12) · 76 B`. -/
theorem path (hW : WF S n) (hs : Sm S τ τ) {r : ℕ} (hr : r < H n) {s : ℕ} (hsW : s < W S) :
    Vp S n τ I.u r s - I.pe s ≤ I.Y s r := by
  have hB0 : 0 ≤ I.B := U_nonneg.trans (B_ge_U hW)
  have hpe : ∀ s, 0 ≤ I.pe s := fun s => mul_nonneg (by positivity) (by positivity)
  induction r generalizing s with
  | zero =>
    have := I.floor s hsW
    simp only [Vp]
    linarith [hpe s]
  | succ r ih =>
    have hY := I.col s r hsW hr
    have h1 := ih (by omega) hsW
    simp only [Vp]
    split_ifs with hst
    · have hm := step_mod hst
      have hs1 : 1 ≤ s := by omega
      have h2 := ih (by omega) (s := s - 1) (by omega)
      have hd := I.diag (s - 1) r (by omega) hr (by rwa [Nat.sub_add_cancel hs1])
      rw [Nat.sub_add_cancel hs1] at hd
      obtain ⟨lb1, lb2⟩ := lamt_bd hW hs (r := r + 1) (s := s) (by omega) hr hs1 hsW
      have hl1 : (1 / 5 : ℝ) ≤ lamt S n τ (r + 1) s := by
        have := (Rat.cast_le (K := ℝ)).2 lb1; push_cast at this; exact this
      have hl2 : (lamt S n τ (r + 1) s : ℝ) ≤ 19 := by exact_mod_cast lb2
      have x1 := abs_le.1 (I.read hW (s := s - 1) (r := r) (by omega) (by omega))
      have x2 := abs_le.1 (I.read hW (s := s) (r := r + 1) hsW hr)
      have hpe1 : I.pe s = I.pe (s - 1) + 76 * I.B := by
        unfold pe
        rw [show s % 12 = (s - 1) % 12 + 1 by omega]
        push_cast; ring
      generalize (lamt S n τ (r + 1) s : ℝ) = lam at hl1 hl2 hd
      have e1 : lam * (I.X (s - 1) r - xs n I.u r) ≥ -(lam * (2 * I.B)) := by nlinarith
      have e2 : lam * (I.X s (r + 1) - xs n I.u (r + 1)) ≤ lam * (2 * I.B) := by nlinarith
      have e3 : lam * (2 * I.B) ≤ 19 * (2 * I.B) := by nlinarith
      rw [sub_le_iff_le_add, max_le_iff]
      constructor
      · linarith [hpe s, hpe (s - 1)]
      · linarith
    · linarith

end Ineqs

end Hull.Cham.Lay
