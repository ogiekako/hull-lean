import Per.PathVal

/-!
# The path values at the four columns of a cut

Cut `p` of the layout of a core instance occupies the columns `c - 1, c, c + 1, c + 2` of its block
(`c = ctr p`), with the designated steps `(3u + 2, c - 1)`, `(3u + 3, c)`, `(3z + 3, c + 1)` and
`(3v + 2, c + 2)` on its signals `u < z < v` (the last halving signals of `X_p`, `Y_p` and the join
signal). Climbing them from the starting column `c - 2` (`PathVal.climb`) bounds the ideal path
values at the tops of the four columns by the floor of `c - 2` plus the partial sums of
`t₁ = -k₁ S_u`, `t₂ - t₁ = 2 val(c₁) S_u`, `S_z`, `-k₄ S_v`, where `S_a = U_a / α_a` (`cut_val`); in
particular the second partial sum is `c_u S_u` (`ccu`).
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand PIneqs

noncomputable section

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {P : LPar}

/-- The designated steps of cut `p`. -/
theorem stepInfo_cut {p : ℕ} (hp : p < nO C) {r s : ℕ}
    (hs : GSys.ctr p - 1 ≤ s ∧ s ≤ GSys.ctr p + 2) :
    (sys C k σ αη).stepInfo r s =
      GSys.cutInfo ⟨hX C k p k, zS C k p, hY C k p k⟩ p (GSys.ctr p) r s := by
  have hcl : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  have hj : (s - 1) / 12 = p := by unfold GSys.ctr at hs; omega
  have hget : (sys C k σ αη).cuts[p]? = some ⟨hX C k p k, zS C k p, hY C k p k⟩ := by
    change (cuts C k)[p]? = _
    simp [cuts, hp]
  unfold GSys.stepInfo
  rw [if_neg (by unfold GSys.ctr at hs; omega), hj, if_pos (by rw [hcl]; exact hp), hget]

/-- The rows below the designated steps of a cut. -/
def cutRw (u z v : ℕ) (l : ℕ) : ℕ :=
  if l = 0 then 3 * u + 1 else if l = 1 then 3 * u + 2 else if l = 2 then 3 * z + 2 else 3 * v + 1

/-- **The path values at the four columns of a cut.** -/
theorem cut_val (h : SysPar C k σ αη P) {p : ℕ} (hp : p < nO C) (U fl : ℕ → ℝ) :
    let u := hX C k p k
    let z := zS C k p
    let v := hY C k p k
    let S := fun a : ℕ => U a / ((1 / 4 + αη * a : ℚ) : ℝ)
    let V := Vp ((sys C k σ αη).play P) (nSig C k) U fl (P.N - 1)
    fl (GSys.ctr p - 2) - (ck1 (nC C k) p : ℝ) * S u ≤ V (GSys.ctr p - 1) ∧
      fl (GSys.ctr p - 2) + (ccu (nC C k) p : ℝ) * S u ≤ V (GSys.ctr p) ∧
      fl (GSys.ctr p - 2) + (ccu (nC C k) p : ℝ) * S u + S z ≤ V (GSys.ctr p + 1) ∧
      fl (GSys.ctr p - 2) + (ccu (nC C k) p : ℝ) * S u + S z - (ck4 (nC C k) p : ℝ) * S v ≤
        V (GSys.ctr p + 2) := by
  intro u z v S V
  have hk := h.hk
  have hu := hX_lt C k hp (le_refl k)
  have hz := zS_lt C k hp
  have hv := hY_lt C k hp (le_refl k)
  have a1 : u < z := by
    show hX C k p k < zS C k p
    rw [hX_k C hk]; unfold zS; omega
  have a2 : z < v := by
    show zS C k p < hY C k p k
    rw [hY_k C hk]; unfold zS; omega
  have hrows := h.rows
  have hc : 2 ≤ GSys.ctr p := by unfold GSys.ctr; omega
  set rw := cutRw u z v with hrw
  have hinc : ∀ l, l + 1 < 4 → rw l < rw (l + 1) := by
    intro l hl
    have : l < 3 := by omega
    simp only [hrw, cutRw]
    interval_cases l <;> simp <;> omega
  -- the designated junctions
  have hsi : ∀ l < 4, (sys C k σ αη).stepInfo (rw l + 1) (GSys.ctr p - 2 + l + 1) =
      some (if l = 0 then (u, .c2 p) else if l = 1 then (u, .c1 p) else if l = 2 then (z, .cz)
        else (v, .c4 p)) := by
    intro l hl
    rw [stepInfo_cut hp (by omega)]
    simp only [hrw, cutRw]
    unfold GSys.cutInfo
    have hc' : GSys.ctr p = 12 * p + 6 := rfl
    interval_cases l <;> simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
      one_ne_zero]
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hd : ∀ l < 4, ((sys C k σ αη).play P).des (rw l + 1) (GSys.ctr p - 2 + l + 1) = true := by
    intro l hl
    simp [GSys.play, GSys.stepAt, hsi l hl]
  have hlam : ∀ l < 4, (((sys C k σ αη).play P).lam (rw l + 1) (GSys.ctr p - 2 + l + 1) : ℝ) =
      (((if l = 0 then (TCode.c2 p).val (nC C k) / (1 / 4 + αη * u)
        else if l = 1 then (TCode.c1 p).val (nC C k) / (1 / 4 + αη * u)
        else if l = 2 then TCode.cz.val (nC C k) / (1 / 4 + αη * z)
        else (TCode.c4 p).val (nC C k) / (1 / 4 + αη * v)) : ℚ) : ℝ) := by
    intro l hl
    rw [GSys.play_lam_some P (hsi l hl)]
    interval_cases l <;> rfl
  have hcl := fun n (hn : n ≤ 4) => PathVal.climb (L := (sys C k σ αη).play P) (nS := nSig C k)
    (U := U) (fl := fl) (GSys.ctr p - 2) rw 4 hinc n hn (fun l hl => hd l (by omega)) (P.N - 1)
    (by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact Or.inl h0
      · right
        have : rw (n - 1) ≤ 3 * v + 1 := by
          simp only [hrw, cutRw]; split_ifs <;> omega
        have hN : P.N = 12 * P.m + 6 := rfl
        omega)
  -- the ideal horizontal values
  have x1 : xs (nSig C k) U (3 * u + 1) = 0 := xs_un (by omega)
  have x2 : xs (nSig C k) U (3 * u + 2) = U u := xs_lo hu
  have x3 : xs (nSig C k) U (3 * u + 3) = -U u := xs_hi hu
  have x4 : xs (nSig C k) U (3 * z + 2) = U z := xs_lo hz
  have x5 : xs (nSig C k) U (3 * z + 3) = -U z := xs_hi hz
  have x6 : xs (nSig C k) U (3 * v + 1) = 0 := xs_un (by omega)
  have x7 : xs (nSig C k) U (3 * v + 2) = U v := xs_lo hv
  have hα : ∀ a : ℕ, ((1 / 4 + αη * a : ℚ) : ℝ) ≠ 0 := fun a => by
    have := h.αη0.le; positivity
  have e1 := hcl 1 (by omega)
  have e2 := hcl 2 (by omega)
  have e3 := hcl 3 (by omega)
  have e4 := hcl 4 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at e1 e2 e3 e4
  rw [hlam 0 (by omega)] at e1 e2 e3 e4
  rw [hlam 1 (by omega)] at e2 e3 e4
  rw [hlam 2 (by omega)] at e3 e4
  rw [hlam 3 (by omega)] at e4
  simp only [hrw, cutRw, if_true, if_false, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (3 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega,
    show (3 : ℕ) ≠ 2 by omega, show 3 * u + 1 + 1 = 3 * u + 2 by omega,
    show 3 * u + 2 + 1 = 3 * u + 3 by omega, show 3 * z + 2 + 1 = 3 * z + 3 by omega,
    show 3 * v + 1 + 1 = 3 * v + 2 by omega, x1, x2, x3, x4, x5, x6, x7] at e1 e2 e3 e4
  rw [show GSys.ctr p - 2 + 1 = GSys.ctr p - 1 by omega] at e1
  rw [show GSys.ctr p - 2 + 2 = GSys.ctr p by omega] at e2
  rw [show GSys.ctr p - 2 + 3 = GSys.ctr p + 1 by omega] at e3
  rw [show GSys.ctr p - 2 + 4 = GSys.ctr p + 2 by omega] at e4
  have k1 : (ck1 (nC C k) p : ℝ) = ((TCode.c2 p).val (nC C k) : ℚ) := rfl
  have k4 : (ck4 (nC C k) p : ℝ) = ((TCode.c4 p).val (nC C k) : ℚ) := rfl
  have cu : (ccu (nC C k) p : ℝ) =
      2 * (((TCode.c1 p).val (nC C k) : ℚ) : ℝ) - (((TCode.c2 p).val (nC C k) : ℚ) : ℝ) := by
    simp only [ccu, TCode.val]; push_cast; ring
  have cz : ((TCode.cz.val (nC C k) : ℚ) : ℝ) = 1 / 2 := by simp [TCode.val]
  simp only [S, V]
  refine ⟨le_trans (le_of_eq ?_) e1, le_trans (le_of_eq ?_) e2, le_trans (le_of_eq ?_) e3,
    le_trans (le_of_eq ?_) e4⟩
  · rw [k1]; push_cast; ring
  · rw [cu]; push_cast; ring
  · rw [cu]; push_cast at cz ⊢; rw [cz]; ring
  · rw [cu, k4]; push_cast at cz ⊢; rw [cz]; ring

end Sys

end

end Hull.Per
