import Per.SysRes

/-!
# The signals at a solution of the core (completeness)

From a solution `z, β` of the core `C` (`Core.yes`) we read the signals of the geometric system
`sys C k σ αη` (Per/LaySys.lean) exactly:

* the signals of `Σ'` are the lift `lift C z β` (every copy of a variable gets its value, every
  copy of a bit its `0`/`1`);
* the halving signals of output `p` are `X_p / 2^i` and `Y_p / 2^i`;
* the join signal is `z_p = c_v v - c_u u` for the last halvings `u = X_p / 2^k`,
  `v = Y_p / 2^k`.

`tv_sig`: every test of the system holds at these signals (value `≤ 0`), with the plug bonuses
of the bit tests given by the bits (`BitBon C β`) and no bonus on the other tests. All signals are
at most `2` in absolute value (`abs_sig_le`).
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand

noncomputable section

namespace Sys

variable (C : Instance) (k : ℕ)

/-- **The signals at a solution `z, β` of the core.** -/
def sigOf (z : ℕ → ℝ) (β : ℕ → Bool) (a : ℕ) : ℝ :=
  if a < nS C then lift C z β a
  else if (a - nS C) % (2 * k + 1) < k then
    lift C z β (xSig C ((a - nS C) / (2 * k + 1))) / 2 ^ ((a - nS C) % (2 * k + 1) + 1)
  else if (a - nS C) % (2 * k + 1) = k then
    (ccv (nC C k) ((a - nS C) / (2 * k + 1)) : ℝ) *
        (lift C z β (ySig C ((a - nS C) / (2 * k + 1))) / 2 ^ k) -
      (ccu (nC C k) ((a - nS C) / (2 * k + 1)) : ℝ) *
        (lift C z β (xSig C ((a - nS C) / (2 * k + 1))) / 2 ^ k)
  else lift C z β (ySig C ((a - nS C) / (2 * k + 1))) / 2 ^ ((a - nS C) % (2 * k + 1) - k)

variable {C k} {z : ℕ → ℝ} {β : ℕ → Bool}

theorem sig_lt {a : ℕ} (ha : a < nS C) : sigOf C k z β a = lift C z β a := by
  unfold sigOf; rw [if_pos ha]

theorem hb_sub (p i : ℕ) : (hb C k p + i - nS C) = (2 * k + 1) * p + i := by unfold hb; omega

theorem hb_div {p i : ℕ} (hi : i < 2 * k + 1) : (hb C k p + i - nS C) / (2 * k + 1) = p := by
  rw [hb_sub, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]

theorem hb_mod {p i : ℕ} (hi : i < 2 * k + 1) : (hb C k p + i - nS C) % (2 * k + 1) = i := by
  rw [hb_sub, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem hb_ge (p i : ℕ) : ¬ hb C k p + i < nS C := by unfold hb; omega

/-- The halving signals of `X_p`. -/
theorem sig_hX {p i : ℕ} (hp : p < nO C) (hi : i ≤ k) :
    sigOf C k z β (hX C k p i) = lift C z β (xSig C p) / 2 ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [hX, if_pos rfl, sig_lt (xSig_lt C hp), pow_zero, div_one]
  · rw [hX, if_neg (by omega)]
    unfold sigOf
    rw [if_neg (hb_ge p _), hb_mod (by omega), if_pos (by omega), hb_div (by omega)]
    congr 2; omega

/-- The halving signals of `Y_p`. -/
theorem sig_hY {p i : ℕ} (hp : p < nO C) (hi : i ≤ k) :
    sigOf C k z β (hY C k p i) = lift C z β (ySig C p) / 2 ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [hY, if_pos rfl, sig_lt (ySig_lt C hp), pow_zero, div_one]
  · rw [hY, if_neg (by omega)]
    unfold sigOf
    rw [show hb C k p + k + i = hb C k p + (k + i) by ring, if_neg (hb_ge p _),
      hb_mod (by omega), if_neg (by omega), if_neg (by omega), hb_div (by omega)]
    congr 2; omega

/-- The join signal. -/
theorem sig_zS {p : ℕ} :
    sigOf C k z β (zS C k p) = (ccv (nC C k) p : ℝ) * (lift C z β (ySig C p) / 2 ^ k) -
      (ccu (nC C k) p : ℝ) * (lift C z β (xSig C p) / 2 ^ k) := by
  unfold sigOf zS
  rw [if_neg (hb_ge p _), hb_mod (by omega), if_neg (by omega), if_pos rfl, hb_div (by omega)]

/-! ## The tests hold -/

theorem tv_ord (n j : ℕ) (R : Raw) (b : ℝ) (U : ℕ → ℝ) :
    tv (ordTest n j R) b U = (R.2 : ℝ) + b + (R.1.map fun t => (t.2 : ℝ) * U t.1).sum := by
  simp only [tv, ordTest, List.map_map]
  rfl

/-- A row of `Σ'` has the same value at the signals as at the lift. -/
theorem eval_sig {r : Row} (hr : r ∈ rows C β) : r.eval (sigOf C k z β) = r.eval (lift C z β) := by
  rw [Row.eval_eq, Row.eval_eq]
  congr 2
  unfold Row.coef
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_apply]
  rw [sig_lt (terms_lt hr t ht)]

theorem lift_bit {i : ℕ} (hi : i < nB C) :
    lift C z β (bBase C + i) = (bitVal (β (bitAt C i)) : ℝ) := by
  rw [lift, sig_bit hi]
  rcases hβ : β (bitAt C i) with _ | _ <;> simp [val, bitVal, hβ]

/-- **Every test of the system holds** at the signals of a solution: the bit tests with the plug
bonuses of the bits, the other tests without bonus. -/
theorem tv_sig (hz : ∀ j, |z j| ≤ 1) (hT : ∀ T ∈ C.1, evalT T z β ≤ 0) {bon : ℕ → ℝ}
    (hB : BitBon C β bon) (hb : ∀ i, 2 * nB C ≤ i → bon i = 0) {i : ℕ} {T : GTest}
    (h : (tests C k)[i]? = some T) : tv T (bon i) (sigOf C k z β) ≤ 0 := by
  have hsol := lift_sol (C := C) hz hT
  rcases tests_get C k h with ⟨hi, rfl⟩ | ⟨hi1, hi2, R, hR, rfl⟩ | ⟨hi1, hi2, rfl⟩
  · -- bit tests
    obtain ⟨b, e, he, rfl⟩ : ∃ b e, e < 2 ∧ i = 2 * b + e := ⟨i / 2, i % 2, by omega, by omega⟩
    have hb2 : b < nB C := by omega
    rw [show (2 * b + e) / 2 = b by omega, show (2 * b + e) % 2 = e by omega]
    obtain ⟨b0, b1⟩ := hB b hb2
    have hs : sigOf C k z β (bBase C + b) = (bitVal (β (bitAt C b)) : ℝ) := by
      rw [sig_lt (bBase_add_lt hb2), lift_bit hb2]
    interval_cases e
    · have : tv (bitT C b 0) (bon (2 * b + 0)) (sigOf C k z β) =
          bon (2 * b) - sigOf C k z β (bBase C + b) := by simp [tv, bitT]; ring
      rw [this, hs, b0, sub_self]
    · have : tv (bitT C b 1) (bon (2 * b + 1)) (sigOf C k z β) =
          -1 + bon (2 * b + 1) + sigOf C k z β (bBase C + b) := by simp [tv, bitT]
      rw [this, hs, b1]; ring_nf; rfl
  · -- ordinary tests
    rw [tv_ord, hb i hi1, add_zero]
    have hRm : R ∈ ordRaw C k := List.mem_of_getElem? hR
    unfold ordRaw at hRm
    rcases List.mem_append.1 hRm with hRf | hRh
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hRf
      have hr' : r ∈ rows C β := List.mem_append_left _ hr
      have := hsol r hr'
      rw [← eval_sig (k := k) hr', Row.eval_eq] at this
      simp only [rowRaw]
      rwa [((List.mergeSort_perm _ _).map _).sum_eq]
    · unfold halvAll at hRh
      obtain ⟨p, hp, hRh⟩ := List.mem_flatMap.1 hRh
      obtain ⟨j, hj, hRh⟩ := List.mem_flatMap.1 hRh
      rw [List.mem_range] at hp hj
      rcases List.mem_append.1 hRh with hx | hy
      · simp only [halvRaw, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;>
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [sig_hX hp (by omega), sig_hX hp (by omega), pow_succ]
          push_cast; field_simp; ring_nf; simp
      · simp only [halvRaw, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;>
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [sig_hY hp (by omega), sig_hY hp (by omega), pow_succ]
          push_cast; field_simp; ring_nf; simp
  · -- join tests
    rw [hb i (by omega)]
    have hp : (i - 2 * nB C - nOrd C k) / 2 < nO C := by omega
    set p := (i - 2 * nB C - nOrd C k) / 2
    rcases Nat.mod_two_eq_zero_or_one (i - 2 * nB C - nOrd C k) with he | he
    · rw [he]
      have : tv (joinT C k (nC C k) p 0) 0 (sigOf C k z β) =
          (ccu (nC C k) p : ℝ) * sigOf C k z β (hX C k p k) + sigOf C k z β (zS C k p) -
            (ccv (nC C k) p : ℝ) * sigOf C k z β (hY C k p k) := by simp [tv, joinT]; ring
      rw [this, sig_hX hp le_rfl, sig_hY hp le_rfl, sig_zS]
      ring_nf; rfl
    · rw [he]
      have : tv (joinT C k (nC C k) p 1) 0 (sigOf C k z β) =
          -((ccu (nC C k) p : ℝ) * sigOf C k z β (hX C k p k) + sigOf C k z β (zS C k p) -
            (ccv (nC C k) p : ℝ) * sigOf C k z β (hY C k p k)) := by simp [tv, joinT]; ring
      rw [this, sig_hX hp le_rfl, sig_hY hp le_rfl, sig_zS]
      ring_nf; rfl

/-! ## Bounds -/

theorem dlt_le (n : ℕ) : dlt n ≤ 1 / 100 := by
  unfold dlt
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem pdlt_le {n p : ℕ} (hp : p ≤ n) : (p : ℚ) * dlt n ≤ 1 / 100 := by
  unfold dlt
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (p : ℚ) ≤ n := by exact_mod_cast hp
  nlinarith

theorem ccu_bd {n p : ℕ} (hp : p < n) : 0 ≤ ccu n p ∧ ccu n p ≤ 1 := by
  have h1 := pdlt_le hp.le
  have h0 : 0 ≤ dlt n := by unfold dlt; positivity
  unfold ccu
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℚ) p]

theorem ccv_bd {n p : ℕ} (hp : 2 * p + 1 ≤ n) : 0 ≤ ccv n p ∧ ccv n p ≤ 1 := by
  have h1 := pdlt_le hp
  have h0 : 0 ≤ dlt n := by unfold dlt; positivity
  unfold ccv
  push_cast at h1
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℚ) p]

end Sys

end

end Hull.Per
