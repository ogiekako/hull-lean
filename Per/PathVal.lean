import Per.LayOut

/-!
# The path values at the test tips

The path lemma (`PIneqs.path`) bounds the lift of a cell from below by the ideal path value
`Vp`. Here `Vp` is evaluated along the designated junctions of a test: if the junctions
`(r_l, s₀ + l + 1)` (`l < n`) are designated with strictly increasing rows, then the value at the
top of column `s₀ + n` is at least the floor of column `s₀` plus the sum of the steps
`λ (xs (r_l - 1) - xs r_l)` (`climb`).

For the layout of a core instance every step of a test `T` equals `γ_T c U_a / α_a`, where `c` is
the coefficient of the term and `U_a` the read displacement of the lower row of signal `a`
(`step_val`); so the top of the center column of the block of `T` is at least the floor of the
starting column plus `γ_T ∑ c U_a / α_a` (`tip_val`).
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand PIneqs

noncomputable section

namespace PathVal

variable {L : PLay} {nS : ℕ} {U : ℕ → ℝ} {fl : ℕ → ℝ}

theorem Vp_succ (r s : ℕ) : Vp L nS U fl r s ≤ Vp L nS U fl (r + 1) s := by
  simp only [Vp]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem Vp_mono {r r' : ℕ} (h : r ≤ r') (s : ℕ) : Vp L nS U fl r s ≤ Vp L nS U fl r' s := by
  induction r', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (Vp_succ k s)

theorem fl_le_Vp (r s : ℕ) : fl s ≤ Vp L nS U fl r s :=
  (show fl s ≤ Vp L nS U fl 0 s from le_rfl).trans (Vp_mono (Nat.zero_le r) s)

theorem Vp_step {r s : ℕ} (hd : L.des (r + 1) s = true) :
    Vp L nS U fl r (s - 1) + (L.lam (r + 1) s : ℝ) * (xs nS U r - xs nS U (r + 1)) ≤
      Vp L nS U fl (r + 1) s := by
  simp only [Vp, hd, if_true]
  exact le_max_right _ _

/-- **Climbing a test.** Designated junctions `(rw l + 1, s₀ + l + 1)` for `l < n`, with
increasing rows, raise the path value of column `s₀ + n` above every row `≥ rw (n - 1) + 1` by the
sum of their steps. -/
theorem climb (s₀ : ℕ) (rw : ℕ → ℕ) (n₀ : ℕ) (hinc : ∀ l, l + 1 < n₀ → rw l < rw (l + 1)) :
    ∀ n, n ≤ n₀ → (∀ l < n, L.des (rw l + 1) (s₀ + l + 1) = true) → ∀ r,
      (n = 0 ∨ rw (n - 1) + 1 ≤ r) →
      fl s₀ + ∑ l ∈ Finset.range n,
        (L.lam (rw l + 1) (s₀ + l + 1) : ℝ) * (xs nS U (rw l) - xs nS U (rw l + 1)) ≤
        Vp L nS U fl r (s₀ + n)
  | 0, _, _, r, _ => by simpa using fl_le_Vp r s₀
  | n + 1, hn, hd, r, hr => by
    have hr' : rw n + 1 ≤ r := by
      rcases hr with h | h
      · omega
      · simpa using h
    have ih := climb s₀ rw n₀ hinc n (by omega) (fun l hl => hd l (by omega)) (rw n)
      (by
        rcases n with _ | n
        · exact Or.inl rfl
        · right; have := hinc n (by omega); simp only [Nat.add_sub_cancel]; omega)
    have hs := Vp_step (L := L) (nS := nS) (U := U) (fl := fl) (r := rw n) (s := s₀ + n + 1)
      (hd n (by omega))
    rw [show s₀ + n + 1 - 1 = s₀ + n by omega] at hs
    rw [Finset.sum_range_succ, show s₀ + (n + 1) = s₀ + n + 1 by omega]
    exact (by linarith : _ ≤ Vp L nS U fl (rw n + 1) (s₀ + n + 1)).trans (Vp_mono hr' _)

end PathVal

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {P : LPar}

theorem kap_of_pos {c : ℚ} (h : 0 < c) : GSys.kap c = c / 2 := by
  unfold GSys.kap; rw [if_neg (not_lt.2 h.le)]

theorem kap_of_neg {c : ℚ} (h : c < 0) : GSys.kap c = -c := by
  unfold GSys.kap; rw [if_pos h]

/-- The terms of a test: increasing signals, and code values `γ κ(c)`. -/
def TermV (n : ℕ) (T : GTest) : Prop :=
  T.terms.Pairwise (fun x y => x.1 < y.1) ∧ ∀ t ∈ T.terms, t.2.2.val n = T.γ * GSys.kap t.2.1

theorem ecode_val {κ : ℚ} (h : K4 κ) (j n : ℕ) :
    (TCode.ord (ecode κ) j).val n = 16 * (1 + (j : ℚ) / (2 * (n + 1))) * κ := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [ecode, TCode.val] <;> norm_num <;> ring

set_option linter.unusedSimpArgs false in
theorem tests_termV (hk : 1 ≤ k) (hC : WF C) {i : ℕ} {T : GTest} (h : (tests C k)[i]? = some T) :
    TermV (nC C k) T := by
  rcases tests_get C k h with ⟨-, rfl⟩ | ⟨-, -, R, hR, rfl⟩ | ⟨-, -, rfl⟩
  · unfold bitT
    split_ifs <;> refine ⟨by simp, ?_⟩ <;> simp [TCode.val, GSys.kap] <;> (try norm_num)
  · have hok := ordRaw_ok k hC (List.mem_of_getElem? hR)
    refine ⟨?_, ?_⟩
    · simp only [ordTest, List.pairwise_map]
      exact hok.sorted
    · intro t ht
      simp only [ordTest, List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      simp only [ordTest, γo]
      rw [ecode_val (hok.kap t' ht')]
  · set q := (i - 2 * nB C - nOrd C k) / 2
    have hp := hX_k C hk q
    have hq := hY_k C hk q
    have a1 : hX C k q k < zS C k q := by rw [hp]; unfold zS; omega
    have a2 : zS C k q < hY C k q k := by rw [hq]; unfold zS; omega
    have hu : (0 : ℚ) < ccu (nC C k) q := by
      unfold ccu; have := TCode.dlt_pos (nC C k); positivity
    have hv : (0 : ℚ) < ccv (nC C k) q := by
      unfold ccv; have := TCode.dlt_pos (nC C k); positivity
    unfold joinT
    split_ifs
    · refine ⟨?_, ?_⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨a1, a1.trans a2⟩, a2, fun _ h => h.elim⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [kap_of_pos hu]; simp only [TCode.val, ccu]; push_cast; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]; ring
        · rw [kap_of_pos one_pos]; simp [TCode.val]; norm_num
        · rw [kap_of_neg (neg_lt_zero.2 hv)]; simp only [TCode.val, ccv]; push_cast; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]; ring
    · refine ⟨?_, ?_⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true]
        exact ⟨⟨a1, a1.trans a2⟩, a2, fun _ h => h.elim⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [kap_of_neg (neg_lt_zero.2 hu)]; simp only [TCode.val, ccu]; push_cast; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]; ring
        · rw [kap_of_neg (by norm_num : (-1 : ℚ) < 0)]; simp [TCode.val]; norm_num
        · rw [kap_of_pos hv]; simp only [TCode.val, ccv]; push_cast; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]; ring

/-- The default term. -/
def t0 : ℕ × ℚ × TCode := (0, 0, .cz)

theorem stepInfo_test (h : SysPar C k σ αη P) {i : ℕ} {T : GTest} (hT : (tests C k)[i]? = some T)
    {l : ℕ} (hl : l < T.terms.length) :
    (sys C k σ αη).stepInfo (GSys.stepRow (T.terms.getD l t0).1 (T.terms.getD l t0).2.1)
      (GSys.ctr (nO C + i) - T.terms.length + l + 1) =
      some ((T.terms.getD l t0).1, (T.terms.getD l t0).2.2) := by
  have hlen := tests_len (k := k) h.hC hT
  have hcl : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  have hj : (GSys.ctr (nO C + i) - T.terms.length + l + 1 - 1) / 12 = nO C + i := by
    unfold GSys.ctr; omega
  unfold GSys.stepInfo
  rw [if_neg (by unfold GSys.ctr; omega), hj, if_neg (by rw [hcl]; omega),
    show nO C + i - (sys C k σ αη).cuts.length = i by rw [hcl]; omega]
  change (match (tests C k)[i]? with
    | some T => GSys.testInfo T (GSys.ctr (nO C + i)) _ _
    | none => none) = _
  rw [hT]
  dsimp only
  unfold GSys.testInfo
  rw [if_pos (by unfold GSys.ctr; omega),
    show GSys.ctr (nO C + i) - T.terms.length + l + 1 - (GSys.ctr (nO C + i) - T.terms.length) - 1
      = l by omega, List.getElem?_eq_getElem hl]
  dsimp only
  rw [if_pos (by rw [List.getD_eq_getElem _ _ hl])]
  rw [List.getD_eq_getElem _ _ hl]

/-- **The value at the tip of a test.** -/
theorem tip_val (h : SysPar C k σ αη P) {i : ℕ} {T : GTest} (hT : (tests C k)[i]? = some T)
    (U fl : ℕ → ℝ) :
    fl (GSys.ctr (nO C + i) - T.terms.length) + ∑ l ∈ Finset.range T.terms.length,
      (T.γ : ℝ) * ((T.terms.getD l t0).2.1 : ℝ) * U (T.terms.getD l t0).1 /
        ((1 / 4 + αη * (T.terms.getD l t0).1 : ℚ) : ℝ) ≤
      Vp ((sys C k σ αη).play P) (nSig C k) U fl (P.N - 1) (GSys.ctr (nO C + i)) := by
  set len := T.terms.length with hlen_def
  have hlen := tests_len (k := k) h.hC hT
  have hTV := tests_termV h.hk h.hC hT
  have hTO := termsOK h.hC h.hk hT
  set t := fun l => T.terms.getD l t0 with ht
  have hmem : ∀ l < len, t l ∈ T.terms := fun l hl => by
    simp only [ht, List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
  set rw := fun l => GSys.stepRow (t l).1 (t l).2.1 - 1 with hrw
  have hrow : ∀ l, GSys.stepRow (t l).1 (t l).2.1 = 3 * (t l).1 + 2 ∨
      GSys.stepRow (t l).1 (t l).2.1 = 3 * (t l).1 + 3 := fun l => stepRow_mem _ _
  have hinc : ∀ l, l + 1 < len → rw l < rw (l + 1) := by
    intro l hl
    have hlt : (t l).1 < (t (l + 1)).1 := by
      simp only [ht, List.getD_eq_getElem _ _ (show l < len by omega),
        List.getD_eq_getElem _ _ hl]
      exact List.pairwise_iff_getElem.1 hTV.1 l (l + 1) (by omega) hl (by omega)
    simp only [hrw]
    rcases hrow l with e | e <;> rcases hrow (l + 1) with e' | e' <;> rw [e, e'] <;> omega
  have hs₀ : GSys.ctr (nO C + i) - len + len = GSys.ctr (nO C + i) := by
    unfold GSys.ctr; omega
  have hd : ∀ l < len, ((sys C k σ αη).play P).des (rw l + 1)
      (GSys.ctr (nO C + i) - len + l + 1) = true := by
    intro l hl
    have e : rw l + 1 = GSys.stepRow (t l).1 (t l).2.1 := by
      simp only [hrw]; rcases hrow l with e | e <;> rw [e] <;> omega
    have hsi : (sys C k σ αη).stepInfo (GSys.stepRow (t l).1 (t l).2.1)
        (GSys.ctr (nO C + i) - len + l + 1) = some ((t l).1, (t l).2.2) := stepInfo_test h hT hl
    rw [e]
    simp [GSys.play, GSys.stepAt, hsi]
  have hc := PathVal.climb (L := (sys C k σ αη).play P) (nS := nSig C k) (U := U) (fl := fl)
    (GSys.ctr (nO C + i) - len) rw len hinc len le_rfl hd (P.N - 1) (by
      rcases Nat.eq_zero_or_pos len with h0 | h0
      · exact Or.inl h0
      · right
        have ha := (hTO.2 _ (hmem (len - 1) (by omega))).2.2
        have := h.rows
        have hN : P.N = 12 * P.m + 6 := rfl
        simp only [hrw]
        rcases hrow (len - 1) with e | e <;> rw [e] <;> omega)
  rw [hs₀] at hc
  refine le_trans (le_of_eq ?_) hc
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  have hsi : (sys C k σ αη).stepInfo (GSys.stepRow (t l).1 (t l).2.1)
      (GSys.ctr (nO C + i) - len + l + 1) = some ((t l).1, (t l).2.2) := stepInfo_test h hT hl
  have hrl : rw l + 1 = GSys.stepRow (t l).1 (t l).2.1 := by
    simp only [hrw]; rcases hrow l with e | e <;> rw [e] <;> omega
  have hlam : ((sys C k σ αη).play P).lam (rw l + 1) (GSys.ctr (nO C + i) - len + l + 1) =
      (t l).2.2.val (nC C k) / (1 / 4 + αη * (t l).1) := by
    rw [hrl]; exact GSys.play_lam_some P hsi
  rw [hlam]
  have hval := hTV.2 _ (hmem l hl)
  have ha := (hTO.2 _ (hmem l hl)).2.2
  have hα : (0 : ℚ) < 1 / 4 + αη * (t l).1 := by
    have := h.αη0.le; positivity
  show (T.γ : ℝ) * ((t l).2.1 : ℝ) * U (t l).1 / ((1 / 4 + αη * (t l).1 : ℚ) : ℝ) =
    (((t l).2.2.val (nC C k) / (1 / 4 + αη * (t l).1) : ℚ) : ℝ) *
      (xs (nSig C k) U (rw l) - xs (nSig C k) U (rw l + 1))
  rw [hval, hrl]
  unfold GSys.stepRow GSys.kap
  by_cases hneg : (t l).2.1 < 0
  · simp only [hrw, GSys.stepRow, if_pos hneg]
    rw [show 3 * (t l).1 + 2 - 1 = 3 * (t l).1 + 1 by omega, xs_lo ha,
      xs_un (by omega)]
    push_cast
    field_simp
    ring
  · simp only [hrw, GSys.stepRow, if_neg hneg]
    rw [show 3 * (t l).1 + 3 - 1 = 3 * (t l).1 + 2 by omega, xs_lo ha, xs_hi ha]
    push_cast
    field_simp
    ring

end Sys

end

end Hull.Per
