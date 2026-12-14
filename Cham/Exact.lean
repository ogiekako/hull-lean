import Cham.PathVals

/-!
# The path values at a solution

Upper bounds for the ideal path values `Vp`, column by column (`Vp_le_col`): a column is bounded
by `B` when its floor is, and every designated step into it adds to a bound `A` of the previous
column at most `B - A`. With signals `|u| ≤ 8 τ²` this gives
* a bound `Vp ≤ 3400 τ²` everywhere (`Vp_le_unif`), and `Vp ≥ fl ≥ -(Mf + 1) τ²`;
* the exact values at the top: posts `0`, the output of a linear test `≤ max(0, l(ε, u))`, the
  supports of `P` and `Q`, and the output of a balance block, matching `Cham.PathVals`.
-/

namespace Hull.Cham.Lay

open Sig

variable {S : Sys} {n : ℕ} {τ : ℚ} {u : ℕ → ℝ}

/-! ## General principles -/

/-- **Upper bound of a column.** -/
theorem Vp_le_col {s : ℕ} {A B : ℝ} (hfl : (fl S τ s : ℝ) ≤ B)
    (hA : ∀ r, Vp S n τ u r (s - 1) ≤ A)
    (hst : ∀ ρ st, step S (ρ + 1) s = some st →
      A + ((st.lam0 + st.lam1 * τ : ℚ) : ℝ) * (xs n u ρ - xs n u (ρ + 1)) ≤ B) :
    ∀ r, Vp S n τ u r s ≤ B := by
  intro r
  induction r with
  | zero => exact hfl
  | succ r ih =>
    simp only [Vp]
    split_ifs with h
    · obtain ⟨st, hst'⟩ := Option.isSome_iff_exists.1 h
      have e : lamt S n τ (r + 1) s = st.lam0 + st.lam1 * τ := by
        unfold lamt lamT; rw [hst']
      rw [e]
      exact max_le ih (by linarith [hA r, hst r st hst'])
    · exact ih

/-- A column without designated steps keeps its floor. -/
theorem Vp_nostep {s : ℕ} (h : ∀ ρ, step S ρ s = none) (r : ℕ) :
    Vp S n τ u r s = fl S τ s := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Vp, h, Option.isSome_none, Bool.false_eq_true, if_false]; exact ih

/-- A column with one designated step. -/
theorem Vp_le_one {s : ℕ} {A B : ℝ} {ρ0 : ℕ} {st0 : StepD}
    (hstep : ∀ ρ st, step S (ρ + 1) s = some st → ρ = ρ0 ∧ st = st0)
    (hfl : (fl S τ s : ℝ) ≤ B) (hA : ∀ r, Vp S n τ u r (s - 1) ≤ A)
    (hinc : A + ((st0.lam0 + st0.lam1 * τ : ℚ) : ℝ) * (xs n u ρ0 - xs n u (ρ0 + 1)) ≤ B) :
    ∀ r, Vp S n τ u r s ≤ B :=
  Vp_le_col hfl hA (fun ρ st h => by obtain ⟨rfl, rfl⟩ := hstep ρ st h; exact hinc)

/-! ## Sizes -/

theorem xs_abs {M : ℝ} (hu : ∀ p, |u p| ≤ M) (r : ℕ) : |xs n u r| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu 0)
  unfold xs
  split_ifs
  · exact hu _
  · rw [abs_neg]; exact hu _
  · rw [abs_zero]; exact hM

theorem inc_abs (hW : WF S n) (hs : Sm S τ τ) {M : ℝ} (hu : ∀ p, |u p| ≤ M) {ρ s : ℕ}
    {st : StepD} (h : step S (ρ + 1) s = some st) :
    |((st.lam0 + st.lam1 * τ : ℚ) : ℝ) * (xs n u ρ - xs n u (ρ + 1))| ≤ 38 * M := by
  obtain ⟨ha, hr, hbd, hs3, hsW, -⟩ := step_spec hW h
  have hl := lamt_bd hW hs (r := ρ + 1) (s := s) (by omega) (by unfold H; omega) (by omega) hsW
  have e : lamt S n τ (ρ + 1) s = st.lam0 + st.lam1 * τ := by unfold lamt lamT; rw [h]
  rw [e] at hl
  have hq : |st.lam0 + st.lam1 * τ| ≤ 19 := abs_le.2 ⟨by linarith [hl.1], hl.2⟩
  have hl' : |((st.lam0 + st.lam1 * τ : ℚ) : ℝ)| ≤ 19 := by exact_mod_cast hq
  have h1 := xs_abs (n := n) hu ρ
  have h2 := xs_abs (n := n) hu (ρ + 1)
  rw [abs_mul]
  have hd : |xs n u ρ - xs n u (ρ + 1)| ≤ 2 * M := by
    calc _ ≤ |xs n u ρ| + |xs n u (ρ + 1)| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  calc _ ≤ 19 * (2 * M) := mul_le_mul hl' hd (abs_nonneg _) (by norm_num)
    _ = 38 * M := by ring

theorem floor_fst_le (hW : WF S n) (s : ℕ) : (floor S s).1 ≤ 2 := by
  unfold floor
  dsimp only
  rcases hb : (blocks S)[s / 12]? with _ | b
  · norm_num
  · cases b with
    | lin l =>
      obtain ⟨-, hl⟩ := blocks_lin hb
      dsimp only
      split_ifs
      · exact (le_abs_self _).trans (hW.c1 l hl)
      · unfold Mf; norm_num
      · norm_num
    | fP _ _ _ => dsimp only; split_ifs <;> (try unfold Mf) <;> norm_num
    | fB _ _ _ => dsimp only; split_ifs <;> (try unfold Mf) <;> norm_num

theorem tau_small (hs : Sm S τ τ) : (0 : ℝ) ≤ τ ∧ (τ : ℝ) ≤ 1 / 10 ^ 12 := by
  have h1 : τ ≤ 1 / 10 ^ 12 := hs.τκ.trans κ_le'
  constructor
  · exact_mod_cast hs.τ0
  · have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this

theorem fl_le3 (hW : WF S n) (hs : Sm S τ τ) (s : ℕ) : (fl S τ s : ℝ) ≤ 3 * (τ : ℝ) ^ 2 := by
  obtain ⟨-, b2⟩ := floor_bd hW s
  have b1 := floor_fst_le hW s
  obtain ⟨t0, t1⟩ := tau_small hs
  have b2' : |((floor S s).2 : ℝ)| ≤ 4 := by exact_mod_cast b2
  have b1' : ((floor S s).1 : ℝ) ≤ 2 := by exact_mod_cast b1
  unfold fl; push_cast
  have e4 : (τ : ℝ) ^ 4 ≤ (τ : ℝ) ^ 2 / 8 := by
    have : (τ : ℝ) ^ 2 ≤ 1 / 8 := by nlinarith
    nlinarith [sq_nonneg (τ : ℝ)]
  have := abs_le.1 b2'
  have h2 : (0 : ℝ) ≤ (τ : ℝ) ^ 2 := by positivity
  have h4 : (0 : ℝ) ≤ (τ : ℝ) ^ 4 := by positivity
  nlinarith

theorem fl_ge (hW : WF S n) (hs : Sm S τ τ) (s : ℕ) :
    -((Mf : ℝ) + 1) * (τ : ℝ) ^ 2 ≤ (fl S τ s : ℝ) := by
  obtain ⟨b1, b2⟩ := floor_bd hW s
  obtain ⟨t0, t1⟩ := tau_small hs
  have b2' : |((floor S s).2 : ℝ)| ≤ 4 := by exact_mod_cast b2
  have b1' : |((floor S s).1 : ℝ)| ≤ Mf := by exact_mod_cast b1
  unfold fl; push_cast
  have e4 : (τ : ℝ) ^ 4 ≤ (τ : ℝ) ^ 2 / 8 := by
    have : (τ : ℝ) ^ 2 ≤ 1 / 8 := by nlinarith
    nlinarith [sq_nonneg (τ : ℝ)]
  have := abs_le.1 b2'
  have := abs_le.1 b1'
  have h2 : (0 : ℝ) ≤ (τ : ℝ) ^ 2 := by positivity
  have h4 : (0 : ℝ) ≤ (τ : ℝ) ^ 4 := by positivity
  nlinarith

/-- **The path values are small.** -/
theorem Vp_le_unif (hW : WF S n) (hs : Sm S τ τ) (hu : ∀ p, |u p| ≤ 8 * (τ : ℝ) ^ 2) :
    ∀ s r, Vp S n τ u r s ≤ (3 + 304 * ((s % 12 : ℕ) : ℝ)) * (τ : ℝ) ^ 2 := by
  have h2 : (0 : ℝ) ≤ (τ : ℝ) ^ 2 := by positivity
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases h0 : s % 12 = 0
    · intro r
      rw [Vp_nostep (fun ρ => by
        rcases hst : step S ρ s with _ | st
        · rfl
        · have := step_mod (S := S) (r := ρ) (s := s) (by rw [hst]; rfl); omega) r]
      have := fl_le3 hW hs s
      have : (0 : ℝ) ≤ 304 * ((s % 12 : ℕ) : ℝ) * (τ : ℝ) ^ 2 := by positivity
      nlinarith
    · have hs1 : 1 ≤ s := by omega
      have hm : (s - 1) % 12 + 1 = s % 12 := by omega
      have hm' : ((s % 12 : ℕ) : ℝ) = (((s - 1) % 12 : ℕ) : ℝ) + 1 := by
        rw [← hm]; push_cast; ring
      refine Vp_le_col (A := (3 + 304 * (((s - 1) % 12 : ℕ) : ℝ)) * (τ : ℝ) ^ 2) ?_
        (ih (s - 1) (by omega)) ?_
      · have := fl_le3 hW hs s
        have : (0 : ℝ) ≤ 304 * ((s % 12 : ℕ) : ℝ) * (τ : ℝ) ^ 2 := by positivity
        nlinarith
      · intro ρ st h
        have := abs_le.1 (inc_abs (n := n) hW hs hu h)
        rw [hm']
        nlinarith

theorem Vp_ge (hW : WF S n) (hs : Sm S τ τ) (r s : ℕ) :
    -((Mf : ℝ) + 1) * (τ : ℝ) ^ 2 ≤ Vp S n τ u r s :=
  (fl_ge hW hs s).trans (Vp_floor r s)

theorem Vp_abs (hW : WF S n) (hs : Sm S τ τ) (hu : ∀ p, |u p| ≤ 8 * (τ : ℝ) ^ 2) (r s : ℕ) :
    |Vp S n τ u r s| ≤ ((Mf : ℝ) + 1) * (τ : ℝ) ^ 2 := by
  have h1 := Vp_le_unif hW hs hu s r
  have h2 := Vp_ge (u := u) hW hs r s
  have h3 : ((s % 12 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (show s % 12 ≤ 11 by omega)
  have h4 : (0 : ℝ) ≤ (τ : ℝ) ^ 2 := by positivity
  have hM : (Mf : ℝ) = 100000 := by unfold Mf; norm_num
  rw [abs_le]; constructor
  · linarith
  · nlinarith

/-! ## Posts -/

theorem Vp_post (hW : WF S n) {s : ℕ} (h : s % 12 = 0) (r : ℕ) : Vp S n τ u r s = 0 := by
  rw [Vp_nostep (fun ρ => by
    rcases hst : step S ρ s with _ | st
    · rfl
    · have := step_mod (S := S) (r := ρ) (s := s) (by rw [hst]; rfl); omega) r, fl_post hW h]
  simp

/-! ## Linear tests -/

theorem termsVal_abs {M : ℝ} (hu : ∀ p, |u p| ≤ M) :
    ∀ L : List (ℕ × ℚ), (∀ p ∈ L, |p.2| ≤ 1) → |termsVal u L| ≤ L.length * M
  | [], _ => by simp [termsVal_nil]
  | p :: L, hc => by
    rw [termsVal_cons]
    have h1 := termsVal_abs hu L (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    have h2 : |(p.2 : ℝ)| ≤ 1 := by exact_mod_cast hc p List.mem_cons_self
    have h3 := hu p.1
    have hM : 0 ≤ M := (abs_nonneg _).trans (hu 0)
    have : |(p.2 : ℝ) * u p.1| ≤ M := by
      rw [abs_mul]; calc _ ≤ 1 * M := mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
        _ = M := one_mul M
    calc _ ≤ |(p.2 : ℝ) * u p.1| + |termsVal u L| := abs_add_le _ _
      _ ≤ M + L.length * M := by linarith
      _ = ((p :: L).length : ℝ) * M := by simp; ring

theorem linStep_eq {ts : List (ℕ × ℚ)} {k : ℕ} (hk : k < ts.length) (hl : ts.length ≤ 7) (R : ℕ) :
    linStep ts (7 - ts.length + k) R =
      if R = 3 * ts[k].1 + 2 + (if ts[k].2 < 0 then 0 else 1) then
        some ⟨ts[k].1, if ts[k].2 < 0 then 0 else 1,
          if ts[k].2 < 0 then -ts[k].2 else ts[k].2 / 2, 0⟩
      else none := by
  unfold linStep
  rw [dif_pos (by omega)]
  have e : 7 - ts.length + k + ts.length - 7 = k := by omega
  simp only [e]

/-- **The output of a linear test, from above.** -/
theorem Vp_lin_le (hW : WF S n) (hs : Sm S τ τ) (hu : ∀ p, |u p| ≤ 8 * (τ : ℝ) ^ 2) {j : ℕ}
    {l : LinT} (hb : (blocks S)[j]? = some (.lin l)) (r : ℕ) :
    Vp S n τ u r (12 * j + 6) ≤ max 0 (l.val ((τ : ℝ) ^ 2) u) := by
  obtain ⟨-, hl⟩ := blocks_lin hb
  obtain ⟨hl1, hl3⟩ := hW.len l hl
  have hcoef : ∀ p ∈ l.terms, |p.2| ≤ 1 := by
    intro p hp
    rcases hW.coef l hl p hp with e | e | e | e <;> rw [e] <;> norm_num
  have h2 : (0 : ℝ) ≤ (τ : ℝ) ^ 2 := by positivity
  set L := l.terms with hL
  set P : ℕ → ℝ := fun k => (fl S τ (12 * j + (6 - L.length)) : ℝ) + termsVal u (L.take k)
    with hP
  have hMf : (Mf : ℝ) = 100000 := by unfold Mf; norm_num
  have hfl0 : fl S τ (12 * j + (6 - L.length)) = l.c1 * τ ^ 2 + l.c2 * τ ^ 4 := by
    unfold fl
    rw [floor_blk (by omega), hb]
    dsimp only
    rw [if_pos (by rw [← hL]; omega)]
  -- the partial values are far above the floors
  have hPge : ∀ k, -((Mf : ℝ) - 1) * (τ : ℝ) ^ 2 ≤ P k := by
    intro k
    have a1 := fl_ge hW hs (12 * j + (6 - L.length))
    have hsub : ∀ p ∈ L.take k, |p.2| ≤ 1 := fun p hp => hcoef p (List.mem_of_mem_take hp)
    have a2 := abs_le.1 (termsVal_abs (u := u) (fun p => hu p) (L.take k) hsub)
    have a3 : ((L.take k).length : ℝ) ≤ 3 := by
      rw [List.length_take]; exact_mod_cast (by omega : min k L.length ≤ 3)
    have a4 := abs_le.1 (show |(fl S τ (12 * j + (6 - L.length)) : ℝ)| ≤ 3 * (τ : ℝ) ^ 2 from by
      rw [abs_le]; constructor
      · rw [hfl0]; push_cast
        have c1 := abs_le.1 (show |(l.c1 : ℝ)| ≤ 2 by exact_mod_cast hW.c1 l hl)
        have c2 := abs_le.1 (show |(l.c2 : ℝ)| ≤ 4 by exact_mod_cast hW.c2 l hl)
        obtain ⟨t0, t1⟩ := tau_small hs
        have e4 : (τ : ℝ) ^ 4 ≤ (τ : ℝ) ^ 2 / 8 := by
          have : (τ : ℝ) ^ 2 ≤ 1 / 8 := by nlinarith
          nlinarith [sq_nonneg (τ : ℝ)]
        have h4 : (0 : ℝ) ≤ (τ : ℝ) ^ 4 := by positivity
        nlinarith
      · exact fl_le3 hW hs _)
    simp only [hP]
    nlinarith
  -- the step into column `6 - ℓ + k + 1`
  have hstep : ∀ k (hk : k < L.length), ∀ ρ st,
      step S (ρ + 1) (12 * j + (6 - L.length) + (k + 1)) = some st →
        ((st.lam0 + st.lam1 * τ : ℚ) : ℝ) * (xs n u ρ - xs n u (ρ + 1)) = (L[k].2 : ℝ) * u L[k].1 := by
    intro k hk ρ st h
    have hpn : L[k].1 < n := hW.idx l hl _ (List.getElem_mem _)
    rw [show 12 * j + (6 - L.length) + (k + 1) = 12 * j + (7 - L.length + k) by omega,
      step_blk (by omega) (by omega), hb] at h
    have h' : linStep L (7 - L.length + k) (ρ + 1) = some st := h
    rw [linStep_eq hk (by omega)] at h'
    by_cases hneg : L[k].2 < 0
    · simp only [hneg, if_true] at h'
      by_cases hr : ρ + 1 = 3 * L[k].1 + 2 + 0
      · rw [if_pos hr] at h'
        cases h'
        rw [show ρ = 3 * L[k].1 + 1 by omega, xs_bd0,
          show 3 * L[k].1 + 1 + 1 = 3 * L[k].1 + 2 by omega, xs_lo hpn]
        push_cast; ring
      · rw [if_neg hr] at h'; cases h'
    · simp only [hneg, if_false] at h'
      by_cases hr : ρ + 1 = 3 * L[k].1 + 2 + 1
      · rw [if_pos hr] at h'
        cases h'
        rw [show ρ = 3 * L[k].1 + 2 by omega, xs_lo hpn,
          show 3 * L[k].1 + 2 + 1 = 3 * L[k].1 + 3 by omega, xs_hi hpn]
        push_cast; ring
      · rw [if_neg hr] at h'; cases h'
  -- the staircase
  have key : ∀ k, k < L.length → ∀ r, Vp S n τ u r (12 * j + (6 - L.length) + k) ≤ P k := by
    intro k
    induction k with
    | zero =>
      intro _ r
      rw [add_zero, Vp_nostep (fun ρ => by
        rcases ρ with _ | ρ
        · rw [step_blk (by omega) (by omega), hb]
          show linStep L (6 - L.length) 0 = none
          unfold linStep; rw [dif_neg (by omega)]
        · rw [step_blk (by omega) (by omega), hb]
          show linStep L (6 - L.length) (ρ + 1) = none
          unfold linStep; rw [dif_neg (by omega)]) r]
      simp [hP, termsVal_nil]
    | succ k ih =>
      intro hk
      have hk' : k < L.length := by omega
      refine Vp_le_col (A := P k) ?_ (by
        rw [show 12 * j + (6 - L.length) + (k + 1) - 1 = 12 * j + (6 - L.length) + k by omega]
        exact ih hk') ?_
      · have hfl : fl S τ (12 * j + (6 - L.length) + (k + 1)) = -Mf * τ ^ 2 := by
          unfold fl
          rw [show 12 * j + (6 - L.length) + (k + 1) = 12 * j + (6 - L.length + (k + 1)) by omega,
            floor_blk (by omega), hb]
          dsimp only
          rw [if_neg (by rw [← hL]; omega), if_pos (by rw [← hL]; omega)]
          ring
        rw [hfl]; push_cast
        have := hPge (k + 1)
        linarith
      · intro ρ st h
        rw [hstep k hk' ρ st h]
        simp only [hP]
        rw [termsVal_take_succ L hk']
        linarith
  -- the output column
  have hlast : ∀ r, Vp S n τ u r (12 * j + 6) ≤ max 0 (P L.length) := by
    have e6 : 12 * j + 6 = 12 * j + (6 - L.length) + ((L.length - 1) + 1) := by omega
    rw [e6]
    refine Vp_le_col (A := P (L.length - 1)) ?_ (by
      rw [show 12 * j + (6 - L.length) + (L.length - 1 + 1) - 1 =
        12 * j + (6 - L.length) + (L.length - 1) by omega]
      exact key _ (by omega)) ?_
    · rw [← e6, fl_lin_out hW hb]; push_cast; exact le_max_left _ _
    · intro ρ st h
      rw [hstep (L.length - 1) (by omega) ρ st h]
      have := termsVal_take_succ (u := u) L (k := L.length - 1) (by omega)
      rw [show L.length - 1 + 1 = L.length by omega] at this
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      simp only [hP]
      rw [this]; ring
  have hval : P L.length = l.val ((τ : ℝ) ^ 2) u := by
    simp only [hP]
    rw [List.take_length, hfl0]
    unfold LinT.val
    push_cast; ring
  rw [← hval]
  exact hlast r

/-! ## `F`-blocks -/

theorem sCo_tau (hs : Sm S τ τ) {j : ℕ} (hj : 12 * j < W S) : |(sCo S j : ℝ) * τ| ≤ 1 / 100 := by
  have h1 := sCo_abs (S := S) j hj
  have hk := κ_le (S := S)
  have hWp := W_pos (S := S)
  have h1W : (1 : ℚ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have : |sCo S j * τ| ≤ 1 / 100 := by
    rw [abs_mul, abs_of_nonneg hs.τ0]
    calc |sCo S j| * τ ≤ (W S + 9) * (1 / (10 ^ 12 * W S)) :=
          mul_le_mul h1 (hs.τκ.trans hk) hs.τ0 (by positivity)
      _ ≤ 1 / 100 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h' := (Rat.cast_le (K := ℝ)).2 this
  rw [Rat.cast_abs] at h'; push_cast at h'; exact h'

/-- The supports of `P`, at a solution: values. -/
noncomputable def vPm (S : Sys) (τ : ℚ) (u : ℕ → ℝ) (j rs : ℕ) (σ : Bool) : ℝ :=
  (kk : ℝ) * u rs * (gOf S (j - S.lin.length) - sgn σ * dd + sCo S j * τ)

noncomputable def vQm (S : Sys) (τ : ℚ) (u : ℕ → ℝ) (j ts : ℕ) (σ : Bool) : ℝ :=
  (kk : ℝ) * u ts * (gOf S (j - S.lin.length + 1) + sgn σ * DD + sCo S j * τ)

noncomputable def vB (τ : ℚ) (u : ℕ → ℝ) (ts : ℕ) (σ : Bool) : ℝ :=
  -((kk : ℝ) * u ts * (sgn σ * DD + 9 / 2 * τ))

theorem fP_zero_col (hW : WF S n) {j rs ts q : ℕ} {σ : Bool}
    (hb : (blocks S)[j]? = some (.fP rs ts σ)) (hq1 : 1 ≤ q) (hq : q < 12)
    (h : q ≠ 3 ∧ q ≠ 4 ∧ q ≠ 7 ∧ q ≠ 8) (r : ℕ) : Vp S n τ u r (12 * j + q) = 0 := by
  have _ := hW
  rw [Vp_nostep (fun ρ => by
    rw [step_blk hq1 (by omega), hb]
    show pStep S j rs ts σ q ρ = none
    unfold pStep; simp only [if_neg h.1, if_neg h.2.1, if_neg h.2.2.1, if_neg h.2.2.2]) r,
    fl_fP hb hq h]
  simp

theorem kk_val : (kk : ℝ) = 105 / 44 := by unfold kk; norm_num
theorem dd_val : (dd : ℝ) = 7 / 2 := by unfold dd; norm_num
theorem DD_val : (DD : ℝ) = 15 / 2 := by unfold DD; norm_num

theorem sgn_abs (σ : Bool) : |(sgn σ : ℝ)| = 1 := by cases σ <;> simp [sgn]

/-- **The supports of `P` at a solution.** -/
theorem Vp_P_le (hW : WF S n) (hs : Sm S τ τ) (hu : ∀ p, |u p| ≤ 8 * (τ : ℝ) ^ 2) {j rs ts : ℕ}
    {σ : Bool} (hb : (blocks S)[j]? = some (.fP rs ts σ)) (r : ℕ) :
    Vp S n τ u r (12 * j + 3) ≤ vPm S τ u j rs σ ∧
      Vp S n τ u r (12 * j + 4) ≤ vPm S τ u j rs σ - 2 * gOf S (j - S.lin.length) * kk * u rs := by
  obtain ⟨-, hf, -, hjt, -⟩ := blocks_fP hb
  have hrs : rs < n := (hW.fs _ hf).1
  have hjW : 12 * j < W S := by have := blocks_lt hb; unfold W; omega
  have h2 : (0 : ℝ) ≤ (τ : ℝ) ^ 2 := by positivity
  have hMf : (Mf : ℝ) = 100000 := by unfold Mf; norm_num
  have hg1 := gOf_gt (S := S) (j - S.lin.length)
  have hg2 := gOf_lt (S := S) (show j - S.lin.length < nT S by omega)
  have hg1' : (1 : ℝ) < gOf S (j - S.lin.length) := by exact_mod_cast hg1
  have hg2' : (gOf S (j - S.lin.length) : ℝ) < 6 / 5 := by
    have := (Rat.cast_lt (K := ℝ)).2 hg2; push_cast at this; exact this
  have hsc := abs_le.1 (sCo_tau hs hjW)
  have hu' := abs_le.1 (hu rs)
  have hsg := sgn_abs σ
  -- the size of `vPm`
  have hv : |vPm S τ u j rs σ| ≤ 100 * (τ : ℝ) ^ 2 := by
    unfold vPm
    rw [abs_mul, abs_mul, kk_val, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 44)]
    have : |(gOf S (j - S.lin.length) : ℝ) - sgn σ * dd + sCo S j * τ| ≤ 5 := by
      have a1 := abs_add_le ((gOf S (j - S.lin.length) : ℝ) - sgn σ * dd) ((sCo S j : ℝ) * τ)
      have a2 := abs_sub (gOf S (j - S.lin.length) : ℝ) (sgn σ * dd)
      have hga : |(gOf S (j - S.lin.length) : ℝ)| = gOf S (j - S.lin.length) := abs_of_pos (by linarith)
      have hdd : |(sgn σ : ℝ) * dd| = 7 / 2 := by rw [abs_mul, hsg, dd_val]; norm_num
      linarith [abs_le.2 hsc]
    calc 105 / 44 * |u rs| * |(gOf S (j - S.lin.length) : ℝ) - sgn σ * dd + sCo S j * τ|
        ≤ 105 / 44 * (8 * (τ : ℝ) ^ 2) * 5 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hu rs) (by norm_num)) this (abs_nonneg _)
          positivity
      _ ≤ 100 * (τ : ℝ) ^ 2 := by nlinarith
  have hv' := abs_le.1 hv
  -- column `12 j + 2`
  have c2 : ∀ r, Vp S n τ u r (12 * j + 3 - 1) ≤ 0 := fun r => by
    rw [show 12 * j + 3 - 1 = 12 * j + 2 by omega, fP_zero_col hW hb (by norm_num) (by norm_num)
      (by omega)]
  have hfl3 : fl S τ (12 * j + 3) = -Mf * τ ^ 2 := by
    unfold fl; rw [floor_blk (by norm_num), hb]; dsimp only; rw [if_pos (by omega)]; ring
  have hfl4 : fl S τ (12 * j + 4) = -Mf * τ ^ 2 := by
    unfold fl; rw [floor_blk (by norm_num), hb]; dsimp only; rw [if_pos (by omega)]; ring
  -- column `12 j + 3`
  have c3 : ∀ r, Vp S n τ u r (12 * j + 3) ≤ vPm S τ u j rs σ := by
    apply Vp_le_col (A := 0)
    · rw [hfl3]; push_cast; nlinarith
    · exact c2
    · intro ρ st h
      rw [step_blk (by norm_num) (by norm_num), hb] at h
      have h' : pStep S j rs ts σ 3 (ρ + 1) = some st := h
      unfold pStep at h'
      unfold vPm
      cases σ
      · simp only [if_true, Bool.false_eq_true, if_false] at h'
        split_ifs at h' with hr
        cases h'
        rw [show ρ = 3 * rs + 2 by omega, xs_lo hrs, show 3 * rs + 2 + 1 = 3 * rs + 3 by omega,
          xs_hi hrs]
        simp only [sgn, Bool.false_eq_true, if_false]
        apply le_of_eq; push_cast; ring
      · simp only [if_true] at h'
        split_ifs at h' with hr
        cases h'
        rw [show ρ = 3 * rs + 1 by omega, xs_bd0, show 3 * rs + 1 + 1 = 3 * rs + 2 by omega,
          xs_lo hrs]
        simp only [sgn, if_true]
        apply le_of_eq; push_cast; ring
  refine ⟨c3 r, ?_⟩
  -- column `12 j + 4`
  apply Vp_le_col (A := vPm S τ u j rs σ)
  · rw [hfl4]; push_cast
    have : |2 * (gOf S (j - S.lin.length) : ℝ) * kk * u rs| ≤ 50 * (τ : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, kk_val, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 44),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith)]
      have := hu rs
      have hab : (0 : ℝ) ≤ |u rs| := abs_nonneg _
      nlinarith
    have := abs_le.1 this
    nlinarith
  · intro r'
    rw [show 12 * j + 4 - 1 = 12 * j + 3 by omega]
    exact c3 r'
  · intro ρ st h
    rw [step_blk (by norm_num) (by norm_num), hb] at h
    have h' : pStep S j rs ts σ 4 (ρ + 1) = some st := h
    unfold pStep at h'
    simp only [show (4 : ℕ) ≠ 3 by norm_num, if_false, if_true] at h'
    split_ifs at h' with hr
    cases h'
    rw [show ρ = 3 * rs + 3 by omega, xs_hi hrs, show 3 * rs + 3 + 1 = 3 * rs + 4 by omega,
      xs_bd2]
    apply le_of_eq; push_cast; ring

/-- **The supports of `Q` at a solution.** -/
theorem Vp_Q_le (hW : WF S n) (hs : Sm S τ τ) (hu : ∀ p, |u p| ≤ 8 * (τ : ℝ) ^ 2) {j rs ts : ℕ}
    {σ : Bool} (hb : (blocks S)[j]? = some (.fP rs ts σ)) (r : ℕ) :
    Vp S n τ u r (12 * j + 7) ≤ vQm S τ u j ts σ ∧
      Vp S n τ u r (12 * j + 8) ≤
        vQm S τ u j ts σ - 2 * gOf S (j - S.lin.length + 1) * kk * u ts := by
  obtain ⟨-, hf, -, hjt, -⟩ := blocks_fP hb
  have hts : ts < n := (hW.fs _ hf).2
  have hjW : 12 * j < W S := by have := blocks_lt hb; unfold W; omega
  have h2 : (0 : ℝ) ≤ (τ : ℝ) ^ 2 := by positivity
  have hMf : (Mf : ℝ) = 100000 := by unfold Mf; norm_num
  have hg1 := gOf_gt (S := S) (j - S.lin.length + 1)
  have hg2 := gOf_lt (S := S) hjt
  have hg1' : (1 : ℝ) < gOf S (j - S.lin.length + 1) := by exact_mod_cast hg1
  have hg2' : (gOf S (j - S.lin.length + 1) : ℝ) < 6 / 5 := by
    have := (Rat.cast_lt (K := ℝ)).2 hg2; push_cast at this; exact this
  have hsc := abs_le.1 (sCo_tau hs hjW)
  have hsg := sgn_abs σ
  have hv : |vQm S τ u j ts σ| ≤ 200 * (τ : ℝ) ^ 2 := by
    unfold vQm
    rw [abs_mul, abs_mul, kk_val, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 44)]
    have : |(gOf S (j - S.lin.length + 1) : ℝ) + sgn σ * DD + sCo S j * τ| ≤ 9 := by
      have a1 := abs_add_le ((gOf S (j - S.lin.length + 1) : ℝ) + sgn σ * DD) ((sCo S j : ℝ) * τ)
      have a2 := abs_add_le (gOf S (j - S.lin.length + 1) : ℝ) (sgn σ * DD)
      have hga : |(gOf S (j - S.lin.length + 1) : ℝ)| = gOf S (j - S.lin.length + 1) :=
        abs_of_pos (by linarith)
      have hdd : |(sgn σ : ℝ) * DD| = 15 / 2 := by rw [abs_mul, hsg, DD_val]; norm_num
      linarith [abs_le.2 hsc]
    calc 105 / 44 * |u ts| * |(gOf S (j - S.lin.length + 1) : ℝ) + sgn σ * DD + sCo S j * τ|
        ≤ 105 / 44 * (8 * (τ : ℝ) ^ 2) * 9 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hu ts) (by norm_num)) this (abs_nonneg _)
          positivity
      _ ≤ 200 * (τ : ℝ) ^ 2 := by nlinarith
  have hv' := abs_le.1 hv
  have c6 : ∀ r, Vp S n τ u r (12 * j + 7 - 1) ≤ 0 := fun r => by
    rw [show 12 * j + 7 - 1 = 12 * j + 6 by omega, fP_zero_col hW hb (by norm_num) (by norm_num)
      (by omega)]
  have hfl7 : fl S τ (12 * j + 7) = -Mf * τ ^ 2 := by
    unfold fl; rw [floor_blk (by norm_num), hb]; dsimp only; rw [if_pos (by omega)]; ring
  have hfl8 : fl S τ (12 * j + 8) = -Mf * τ ^ 2 := by
    unfold fl; rw [floor_blk (by norm_num), hb]; dsimp only; rw [if_pos (by omega)]; ring
  have c7 : ∀ r, Vp S n τ u r (12 * j + 7) ≤ vQm S τ u j ts σ := by
    apply Vp_le_col (A := 0)
    · rw [hfl7]; push_cast; nlinarith
    · exact c6
    · intro ρ st h
      rw [step_blk (by norm_num) (by norm_num), hb] at h
      have h' : pStep S j rs ts σ 7 (ρ + 1) = some st := h
      unfold pStep at h'
      unfold vQm
      cases σ
      · simp only [show (7 : ℕ) ≠ 3 by norm_num, show (7 : ℕ) ≠ 4 by norm_num, if_false,
          if_true, Bool.false_eq_true] at h'
        split_ifs at h' with hr
        cases h'
        rw [show ρ = 3 * ts + 1 by omega, xs_bd0, show 3 * ts + 1 + 1 = 3 * ts + 2 by omega,
          xs_lo hts]
        simp only [sgn, Bool.false_eq_true, if_false]
        apply le_of_eq; push_cast; ring
      · simp only [show (7 : ℕ) ≠ 3 by norm_num, show (7 : ℕ) ≠ 4 by norm_num, if_false,
          if_true] at h'
        split_ifs at h' with hr
        cases h'
        rw [show ρ = 3 * ts + 2 by omega, xs_lo hts, show 3 * ts + 2 + 1 = 3 * ts + 3 by omega,
          xs_hi hts]
        simp only [sgn, if_true]
        apply le_of_eq; push_cast; ring
  refine ⟨c7 r, ?_⟩
  apply Vp_le_col (A := vQm S τ u j ts σ)
  · rw [hfl8]; push_cast
    have : |2 * (gOf S (j - S.lin.length + 1) : ℝ) * kk * u ts| ≤ 50 * (τ : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, kk_val, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 44),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith)]
      have := hu ts
      have hab : (0 : ℝ) ≤ |u ts| := abs_nonneg _
      nlinarith
    have := abs_le.1 this
    nlinarith
  · intro r'
    rw [show 12 * j + 8 - 1 = 12 * j + 7 by omega]
    exact c7 r'
  · intro ρ st h
    rw [step_blk (by norm_num) (by norm_num), hb] at h
    have h' : pStep S j rs ts σ 8 (ρ + 1) = some st := h
    unfold pStep at h'
    simp only [show (8 : ℕ) ≠ 3 by norm_num, show (8 : ℕ) ≠ 4 by norm_num,
      show (8 : ℕ) ≠ 7 by norm_num, if_false, if_true] at h'
    split_ifs at h' with hr
    cases h'
    rw [show ρ = 3 * ts + 3 by omega, xs_hi hts, show 3 * ts + 3 + 1 = 3 * ts + 4 by omega,
      xs_bd2]
    apply le_of_eq; push_cast; ring

/-- **The output of a balance block at a solution.** -/
theorem Vp_B_le (hW : WF S n) (hs : Sm S τ τ) (hu : ∀ p, |u p| ≤ 8 * (τ : ℝ) ^ 2) {j rs ts : ℕ}
    {σ : Bool} (hb : (blocks S)[j]? = some (.fB rs ts σ)) (r : ℕ) :
    Vp S n τ u r (12 * j + 6) ≤ vB τ u ts σ := by
  obtain ⟨-, hf⟩ := blocks_fB hb
  have hts : ts < n := (hW.fs _ hf).2
  have h2 : (0 : ℝ) ≤ (τ : ℝ) ^ 2 := by positivity
  have hMf : (Mf : ℝ) = 100000 := by unfold Mf; norm_num
  obtain ⟨t0, t1⟩ := tau_small hs
  have hsg := sgn_abs σ
  have hv : |vB τ u ts σ| ≤ 200 * (τ : ℝ) ^ 2 := by
    unfold vB
    rw [abs_neg, abs_mul, abs_mul, kk_val, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 44)]
    have : |(sgn σ : ℝ) * DD + 9 / 2 * τ| ≤ 8 := by
      have a1 := abs_add_le ((sgn σ : ℝ) * DD) (9 / 2 * τ)
      have hdd : |(sgn σ : ℝ) * DD| = 15 / 2 := by rw [abs_mul, hsg, DD_val]; norm_num
      have h9 : |(9 / 2 * τ : ℝ)| = 9 / 2 * τ := abs_of_nonneg (by positivity)
      linarith
    calc 105 / 44 * |u ts| * |(sgn σ : ℝ) * DD + 9 / 2 * τ| ≤ 105 / 44 * (8 * (τ : ℝ) ^ 2) * 8 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hu ts) (by norm_num)) this (abs_nonneg _)
          positivity
      _ ≤ 200 * (τ : ℝ) ^ 2 := by nlinarith
  have hv' := abs_le.1 hv
  have c5 : ∀ r, Vp S n τ u r (12 * j + 6 - 1) ≤ 0 := fun r => by
    rw [show 12 * j + 6 - 1 = 12 * j + 5 by omega, Vp_nostep (fun ρ => by
      rw [step_blk (by norm_num) (by norm_num), hb]
      show bStep ts σ 5 ρ = none
      unfold bStep; simp) r, fl_fB hb (by norm_num) (by norm_num)]
    simp
  have hfl6 : fl S τ (12 * j + 6) = -Mf * τ ^ 2 := by
    unfold fl; rw [floor_blk (by norm_num), hb]; dsimp only; rw [if_pos rfl]; ring
  apply Vp_le_col (A := 0)
  · rw [hfl6]; push_cast; nlinarith
  · exact c5
  · intro ρ st h
    rw [step_blk (by norm_num) (by norm_num), hb] at h
    have h' : bStep ts σ 6 (ρ + 1) = some st := h
    unfold bStep at h'
    unfold vB
    cases σ
    · simp only [if_true, Bool.false_eq_true, if_false] at h'
      split_ifs at h' with hr
      cases h'
      rw [show ρ = 3 * ts + 2 by omega, xs_lo hts, show 3 * ts + 2 + 1 = 3 * ts + 3 by omega,
        xs_hi hts]
      simp only [sgn, Bool.false_eq_true, if_false]
      apply le_of_eq; push_cast; ring
    · simp only [if_true] at h'
      split_ifs at h' with hr
      cases h'
      rw [show ρ = 3 * ts + 1 by omega, xs_bd0, show 3 * ts + 1 + 1 = 3 * ts + 2 by omega,
        xs_lo hts]
      simp only [sgn, if_true]
      apply le_of_eq; push_cast; ring

end Hull.Cham.Lay
