import Cham.Paths

/-!
# The path values at the top

Lower bounds for the ideal path values `Vp (H - 1) s` at the columns that carry tips or supports:
* a post column has value `≥ 0`;
* the output column `12 j + 6` of a linear test `l` has value `≥ max(0, l(ε, u))`, `ε = τ²`;
* the supports `12 j + 3, 12 j + 4` of `P` and `12 j + 7, 12 j + 8` of `Q` in an `F`-block;
* the output column `12 j + 6` of a balance block.
-/

namespace Hull.Cham.Lay

open Sig

variable {S : Sys} {n : ℕ} {τ : ℚ} {u : ℕ → ℝ}

/-! ## General facts -/

theorem Vp_mono_succ (r s : ℕ) : Vp S n τ u r s ≤ Vp S n τ u (r + 1) s := by
  simp only [Vp]; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem Vp_mono {r r' : ℕ} (h : r ≤ r') (s : ℕ) : Vp S n τ u r s ≤ Vp S n τ u r' s := by
  induction r', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (Vp_mono_succ k s)

theorem Vp_floor (r s : ℕ) : (fl S τ s : ℝ) ≤ Vp S n τ u r s :=
  (show (fl S τ s : ℝ) ≤ Vp S n τ u 0 s from le_rfl).trans (Vp_mono (Nat.zero_le r) s)

theorem Vp_step {ρ s : ℕ} {st : StepD} (h : step S ρ s = some st) (hρ : 1 ≤ ρ) :
    Vp S n τ u (ρ - 1) (s - 1) + ((st.lam0 + st.lam1 * τ : ℚ) : ℝ) * (xs n u (ρ - 1) - xs n u ρ) ≤
      Vp S n τ u ρ s := by
  obtain ⟨r, rfl⟩ : ∃ r, ρ = r + 1 := ⟨ρ - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Vp, h, Option.isSome_some, if_true]
  have : lamt S n τ (r + 1) s = st.lam0 + st.lam1 * τ := by
    unfold lamt lamT; rw [h]
  rw [this]
  exact le_max_right _ _

theorem step_blk {r j q : ℕ} (h1 : 1 ≤ q) (h2 : q ≤ 12) :
    step S r (12 * j + q) = match (blocks S)[j]? with
      | some (.lin l) => linStep l.terms q r
      | some (.fP rs ts σ) => pStep S j rs ts σ q r
      | some (.fB _ ts σ) => bStep ts σ q r
      | none => none := by
  unfold step
  rw [if_neg (by omega)]
  simp only [show (12 * j + q - 1) / 12 = j by omega, show 12 * j + q - 12 * j = q by omega]
  rfl

theorem floor_blk {j q : ℕ} (h : q < 12) :
    floor S (12 * j + q) = match (blocks S)[j]? with
      | some (.lin l) =>
        if q + l.terms.length = 6 then (l.c1, l.c2)
        else if 6 < q + l.terms.length ∧ q < 6 then (-Mf, 0) else (0, 0)
      | some (.fP _ _ _) => if q = 3 ∨ q = 4 ∨ q = 7 ∨ q = 8 then (-Mf, 0) else (0, 0)
      | some (.fB _ _ _) => if q = 6 then (-Mf, 0) else (0, 0)
      | none => (0, 0) := by
  unfold floor
  simp only [show (12 * j + q) / 12 = j by omega, show (12 * j + q) % 12 = q by omega]
  rfl

theorem xs_bd0 (a : ℕ) : xs n u (3 * a + 1) = 0 :=
  xs_un (by unfold paired; omega)

theorem xs_bd2 (a : ℕ) : xs n u (3 * a + 4) = 0 :=
  xs_un (by unfold paired; omega)

/-! ## Linear tests -/

theorem linStep_at {ts : List (ℕ × ℚ)} {k : ℕ} (hk : k < ts.length) (hl : ts.length ≤ 7) :
    linStep ts (7 - ts.length + k) (3 * ts[k].1 + 2 + (if ts[k].2 < 0 then 0 else 1)) =
      some ⟨ts[k].1, if ts[k].2 < 0 then 0 else 1,
        if ts[k].2 < 0 then -ts[k].2 else ts[k].2 / 2, 0⟩ := by
  unfold linStep
  rw [dif_pos (by omega)]
  have e : 7 - ts.length + k + ts.length - 7 = k := by omega
  simp only [e]
  rw [if_pos trivial]

theorem termsVal_take_succ (L : List (ℕ × ℚ)) {k : ℕ} (hk : k < L.length) :
    termsVal u (L.take (k + 1)) = termsVal u (L.take k) + (L[k].2 : ℝ) * u L[k].1 := by
  unfold termsVal
  rw [show L.take (k + 1) = L.take k ++ [L[k]] by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- **The output of a linear test.** -/
theorem Vp_lin (hW : WF S n) {j : ℕ} {l : LinT} (hb : (blocks S)[j]? = some (.lin l)) :
    l.val ((τ : ℝ) ^ 2) u ≤ Vp S n τ u (H n - 1) (12 * j + 6) := by
  obtain ⟨-, hl⟩ := blocks_lin hb
  obtain ⟨hl1, hl3⟩ := hW.len l hl
  have hsort := hW.sorted l hl
  have hidx := hW.idx l hl
  set L := l.terms with hL
  -- the claim along the staircase
  have key : ∀ k (hk : k ≤ L.length) r, r < H n →
      (∀ h : 0 < k, 3 * (L[k - 1]'(by omega)).1 + 3 ≤ r) →
      (fl S τ (12 * j + (6 - L.length)) : ℝ) + termsVal u (L.take k) ≤
        Vp S n τ u r (12 * j + (6 - L.length) + k) := by
    intro k
    induction k with
    | zero =>
      intro _ r _ _
      simp only [List.take_zero, add_zero]
      have : termsVal u [] = 0 := rfl
      rw [this, add_zero]
      exact Vp_floor r _
    | succ k ih =>
      intro hk r hr hrow
      have hk' : k < L.length := by omega
      set p := L[k] with hp
      have hpn : p.1 < n := hidx p (List.getElem_mem _)
      set bd : ℕ := if p.2 < 0 then 0 else 1 with hbd
      set ρ := 3 * p.1 + 2 + bd with hρ
      have hbd1 : bd ≤ 1 := by rw [hbd]; split_ifs <;> norm_num
      have hρr : ρ ≤ r := by
        have := hrow (by omega); simp only [Nat.add_sub_cancel] at this; rw [← hp] at this; omega
      -- the junction
      have hst : step S ρ (12 * j + (6 - L.length) + k + 1) =
          some ⟨p.1, bd, if p.2 < 0 then -p.2 else p.2 / 2, 0⟩ := by
        rw [show 12 * j + (6 - L.length) + k + 1 = 12 * j + (7 - L.length + k) by omega,
          step_blk (by omega) (by omega), hb]
        exact linStep_at hk' (by omega)
      have hV := Vp_step (n := n) (τ := τ) (u := u) hst (by omega)
      rw [show 12 * j + (6 - L.length) + k + 1 - 1 = 12 * j + (6 - L.length) + k by omega] at hV
      -- the previous column at row `ρ - 1`
      have hprev := ih (by omega) (ρ - 1) (by unfold H; omega) (by
        intro h0
        have hlt : L[k - 1].1 < p.1 := by
          have := List.pairwise_iff_getElem.1 hsort (k - 1) k (by omega) hk' (by omega)
          rw [hp]; exact this
        omega)
      -- the value added by the junction
      have hadd : ((((if p.2 < 0 then -p.2 else p.2 / 2) + 0 * τ : ℚ)) : ℝ) *
          (xs n u (ρ - 1) - xs n u ρ) = (p.2 : ℝ) * u p.1 := by
        rw [hρ, hbd]
        split_ifs with hneg
        · rw [show 3 * p.1 + 2 + 0 - 1 = 3 * p.1 + 1 by omega, xs_bd0,
            show 3 * p.1 + 2 + 0 = 3 * p.1 + 2 by omega, xs_lo hpn]
          push_cast; ring
        · rw [show 3 * p.1 + 2 + 1 - 1 = 3 * p.1 + 2 by omega, xs_lo hpn,
            show 3 * p.1 + 2 + 1 = 3 * p.1 + 3 by omega, xs_hi hpn]
          push_cast; ring
      rw [termsVal_take_succ L hk', ← add_assoc,
        show 12 * j + (6 - L.length) + (k + 1) = 12 * j + (6 - L.length) + k + 1 by omega]
      have hmono := Vp_mono (S := S) (n := n) (τ := τ) (u := u) hρr (12 * j + (6 - L.length) + k + 1)
      rw [hadd] at hV
      linarith
  have hfin := key L.length le_rfl (H n - 1) Hm1_lt (fun h => by
    have := hidx _ (List.getElem_mem (show L.length - 1 < L.length by omega))
    unfold H; omega)
  rw [List.take_length, show 12 * j + (6 - L.length) + L.length = 12 * j + 6 by omega] at hfin
  have hfl : fl S τ (12 * j + (6 - L.length)) = l.c1 * τ ^ 2 + l.c2 * τ ^ 4 := by
    unfold fl
    rw [floor_blk (by omega), hb]
    dsimp only
    rw [if_pos (by rw [← hL]; omega)]
  rw [hfl] at hfin
  unfold LinT.val
  push_cast at hfin
  rw [show ((τ : ℝ) ^ 2) ^ 2 = (τ : ℝ) ^ 4 by ring]
  exact hfin

/-! ## `F`-blocks -/

/-- `σ` as a sign. -/
def sgn (σ : Bool) : ℚ := if σ then 1 else -1

theorem fl_fP {j q rs ts : ℕ} {σ : Bool} (hb : (blocks S)[j]? = some (.fP rs ts σ)) (hq : q < 12)
    (h : q ≠ 3 ∧ q ≠ 4 ∧ q ≠ 7 ∧ q ≠ 8) : fl S τ (12 * j + q) = 0 := by
  unfold fl; rw [floor_blk hq, hb]; dsimp only; rw [if_neg (by omega)]; ring

theorem fl_fB {j q rs ts : ℕ} {σ : Bool} (hb : (blocks S)[j]? = some (.fB rs ts σ)) (hq : q < 12)
    (h : q ≠ 6) : fl S τ (12 * j + q) = 0 := by
  unfold fl; rw [floor_blk hq, hb]; dsimp only; rw [if_neg h]; ring

/-- One designated step from a column with floor `0`, read at the top. -/
theorem Vp_one {s ρ : ℕ} {st : StepD} (h0 : fl S τ (s - 1) = 0)
    (hst : step S ρ s = some st) (hρ1 : 1 ≤ ρ) (hρH : ρ ≤ H n - 1) :
    ((st.lam0 + st.lam1 * τ : ℚ) : ℝ) * (xs n u (ρ - 1) - xs n u ρ) ≤ Vp S n τ u ρ s ∧
      Vp S n τ u ρ s ≤ Vp S n τ u (H n - 1) s := by
  have h1 := Vp_step (n := n) (τ := τ) (u := u) hst hρ1
  have h2 := Vp_floor (S := S) (n := n) (τ := τ) (u := u) (ρ - 1) (s - 1)
  rw [h0] at h2
  push_cast at h2
  exact ⟨by linarith, Vp_mono hρH s⟩

/-- Two designated steps in successive columns, from a column with floor `0`. -/
theorem Vp_two {s ρ1 ρ2 : ℕ} {st1 st2 : StepD} (hs : 2 ≤ s) (h0 : fl S τ (s - 2) = 0)
    (h1 : step S ρ1 (s - 1) = some st1) (h2 : step S ρ2 s = some st2) (hρ1 : 1 ≤ ρ1)
    (hρ12 : ρ1 ≤ ρ2 - 1) (hρ2 : ρ2 ≤ H n - 1) :
    ((st1.lam0 + st1.lam1 * τ : ℚ) : ℝ) * (xs n u (ρ1 - 1) - xs n u ρ1) ≤
        Vp S n τ u (H n - 1) (s - 1) ∧
      ((st1.lam0 + st1.lam1 * τ : ℚ) : ℝ) * (xs n u (ρ1 - 1) - xs n u ρ1) +
        ((st2.lam0 + st2.lam1 * τ : ℚ) : ℝ) * (xs n u (ρ2 - 1) - xs n u ρ2) ≤
        Vp S n τ u (H n - 1) s := by
  obtain ⟨a1, a2⟩ := Vp_one (n := n) (τ := τ) (u := u) (s := s - 1) (by rwa [show s - 1 - 1 = s - 2 by omega]) h1 hρ1
    (by omega)
  have b1 := Vp_step (n := n) (τ := τ) (u := u) h2 (by omega)
  have b2 := Vp_mono (S := S) (n := n) (τ := τ) (u := u) hρ12 (s - 1)
  have b3 := Vp_mono (S := S) (n := n) (τ := τ) (u := u) hρ2 s
  refine ⟨a1.trans a2, by linarith⟩

/-- **The supports of `P`.** -/
theorem Vp_P (hW : WF S n) {j rs ts : ℕ} {σ : Bool} (hb : (blocks S)[j]? = some (.fP rs ts σ)) :
    (kk : ℝ) * u rs * (gOf S (j - S.lin.length) - sgn σ * dd + sCo S j * τ) ≤
        Vp S n τ u (H n - 1) (12 * j + 3) ∧
      (kk : ℝ) * u rs * (gOf S (j - S.lin.length) - sgn σ * dd + sCo S j * τ) -
        2 * gOf S (j - S.lin.length) * kk * u rs ≤ Vp S n τ u (H n - 1) (12 * j + 4) := by
  obtain ⟨-, hf, -⟩ := blocks_fP hb
  have hrs : rs < n := (hW.fs _ hf).1
  have hst2 : step S (3 * rs + 4) (12 * j + 4) =
      some ⟨rs, 2, 2 * gOf S (j - S.lin.length) * kk, 0⟩ := by
    rw [step_blk (by norm_num) (by norm_num), hb]
    simp only [pStep, show (4 : ℕ) ≠ 3 by norm_num, if_false, if_true]
  have hH : 3 * rs + 4 ≤ H n - 1 := by unfold H; omega
  have h0 : fl S τ (12 * j + 4 - 2) = 0 := by
    rw [show 12 * j + 4 - 2 = 12 * j + 2 by omega]; exact fl_fP hb (by norm_num) (by omega)
  cases σ
  · have hst1 : step S (3 * rs + 3) (12 * j + 4 - 1) =
        some ⟨rs, 1, kk * (gOf S (j - S.lin.length) + dd) / 2, kk * sCo S j / 2⟩ := by
      rw [show 12 * j + 4 - 1 = 12 * j + 3 by omega, step_blk (by norm_num) (by norm_num), hb]
      simp only [pStep, if_true, Bool.false_eq_true, if_false]
    obtain ⟨a1, a2⟩ := Vp_two (u := u) (by omega) h0 hst1 hst2 (by omega) (by omega) hH
    rw [show 3 * rs + 3 - 1 = 3 * rs + 2 by omega, xs_lo hrs, xs_hi hrs,
      show 12 * j + 4 - 1 = 12 * j + 3 by omega] at a1
    rw [show 3 * rs + 3 - 1 = 3 * rs + 2 by omega, show 3 * rs + 4 - 1 = 3 * rs + 3 by omega,
      xs_lo hrs, xs_hi hrs, xs_bd2] at a2
    simp only [sgn, Bool.false_eq_true, if_false]
    push_cast at a1 a2 ⊢
    constructor <;> linarith
  · have hst1 : step S (3 * rs + 2) (12 * j + 4 - 1) =
        some ⟨rs, 0, kk * (dd - gOf S (j - S.lin.length)), -kk * sCo S j⟩ := by
      rw [show 12 * j + 4 - 1 = 12 * j + 3 by omega, step_blk (by norm_num) (by norm_num), hb]
      simp only [pStep, if_true]
    obtain ⟨a1, a2⟩ := Vp_two (u := u) (by omega) h0 hst1 hst2 (by omega) (by omega) hH
    rw [show 3 * rs + 2 - 1 = 3 * rs + 1 by omega, xs_bd0, xs_lo hrs,
      show 12 * j + 4 - 1 = 12 * j + 3 by omega] at a1
    rw [show 3 * rs + 2 - 1 = 3 * rs + 1 by omega, show 3 * rs + 4 - 1 = 3 * rs + 3 by omega,
      xs_bd0, xs_lo hrs, xs_hi hrs, xs_bd2] at a2
    simp only [sgn, if_true]
    push_cast at a1 a2 ⊢
    constructor <;> linarith

/-- **The supports of `Q`.** -/
theorem Vp_Q (hW : WF S n) {j rs ts : ℕ} {σ : Bool} (hb : (blocks S)[j]? = some (.fP rs ts σ)) :
    (kk : ℝ) * u ts * (gOf S (j - S.lin.length + 1) + sgn σ * DD + sCo S j * τ) ≤
        Vp S n τ u (H n - 1) (12 * j + 7) ∧
      (kk : ℝ) * u ts * (gOf S (j - S.lin.length + 1) + sgn σ * DD + sCo S j * τ) -
        2 * gOf S (j - S.lin.length + 1) * kk * u ts ≤ Vp S n τ u (H n - 1) (12 * j + 8) := by
  obtain ⟨-, hf, -⟩ := blocks_fP hb
  have hts : ts < n := (hW.fs _ hf).2
  have hst2 : step S (3 * ts + 4) (12 * j + 8) =
      some ⟨ts, 2, 2 * gOf S (j - S.lin.length + 1) * kk, 0⟩ := by
    rw [step_blk (by norm_num) (by norm_num), hb]
    simp only [pStep, show (8 : ℕ) ≠ 3 by norm_num, show (8 : ℕ) ≠ 4 by norm_num,
      show (8 : ℕ) ≠ 7 by norm_num, if_false, if_true]
  have hH : 3 * ts + 4 ≤ H n - 1 := by unfold H; omega
  have h0 : fl S τ (12 * j + 8 - 2) = 0 := by
    rw [show 12 * j + 8 - 2 = 12 * j + 6 by omega]; exact fl_fP hb (by norm_num) (by omega)
  cases σ
  · have hst1 : step S (3 * ts + 2) (12 * j + 8 - 1) =
        some ⟨ts, 0, kk * (DD - gOf S (j - S.lin.length + 1)), -kk * sCo S j⟩ := by
      rw [show 12 * j + 8 - 1 = 12 * j + 7 by omega, step_blk (by norm_num) (by norm_num), hb]
      simp only [pStep, show (7 : ℕ) ≠ 3 by norm_num, show (7 : ℕ) ≠ 4 by norm_num, if_false,
        if_true, Bool.false_eq_true]
    obtain ⟨a1, a2⟩ := Vp_two (u := u) (by omega) h0 hst1 hst2 (by omega) (by omega) hH
    rw [show 3 * ts + 2 - 1 = 3 * ts + 1 by omega, xs_bd0, xs_lo hts,
      show 12 * j + 8 - 1 = 12 * j + 7 by omega] at a1
    rw [show 3 * ts + 2 - 1 = 3 * ts + 1 by omega, show 3 * ts + 4 - 1 = 3 * ts + 3 by omega,
      xs_bd0, xs_lo hts, xs_hi hts, xs_bd2] at a2
    simp only [sgn, Bool.false_eq_true, if_false]
    push_cast at a1 a2 ⊢
    constructor <;> linarith
  · have hst1 : step S (3 * ts + 3) (12 * j + 8 - 1) =
        some ⟨ts, 1, kk * (gOf S (j - S.lin.length + 1) + DD) / 2, kk * sCo S j / 2⟩ := by
      rw [show 12 * j + 8 - 1 = 12 * j + 7 by omega, step_blk (by norm_num) (by norm_num), hb]
      simp only [pStep, show (7 : ℕ) ≠ 3 by norm_num, show (7 : ℕ) ≠ 4 by norm_num, if_false,
        if_true]
    obtain ⟨a1, a2⟩ := Vp_two (u := u) (by omega) h0 hst1 hst2 (by omega) (by omega) hH
    rw [show 3 * ts + 3 - 1 = 3 * ts + 2 by omega, xs_lo hts, xs_hi hts,
      show 12 * j + 8 - 1 = 12 * j + 7 by omega] at a1
    rw [show 3 * ts + 3 - 1 = 3 * ts + 2 by omega, show 3 * ts + 4 - 1 = 3 * ts + 3 by omega,
      xs_lo hts, xs_hi hts, xs_bd2] at a2
    simp only [sgn, if_true]
    push_cast at a1 a2 ⊢
    constructor <;> linarith

/-- **The output of a balance block.** -/
theorem Vp_B (hW : WF S n) {j rs ts : ℕ} {σ : Bool} (hb : (blocks S)[j]? = some (.fB rs ts σ)) :
    -((kk : ℝ) * u ts * (sgn σ * DD + 9 / 2 * τ)) ≤ Vp S n τ u (H n - 1) (12 * j + 6) := by
  obtain ⟨-, hf⟩ := blocks_fB hb
  have hts : ts < n := (hW.fs _ hf).2
  have hH : 3 * ts + 3 ≤ H n - 1 := by unfold H; omega
  have h0 : fl S τ (12 * j + 6 - 1) = 0 := by
    rw [show 12 * j + 6 - 1 = 12 * j + 5 by omega]; exact fl_fB hb (by norm_num) (by omega)
  cases σ
  · have hst : step S (3 * ts + 3) (12 * j + 6) = some ⟨ts, 1, kk * DD / 2, -(9 * kk / 4)⟩ := by
      rw [step_blk (by norm_num) (by norm_num), hb]
      simp only [bStep, if_true, Bool.false_eq_true, if_false]
    obtain ⟨a1, a2⟩ := Vp_one (n := n) (u := u) h0 hst (by omega) hH
    rw [show 3 * ts + 3 - 1 = 3 * ts + 2 by omega, xs_lo hts, xs_hi hts] at a1
    simp only [sgn, Bool.false_eq_true, if_false]
    push_cast at a1 ⊢
    linarith
  · have hst : step S (3 * ts + 2) (12 * j + 6) = some ⟨ts, 0, kk * DD, 9 * kk / 2⟩ := by
      rw [step_blk (by norm_num) (by norm_num), hb]
      simp only [bStep, if_true]
    obtain ⟨a1, a2⟩ := Vp_one (n := n) (u := u) h0 hst (by omega) (by omega)
    rw [show 3 * ts + 2 - 1 = 3 * ts + 1 by omega, xs_bd0, xs_lo hts] at a1
    simp only [sgn, if_true]
    push_cast at a1 ⊢
    linarith

/-- Columns with floor `0` have nonnegative path values. -/
theorem Vp_nonneg {s : ℕ} (h : fl S τ s = 0) (r : ℕ) : 0 ≤ Vp S n τ u r s := by
  have := Vp_floor (S := S) (n := n) (τ := τ) (u := u) r s
  rw [h] at this; push_cast at this; exact this

theorem fl_lin_out {j : ℕ} {l : LinT} (hW : WF S n) (hb : (blocks S)[j]? = some (.lin l)) :
    fl S τ (12 * j + 6) = 0 := by
  obtain ⟨-, hl⟩ := blocks_lin hb
  have := hW.len l hl
  unfold fl; rw [floor_blk (by norm_num), hb]; dsimp only
  rw [if_neg (by omega), if_neg (by omega)]; ring

end Hull.Cham.Lay
