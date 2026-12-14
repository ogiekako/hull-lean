import Per.Sound
import Per.CYes
import Per.TmplFact

/-!
# Explicit parameters for the perimeter reduction

Given a core instance `C` in normal form (`Core.WF C`) and a uniform output angle
`σ = (1 / 2 : ℚ) ^ q` with `33 * B + 340 ≤ q` (where `B = BOf (12 * mOf C (kOf C) + 6)`),
this file defines all parameters of the perimeter layout explicitly (`kOf`, `mOf`, `BOf`,
`αηOf`, `lparOf`, `tall0`, `BqOf`), checks every hypothesis of `Sys.sound` (Per/Sound.lean) and
`Sys.complete` (Per/CYes.lean), and establishes the reduction equivalence `core_iff_outIn`.
-/

namespace Hull.Per.Param

open Hull.Cham Hull.Core Hull.Core.Expand Hull.Per Real ConnLean Schoenflies

/-! ## Explicit parameter definitions -/

def kOf (C : Core.Instance) : ℕ := 2 * 10 ^ 4 * (Core.Expand.sz C) ^ 3 + 2000

def mOf (C : Core.Instance) (k : ℕ) : ℕ :=
  Core.Expand.nO C + (Sys.tests C k).length + Sys.nSig C k + 1

def BOf (N : ℕ) : ℕ := Nat.log 2 N + 1

def αηOf (B : ℕ) : ℚ := (1 / 2 : ℚ) ^ (2 * B + 30)

def lparOf (m : ℕ) : LPar :=
  let B := BOf (12 * m + 6)
  { m := m
    η := (1 / 2 : ℚ) ^ (5 * B + 25)
    ρl := (1 / 2 : ℚ) ^ (4 * B + 25)
    δa := (1 / 2 : ℚ) ^ (B + 20)
    p := (1 / 2 : ℚ) ^ (31 * B + 300)
    D := (1 / 2 : ℚ) ^ (32 * B + 330)
    ε := (1 / 2 : ℚ) ^ (62 * B + 620)
    F := 26
    pl := (1 / 2 : ℚ) ^ (4 * B + 15) }

def tall0 (nB : ℕ) : Fin nB → Fin 2 → Bool := fun _ e => decide (e = 0)

def BqOf (C : Core.Instance) (k : ℕ) (σ αη : ℚ) (Pa : LPar) : ℚ :=
  let G := Sys.sys C k σ αη
  G.P0q Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) +
    8 * Pa.ε * ((1 / 2 : ℚ) ^ k) * C.2.2

theorem tall0_flip (nB : ℕ) (b : Fin nB) : tall0 nB b 1 = !tall0 nB b 0 := by
  simp [tall0]

/-! ## Power-of-two arithmetic helpers (avoiding large exponent evaluation) -/

private theorem q_half_pos (n : ℕ) : (0 : ℚ) < (1 / 2 : ℚ) ^ n := by positivity

private theorem q_two_pos (n : ℕ) : (0 : ℚ) < (2 : ℚ) ^ n := by positivity

private theorem q_half_anti {a b : ℕ} (h : a ≤ b) : (1 / 2 : ℚ) ^ b ≤ (1 / 2 : ℚ) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem q_two_mul_half_eq {a b c : ℕ} (h : a + c = b) :
    (2 : ℚ) ^ a * (1 / 2 : ℚ) ^ b = (1 / 2 : ℚ) ^ c := by
  rw [← h, pow_add, ← mul_assoc, ← mul_pow]; norm_num

private theorem q_half_mul_two_eq {a b c : ℕ} (h : a + c = b) :
    (1 / 2 : ℚ) ^ b * (2 : ℚ) ^ a = (1 / 2 : ℚ) ^ c := by
  rw [mul_comm, q_two_mul_half_eq h]

private theorem q_two_mul_two_eq {a b c : ℕ} (h : a + b = c) :
    (2 : ℚ) ^ a * (2 : ℚ) ^ b = (2 : ℚ) ^ c := by
  rw [← h, pow_add]

private theorem q_half_mul_eq {a b c : ℕ} (h : a + b = c) :
    (1 / 2 : ℚ) ^ a * (1 / 2 : ℚ) ^ b = (1 / 2 : ℚ) ^ c := by
  rw [← h, pow_add]

private theorem q_half_div_pow_eq {a b c : ℕ} (h : a + b = c) :
    (1 / 2 : ℚ) ^ c = (1 / 2 : ℚ) ^ a / (2 : ℚ) ^ b := by
  rw [← h, pow_add, one_div, inv_pow, inv_pow, div_eq_mul_inv]

private theorem q_inv_two_pow (a : ℕ) : (1 : ℚ) / (2 : ℚ) ^ a = (1 / 2 : ℚ) ^ a := by
  rw [one_div, one_div, inv_pow]

private theorem r_half_pos (n : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity

private theorem r_two_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n := by positivity

private theorem r_half_anti {a b : ℕ} (h : a ≤ b) : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem r_half_lt {a b : ℕ} (h : a < b) : (1 / 2 : ℝ) ^ b < (1 / 2 : ℝ) ^ a :=
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

private theorem r_two_mul_half_eq {a b c : ℕ} (h : a + c = b) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ c := by
  rw [← h, pow_add, ← mul_assoc, ← mul_pow]; norm_num

private theorem r_half_mul_two_eq {a b c : ℕ} (h : a + c = b) :
    (1 / 2 : ℝ) ^ b * (2 : ℝ) ^ a = (1 / 2 : ℝ) ^ c := by
  rw [mul_comm, r_two_mul_half_eq h]

private theorem r_two_mul_half_two {a b c : ℕ} (h : b + c = a) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← h, pow_add, mul_comm ((2 : ℝ) ^ b), mul_assoc, ← mul_pow]; norm_num

private theorem r_half_div_pow_eq {a b c : ℕ} (h : a + b = c) :
    (1 / 2 : ℝ) ^ c = (1 / 2 : ℝ) ^ a / (2 : ℝ) ^ b := by
  rw [← h, pow_add, one_div, inv_pow, inv_pow, div_eq_mul_inv]

private theorem r_half_add_self {a b : ℕ} (h : a + 1 = b) :
    (1 / 2 : ℝ) ^ b + (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ a := by
  rw [r_half_div_pow_eq (a := a) (b := 1) h, pow_one]; ring

private theorem r_two_add_self {a b : ℕ} (h : a + 1 = b) :
    (2 : ℝ) ^ a + (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
  rw [← h, pow_succ]; ring

private theorem r_two_mul_two_eq {a b c : ℕ} (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← h, pow_add]

private theorem r_half_mul_eq {a b c : ℕ} (h : a + b = c) :
    (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ c := by
  rw [← h, pow_add]

private theorem r_half_sq_eq {a c : ℕ} (h : 2 * a = c) :
    ((1 / 2 : ℝ) ^ a) ^ 2 = (1 / 2 : ℝ) ^ c := by
  rw [← pow_mul, show a * 2 = c by omega]

private theorem r_half_div_two {a b : ℕ} (h : a + 1 = b) :
    (1 / 2 : ℝ) ^ a / 2 = (1 / 2 : ℝ) ^ b := by
  rw [r_half_div_pow_eq (a := a) (b := 1) h, pow_one]

private theorem one_le_four_mul_sq_one_sub {x : ℝ} (h : x ≤ 1 / 2) :
    1 ≤ (1 - x) ^ 2 * 4 := by nlinarith

private theorem four_mul_le_sixteen {a b : ℝ} (h0 : 0 ≤ b) (h : a ≤ b) :
    4 * (a + b + b) ≤ (2 : ℝ) ^ 4 * b := by norm_num; linarith

private theorem r_cast_half (n : ℕ) : (((1 / 2 : ℚ) ^ n : ℚ) : ℝ) = (1 / 2 : ℝ) ^ n := by
  push_cast; rfl

/-! ## Basic size bounds -/

theorem sz_pos (C : Core.Instance) : 1 ≤ sz C := by unfold sz; omega

theorem kOf_ge (C : Core.Instance) : 2000 ≤ kOf C := by unfold kOf; omega

theorem kOf_pos (C : Core.Instance) : 1 ≤ kOf C := by have := kOf_ge C; omega

theorem mOf_pos (C : Core.Instance) (k : ℕ) : 1 ≤ mOf C k := by unfold mOf; omega

theorem lparOf_N (m : ℕ) : (lparOf m).N = 12 * m + 6 := rfl

theorem N_ge_18 (C : Core.Instance) (k : ℕ) : 18 ≤ (lparOf (mOf C k)).N := by
  have := mOf_pos C k
  rw [lparOf_N]; omega

theorem BOf_ge_5 {N : ℕ} (hN : 18 ≤ N) : 5 ≤ BOf N := by
  unfold BOf
  have h16 : 2 ^ 4 ≤ N := by omega
  have hlog : 4 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h16
  omega

theorem lt_two_pow_BOf (N : ℕ) : N < 2 ^ BOf N :=
  Nat.lt_pow_succ_log_self (by norm_num) N

theorem fixedRows_length_le (C : Core.Instance) : (fixedRows C).length ≤ nR C := by
  unfold nR rows
  rw [List.length_append]
  omega

theorem nS_le_sz (C : Core.Instance) : nS C ≤ 4 * sz C := by
  have := nS_eq C
  have := nB_le (C := C)
  unfold sz
  omega

theorem nSig_le_sz (C : Core.Instance) {k : ℕ} (hk : 5 ≤ k) :
    Sys.nSig C k ≤ 3 * k * sz C := by
  have hS := nS_le_sz C
  have hO : nO C ≤ sz C := by unfold sz; omega
  unfold Sys.nSig
  nlinarith

theorem nOrd_le_sz (C : Core.Instance) {k : ℕ} (hk : 10 ≤ k) :
    Sys.nOrd C k ≤ 5 * k * sz C := by
  have hF1 : (fixedRows C).length ≤ nR C := fixedRows_length_le C
  have hF2 : nR C + 1 ≤ 10 * sz C := nR_add_one_le
  have hF : (fixedRows C).length ≤ 10 * sz C := by omega
  have hH := Sys.halvAll_length C k
  have hO : nO C ≤ sz C := by unfold sz; omega
  have hord : Sys.nOrd C k = (fixedRows C).length + (Sys.halvAll C k).length := by
    simp [Sys.nOrd, Sys.ordRaw]
  rw [hord, hH]
  nlinarith

theorem tests_length_le_sz (C : Core.Instance) {k : ℕ} (hk : 10 ≤ k) :
    (Sys.tests C k).length ≤ 6 * k * sz C := by
  rw [Sys.length_tests]
  have hB : nB C ≤ sz C := (nB_le (C := C)).trans (by unfold sz; omega)
  have hO : nO C ≤ sz C := by unfold sz; omega
  have hOrd := nOrd_le_sz C hk
  nlinarith

theorem mOf_le_sz (C : Core.Instance) {k : ℕ} (hk : 10 ≤ k) :
    mOf C k ≤ 11 * k * sz C := by
  have h1 := tests_length_le_sz C hk
  have h2 := nSig_le_sz C (k := k) (by omega)
  have hO : nO C ≤ sz C := by unfold sz; omega
  have hsz := sz_pos C
  unfold mOf
  nlinarith

theorem BOf_le_sz (C : Core.Instance) :
    BOf (12 * mOf C (kOf C) + 6) ≤ 4 * sz C + 22 := by
  set k := kOf C
  set s := sz C
  have hs : 1 ≤ s := sz_pos C
  have hk : 10 ≤ k := by have := kOf_ge C; omega
  have hm := mOf_le_sz C hk
  have hk_le : k ≤ 22000 * s ^ 3 := by
    have h1 : 1 ≤ s ^ 3 := Nat.one_le_pow 3 s hs
    change 2 * 10 ^ 4 * s ^ 3 + 2000 ≤ 22000 * s ^ 3
    nlinarith
  have hN1 : 12 * mOf C k + 6 ≤ 140 * k * s := by
    have hks : 1 ≤ k * s := Nat.mul_pos (by omega) hs
    nlinarith
  have hN2 : 140 * k * s ≤ 3080000 * s ^ 4 := by
    have : 140 * k * s ≤ 140 * (22000 * s ^ 3) * s :=
      Nat.mul_le_mul_right s (Nat.mul_le_mul_left 140 hk_le)
    calc 140 * k * s ≤ 140 * (22000 * s ^ 3) * s := this
      _ = 3080000 * s ^ 4 := by ring
  have hs_pow : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  have hs4 : s ^ 4 ≤ 2 ^ (4 * s) := by
    calc s ^ 4 ≤ (2 ^ s) ^ 4 := Nat.pow_le_pow_left hs_pow 4
      _ = 2 ^ (4 * s) := by rw [← pow_mul, mul_comm]
  have hNlt : 12 * mOf C k + 6 < 2 ^ (4 * s + 22) := by
    have h1 : 3080000 < 2 ^ 22 := by norm_num
    have h2 : 3080000 * s ^ 4 < 2 ^ 22 * 2 ^ (4 * s) := by
      have hpos : 0 < 2 ^ (4 * s) := by positivity
      calc 3080000 * s ^ 4 ≤ 3080000 * 2 ^ (4 * s) := Nat.mul_le_mul_left _ hs4
        _ < 2 ^ 22 * 2 ^ (4 * s) := Nat.mul_lt_mul_of_pos_right h1 hpos
    rw [pow_add, mul_comm (2 ^ (4 * s))]
    omega
  have hlog : Nat.log 2 (12 * mOf C k + 6) < 4 * s + 22 :=
    Nat.log_lt_of_lt_pow (by omega) hNlt
  unfold BOf
  omega

theorem kOf_ge_exp (C : Core.Instance) :
    10 ^ 4 * (sz C) ^ 3 + (32 * BOf (12 * mOf C (kOf C) + 6) + 340) ≤ kOf C := by
  have hB : BOf (12 * mOf C (kOf C) + 6) ≤ 4 * sz C + 22 := BOf_le_sz C
  have hs : 1 ≤ sz C := sz_pos C
  have hcube : sz C ≤ (sz C) ^ 3 := by
    have h1 : 1 ≤ (sz C) ^ 2 := Nat.one_le_pow 2 _ hs
    nlinarith
  have hdef : kOf C = 2 * 10 ^ 4 * (sz C) ^ 3 + 2000 := rfl
  omega

/-! ## Bounds on `P0q - (perK w N + 2 * w)` -/

section P0qBounds

noncomputable section

/-- For an edge along a unit direction `(c, s)` (`c > 0`, `c² + s² = 1`) with slope `|s/c| ≤ M`,
its excess length over its horizontal run `dx ≥ 0` lies in `[0, (M² / 2) dx]`. -/
private theorem unit_edge_excess {c s dx dy M : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (hc : 0 < c)
    (hdx : 0 ≤ dx) (hdy : dy = dx * (s / c)) (hM : |s / c| ≤ M) :
    0 ≤ (c * dx + s * dy) - dx ∧ (c * dx + s * dy) - dx ≤ M ^ 2 / 2 * dx := by
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  have heq : (c * dx + s * dy) - dx = dx * ((1 - c) / c) := by
    rw [hdy]; field_simp; linear_combination dx * hu
  rw [heq]
  constructor
  · exact mul_nonneg hdx (div_nonneg (by linarith) hc.le)
  · have hsc2 : (s / c) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (s / c)]; exact pow_le_pow_left₀ (abs_nonneg _) hM 2
    have hs2 : s ^ 2 ≤ c ^ 2 * M ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsc2 (sq_nonneg c)
      rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')] at this
    have h1c : (1 - c) / c ≤ M ^ 2 / 2 := by
      rw [div_le_div_iff₀ hc (by norm_num)]
      have hfac : (1 - c) * (1 + c) = s ^ 2 := by nlinarith
      have hpos : 0 < 1 + c := by linarith
      have hle : (1 - c) * (1 + c) ≤ c ^ 2 * M ^ 2 := by linarith
      have h2c : 2 * c ≤ 1 + c := by linarith
      nlinarith [sq_nonneg M, mul_le_mul_of_nonneg_right h2c (mul_nonneg hc.le (sq_nonneg M))]
    exact (mul_le_mul_of_nonneg_left h1c hdx).trans (le_of_eq (mul_comm _ _))

/-- Lower bound for the excess of an edge along a unit direction `(c, s)` with `c ≥ 1/2` and
`|s/c| ≥ m`. -/
private theorem unit_edge_excess_ge {c s dx dy m : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (hc : 1 / 2 ≤ c)
    (hdx : 0 ≤ dx) (hdy : dy = dx * (s / c)) (hm0 : 0 ≤ m) (hm : m ≤ |s / c|) :
    m ^ 2 / 3 * dx ≤ (c * dx + s * dy) - dx := by
  have hc0 : 0 < c := by linarith
  have heq : (c * dx + s * dy) - dx = dx * ((1 - c) / c) := by
    rw [hdy]; field_simp; linear_combination dx * hu
  rw [heq]
  have hsc2 : m ^ 2 ≤ (s / c) ^ 2 := by
    rw [← sq_abs (s / c)]; exact pow_le_pow_left₀ hm0 hm 2
  have hs2 : c ^ 2 * m ^ 2 ≤ s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsc2 (sq_nonneg c)
    rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc0.ne')] at this
  have hfac : (1 - c) * (1 + c) = s ^ 2 := by nlinarith
  have hge : m ^ 2 / 3 ≤ (1 - c) / c := by
    rw [div_le_div_iff₀ (by norm_num) hc0]
    have hpos : 0 < 1 + c := by linarith
    have h3c : 1 + c ≤ 3 * c := by linarith
    have h1 : m ^ 2 * c * (1 + c) ≤ 3 * c ^ 2 * m ^ 2 := by
      have := mul_le_mul_of_nonneg_left h3c (mul_nonneg (sq_nonneg m) hc0.le)
      linarith
    have h2 : 3 * c ^ 2 * m ^ 2 ≤ 3 * (1 - c) * (1 + c) := by linarith
    nlinarith
  exact (le_of_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hge hdx)

private theorem nomE_sum_dx (G : GSys) (Pa : LPar) (k : ℕ) :
    ∑ j ∈ Finset.range k, ((CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1) =
      (CLen.Zp G Pa k).1 - (CLen.Zp G Pa 0).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem nomE_excess {G : GSys} {Pa : LPar} (hrp : RoofPar G Pa) {j : ℕ} (hj : j < Pa.m) :
    0 ≤ CLen.nomE G Pa j - ((CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1) ∧
    CLen.nomE G Pa j - ((CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1) ≤
      2 * (Pa.p : ℝ) ^ 2 * ((CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1) := by
  have hdx : 0 ≤ (CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1 := by
    have := CLen.blk_dx hrp j
    change 5 ≤ (CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1 at this
    linarith
  have hdy : (CLen.Zp G Pa (j + 1)).2 - (CLen.Zp G Pa j).2 =
      ((CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1) * ((CLen.dr G Pa j).2 / (CLen.dr G Pa j).1) :=
    CLen.blk_par j
  have hsl : |(CLen.dr G Pa j).2 / (CLen.dr G Pa j).1| ≤ 2 * (Pa.p : ℝ) := by
    change |CLen.sT G Pa j| ≤ _
    rw [CLen.sT_cast]
    have h1 := hrp.abs_slope_tIn_le hj.le
    have h1' : |(slope (G.tIn Pa.D j) : ℝ)| ≤ (Pa.p : ℝ) / 100 := by exact_mod_cast h1
    have hp := CLen.p0 hrp
    linarith
  have ⟨h0, h1⟩ := unit_edge_excess (CLen.dr_unit j) (CLen.dr_pos hrp hj.le) hdx hdy hsl
  refine ⟨h0, h1.trans (le_of_eq (by ring))⟩

/-- **Excess perimeter of the nominal outline over `perK w N + 2 w`**:
it lies in `[N p², 200 N p²]` for every `RoofPar G Pa`. -/
theorem P0q_sub_perK_bounds {G : GSys} {Pa : LPar} (hrp : RoofPar G Pa) :
    (Pa.N : ℝ) * (Pa.p : ℝ) ^ 2 ≤
      (G.P0q Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) : ℝ) -
        (perK (G.wF Pa : ℝ) (Pa.N : ℝ) + 2 * (G.wF Pa : ℝ)) ∧
    (G.P0q Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) : ℝ) -
        (perK (G.wF Pa : ℝ) (Pa.N : ℝ) + 2 * (G.wF Pa : ℝ)) ≤
      200 * (Pa.N : ℝ) * (Pa.p : ℝ) ^ 2 := by
  have hcl : CLen.ClipOK G 1 (fun _ => 0) (fun _ => 0) :=
    ⟨by norm_num, fun _ _ => le_rfl, fun _ _ => le_rfl,
      fun _ _ => by norm_num, fun _ _ => by norm_num⟩
  have hclip0 : Core.clip G.σ 0 0 = 0 := by simp [Core.clip]
  have hlen := CLen.len_eq' hrp hcl
  simp only [hclip0, Finset.sum_const_zero, mul_zero, add_zero] at hlen
  rw [CLen.plen_Uc hrp hcl, CLen.plen_Lc] at hlen
  have hclipT0 : ∑ j ∈ Finset.range Pa.m, CLen.clipT G (fun _ => 0) (fun _ => 0) j = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [CLen.clipT, CLen.eff, Core.clip]
  rw [hclipT0, mul_zero, add_zero] at hlen
  rw [(CLen.e_V1V2 (G := G) (Pa := Pa)).2.2, (CLen.e_V2post1 hrp).2.2,
    (CLen.e_post2RF hrp).2.2, (CLen.e_RFV3 hrp).2.2,
    (CLen.e_V6V5 (G := G) (Pa := Pa)).2.2, (CLen.e_V5BF hrp).2.2,
    (CLen.e_BFV4 hrp).2.2] at hlen
  set E2p := ((edc (21 * Pa.p / 80) : ℝ) * ((CLen.zr G Pa .post1).1 - (CLen.zr G Pa .V2).1) +
      (eds (21 * Pa.p / 80) : ℝ) * ((CLen.zr G Pa .post1).2 - (CLen.zr G Pa .V2).2)) -
      ((CLen.zr G Pa .post1).1 - (CLen.zr G Pa .V2).1)
  set Em := ∑ j ∈ Finset.range Pa.m,
      (CLen.nomE G Pa j - ((CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1))
  set Elast := ((CLen.dr G Pa Pa.m).1 * ((CLen.zr G Pa .post2).1 - (CLen.Zp G Pa Pa.m).1) +
      (CLen.dr G Pa Pa.m).2 * ((CLen.zr G Pa .post2).2 - (CLen.Zp G Pa Pa.m).2)) -
      ((CLen.zr G Pa .post2).1 - (CLen.Zp G Pa Pa.m).1)
  set EpR := ((edc (-(Pa.p / 8)) : ℝ) * ((CLen.zr G Pa .RF).1 - (CLen.zr G Pa .post2).1) +
      (eds (-(Pa.p / 8)) : ℝ) * ((CLen.zr G Pa .RF).2 - (CLen.zr G Pa .post2).2)) -
      ((CLen.zr G Pa .RF).1 - (CLen.zr G Pa .post2).1)
  set ER3 := ((edc (Pa.p / 4) : ℝ) * ((CLen.zr G Pa .V3).1 - (CLen.zr G Pa .RF).1) +
      (-(eds (Pa.p / 4) : ℝ)) * ((CLen.zr G Pa .V3).2 - (CLen.zr G Pa .RF).2)) -
      ((CLen.zr G Pa .V3).1 - (CLen.zr G Pa .RF).1)
  set E5B := ((edc (21 * Pa.p / 80) : ℝ) * ((CLen.zr G Pa .BF).1 - (CLen.zr G Pa .V5).1) +
      (-(eds (21 * Pa.p / 80) : ℝ)) * ((CLen.zr G Pa .BF).2 - (CLen.zr G Pa .V5).2)) -
      ((CLen.zr G Pa .BF).1 - (CLen.zr G Pa .V5).1)
  set EB4 := ((edc (Pa.p / 4) : ℝ) * ((CLen.zr G Pa .V4).1 - (CLen.zr G Pa .BF).1) +
      (eds (Pa.p / 4) : ℝ) * ((CLen.zr G Pa .V4).2 - (CLen.zr G Pa .BF).2)) -
      ((CLen.zr G Pa .V4).1 - (CLen.zr G Pa .BF).1)
  have hdiff :
      (G.P0q Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) : ℝ) -
        (perK (G.wF Pa : ℝ) (Pa.N : ℝ) + 2 * (G.wF Pa : ℝ)) =
      E2p + Em + Elast + EpR + ER3 + E5B + EB4 := by
    rw [← hlen]
    have hEm : Em = (∑ j ∈ Finset.range Pa.m, CLen.nomE G Pa j) -
        ((CLen.Zp G Pa Pa.m).1 - (CLen.Zp G Pa 0).1) := by
      show (∑ j ∈ Finset.range Pa.m, (CLen.nomE G Pa j -
          ((CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1))) = _
      rw [Finset.sum_sub_distrib, nomE_sum_dx]
    rw [hEm]
    simp only [E2p, Elast, EpR, ER3, E5B, EB4, CLen.Zp, CLen.zr_V1, CLen.zr_V2, CLen.zr_V3,
      CLen.zr_V4, CLen.zr_V5, CLen.zr_V6, CLen.zr_BF, CLen.zr_RF, CLen.zr_post1, CLen.zr_post2,
      perK]
    ring
  rw [hdiff]
  have hp0 := CLen.p0 hrp
  have ha0_ge := CLen.a0_ge hrp
  have ha0_le := CLen.a0_le hrp
  have hb0_ge := CLen.b0_ge hrp
  have hb0_le := CLen.b0_le hrp
  have ha_abs : |(eds (21 * Pa.p / 80) : ℝ) / (edc (21 * Pa.p / 80) : ℝ)| ≤ 2 * (Pa.p : ℝ) := by
    rw [← CLen.a0_cast, abs_of_pos (by linarith only [hp0, ha0_ge])]; linarith only [hp0, ha0_le]
  have hb_abs : |(eds (Pa.p / 4) : ℝ) / (edc (Pa.p / 4) : ℝ)| ≤ 2 * (Pa.p : ℝ) := by
    rw [← CLen.b0_cast, abs_of_pos (by linarith only [hp0, hb0_ge])]; linarith only [hp0, hb0_le]
  have hR_abs : |(eds (-(Pa.p / 8)) : ℝ) / (edc (-(Pa.p / 8)) : ℝ)| ≤ 2 * (Pa.p : ℝ) := by
    rw [← CLen.slope_cast]
    have h1 := hrp.slope_last_near
    have h2 := hrp.p3_le
    have h3 : |slope (-(Pa.p / 8))| ≤ Pa.p := by
      have := abs_le.1 h1
      rw [abs_le]; constructor <;> linarith only [this.1, this.2, h2, hrp.p0]
    have h3' : |(slope (-(Pa.p / 8)) : ℝ)| ≤ (Pa.p : ℝ) := by exact_mod_cast h3
    linarith only [h3', hp0]
  have hE2p : 0 ≤ E2p ∧ E2p ≤ 2 * (Pa.p : ℝ) ^ 2 * ((CLen.zr G Pa .post1).1 - (CLen.zr G Pa .V2).1) := by
    have hdx : 0 ≤ (CLen.zr G Pa .post1).1 - (CLen.zr G Pa .V2).1 :=
      sub_nonneg.2 (CLen.e_V2post1 hrp).1.le
    have hdy : (CLen.zr G Pa .post1).2 - (CLen.zr G Pa .V2).2 =
        ((CLen.zr G Pa .post1).1 - (CLen.zr G Pa .V2).1) *
          ((eds (21 * Pa.p / 80) : ℝ) / (edc (21 * Pa.p / 80) : ℝ)) := by
      simp only [CLen.zr_V2, CLen.zr_post1]; rw [CLen.h0_eq, CLen.a0_cast]; ring
    have ⟨a, b⟩ := unit_edge_excess (CLen.edc_sq_add_eds_sq_real _)
      (CLen.edc_pos (CLen.small_a hrp)) hdx hdy ha_abs
    exact ⟨a, b.trans (le_of_eq (by ring))⟩
  have hEm_b : 0 ≤ Em ∧ Em ≤ 2 * (Pa.p : ℝ) ^ 2 * ((CLen.Zp G Pa Pa.m).1 - (CLen.Zp G Pa 0).1) := by
    constructor
    · exact Finset.sum_nonneg fun j hj => (nomE_excess hrp (Finset.mem_range.1 hj)).1
    · calc Em ≤ ∑ j ∈ Finset.range Pa.m,
            2 * (Pa.p : ℝ) ^ 2 * ((CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1) :=
          Finset.sum_le_sum fun j hj => (nomE_excess hrp (Finset.mem_range.1 hj)).2
        _ = 2 * (Pa.p : ℝ) ^ 2 *
            ∑ j ∈ Finset.range Pa.m, ((CLen.Zp G Pa (j + 1)).1 - (CLen.Zp G Pa j).1) := by
          rw [← Finset.mul_sum]
        _ = 2 * (Pa.p : ℝ) ^ 2 * ((CLen.Zp G Pa Pa.m).1 - (CLen.Zp G Pa 0).1) := by
          rw [nomE_sum_dx]
  have hElast : 0 ≤ Elast ∧ Elast ≤ 2 * (Pa.p : ℝ) ^ 2 * ((CLen.zr G Pa .post2).1 - (CLen.Zp G Pa Pa.m).1) := by
    have hdx : 0 ≤ (CLen.zr G Pa .post2).1 - (CLen.Zp G Pa Pa.m).1 := by
      have := CLen.post2_dx hrp; linarith only [this]
    have hsl : |(CLen.dr G Pa Pa.m).2 / (CLen.dr G Pa Pa.m).1| ≤ 2 * (Pa.p : ℝ) := by
      change |CLen.sT G Pa Pa.m| ≤ _
      rw [CLen.sT_cast]
      have h1' : |(slope (G.tIn Pa.D Pa.m) : ℝ)| ≤ (Pa.p : ℝ) / 100 := by
        exact_mod_cast hrp.abs_slope_tIn_le le_rfl
      linarith only [h1', hp0]
    have ⟨a, b⟩ := unit_edge_excess (CLen.dr_unit Pa.m) (CLen.dr_pos hrp le_rfl) hdx
      CLen.post2_par hsl
    exact ⟨a, b.trans (le_of_eq (by ring))⟩
  have hEpR : 0 ≤ EpR ∧ EpR ≤ 2 * (Pa.p : ℝ) ^ 2 * ((CLen.zr G Pa .RF).1 - (CLen.zr G Pa .post2).1) := by
    have hdx : 0 ≤ (CLen.zr G Pa .RF).1 - (CLen.zr G Pa .post2).1 :=
      sub_nonneg.2 (CLen.e_post2RF hrp).1.le
    have hdy : (CLen.zr G Pa .RF).2 - (CLen.zr G Pa .post2).2 =
        ((CLen.zr G Pa .RF).1 - (CLen.zr G Pa .post2).1) *
          ((eds (-(Pa.p / 8)) : ℝ) / (edc (-(Pa.p / 8)) : ℝ)) := by
      simp only [CLen.zr_post2, CLen.zr_RF]; rw [CLen.J_eq, CLen.slope_cast]; ring
    have ⟨a, b⟩ := unit_edge_excess (CLen.edc_sq_add_eds_sq_real _)
      (CLen.edc_pos (CLen.small_R hrp)) hdx hdy hR_abs
    exact ⟨a, b.trans (le_of_eq (by ring))⟩
  have hER3 : 0 ≤ ER3 ∧ ER3 ≤ 2 * (Pa.p : ℝ) ^ 2 * ((CLen.zr G Pa .V3).1 - (CLen.zr G Pa .RF).1) := by
    have hdx : 0 ≤ (CLen.zr G Pa .V3).1 - (CLen.zr G Pa .RF).1 :=
      sub_nonneg.2 (CLen.e_RFV3 hrp).1.le
    have hdy : (CLen.zr G Pa .V3).2 - (CLen.zr G Pa .RF).2 =
        ((CLen.zr G Pa .V3).1 - (CLen.zr G Pa .RF).1) *
          ((-(eds (Pa.p / 4) : ℝ)) / (edc (Pa.p / 4) : ℝ)) := by
      simp only [CLen.zr_RF, CLen.zr_V3]
      have := CLen.close_real hrp
      rw [CLen.b0_cast] at this
      linear_combination -this
    have habs : |(-(eds (Pa.p / 4) : ℝ)) / (edc (Pa.p / 4) : ℝ)| ≤ 2 * (Pa.p : ℝ) := by
      rw [neg_div, abs_neg]; exact hb_abs
    have ⟨a, b⟩ := unit_edge_excess (by rw [neg_sq]; exact CLen.edc_sq_add_eds_sq_real _)
      (CLen.edc_pos (CLen.small_b hrp)) hdx hdy habs
    exact ⟨a, b.trans (le_of_eq (by ring))⟩
  have hE5B_dy : (CLen.zr G Pa .BF).2 - (CLen.zr G Pa .V5).2 =
      ((CLen.zr G Pa .BF).1 - (CLen.zr G Pa .V5).1) *
        ((-(eds (21 * Pa.p / 80) : ℝ)) / (edc (21 * Pa.p / 80) : ℝ)) := by
    simp only [CLen.zr_V5, CLen.zr_BF]
    have e : (G.hb Pa : ℝ) = Pa.a₀ * ((G.xb Pa : ℝ) + G.wF Pa - 17 * Pa.N / 12) := by
      simp [GSys.hb, LPar.A]
    rw [e, CLen.a0_cast]; ring
  have hE5B : 0 ≤ E5B ∧ E5B ≤ 2 * (Pa.p : ℝ) ^ 2 * ((CLen.zr G Pa .BF).1 - (CLen.zr G Pa .V5).1) := by
    have hdx : 0 ≤ (CLen.zr G Pa .BF).1 - (CLen.zr G Pa .V5).1 :=
      sub_nonneg.2 (CLen.e_V5BF hrp).1.le
    have habs : |(-(eds (21 * Pa.p / 80) : ℝ)) / (edc (21 * Pa.p / 80) : ℝ)| ≤ 2 * (Pa.p : ℝ) := by
      rw [neg_div, abs_neg]; exact ha_abs
    have ⟨a, b⟩ := unit_edge_excess (by rw [neg_sq]; exact CLen.edc_sq_add_eds_sq_real _)
      (CLen.edc_pos (CLen.small_a hrp)) hdx hE5B_dy habs
    exact ⟨a, b.trans (le_of_eq (by ring))⟩
  have hEB4 : 0 ≤ EB4 ∧ EB4 ≤ 2 * (Pa.p : ℝ) ^ 2 * ((CLen.zr G Pa .V4).1 - (CLen.zr G Pa .BF).1) := by
    have hdx : 0 ≤ (CLen.zr G Pa .V4).1 - (CLen.zr G Pa .BF).1 :=
      sub_nonneg.2 (CLen.e_BFV4 hrp).1.le
    have hdy : (CLen.zr G Pa .V4).2 - (CLen.zr G Pa .BF).2 =
        ((CLen.zr G Pa .V4).1 - (CLen.zr G Pa .BF).1) *
          ((eds (Pa.p / 4) : ℝ) / (edc (Pa.p / 4) : ℝ)) := by
      simp only [CLen.zr_BF, CLen.zr_V4]
      have e : (G.hb Pa : ℝ) = Pa.b₀ * ((G.wF Pa : ℝ) - G.xb Pa) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hrp.hb_eq; push_cast at this; exact this
      rw [e, CLen.b0_cast]; ring
    have ⟨a, b⟩ := unit_edge_excess (CLen.edc_sq_add_eds_sq_real _)
      (CLen.edc_pos (CLen.small_b hrp)) hdx hdy hb_abs
    exact ⟨a, b.trans (le_of_eq (by ring))⟩
  have hE5B_ge : (Pa.N : ℝ) * (Pa.p : ℝ) ^ 2 ≤ E5B := by
    have hN0 := CLen.N_pos (Pa := Pa)
    have hdx5 : 5 * (Pa.N : ℝ) ≤ (CLen.zr G Pa .BF).1 - (CLen.zr G Pa .V5).1 := by
      have hw := CLen.w_gt hrp
      have hxb := CLen.xb_pos' hrp
      simp only [CLen.zr_V5, CLen.zr_BF]
      linarith only [hw, hxb, hN0]
    have hc_ge : (1 / 2 : ℝ) ≤ (edc (21 * Pa.p / 80) : ℝ) := by
      have ht := CLen.small_a hrp
      have hd := slope_den_ge ht
      have ht2 := sq_le_of_abs_le_tenth ht
      have hq : (1 / 2 : ℚ) ≤ edc (21 * Pa.p / 80) := by
        unfold edc
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [hd, ht2, sq_nonneg ((21 * Pa.p / 80) ^ 2)]
      have hcast := Rat.cast_le (K := ℝ) |>.2 hq
      push_cast at hcast
      exact hcast
    have hm_ge : (Pa.p : ℝ) ≤ |(-(eds (21 * Pa.p / 80) : ℝ)) / (edc (21 * Pa.p / 80) : ℝ)| := by
      rw [neg_div, abs_neg, ← CLen.a0_cast, abs_of_pos (by linarith only [hp0, ha0_ge])]
      linarith only [hp0, ha0_ge]
    have hlow := unit_edge_excess_ge (by rw [neg_sq]; exact CLen.edc_sq_add_eds_sq_real _)
      hc_ge (by linarith only [hdx5, hN0]) hE5B_dy hp0.le hm_ge
    have hp2 : 0 ≤ (Pa.p : ℝ) ^ 2 := sq_nonneg _
    have hstep := mul_le_mul_of_nonneg_left hdx5 (by positivity : (0 : ℝ) ≤ (Pa.p : ℝ) ^ 2 / 3)
    have h53 : (Pa.N : ℝ) * (Pa.p : ℝ) ^ 2 ≤ (Pa.p : ℝ) ^ 2 / 3 * (5 * (Pa.N : ℝ)) := by
      have : 0 ≤ (Pa.N : ℝ) * (Pa.p : ℝ) ^ 2 := mul_nonneg hN0.le hp2
      linarith only [this]
    exact h53.trans (hstep.trans hlow)
  constructor
  · linarith only [hE2p.1, hEm_b.1, hElast.1, hEpR.1, hER3.1, hEB4.1, hE5B_ge]
  · have hsum_dx :
        ((CLen.zr G Pa .post1).1 - (CLen.zr G Pa .V2).1) +
        ((CLen.Zp G Pa Pa.m).1 - (CLen.Zp G Pa 0).1) +
        ((CLen.zr G Pa .post2).1 - (CLen.Zp G Pa Pa.m).1) +
        ((CLen.zr G Pa .RF).1 - (CLen.zr G Pa .post2).1) +
        ((CLen.zr G Pa .V3).1 - (CLen.zr G Pa .RF).1) +
        ((CLen.zr G Pa .BF).1 - (CLen.zr G Pa .V5).1) +
        ((CLen.zr G Pa .V4).1 - (CLen.zr G Pa .BF).1) =
        4 * (G.wF Pa : ℝ) - 17 * Pa.N / 6 := by
      simp only [CLen.Zp, CLen.zr_V2, CLen.zr_V3, CLen.zr_V4, CLen.zr_V5, CLen.zr_post1]
      ring
    have hw_lt : (G.wF Pa : ℝ) < 12 * Pa.N := by exact_mod_cast hrp.wF_bounds.2
    have hN0 := CLen.N_pos (Pa := Pa)
    have hle1 : E2p + Em + Elast + EpR + ER3 + E5B + EB4 ≤
        2 * (Pa.p : ℝ) ^ 2 * (4 * (G.wF Pa : ℝ) - 17 * Pa.N / 6) := by
      rw [← hsum_dx]
      linarith only [hE2p.2, hEm_b.2, hElast.2, hEpR.2, hER3.2, hE5B.2, hEB4.2]
    have hle2 : 4 * (G.wF Pa : ℝ) - 17 * Pa.N / 6 ≤ 100 * Pa.N := by linarith only [hw_lt, hN0]
    have hp2 : 0 ≤ 2 * (Pa.p : ℝ) ^ 2 := by positivity
    have hle3 := mul_le_mul_of_nonneg_left hle2 hp2
    linarith only [hle1, hle3]

end

end P0qBounds

/-! ## Verification of all hypotheses of `Sys.sound` and `Sys.complete` -/

section Verify

variable (C : Core.Instance) (q : ℕ)

private abbrev kP (C : Core.Instance) : ℕ := kOf C
private abbrev mP (C : Core.Instance) : ℕ := mOf C (kP C)
private def BP (C : Core.Instance) : ℕ := BOf (12 * mOf C (kOf C) + 6)
private abbrev σP (q : ℕ) : ℚ := (1 / 2 : ℚ) ^ q
private abbrev αηP (C : Core.Instance) : ℚ := αηOf (BP C)
private abbrev PaP (C : Core.Instance) : LPar := lparOf (mP C)
private abbrev GP (C : Core.Instance) (q : ℕ) : GSys := Sys.sys C (kP C) (σP q) (αηP C)
private abbrev LP (C : Core.Instance) (q : ℕ) : PLay := (GP C q).play (PaP C)

private theorem PaP_η : (PaP C).η = (1 / 2 : ℚ) ^ (5 * BP C + 25) := rfl
private theorem PaP_ρl : (PaP C).ρl = (1 / 2 : ℚ) ^ (4 * BP C + 25) := rfl
private theorem PaP_δa : (PaP C).δa = (1 / 2 : ℚ) ^ (BP C + 20) := rfl
private theorem PaP_p : (PaP C).p = (1 / 2 : ℚ) ^ (31 * BP C + 300) := rfl
private theorem PaP_D : (PaP C).D = (1 / 2 : ℚ) ^ (32 * BP C + 330) := rfl
private theorem PaP_ε : (PaP C).ε = (1 / 2 : ℚ) ^ (62 * BP C + 620) := rfl
private theorem PaP_F : (PaP C).F = 26 := rfl
private theorem PaP_pl : (PaP C).pl = (1 / 2 : ℚ) ^ (4 * BP C + 15) := rfl

private theorem BP_ge_5 : 5 ≤ BP C := BOf_ge_5 (N_ge_18 C (kOf C))

private theorem NP_eq : (PaP C).N = 12 * mP C + 6 := rfl

private theorem NP_lt : (PaP C).N < 2 ^ BP C := lt_two_pow_BOf _

private theorem mP_lt_NP : mP C < (PaP C).N := by rw [NP_eq]; omega

private theorem mP_add_one_lt : mP C + 1 < 2 ^ BP C := by
  have h1 := NP_lt C; rw [NP_eq] at h1; omega

private theorem nSig_lt_mP : Sys.nSig C (kP C) < mP C := by
  change Sys.nSig C (kP C) < nO C + (Sys.tests C (kP C)).length + Sys.nSig C (kP C) + 1; omega

private theorem nO_lt_mP : nO C < mP C := by
  change nO C < nO C + (Sys.tests C (kP C)).length + Sys.nSig C (kP C) + 1; omega

private theorem nC_add_one_le_mP : Sys.nC C (kP C) + 1 ≤ mP C := by
  have ht := Sys.length_tests C (kP C)
  change Sys.nOrd C (kP C) + nO C + 1 ≤ nO C + (Sys.tests C (kP C)).length + Sys.nSig C (kP C) + 1
  omega

private theorem nB_mul_24_lt_NP : 24 * nB C < (PaP C).N := by
  have ht := Sys.length_tests C (kP C)
  have hm : mP C = nO C + (Sys.tests C (kP C)).length + Sys.nSig C (kP C) + 1 := rfl
  rw [NP_eq]; omega

private theorem nB_add_one_le_mP : nB C + 1 ≤ mP C := by
  have ht := Sys.length_tests C (kP C)
  change nB C + 1 ≤ nO C + (Sys.tests C (kP C)).length + Sys.nSig C (kP C) + 1
  omega

private theorem one_add_two_nSig_lt : 1 + 2 * Sys.nSig C (kP C) < 2 ^ BP C := by
  have h1 := nSig_lt_mP C
  have h2 := NP_lt C
  rw [NP_eq] at h2
  omega

private theorem q_cast_nat_lt {a : ℕ} (h : a < 2 ^ BP C) : (a : ℚ) < (2 : ℚ) ^ BP C := by
  exact_mod_cast h

private theorem r_cast_nat_lt {a : ℕ} (h : a < 2 ^ BP C) : (a : ℝ) < (2 : ℝ) ^ BP C := by
  exact_mod_cast h

private theorem dlt_ge : (1 / 2 : ℚ) ^ (BP C + 7) ≤ dlt (Sys.nC C (kP C)) := by
  unfold dlt
  rw [← q_inv_two_pow, one_div_le_one_div (q_two_pos _) (by positivity)]
  have h1 : (Sys.nC C (kP C) : ℚ) + 1 ≤ (2 : ℚ) ^ BP C := by
    have : Sys.nC C (kP C) + 1 < 2 ^ BP C :=
      (nC_add_one_le_mP C).trans_lt ((mP_lt_NP C).trans (NP_lt C))
    exact_mod_cast this.le
  have h2 : (100 : ℚ) ≤ (2 : ℚ) ^ 7 := by norm_num
  exact (mul_le_mul h2 h1 (by positivity) (by positivity)).trans_eq (q_two_mul_two_eq (by omega))

/-- **`SysPar`** for our explicit parameters. -/
theorem sysParOf (hC : Core.WF C) (hq : 33 * BP C + 340 ≤ q) :
    Sys.SysPar C (kP C) (σP q) (αηP C) (PaP C) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hNlt : ((PaP C).N : ℚ) < (2 : ℚ) ^ BP C := q_cast_nat_lt C (NP_lt C)
  have hSlt : (Sys.nSig C (kP C) : ℚ) < (2 : ℚ) ^ BP C :=
    q_cast_nat_lt C ((nSig_lt_mP C).trans ((mP_lt_NP C).trans (NP_lt C)))
  have hClt : (Sys.nC C (kP C) : ℚ) + 1 < (2 : ℚ) ^ BP C := by
    have : Sys.nC C (kP C) + 1 < 2 ^ BP C :=
      (nC_add_one_le_mP C).trans_lt ((mP_lt_NP C).trans (NP_lt C))
    exact_mod_cast this
  have hαS : αηP C * Sys.nSig C (kP C) ≤ (1 / 2 : ℚ) ^ (BP C + 30) := by
    calc (1 / 2 : ℚ) ^ (2 * BP C + 30) * (Sys.nSig C (kP C) : ℚ)
        ≤ (1 / 2 : ℚ) ^ (2 * BP C + 30) * (2 : ℚ) ^ BP C :=
          mul_le_mul_of_nonneg_left hSlt.le (q_half_pos _).le
      _ = (1 / 2 : ℚ) ^ (BP C + 30) := q_half_mul_two_eq (by omega)
  have hαS14 : αηP C * Sys.nSig C (kP C) ≤ 1 / 4 :=
    hαS.trans ((q_half_anti (by omega : 2 ≤ BP C + 30)).trans (by norm_num))
  refine
    { hC := hC
      hk := kOf_pos C
      rows := by have := nSig_lt_mP C; rw [NP_eq]; omega
      blocks := by
        change nO C + (Sys.tests C (kP C)).length ≤
          nO C + (Sys.tests C (kP C)).length + Sys.nSig C (kP C) + 1
        omega
      αη0 := q_half_pos _
      hcl := ?_
      αη1 := hαS14
      σ0 := (q_half_pos _).le
      σn := ?_
      η0 := by rw [PaP_η]; exact q_half_pos _
      κ1 := ?_
      ρ0 := by rw [PaP_ρl]; exact q_half_pos _
      ρ1 := ?_
      small := ?_
      δa0 := by rw [PaP_δa]; exact q_half_pos _
      δa1 := ?_
      pl0 := by rw [PaP_pl]; exact q_half_pos _
      pl1 := ?_ }
  · -- hcl
    have hL : 1024 * (αηP C * Sys.nSig C (kP C)) / (1 / 4) ^ 2 ≤ (1 / 2 : ℚ) ^ (BP C + 16) := by
      have e : 1024 * (αηP C * Sys.nSig C (kP C)) / (1 / 4 : ℚ) ^ 2 =
          (2 : ℚ) ^ 14 * (αηP C * Sys.nSig C (kP C)) := by ring
      rw [e]
      calc (2 : ℚ) ^ 14 * (αηP C * Sys.nSig C (kP C))
          ≤ (2 : ℚ) ^ 14 * (1 / 2 : ℚ) ^ (BP C + 30) :=
            mul_le_mul_of_nonneg_left hαS (q_two_pos 14).le
        _ = (1 / 2 : ℚ) ^ (BP C + 16) := q_two_mul_half_eq (by omega)
    have hR : (1 / 2 : ℚ) ^ (BP C + 7) ≤
        dlt (Sys.nC C (kP C)) / (2 * (1 / 4 + αηP C * Sys.nSig C (kP C))) := by
      have hα0 : 0 ≤ αηP C * Sys.nSig C (kP C) := mul_nonneg (q_half_pos _).le (Nat.cast_nonneg _)
      have hden : 2 * (1 / 4 + αηP C * Sys.nSig C (kP C)) ≤ 1 := by linarith only [hαS14]
      have hpos : 0 < 2 * (1 / 4 + αηP C * Sys.nSig C (kP C)) := by linarith only [hα0]
      have hdpos := TCode.dlt_pos (Sys.nC C (kP C))
      exact (dlt_ge C).trans ((le_div_iff₀ hpos).2 (mul_le_of_le_one_right hdpos.le hden))
    exact hL.trans ((q_half_anti (by omega)).trans hR)
  · -- σn
    have hL : ((Sys.nC C (kP C) : ℚ) + 1) * σP q ≤ (1 / 2 : ℚ) ^ (32 * BP C + 340) := by
      calc ((Sys.nC C (kP C) : ℚ) + 1) * (1 / 2 : ℚ) ^ q
          ≤ (2 : ℚ) ^ BP C * (1 / 2 : ℚ) ^ (33 * BP C + 340) :=
            mul_le_mul hClt.le (q_half_anti hq) (q_half_pos _).le (q_two_pos _).le
        _ = (1 / 2 : ℚ) ^ (32 * BP C + 340) := q_two_mul_half_eq (by omega)
    have hR : (1 / 2 : ℚ) ^ (BP C + 17) ≤ dlt (Sys.nC C (kP C)) / 1000 := by
      have h1 := dlt_ge C
      have h2 : (1 / 2 : ℚ) ^ (BP C + 17) = (1 / 2 : ℚ) ^ (BP C + 7) / (2 : ℚ) ^ 10 :=
        q_half_div_pow_eq (by omega)
      rw [h2]
      have h3 : (1 / 2 : ℚ) ^ (BP C + 7) / (2 : ℚ) ^ 10 ≤ (1 / 2 : ℚ) ^ (BP C + 7) / 1000 :=
        div_le_div_of_nonneg_left (q_half_pos _).le (by norm_num) (by norm_num)
      exact h3.trans (div_le_div_of_nonneg_right h1 (by norm_num))
    exact hL.trans ((q_half_anti (by omega)).trans hR)
  · -- κ1: 2 * η ≤ 1/50
    rw [PaP_η]
    have h1 : 2 * (1 / 2 : ℚ) ^ (5 * BP C + 25) = (1 / 2 : ℚ) ^ (5 * BP C + 24) := by
      rw [← pow_one (2 : ℚ)]; exact q_two_mul_half_eq (by omega)
    rw [h1]
    exact (q_half_anti (by omega : 6 ≤ 5 * BP C + 24)).trans (by norm_num)
  · -- ρ1
    rw [PaP_ρl]
    exact (q_half_anti (by omega : 4 ≤ 4 * BP C + 25)).trans (by norm_num)
  · -- small
    rw [PaP_η, PaP_ρl]
    have hNη : ((PaP C).N : ℚ) * (1 / 2 : ℚ) ^ (5 * BP C + 25) ≤ (1 / 2 : ℚ) ^ (4 * BP C + 25) := by
      calc ((PaP C).N : ℚ) * (1 / 2 : ℚ) ^ (5 * BP C + 25)
          ≤ (2 : ℚ) ^ BP C * (1 / 2 : ℚ) ^ (5 * BP C + 25) :=
            mul_le_mul_of_nonneg_right hNlt.le (q_half_pos _).le
        _ = (1 / 2 : ℚ) ^ (4 * BP C + 25) := q_two_mul_half_eq (by omega)
    have hsum : ((PaP C).N : ℚ) * (1 / 2 : ℚ) ^ (5 * BP C + 25) + (1 / 2 : ℚ) ^ (4 * BP C + 25) +
        2 ^ 14 * (1 / 2 : ℚ) ^ (4 * BP C + 25) ≤ (1 / 2 : ℚ) ^ (4 * BP C + 10) := by
      have hpos := q_half_pos (4 * BP C + 25)
      have hc : (1 : ℚ) + 1 + 2 ^ 14 ≤ (2 : ℚ) ^ 15 := by norm_num
      have h1 : ((PaP C).N : ℚ) * (1 / 2 : ℚ) ^ (5 * BP C + 25) + (1 / 2 : ℚ) ^ (4 * BP C + 25) +
          2 ^ 14 * (1 / 2 : ℚ) ^ (4 * BP C + 25) ≤
          (2 : ℚ) ^ 15 * (1 / 2 : ℚ) ^ (4 * BP C + 25) := by
        linarith only [hNη, mul_le_mul_of_nonneg_right hc hpos.le]
      exact h1.trans_eq (q_two_mul_half_eq (by omega))
    have hN3 : 120 * ((PaP C).N : ℚ) ^ 3 ≤ (2 : ℚ) ^ (3 * BP C + 7) := by
      have h3 : ((PaP C).N : ℚ) ^ 3 ≤ ((2 : ℚ) ^ BP C) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hNlt.le 3
      rw [← pow_mul, mul_comm (BP C) 3] at h3
      have h4 : 120 * ((PaP C).N : ℚ) ^ 3 ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ (3 * BP C) :=
        mul_le_mul (by norm_num) h3 (pow_nonneg (Nat.cast_nonneg _) 3) (q_two_pos 7).le
      exact h4.trans_eq (q_two_mul_two_eq (by omega))
    have hsum0 : 0 ≤ ((PaP C).N : ℚ) * (1 / 2 : ℚ) ^ (5 * BP C + 25) +
        (1 / 2 : ℚ) ^ (4 * BP C + 25) + 2 ^ 14 * (1 / 2 : ℚ) ^ (4 * BP C + 25) := by
      have h1 := q_half_pos (5 * BP C + 25)
      have h2 := q_half_pos (4 * BP C + 25)
      exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h1.le) h2.le)
        (mul_nonneg (q_two_pos 14).le h2.le)
    calc 120 * ((PaP C).N : ℚ) ^ 3 * (((PaP C).N : ℚ) * (1 / 2 : ℚ) ^ (5 * BP C + 25) +
            (1 / 2 : ℚ) ^ (4 * BP C + 25) + 2 ^ 14 * (1 / 2 : ℚ) ^ (4 * BP C + 25))
        ≤ (2 : ℚ) ^ (3 * BP C + 7) * (1 / 2 : ℚ) ^ (4 * BP C + 10) :=
          mul_le_mul hN3 hsum hsum0 (q_two_pos _).le
      _ = (1 / 2 : ℚ) ^ (BP C + 3) := q_two_mul_half_eq (by omega)
      _ ≤ 1 := (q_half_anti (Nat.zero_le _)).trans (by norm_num)
  · -- δa1
    rw [PaP_δa]
    have h12 : (1 + 2 * (Sys.nSig C (kP C) : ℚ)) ≤ (2 : ℚ) ^ BP C := by
      exact_mod_cast (one_add_two_nSig_lt C).le
    have hstep1 : (1 / 2 : ℚ) ^ (BP C + 20) * (1 + 2 * (Sys.nSig C (kP C) : ℚ)) ≤
        (1 / 2 : ℚ) ^ 20 :=
      (mul_le_mul_of_nonneg_left h12 (q_half_pos _).le).trans_eq (q_half_mul_two_eq (by omega))
    calc (1 / 2 : ℚ) ^ (BP C + 20) * (1 + 2 * (Sys.nSig C (kP C) : ℚ)) * 2 ^ 14
        ≤ (1 / 2 : ℚ) ^ 20 * (2 : ℚ) ^ 14 :=
          mul_le_mul_of_nonneg_right hstep1 (q_two_pos 14).le
      _ = (1 / 2 : ℚ) ^ 6 := q_half_mul_two_eq (by omega)
      _ ≤ 1 / 2 := by norm_num
  · -- pl1
    rw [PaP_pl]
    exact (q_half_anti (by omega : 4 ≤ 4 * BP C + 15)).trans (by norm_num)

/-- **`RoofPar`** for our explicit parameters. -/
theorem roofParOf (hC : Core.WF C) (hq : 33 * BP C + 340 ≤ q) :
    RoofPar (GP C q) (PaP C) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hsys := sysParOf C q hC hq
  refine hsys.roofPar (by rw [PaP_p]; exact q_half_pos _) ?_
    (by rw [PaP_D]; exact (q_half_pos _).le) ?_ ?_
  · -- N * p ≤ 1 / 1000
    rw [PaP_p]
    have hNlt : ((PaP C).N : ℚ) ≤ (2 : ℚ) ^ BP C := (q_cast_nat_lt C (NP_lt C)).le
    calc ((PaP C).N : ℚ) * (1 / 2 : ℚ) ^ (31 * BP C + 300)
        ≤ (2 : ℚ) ^ BP C * (1 / 2 : ℚ) ^ (31 * BP C + 300) :=
          mul_le_mul_of_nonneg_right hNlt (q_half_pos _).le
      _ = (1 / 2 : ℚ) ^ (30 * BP C + 300) := q_two_mul_half_eq (by omega)
      _ ≤ (1 / 2 : ℚ) ^ 10 := q_half_anti (by omega)
      _ ≤ 1 / 1000 := by norm_num
  · -- (m + 1) * D ≤ p / 1000
    rw [PaP_D, PaP_p]
    have hmlt : ((PaP C).m : ℚ) + 1 ≤ (2 : ℚ) ^ BP C := by exact_mod_cast (mP_add_one_lt C).le
    calc (((PaP C).m : ℚ) + 1) * (1 / 2 : ℚ) ^ (32 * BP C + 330)
        ≤ (2 : ℚ) ^ BP C * (1 / 2 : ℚ) ^ (32 * BP C + 330) :=
          mul_le_mul_of_nonneg_right hmlt (q_half_pos _).le
      _ = (1 / 2 : ℚ) ^ (31 * BP C + 330) := q_two_mul_half_eq (by omega)
      _ = (1 / 2 : ℚ) ^ (31 * BP C + 300) / (2 : ℚ) ^ 30 := q_half_div_pow_eq (by omega)
      _ ≤ (1 / 2 : ℚ) ^ (31 * BP C + 300) / 1000 :=
          div_le_div_of_nonneg_left (q_half_pos _).le (by norm_num) (by norm_num)
  · -- (nO + 1) * σ ≤ D
    rw [PaP_D]
    have hOlt : (nO C : ℚ) + 1 ≤ (2 : ℚ) ^ BP C := by
      have : nO C + 1 < 2 ^ BP C :=
        (Nat.succ_le_of_lt (nO_lt_mP C)).trans_lt ((mP_lt_NP C).trans (NP_lt C))
      exact_mod_cast this.le
    calc ((nO C : ℚ) + 1) * (1 / 2 : ℚ) ^ q
        ≤ (2 : ℚ) ^ BP C * (1 / 2 : ℚ) ^ (33 * BP C + 340) :=
          mul_le_mul hOlt (q_half_anti hq) (q_half_pos _).le (q_two_pos _).le
      _ = (1 / 2 : ℚ) ^ (32 * BP C + 340) := q_two_mul_half_eq (by omega)
      _ ≤ (1 / 2 : ℚ) ^ (32 * BP C + 330) := q_half_anti (by omega)

/-- **`OutPar`** for our explicit parameters. -/
theorem outParOf : Sys.OutPar (PaP C) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  refine ⟨by rw [PaP_p]; exact (q_half_pos _).le, ?_,
    by rw [PaP_F]; norm_num, by rw [PaP_ε]; exact (q_half_pos _).le, ?_⟩
  · -- p ≤ ρl * δa / 100
    rw [PaP_p, PaP_ρl, PaP_δa, q_half_mul_eq (c := 5 * BP C + 45) (by omega)]
    calc (1 / 2 : ℚ) ^ (31 * BP C + 300)
        ≤ (1 / 2 : ℚ) ^ (5 * BP C + 52) := q_half_anti (by omega)
      _ = (1 / 2 : ℚ) ^ (5 * BP C + 45) / (2 : ℚ) ^ 7 := q_half_div_pow_eq (by omega)
      _ ≤ (1 / 2 : ℚ) ^ (5 * BP C + 45) / 100 :=
          div_le_div_of_nonneg_left (q_half_pos _).le (by norm_num) (by norm_num)
  · -- 4 * (ε * (1024 * (F + 2))) ≤ pl
    rw [PaP_F, PaP_ε, PaP_pl]
    have hpos := q_half_pos (62 * BP C + 620)
    have hc : (4 : ℚ) * (1024 * (26 + 2)) ≤ (2 : ℚ) ^ 17 := by norm_num
    have h1 : 4 * ((1 / 2 : ℚ) ^ (62 * BP C + 620) * (1024 * (26 + 2))) ≤
        (2 : ℚ) ^ 17 * (1 / 2 : ℚ) ^ (62 * BP C + 620) := by
      rw [← mul_assoc, mul_comm (4 : ℚ), mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right hc hpos.le
    exact (h1.trans_eq (q_two_mul_half_eq (c := 62 * BP C + 603) (by omega))).trans
      (q_half_anti (by omega))

/-- `POK` for our explicit parameters. -/
theorem pokOf (hC : Core.WF C) (hq : 33 * BP C + 340 ≤ q) : (LP C q).POK :=
  (sysParOf C q hC hq).ok.pok
    (by
      show 0 ≤ (PaP C).ε * 16
      rw [PaP_ε]; exact mul_nonneg (q_half_pos _).le (by norm_num))
    (fun c => (roofParOf C q hC hq).hcut_pos c)

/-- `ocell_good` for our explicit parameters. -/
theorem ocellGoodOf (hC : Core.WF C) (hq : 33 * BP C + 340 ≤ q) :
    ∀ s r, s < (LP C q).N → r < (LP C q).N → ((LP C q).ocell true s r).Good :=
  fun _ _ hs hr => PLay.ocell_good (sysParOf C q hC hq).ok
    ((sysParOf C q hC hq).outOK (outParOf C) (roofParOf C q hC hq)) hs hr

/-- `17 * N < 12 * wF`. -/
theorem hwOf (hC : Core.WF C) (hq : 33 * BP C + 340 ≤ q) :
    17 * ((LP C q).N : ℚ) < 12 * (GP C q).wF (PaP C) := by
  have h1 := (roofParOf C q hC hq).A_lt_wF
  unfold LPar.A at h1
  change 17 * ((PaP C).N : ℚ) < 12 * (GP C q).wF (PaP C)
  linarith

/-- `xb < 17 * N / 12`. -/
theorem hx1Of (hC : Core.WF C) (hq : 33 * BP C + 340 ≤ q) :
    (GP C q).xb (PaP C) < 17 * ((LP C q).N : ℚ) / 12 :=
  (roofParOf C q hC hq).xb_lt

/-- **The output instance of the perimeter reduction** for a core instance `C` and angle
`σ = (1 / 2) ^ q`. -/
noncomputable def outInOf (C : Core.Instance) (q : ℕ) (hC : Core.WF C)
    (_hσ : ∀ o ∈ C.2.1, o.2.2 = (1 / 2 : ℚ) ^ q)
    (hq : 33 * BOf (12 * mOf C (kOf C) + 6) + 340 ≤ q)
    {n : ℕ} (e : Fin n ≃ LPc ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).pt)
    (hn : 1 ≤ n) : Input .convex :=
  (LP C q).outIn (pokOf C q hC hq) (tall0 (LP C q).nB)
    ((GP C q).h₀ (PaP C) + (GP C q).J (PaP C)) (roofParOf C q hC hq).h₀_add_J_pos
    ((GP C q).wF (PaP C)) (hwOf C q hC hq)
    ((GP C q).xb (PaP C)) ((GP C q).hb (PaP C))
    (roofParOf C q hC hq).xb_pos (hx1Of C q hC hq) (roofParOf C q hC hq).hb_pos
    (ocellGoodOf C q hC hq) e hn (BqOf C (kP C) (σP q) (αηP C) (PaP C))

/-! ## Rigidity, lock, contact, and accounting bounds -/

noncomputable section Bounds

private theorem δL_ge : (1 / 2 : ℚ) ^ (2 * BP C + 30) ≤ Sys.δL C (kP C) (αηP C) (PaP C) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hSlt : (Sys.nSig C (kP C) : ℚ) < (2 : ℚ) ^ BP C :=
    q_cast_nat_lt C ((nSig_lt_mP C).trans ((mP_lt_NP C).trans (NP_lt C)))
  have hαS : αηP C * Sys.nSig C (kP C) ≤ 1 / 4 := by
    have h1 : αηP C * Sys.nSig C (kP C) ≤ (1 / 2 : ℚ) ^ (BP C + 30) := by
      calc (1 / 2 : ℚ) ^ (2 * BP C + 30) * (Sys.nSig C (kP C) : ℚ)
          ≤ (1 / 2 : ℚ) ^ (2 * BP C + 30) * (2 : ℚ) ^ BP C :=
            mul_le_mul_of_nonneg_left hSlt.le (q_half_pos _).le
        _ = (1 / 2 : ℚ) ^ (BP C + 30) := q_half_mul_two_eq (by omega)
    exact h1.trans ((q_half_anti (by omega : 2 ≤ BP C + 30)).trans (by norm_num))
  have hα0' : 0 ≤ αηP C * Sys.nSig C (kP C) := mul_nonneg (q_half_pos _).le (Nat.cast_nonneg _)
  have hα1 : (1 / 4 : ℚ) + αηP C * Sys.nSig C (kP C) ≤ 1 / 2 := by linarith only [hαS]
  have hα0 : (0 : ℚ) < 1 / 4 + αηP C * Sys.nSig C (kP C) := by linarith only [hα0']
  unfold Sys.δL
  refine le_min (le_min ?_ ?_) (le_min ?_ (le_min ?_ ?_))
  · -- GSys.δ1
    unfold GSys.δ1
    refine le_min ?_ ?_
    · have hd := dlt_ge C
      have hden : 2 * (1 / 4 + αηP C * Sys.nSig C (kP C)) ≤ 1 := by linarith only [hα1]
      have hdpos := TCode.dlt_pos (Sys.nC C (kP C))
      exact (q_half_anti (by omega : BP C + 7 ≤ 2 * BP C + 30)).trans
        (hd.trans ((le_div_iff₀ (by positivity)).2 (mul_le_of_le_one_right hdpos.le hden)))
    · have hden : 2 * (1 / 4 + αηP C * Sys.nSig C (kP C)) ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
      exact (le_div_iff₀ (by positivity)).2 (mul_le_of_le_one_right (q_half_pos _).le hden)
  · -- δU
    unfold LPar.δU
    have hNlt : (PaP C).N < 2 ^ BP C := NP_lt C
    have hden : ((PaP C).N * (PaP C).N + (PaP C).N + 1 : ℕ) ≤ 2 ^ (2 * BP C + 1) := by
      have h1 : (PaP C).N * (PaP C).N ≤ 2 ^ BP C * 2 ^ BP C := Nat.mul_le_mul hNlt.le hNlt.le
      have h2 : (PaP C).N + 1 ≤ 2 ^ BP C := hNlt
      have h3 : 2 ^ BP C ≤ 2 ^ BP C * 2 ^ BP C := Nat.le_mul_of_pos_right _ (by positivity)
      rw [pow_add, pow_one, show 2 * BP C = BP C + BP C by omega, pow_add]
      omega
    have hdenq : (((PaP C).N * (PaP C).N + (PaP C).N + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ (2 * BP C + 1) := by
      exact_mod_cast hden
    have hdenpos : (0 : ℚ) < (((PaP C).N * (PaP C).N + (PaP C).N + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.succ_pos _
    rw [le_div_iff₀ hdenpos]
    calc (1 / 2 : ℚ) ^ (2 * BP C + 30) * (((PaP C).N * (PaP C).N + (PaP C).N + 1 : ℕ) : ℚ)
        ≤ (1 / 2 : ℚ) ^ (2 * BP C + 30) * (2 : ℚ) ^ (2 * BP C + 1) :=
          mul_le_mul_of_nonneg_left hdenq (q_half_pos _).le
      _ = (1 / 2 : ℚ) ^ 29 := q_half_mul_two_eq (by omega)
      _ ≤ 2 ^ 13 := by norm_num
  · -- δa
    rw [PaP_δa]
    exact q_half_anti (by omega)
  · -- 1 / (nB + 1)
    have hBlt : (nB C : ℚ) + 1 ≤ (2 : ℚ) ^ BP C := by
      have : nB C + 1 < 2 ^ BP C := (nB_add_one_le_mP C).trans_lt ((mP_lt_NP C).trans (NP_lt C))
      exact_mod_cast this.le
    rw [le_div_iff₀ (by positivity)]
    calc (1 / 2 : ℚ) ^ (2 * BP C + 30) * ((nB C : ℚ) + 1)
        ≤ (1 / 2 : ℚ) ^ (2 * BP C + 30) * (2 : ℚ) ^ BP C :=
          mul_le_mul_of_nonneg_left hBlt (q_half_pos _).le
      _ = (1 / 2 : ℚ) ^ (BP C + 30) := q_half_mul_two_eq (by omega)
      _ ≤ 1 := (q_half_anti (Nat.zero_le _)).trans (by norm_num)
  · -- dlt / 16
    have hd := dlt_ge C
    calc (1 / 2 : ℚ) ^ (2 * BP C + 30)
        ≤ (1 / 2 : ℚ) ^ (BP C + 11) := q_half_anti (by omega)
      _ = (1 / 2 : ℚ) ^ (BP C + 7) / (2 : ℚ) ^ 4 := q_half_div_pow_eq (by omega)
      _ = (1 / 2 : ℚ) ^ (BP C + 7) / 16 := by rw [show (2 : ℚ) ^ 4 = 16 by norm_num]
      _ ≤ dlt (Sys.nC C (kP C)) / 16 := div_le_div_of_nonneg_right hd (by norm_num)

private theorem r0_ge : (1 / 2 : ℝ) ^ (4 * BP C + 20) ≤ (Sys.r₀ (PaP C) : ℝ) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hmin : min (PaP C).pl (PaP C).δa = (PaP C).pl := by
    rw [PaP_pl, PaP_δa]; exact min_eq_left (q_half_anti (by omega))
  have hq : (1 / 2 : ℚ) ^ (4 * BP C + 20) ≤ Sys.r₀ (PaP C) := by
    unfold Sys.r₀
    rw [hmin, PaP_pl]
    calc (1 / 2 : ℚ) ^ (4 * BP C + 20)
        = (1 / 2 : ℚ) ^ (4 * BP C + 15) / (2 : ℚ) ^ 5 := q_half_div_pow_eq (by omega)
      _ ≤ (1 / 2 : ℚ) ^ (4 * BP C + 15) / 20 :=
          div_le_div_of_nonneg_left (q_half_pos _).le (by norm_num) (by norm_num)
  have := Rat.cast_le (K := ℝ) |>.2 hq
  rwa [r_cast_half] at this

private theorem card_PPc_le :
    (Fintype.card (PPc (LP C q).pt) : ℝ) ≤ (2 : ℝ) ^ (2 * BP C + 1) := by
  set L := LP C q
  set pt := L.pt
  let e : PPc pt ≃
      Unit ⊕ Unit ⊕ Cell pt.g.D ⊕ Fin pt.g.nA ⊕ Fin pt.g.nA ⊕ (Fin pt.nB × Fin 2) ⊕
        Fin pt.nC ⊕ Fin pt.nC :=
    { toFun := fun
        | .fLow => Sum.inl ()
        | .fRight => Sum.inr (Sum.inl ())
        | .cell k => Sum.inr (Sum.inr (Sum.inl k))
        | .ancL i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
        | .ancR i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        | .plug b s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, s))))))
        | .triL c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))))
        | .triR c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))))))
      invFun := fun
        | Sum.inl () => .fLow
        | Sum.inr (Sum.inl ()) => .fRight
        | Sum.inr (Sum.inr (Sum.inl k)) => .cell k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .ancL i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .ancR i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) => .plug p.1 p.2
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))) => .triL c
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))))) => .triR c
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | ⟨⟩ | k | i | i | ⟨b, s⟩ | c | c <;> rfl }
  have hcard : Fintype.card (PPc pt) =
      2 + L.N * L.N + 2 * L.nA + 2 * L.nB + 2 * L.nC := by
    rw [Fintype.card_congr e]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have hcell : Fintype.card (Cell pt.g.D) = L.N * L.N := by
      have h := GridHyp.card_cell (D := pt.g.D)
      have h' : (Fintype.card (Cell pt.g.D) : ℝ) = (L.N : ℝ) * (L.N : ℝ) := by
        rw [h]; simp [Tmpl.D, pt, PLay.pt, GridPar.tmpl, PLay.grid]
      exact_mod_cast h'
    rw [hcell]
    change 1 + (1 + (L.N * L.N + (L.nA + (L.nA + (L.nB * 2 + (L.nC + L.nC)))))) = _
    ring
  have hN18 : 18 ≤ L.N := N_ge_18 C (kOf C)
  have hA : L.nA < L.N := (nSig_lt_mP C).trans (mP_lt_NP C)
  have hB : L.nB < L.N := by have := nB_mul_24_lt_NP C; change 24 * L.nB < L.N at this; omega
  have hC : L.nC < L.N := by
    have : L.nC = nO C := Sys.length_cuts C (kP C)
    rw [this]; exact (nO_lt_mP C).trans (mP_lt_NP C)
  have hle : Fintype.card (PPc pt) ≤ 2 * L.N * L.N := by
    rw [hcard]; nlinarith
  have hNlt : L.N < 2 ^ BP C := NP_lt C
  have hnat : Fintype.card (PPc pt) ≤ 2 ^ (2 * BP C + 1) := by
    calc Fintype.card (PPc pt) ≤ 2 * L.N * L.N := hle
      _ ≤ 2 * 2 ^ BP C * 2 ^ BP C := by
          have := Nat.mul_le_mul hNlt.le hNlt.le; nlinarith
      _ = 2 ^ (2 * BP C + 1) := by
          rw [pow_add, pow_one, show 2 * BP C = BP C + BP C by omega, pow_add]; ring
  exact_mod_cast hnat

private theorem list_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, mul_add, mul_one]
    have h1 := h a (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    omega

private theorem L0_length_le (j : PPc (LP C q).pt) :
    ((LP C q).pt.L0 j).length + 1 ≤ 12 * (LP C q).N := by
  have hN18 : 18 ≤ (LP C q).N := N_ge_18 C (kOf C)
  have hA : (LP C q).nA < (LP C q).N := (nSig_lt_mP C).trans (mP_lt_NP C)
  have hB : (LP C q).nB < (LP C q).N := by
    have := nB_mul_24_lt_NP C; change 24 * (LP C q).nB < (LP C q).N at this; omega
  have hC : (LP C q).nC < (LP C q).N := by
    have : (LP C q).nC = nO C := Sys.length_cuts C (kP C)
    rw [this]; exact (nO_lt_mP C).trans (mP_lt_NP C)
  cases j with
  | fLow => simp [PT.L0, PT.fLow]; omega
  | fRight => simp [PT.L0, PT.fRight]; omega
  | ancL i => simp [PT.L0, Tmpl.ancL]; omega
  | ancR i => simp [PT.L0, Tmpl.ancR]; omega
  | plug b e => simp [PT.L0, PT.plug]; omega
  | triL c => simp [PT.L0, PT.triL]; omega
  | triR c => simp [PT.L0, PT.triR]; omega
  | cell k =>
    simp only [PT.L0, PT.cell, Tmpl.cell, List.length_append]
    have hfull : ((LP C q).pt.g.full (k 0) (k 1)).length ≤ 6 := by
      unfold Tmpl.full
      simp only [List.length_append, List.length_cons, List.length_nil]
      split_ifs <;> simp
    have hextra : ((LP C q).pt.g.extra (k 0) (k 1)).length ≤ 4 * (LP C q).nA := by
      unfold Tmpl.extra
      rw [List.length_append]
      have h1 := list_flatMap_length_le (List.finRange (LP C q).pt.g.nA) (fun i =>
        (if (k 0 : ℕ) = 0 ∧ (LP C q).pt.g.ar i = (k 1 : ℕ) + 1 then [(LP C q).pt.g.cutLlo i] else []) ++
        ((if (k 0 : ℕ) = 0 ∧ (LP C q).pt.g.ar i = (k 1 : ℕ) then [(LP C q).pt.g.cutLup i] else []) ++
        ((if (k 0 : ℕ) + 1 = (LP C q).pt.g.W ∧ (LP C q).pt.g.ar i = (k 1 : ℕ) + 1 then [(LP C q).pt.g.cutRlo i] else []) ++
        (if (k 0 : ℕ) + 1 = (LP C q).pt.g.W ∧ (LP C q).pt.g.ar i = (k 1 : ℕ) then [(LP C q).pt.g.cutRup i] else [])))) 4
        (fun i _ => by simp only [List.length_append]; split_ifs <;> simp)
      have h2 := list_flatMap_length_le (List.finRange (LP C q).pt.g.nT) (fun j =>
        (if (k 1 : ℕ) + 1 = (LP C q).pt.g.H ∧ (LP C q).pt.g.tc j = (k 0 : ℕ) + 1 then [(LP C q).pt.g.cutTl j] else []) ++
        (if (k 1 : ℕ) + 1 = (LP C q).pt.g.H ∧ (LP C q).pt.g.tc j = (k 0 : ℕ) then [(LP C q).pt.g.cutTr j] else [])) 2
        (fun j _ => by simp only [List.length_append]; split_ifs <;> simp)
      rw [List.length_finRange] at h1 h2
      have hnT : (LP C q).pt.g.nT = 0 := rfl
      have hnA : (LP C q).pt.g.nA = (LP C q).nA := rfl
      omega
    have hextraP : ((LP C q).pt.extraP (k 0) (k 1)).length ≤ 2 * (LP C q).nB + 4 * (LP C q).nC := by
      unfold PT.extraP
      rw [List.length_append]
      have h1 := list_flatMap_length_le (List.finRange (LP C q).pt.nB) (fun b =>
        (List.finRange 2).flatMap fun e =>
          if (k 1 : ℕ) = 0 ∧ (LP C q).pt.sc b e = (k 0 : ℕ) then [(LP C q).pt.slot b e] else []) 2
        (fun b _ => by
          have hb := list_flatMap_length_le (List.finRange 2) (fun e =>
            if (k 1 : ℕ) = 0 ∧ (LP C q).pt.sc b e = (k 0 : ℕ) then [(LP C q).pt.slot b e] else []) 1
            (fun e _ => by split_ifs <;> simp)
          rw [List.length_finRange] at hb; omega)
      have h2 := list_flatMap_length_le (List.finRange (LP C q).pt.nC) (fun c =>
        (if (k 1 : ℕ) + 1 = (LP C q).pt.g.H ∧ (LP C q).pt.cc c = (k 0 : ℕ) + 2 then [(LP C q).pt.cutLo c] else []) ++
        ((if (k 1 : ℕ) + 1 = (LP C q).pt.g.H ∧ (LP C q).pt.cc c = (k 0 : ℕ) + 1 then [(LP C q).pt.cutLi c] else []) ++
        ((if (k 1 : ℕ) + 1 = (LP C q).pt.g.H ∧ (LP C q).pt.cc c = (k 0 : ℕ) then [(LP C q).pt.cutRi c] else []) ++
        (if (k 1 : ℕ) + 1 = (LP C q).pt.g.H ∧ (LP C q).pt.cc c + 1 = (k 0 : ℕ) then [(LP C q).pt.cutRo c] else [])))) 4
        (fun c _ => by simp only [List.length_append]; split_ifs <;> simp)
      rw [List.length_finRange] at h1 h2
      exact Nat.add_le_add h1 h2
    omega

private theorem Rb_le : (LP C q).pt.Rb ≤ (2 : ℝ) ^ (3 * BP C + 6) := by
  set L := LP C q
  set pt := L.pt
  have h1 : ∑ j : PPc pt, (((pt.L0 j).length : ℝ) + 1) ≤
      (Fintype.card (PPc pt) : ℝ) * (12 * (L.N : ℝ)) := by
    calc ∑ j : PPc pt, (((pt.L0 j).length : ℝ) + 1)
        ≤ ∑ _j : PPc pt, (12 * (L.N : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact_mod_cast L0_length_le C q j
      _ = (Fintype.card (PPc pt) : ℝ) * (12 * (L.N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard := card_PPc_le C q
  have hN : (L.N : ℝ) ≤ (2 : ℝ) ^ BP C := (r_cast_nat_lt C (NP_lt C)).le
  have hprod : (Fintype.card (PPc pt) : ℝ) * (12 * (L.N : ℝ)) ≤
      (2 : ℝ) ^ (2 * BP C + 1) * (12 * (2 : ℝ) ^ BP C) :=
    mul_le_mul hcard (mul_le_mul_of_nonneg_left hN (by norm_num))
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (r_two_pos _).le
  have h24 : (2 : ℝ) ^ (2 * BP C + 1) * (12 * (2 : ℝ) ^ BP C) = 24 * (2 : ℝ) ^ (3 * BP C) := by
    have e1 : (2 : ℝ) ^ (2 * BP C + 1) * (2 : ℝ) ^ BP C = (2 : ℝ) ^ (3 * BP C + 1) :=
      r_two_mul_two_eq (by omega)
    calc (2 : ℝ) ^ (2 * BP C + 1) * (12 * (2 : ℝ) ^ BP C)
        = 12 * ((2 : ℝ) ^ (2 * BP C + 1) * (2 : ℝ) ^ BP C) := by ring
      _ = 12 * (2 : ℝ) ^ (3 * BP C + 1) := by rw [e1]
      _ = 24 * (2 : ℝ) ^ (3 * BP C) := by rw [pow_succ]; ring
  have h64 : 24 * (2 : ℝ) ^ (3 * BP C) + 3 ≤ (2 : ℝ) ^ (3 * BP C + 6) := by
    have h1B : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * BP C) := one_le_pow₀ (by norm_num)
    have e : (2 : ℝ) ^ (3 * BP C) * (2 : ℝ) ^ 6 = (2 : ℝ) ^ (3 * BP C + 6) :=
      r_two_mul_two_eq (by omega)
    have h6 : (2 : ℝ) ^ 6 = 64 := by norm_num
    rw [h6] at e
    linarith only [h1B, e]
  unfold PT.Rb
  linarith only [h1, hprod, h24, h64]

private theorem Kc_le :
    (LP C q).pt.Kc (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) ≤ (2 : ℝ) ^ (5 * BP C + 53) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hN : ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ BP C := by
    rw [PLay.pt_N]; exact (r_cast_nat_lt C (NP_lt C)).le
  have hRb := Rb_le C q
  have hδ : (1 / 2 : ℝ) ^ (2 * BP C + 30) ≤ (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) := by
    have := Rat.cast_le (K := ℝ) |>.2 (δL_ge C); rwa [r_cast_half] at this
  have hδ0 : (0 : ℝ) < (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) :=
    lt_of_lt_of_le (r_half_pos _) hδ
  have h1 : 144 * ((LP C q).pt.N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * BP C + 8) := by
    have h2 : ((LP C q).pt.N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ BP C) ^ 2 :=
      pow_le_pow_left₀ (by rw [PLay.pt_N]; exact Nat.cast_nonneg _) hN 2
    rw [← pow_mul, mul_comm (BP C) 2] at h2
    have h3 := mul_le_mul (by norm_num : (144 : ℝ) ≤ (2 : ℝ) ^ 8) h2 (sq_nonneg _) (r_two_pos 8).le
    exact h3.trans_eq (r_two_mul_two_eq (by omega))
  have h2 : 2 * (LP C q).pt.Rb * ((2 ^ 14 : ℝ) + 11) / (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) ≤
      (2 : ℝ) ^ (5 * BP C + 52) := by
    rw [div_le_iff₀ hδ0]
    have hnum : 2 * (LP C q).pt.Rb * ((2 ^ 14 : ℝ) + 11) ≤ (2 : ℝ) ^ (3 * BP C + 22) := by
      have h15 : (2 ^ 14 : ℝ) + 11 ≤ (2 : ℝ) ^ 15 := by norm_num
      have ha : 2 * (LP C q).pt.Rb ≤ (2 : ℝ) ^ 1 * (2 : ℝ) ^ (3 * BP C + 6) := by
        rw [pow_one]; linarith only [hRb]
      have hstep := mul_le_mul ha h15 (by norm_num) (mul_nonneg (r_two_pos 1).le (r_two_pos _).le)
      exact hstep.trans_eq (by
        rw [r_two_mul_two_eq (c := 3 * BP C + 7) (by omega),
            r_two_mul_two_eq (c := 3 * BP C + 22) (by omega)])
    have hr := r_two_mul_half_two (a := 5 * BP C + 52) (b := 2 * BP C + 30)
      (c := 3 * BP C + 22) (by omega)
    rw [← hr] at hnum
    exact hnum.trans (mul_le_mul_of_nonneg_left hδ (r_two_pos _).le)
  unfold PT.Kc
  have h1' : (2 : ℝ) ^ (2 * BP C + 8) ≤ (2 : ℝ) ^ (5 * BP C + 52) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have e := r_two_add_self (a := 5 * BP C + 52) (b := 5 * BP C + 53) (by omega)
  linarith only [h1, h1', h2, e]

private theorem Kc_steep_le :
    (LP C q).pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5) (Sys.δL C (kP C) (αηP C) (PaP C)) ≤
      (2 : ℝ) ^ (5 * BP C + 67) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hN : ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ BP C := by
    rw [PLay.pt_N]; exact (r_cast_nat_lt C (NP_lt C)).le
  have hRb := Rb_le C q
  have hδ : (1 / 2 : ℝ) ^ (2 * BP C + 30) ≤ (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) := by
    have := Rat.cast_le (K := ℝ) |>.2 (δL_ge C); rwa [r_cast_half] at this
  have hδ0 : (0 : ℝ) < (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) :=
    lt_of_lt_of_le (r_half_pos _) hδ
  have h1 : 144 * ((LP C q).pt.N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * BP C + 8) := by
    have h2 : ((LP C q).pt.N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ BP C) ^ 2 :=
      pow_le_pow_left₀ (by rw [PLay.pt_N]; exact Nat.cast_nonneg _) hN 2
    rw [← pow_mul, mul_comm (BP C) 2] at h2
    have h3 := mul_le_mul (by norm_num : (144 : ℝ) ≤ (2 : ℝ) ^ 8) h2 (sq_nonneg _) (r_two_pos 8).le
    exact h3.trans_eq (r_two_mul_two_eq (by omega))
  have h2 : 2 * (LP C q).pt.Rb * (((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5) + 11) /
      (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) ≤ (2 : ℝ) ^ (5 * BP C + 66) := by
    rw [div_le_iff₀ hδ0]
    have hnum : 2 * (LP C q).pt.Rb * (((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5) + 11) ≤
        (2 : ℝ) ^ (3 * BP C + 36) := by
      have h29 : ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5) + 11 ≤ (2 : ℝ) ^ 29 := by norm_num
      have ha : 2 * (LP C q).pt.Rb ≤ (2 : ℝ) ^ 1 * (2 : ℝ) ^ (3 * BP C + 6) := by
        rw [pow_one]; linarith only [hRb]
      have hstep := mul_le_mul ha h29 (by norm_num) (mul_nonneg (r_two_pos 1).le (r_two_pos _).le)
      exact hstep.trans_eq (by
        rw [r_two_mul_two_eq (c := 3 * BP C + 7) (by omega),
            r_two_mul_two_eq (c := 3 * BP C + 36) (by omega)])
    have hr := r_two_mul_half_two (a := 5 * BP C + 66) (b := 2 * BP C + 30)
      (c := 3 * BP C + 36) (by omega)
    rw [← hr] at hnum
    exact hnum.trans (mul_le_mul_of_nonneg_left hδ (r_two_pos _).le)
  unfold PT.Kc
  have h1' : (2 : ℝ) ^ (2 * BP C + 8) ≤ (2 : ℝ) ^ (5 * BP C + 66) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have e := r_two_add_self (a := 5 * BP C + 66) (b := 5 * BP C + 67) (by omega)
  linarith only [h1, h1', h2, e]

private theorem Kn_le :
    (LP C q).pt.Kn (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) ≤ (2 : ℝ) ^ (5 * BP C + 54) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have h1 := Kc_le C q
  have hN : ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ BP C := by
    rw [PLay.pt_N]; exact (r_cast_nat_lt C (NP_lt C)).le
  have h2 : 1 + 3 * (2 : ℝ) ^ BP C ≤ (2 : ℝ) ^ (5 * BP C + 53) := by
    have h1B : (1 : ℝ) ≤ (2 : ℝ) ^ BP C := one_le_pow₀ (by norm_num)
    have h4 : 1 + 3 * (2 : ℝ) ^ BP C ≤ (2 : ℝ) ^ 2 * (2 : ℝ) ^ BP C := by
      have hc : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hc]; linarith only [h1B]
    exact h4.trans ((le_of_eq (r_two_mul_two_eq (c := BP C + 2) (by omega))).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have e := r_two_add_self (a := 5 * BP C + 53) (b := 5 * BP C + 54) (by omega)
  unfold PT.Kn
  linarith only [h1, hN, h2, e]

private theorem Kj_le :
    (LP C q).pt.Kj (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) ≤ (2 : ℝ) ^ (5 * BP C + 84) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have h1 := Kc_steep_le C q
  have hN : ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ BP C := by
    rw [PLay.pt_N]; exact (r_cast_nat_lt C (NP_lt C)).le
  have h2 : (LP C q).pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
      (Sys.δL C (kP C) (αηP C) (PaP C)) + 1 ≤ (2 : ℝ) ^ (5 * BP C + 68) := by
    have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * BP C + 67) := one_le_pow₀ (by norm_num)
    have e := r_two_add_self (a := 5 * BP C + 67) (b := 5 * BP C + 68) (by omega)
    linarith only [h1, h1p, e]
  have h3 : (1 + (2 ^ 14 : ℝ)) * ((LP C q).pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
      (Sys.δL C (kP C) (αηP C) (PaP C)) + 1) ≤ (2 : ℝ) ^ (5 * BP C + 83) := by
    have h15 : 1 + (2 ^ 14 : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
    have hKc0 : 0 ≤ (LP C q).pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
        (Sys.δL C (kP C) (αηP C) (PaP C)) + 1 := by
      have hRb0 := (LP C q).pt.Rb_nonneg
      have hδ0 : (0 : ℝ) < (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) :=
        lt_of_lt_of_le (r_half_pos _) (by have := Rat.cast_le (K := ℝ) |>.2 (δL_ge C); rwa [r_cast_half] at this)
      unfold PT.Kc
      have h1' : 0 ≤ 144 * ((LP C q).pt.N : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have h2' : 0 ≤ 2 * (LP C q).pt.Rb * (((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5) + 11) /
          (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hRb0) (by norm_num)) hδ0.le
      linarith only [h1', h2']
    exact (mul_le_mul h15 h2 hKc0 (r_two_pos 15).le).trans_eq (r_two_mul_two_eq (by omega))
  have h4 : 3 * ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ (5 * BP C + 83) := by
    have hpos := r_two_pos (BP C)
    have h4a : 3 * ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ 2 * (2 : ℝ) ^ BP C := by
      have hc : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hc]; linarith only [hN, hpos]
    exact h4a.trans ((le_of_eq (r_two_mul_two_eq (c := BP C + 2) (by omega))).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have e := r_two_add_self (a := 5 * BP C + 83) (b := 5 * BP C + 84) (by omega)
  unfold PT.Kj
  linarith only [h3, h4, e]

private theorem KH_le : (LP C q).pt.KH (2 ^ 14 : ℝ) ≤ (2 : ℝ) ^ (3 * BP C + 27) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hN : ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ BP C := by
    rw [PLay.pt_N]; exact (r_cast_nat_lt C (NP_lt C)).le
  have hN1 : (1 : ℝ) ≤ ((LP C q).pt.N : ℝ) := by
    rw [PLay.pt_N]
    have h18 : 18 ≤ (PaP C).N := N_ge_18 C (kOf C)
    exact_mod_cast (show 1 ≤ (PaP C).N by omega)
  have hRb := Rb_le C q
  have hRb0 := (LP C q).pt.Rb_nonneg
  unfold PT.KH
  have hdiv : 60 * (LP C q).pt.Rb * (2 ^ 14 : ℝ) / ((LP C q).pt.N : ℝ) ≤
      60 * (LP C q).pt.Rb * (2 ^ 14 : ℝ) :=
    div_le_self (mul_nonneg (mul_nonneg (by norm_num) hRb0) (r_two_pos 14).le) hN1
  have h1 : 60 * (LP C q).pt.Rb * (2 ^ 14 : ℝ) ≤ (2 : ℝ) ^ (3 * BP C + 26) := by
    have ha : 60 * (LP C q).pt.Rb ≤ (2 : ℝ) ^ 6 * (2 : ℝ) ^ (3 * BP C + 6) :=
      mul_le_mul (by norm_num) hRb hRb0 (r_two_pos 6).le
    have hb : 60 * (LP C q).pt.Rb * (2 ^ 14 : ℝ) ≤
        ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (3 * BP C + 6)) * (2 : ℝ) ^ 14 :=
      mul_le_mul_of_nonneg_right ha (r_two_pos 14).le
    exact hb.trans_eq (by
      rw [r_two_mul_two_eq (c := 3 * BP C + 12) (by omega),
          r_two_mul_two_eq (c := 3 * BP C + 26) (by omega)])
  have h2 : 2 * ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ (3 * BP C + 26) := by
    have h2a : 2 * ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ 1 * (2 : ℝ) ^ BP C := by
      rw [pow_one]; linarith only [hN]
    exact h2a.trans ((le_of_eq (r_two_mul_two_eq (c := BP C + 1) (by omega))).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have e := r_two_add_self (a := 3 * BP C + 26) (b := 3 * BP C + 27) (by omega)
  linarith only [hdiv, h1, h2, e]

private theorem Kf_le : (LP C q).pt.Kf (2 ^ 14 : ℝ) ≤ (2 : ℝ) ^ (4 * BP C + 32) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hN : ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ BP C := by
    rw [PLay.pt_N]; exact (r_cast_nat_lt C (NP_lt C)).le
  have hN0 : (0 : ℝ) ≤ (LP C q).pt.N := by rw [PLay.pt_N]; exact Nat.cast_nonneg _
  have hKH := KH_le C q
  have hKH0 : (0 : ℝ) ≤ (LP C q).pt.KH (2 ^ 14 : ℝ) := by
    have hRb0 := (LP C q).pt.Rb_nonneg
    unfold PT.KH
    exact add_nonneg (mul_nonneg (by norm_num) hN0)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hRb0) (r_two_pos 14).le) hN0)
  have h1 : 11 * ((LP C q).pt.N : ℝ) * (LP C q).pt.KH (2 ^ 14 : ℝ) ≤ (2 : ℝ) ^ (4 * BP C + 31) := by
    have hprod : ((LP C q).pt.N : ℝ) * (LP C q).pt.KH (2 ^ 14 : ℝ) ≤
        (2 : ℝ) ^ BP C * (2 : ℝ) ^ (3 * BP C + 27) :=
      mul_le_mul hN hKH hKH0 (r_two_pos _).le
    rw [r_two_mul_two_eq (c := 4 * BP C + 27) (by omega)] at hprod
    have h11 : 11 * (((LP C q).pt.N : ℝ) * (LP C q).pt.KH (2 ^ 14 : ℝ)) ≤
        (2 : ℝ) ^ 4 * (2 : ℝ) ^ (4 * BP C + 27) :=
      mul_le_mul (by norm_num) hprod (mul_nonneg hN0 hKH0) (r_two_pos 4).le
    calc 11 * ((LP C q).pt.N : ℝ) * (LP C q).pt.KH (2 ^ 14 : ℝ)
        = 11 * (((LP C q).pt.N : ℝ) * (LP C q).pt.KH (2 ^ 14 : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ (4 * BP C + 27) := h11
      _ = (2 : ℝ) ^ (4 * BP C + 31) := r_two_mul_two_eq (by omega)
  have h2 : 12 + 5 * ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ (4 * BP C + 31) := by
    have h1B : (1 : ℝ) ≤ (2 : ℝ) ^ BP C := one_le_pow₀ (by norm_num)
    have h17 : 12 + 5 * ((LP C q).pt.N : ℝ) ≤ (2 : ℝ) ^ 5 * (2 : ℝ) ^ BP C := by
      have hc : (2 : ℝ) ^ 5 = 32 := by norm_num
      rw [hc]; linarith only [hN, h1B]
    exact h17.trans ((le_of_eq (r_two_mul_two_eq (c := BP C + 5) (by omega))).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have e := r_two_add_self (a := 4 * BP C + 31) (b := 4 * BP C + 32) (by omega)
  unfold PT.Kf
  linarith only [h1, h2, e]

private theorem Vs_term_le :
    (((LP C q).pt.N : ℝ) ^ 2 + 1) * (LP C q).Vs ≤ (1 / 2 : ℝ) ^ (5 * BP C + 35) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hN18 : (18 : ℝ) ≤ (LP C q).N := by exact_mod_cast N_ge_18 C (kOf C)
  have hNlt : ((LP C q).N : ℝ) ≤ (2 : ℝ) ^ BP C := (r_cast_nat_lt C (NP_lt C)).le
  have hnB : 24 * ((LP C q).nB : ℝ) ≤ (LP C q).N := by
    exact_mod_cast (nB_mul_24_lt_NP C).le
  have hpl : ((LP C q).pl : ℝ) = (1 / 2 : ℝ) ^ (4 * BP C + 15) := by
    change (((PaP C).pl : ℚ) : ℝ) = _; rw [PaP_pl, r_cast_half]
  have hpl2 : ((LP C q).pl : ℝ) ^ 2 = (1 / 2 : ℝ) ^ (8 * BP C + 30) := by
    rw [hpl]; exact r_half_sq_eq (by omega)
  have hVs : (LP C q).Vs ≤ ((LP C q).N : ℝ) / 36 * (1 / 2 : ℝ) ^ (8 * BP C + 30) := by
    unfold PLay.Vs
    rw [hpl2]
    have h1 : 2 * ((LP C q).nB : ℝ) / 3 ≤ ((LP C q).N : ℝ) / 36 := by linarith only [hnB]
    have h2 : 2 * ((LP C q).nB : ℝ) * (1 / 2 : ℝ) ^ (8 * BP C + 30) / 3 =
        (2 * ((LP C q).nB : ℝ) / 3) * (1 / 2 : ℝ) ^ (8 * BP C + 30) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (r_half_pos _).le
  have hN21 : ((LP C q).pt.N : ℝ) ^ 2 + 1 ≤ 36 / 32 * ((LP C q).N : ℝ) ^ 2 := by
    rw [PLay.pt_N]; nlinarith only [hN18]
  have hN3 : ((LP C q).N : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * BP C) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hNlt 3
    rwa [← pow_mul, mul_comm (BP C) 3] at this
  have hVs0 : 0 ≤ (LP C q).Vs := by
    unfold PLay.Vs; rw [hpl2]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (r_half_pos _).le)
      (by norm_num)
  calc (((LP C q).pt.N : ℝ) ^ 2 + 1) * (LP C q).Vs
      ≤ (36 / 32 * ((LP C q).N : ℝ) ^ 2) * (((LP C q).N : ℝ) / 36 * (1 / 2 : ℝ) ^ (8 * BP C + 30)) :=
        mul_le_mul hN21 hVs hVs0 (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = ((LP C q).N : ℝ) ^ 3 * ((1 / 2 : ℝ) ^ (8 * BP C + 30) / (2 : ℝ) ^ 5) := by
        rw [show (2 : ℝ) ^ 5 = 32 by norm_num]; ring
    _ = ((LP C q).N : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (8 * BP C + 35) := by
        rw [← r_half_div_pow_eq (a := 8 * BP C + 30) (b := 5) (c := 8 * BP C + 35) (by omega)]
    _ ≤ (2 : ℝ) ^ (3 * BP C) * (1 / 2 : ℝ) ^ (8 * BP C + 35) :=
        mul_le_mul_of_nonneg_right hN3 (r_half_pos _).le
    _ = (1 / 2 : ℝ) ^ (5 * BP C + 35) := r_two_mul_half_eq (by omega)

private theorem Eb_le :
    (LP C q).pt.Eb (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C))
      ((1 / 2 : ℝ) ^ (13 * BP C + 130)) (LP C q).Vs ≤
    5 / 4 * (1 / 2 : ℝ) ^ (5 * BP C + 35) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  set L := LP C q
  set pt := L.pt
  have hN : (pt.N : ℝ) ≤ (2 : ℝ) ^ BP C := by rw [PLay.pt_N]; exact (r_cast_nat_lt C (NP_lt C)).le
  have hN0 : (0 : ℝ) ≤ pt.N := by rw [PLay.pt_N]; exact Nat.cast_nonneg _
  have hcard := card_PPc_le C q
  have hKn := Kn_le C q
  have hKf := Kf_le C q
  have hCA : (pt.nC : ℝ) + (pt.g.nA : ℝ) ≤ (2 : ℝ) ^ (BP C + 1) := by
    have h1 : (pt.nC : ℝ) ≤ (2 : ℝ) ^ BP C := by
      have : pt.nC = nO C := Sys.length_cuts C (kP C)
      rw [this]; exact (r_cast_nat_lt C ((nO_lt_mP C).trans ((mP_lt_NP C).trans (NP_lt C)))).le
    have h2 : (pt.g.nA : ℝ) ≤ (2 : ℝ) ^ BP C := by
      change (Sys.nSig C (kP C) : ℝ) ≤ _
      exact (r_cast_nat_lt C ((nSig_lt_mP C).trans ((mP_lt_NP C).trans (NP_lt C)))).le
    have e := r_two_add_self (a := BP C) (b := BP C + 1) rfl
    linarith only [h1, h2, e]
  have t1 : 36 * pt.N ^ 2 * (1 + 4 * (Fintype.card (PPc pt) : ℝ)) ≤ (2 : ℝ) ^ (4 * BP C + 10) := by
    have hN2 : pt.N ^ 2 ≤ (2 : ℝ) ^ (2 * BP C) := by
      have := pow_le_pow_left₀ hN0 hN 2
      rwa [← pow_mul, mul_comm (BP C) 2] at this
    have hc4 : 1 + 4 * (Fintype.card (PPc pt) : ℝ) ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ (2 * BP C) := by
      have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * BP C) := one_le_pow₀ (by norm_num)
      have e : (2 : ℝ) ^ (2 * BP C + 1) = 2 * (2 : ℝ) ^ (2 * BP C) := by rw [pow_succ]; ring
      have hc16 : (2 : ℝ) ^ 4 = 16 := by norm_num
      rw [hc16]
      linarith only [hcard, h1p, e]
    rw [r_two_mul_two_eq (c := 2 * BP C + 4) (by omega)] at hc4
    have hcard_nn : (0 : ℝ) ≤ 1 + 4 * (Fintype.card (PPc pt) : ℝ) :=
      add_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hprod := mul_le_mul hN2 hc4 hcard_nn (r_two_pos _).le
    rw [r_two_mul_two_eq (c := 4 * BP C + 4) (by omega)] at hprod
    have h36 : 36 * (pt.N ^ 2 * (1 + 4 * (Fintype.card (PPc pt) : ℝ))) ≤
        (2 : ℝ) ^ 6 * (2 : ℝ) ^ (4 * BP C + 4) :=
      mul_le_mul (by norm_num) hprod (mul_nonneg (sq_nonneg _) hcard_nn) (r_two_pos 6).le
    calc 36 * pt.N ^ 2 * (1 + 4 * (Fintype.card (PPc pt) : ℝ))
        = 36 * (pt.N ^ 2 * (1 + 4 * (Fintype.card (PPc pt) : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ 6 * (2 : ℝ) ^ (4 * BP C + 4) := h36
      _ = (2 : ℝ) ^ (4 * BP C + 10) := r_two_mul_two_eq (by omega)
  have t2 : 192 * pt.N * ((pt.nC : ℝ) + (pt.g.nA : ℝ)) *
      pt.Kn (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) ≤ (2 : ℝ) ^ (7 * BP C + 63) := by
    have hKn0 : 0 ≤ pt.Kn (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) := by
      have hRb0 := pt.Rb_nonneg
      have hδ0 : (0 : ℝ) < (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) :=
        lt_of_lt_of_le (r_half_pos _) (by have := Rat.cast_le (K := ℝ) |>.2 (δL_ge C); rwa [r_cast_half] at this)
      unfold PT.Kn PT.Kc
      have h1' : 0 ≤ 144 * pt.N ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have h2' : 0 ≤ 2 * pt.Rb * ((2 ^ 14 : ℝ) + 11) / (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hRb0) (by norm_num)) hδ0.le
      linarith only [h1', h2', hN0]
    have hCA0 : (0 : ℝ) ≤ (pt.nC : ℝ) + (pt.g.nA : ℝ) :=
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hprod1 : pt.N * ((pt.nC : ℝ) + (pt.g.nA : ℝ)) ≤ (2 : ℝ) ^ (2 * BP C + 1) :=
      (mul_le_mul hN hCA hCA0 (r_two_pos _).le).trans_eq (r_two_mul_two_eq (by omega))
    have hprod2 : pt.N * ((pt.nC : ℝ) + (pt.g.nA : ℝ)) *
        pt.Kn (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) ≤ (2 : ℝ) ^ (7 * BP C + 55) :=
      (mul_le_mul hprod1 hKn hKn0 (r_two_pos _).le).trans_eq (r_two_mul_two_eq (by omega))
    have h192 : 192 * (pt.N * ((pt.nC : ℝ) + (pt.g.nA : ℝ)) *
        pt.Kn (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C))) ≤
        (2 : ℝ) ^ 8 * (2 : ℝ) ^ (7 * BP C + 55) :=
      mul_le_mul (by norm_num) hprod2 (mul_nonneg (mul_nonneg hN0 hCA0) hKn0) (r_two_pos 8).le
    calc 192 * pt.N * ((pt.nC : ℝ) + (pt.g.nA : ℝ)) *
          pt.Kn (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C))
        = 192 * (pt.N * ((pt.nC : ℝ) + (pt.g.nA : ℝ)) *
          pt.Kn (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C))) := by ring
      _ ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ (7 * BP C + 55) := h192
      _ = (2 : ℝ) ^ (7 * BP C + 63) := r_two_mul_two_eq (by omega)
  have t3 : 96 * pt.N * pt.Kf (2 ^ 14 : ℝ) ≤ (2 : ℝ) ^ (5 * BP C + 39) := by
    have hKf0 : 0 ≤ pt.Kf (2 ^ 14 : ℝ) := by
      have hRb0 := pt.Rb_nonneg
      unfold PT.Kf PT.KH
      have hKH0 : 0 ≤ 2 * pt.N + 60 * pt.Rb * (2 ^ 14 : ℝ) / pt.N :=
        add_nonneg (mul_nonneg (by norm_num) hN0)
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hRb0) (r_two_pos 14).le) hN0)
      have h1' : 0 ≤ 11 * pt.N * (2 * pt.N + 60 * pt.Rb * (2 ^ 14 : ℝ) / pt.N) :=
        mul_nonneg (mul_nonneg (by norm_num) hN0) hKH0
      linarith only [h1', hN0]
    have hprod : pt.N * pt.Kf (2 ^ 14 : ℝ) ≤ (2 : ℝ) ^ (5 * BP C + 32) :=
      (mul_le_mul hN hKf hKf0 (r_two_pos _).le).trans_eq (r_two_mul_two_eq (by omega))
    have h96 : 96 * (pt.N * pt.Kf (2 ^ 14 : ℝ)) ≤ (2 : ℝ) ^ 7 * (2 : ℝ) ^ (5 * BP C + 32) :=
      mul_le_mul (by norm_num) hprod (mul_nonneg hN0 hKf0) (r_two_pos 7).le
    calc 96 * pt.N * pt.Kf (2 ^ 14 : ℝ)
        = 96 * (pt.N * pt.Kf (2 ^ 14 : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ 7 * (2 : ℝ) ^ (5 * BP C + 32) := h96
      _ = (2 : ℝ) ^ (5 * BP C + 39) := r_two_mul_two_eq (by omega)
  have t1' : (2 : ℝ) ^ (4 * BP C + 10) ≤ (2 : ℝ) ^ (7 * BP C + 62) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have t3' : (2 : ℝ) ^ (5 * BP C + 39) ≤ (2 : ℝ) ^ (7 * BP C + 62) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hbrack :
      36 * pt.N ^ 2 * (1 + 4 * (Fintype.card (PPc pt) : ℝ)) +
      192 * pt.N * ((pt.nC : ℝ) + (pt.g.nA : ℝ)) *
        pt.Kn (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) +
      96 * pt.N * pt.Kf (2 ^ 14 : ℝ) ≤ (2 : ℝ) ^ (7 * BP C + 64) := by
    have e1 := r_two_add_self (a := 7 * BP C + 62) (b := 7 * BP C + 63) (by omega)
    have e2 := r_two_add_self (a := 7 * BP C + 63) (b := 7 * BP C + 64) (by omega)
    linarith only [t1, t1', t2, t3, t3', e1, e2]
  have hpart1 :
      (1 / 2 : ℝ) ^ (13 * BP C + 130) *
        (36 * pt.N ^ 2 * (1 + 4 * (Fintype.card (PPc pt) : ℝ)) +
        192 * pt.N * ((pt.nC : ℝ) + (pt.g.nA : ℝ)) *
          pt.Kn (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) +
        96 * pt.N * pt.Kf (2 ^ 14 : ℝ)) ≤ (1 / 2 : ℝ) ^ (6 * BP C + 66) := by
    calc _ ≤ (1 / 2 : ℝ) ^ (13 * BP C + 130) * (2 : ℝ) ^ (7 * BP C + 64) :=
          mul_le_mul_of_nonneg_left hbrack (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (6 * BP C + 66) := r_half_mul_two_eq (by omega)
  have hpart2 := Vs_term_le C q
  have hpart1' : (1 / 2 : ℝ) ^ (6 * BP C + 66) ≤ 1 / 4 * (1 / 2 : ℝ) ^ (5 * BP C + 35) := by
    have hc4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    calc (1 / 2 : ℝ) ^ (6 * BP C + 66)
        ≤ (1 / 2 : ℝ) ^ (5 * BP C + 37) := r_half_anti (by omega)
      _ = (1 / 2 : ℝ) ^ (5 * BP C + 35) / (2 : ℝ) ^ 2 := r_half_div_pow_eq (by omega)
      _ = 1 / 4 * (1 / 2 : ℝ) ^ (5 * BP C + 35) := by rw [hc4]; ring
  unfold PT.Eb
  linarith only [hpart1, hpart1', hpart2]

/-- **`RigPar`** for our explicit parameters. -/
private theorem rigParOf :
    RigPar (LP C q).pt
      ((LP C q).grid.β ((PaP C).N * (PaP C).η) (PaP C).ρl (2 ^ 14))
      (9 / 100 : ℚ) (Sys.δL C (kP C) (αηP C) (PaP C)) (2 ^ 14 : ℚ)
      (PaP C).ρl (((2 * (PaP C).η : ℚ) : ℝ)) (LP C q).Vs
      ((1 / 2 : ℝ) ^ (13 * BP C + 130)) ((1 / 2 : ℝ) ^ (26 * BP C + 260))
      ((1 / 2 : ℝ) ^ (4 * BP C + 20)) ((1 / 2 : ℝ) ^ (4 * BP C + 35)) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  set L := LP C q
  set pt := L.pt
  set τ : ℝ := (1 / 2 : ℝ) ^ (13 * BP C + 130)
  set s : ℝ := (1 / 2 : ℝ) ^ (26 * BP C + 260)
  set r : ℝ := (1 / 2 : ℝ) ^ (4 * BP C + 20)
  set δt : ℝ := (1 / 2 : ℝ) ^ (4 * BP C + 35)
  have hsτ : s = τ ^ 2 := (r_half_sq_eq (by omega)).symm
  have hKc := Kc_le C q
  have hKcs := Kc_steep_le C q
  have hKn := Kn_le C q
  have hKj := Kj_le C q
  have hKH := KH_le C q
  have hKf := Kf_le C q
  have hEb := Eb_le C q
  have hN : (pt.N : ℝ) ≤ (2 : ℝ) ^ BP C := by rw [PLay.pt_N]; exact (r_cast_nat_lt C (NP_lt C)).le
  have hρl : ((PaP C).ρl : ℝ) = (1 / 2 : ℝ) ^ (4 * BP C + 25) := by rw [PaP_ρl, r_cast_half]
  have hpl : (pt.pl : ℝ) = (1 / 2 : ℝ) ^ (4 * BP C + 15) := by
    change (((PaP C).pl : ℚ) : ℝ) = _; rw [PaP_pl, r_cast_half]
  have hκ : (((2 * (PaP C).η : ℚ) : ℝ)) = (1 / 2 : ℝ) ^ (5 * BP C + 24) := by
    have e : (2 * (PaP C).η : ℚ) = (1 / 2 : ℚ) ^ (5 * BP C + 24) := by
      rw [PaP_η, ← pow_one (2 : ℚ)]; exact q_two_mul_half_eq (by omega)
    rw [e, r_cast_half]
  have hM : (((2 ^ 14 : ℚ) : ℝ)) = (2 ^ 14 : ℝ) := by norm_num
  have hτKcs : τ * pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
      (Sys.δL C (kP C) (αηP C) (PaP C)) ≤ (1 / 2 : ℝ) ^ (8 * BP C + 63) := by
    calc τ * _ ≤ (1 / 2 : ℝ) ^ (13 * BP C + 130) * (2 : ℝ) ^ (5 * BP C + 67) :=
          mul_le_mul_of_nonneg_left hKcs (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (8 * BP C + 63) := r_half_mul_two_eq (by omega)
  have hτKcs1 : τ * (pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
      (Sys.δL C (kP C) (αηP C) (PaP C)) + 1) ≤ (1 / 2 : ℝ) ^ (8 * BP C + 62) := by
    have h1 : τ * (pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
        (Sys.δL C (kP C) (αηP C) (PaP C)) + 1) =
        τ * pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
          (Sys.δL C (kP C) (αηP C) (PaP C)) + τ := by ring
    have h2 : τ ≤ (1 / 2 : ℝ) ^ (8 * BP C + 63) := r_half_anti (by omega)
    have e := r_half_add_self (a := 8 * BP C + 62) (b := 8 * BP C + 63) (by omega)
    linarith only [h1, hτKcs, h2, e]
  have h12Eb : 12 * pt.Eb (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) τ L.Vs ≤
      (1 / 2 : ℝ) ^ (5 * BP C + 31) := by
    have hpos := r_half_pos (5 * BP C + 35)
    have hc16 : (2 : ℝ) ^ 4 = 16 := by norm_num
    calc 12 * _ ≤ 12 * (5 / 4 * (1 / 2 : ℝ) ^ (5 * BP C + 35)) := by linarith only [hEb]
      _ ≤ (2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (5 * BP C + 35) := by rw [hc16]; linarith only [hpos]
      _ = (1 / 2 : ℝ) ^ (5 * BP C + 31) := r_two_mul_half_eq (by omega)
  have h4Nτ2 : 4 * pt.N * τ ^ 2 ≤ (1 / 2 : ℝ) ^ (25 * BP C + 258) := by
    rw [← hsτ]
    have h1 : 4 * pt.N ≤ (2 : ℝ) ^ (BP C + 2) := by
      have hc4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      have ha : 4 * pt.N ≤ (2 : ℝ) ^ 2 * (2 : ℝ) ^ BP C := by rw [hc4]; linarith only [hN]
      exact ha.trans_eq (r_two_mul_two_eq (by omega))
    calc 4 * pt.N * s ≤ (2 : ℝ) ^ (BP C + 2) * (1 / 2 : ℝ) ^ (26 * BP C + 260) :=
          mul_le_mul_of_nonneg_right h1 (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (25 * BP C + 258) := r_two_mul_half_eq (by omega)
  refine
    { τ0 := r_half_pos _
      τ2 := (r_half_anti (by omega : 1 ≤ 13 * BP C + 130)).trans (by norm_num)
      sτ := hsτ.le
      τc := ?_
      τj := ?_
      τH := ?_
      hEb := ?_
      hρ := ?_
      τM := ?_
      cl := ?_
      τP := ?_
      rr := ?_
      δf := ?_
      δn := ?_
      δp := ?_ }
  · -- τc
    rw [hM, hρl]
    calc τ * pt.Kc (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C))
        ≤ (1 / 2 : ℝ) ^ (13 * BP C + 130) * (2 : ℝ) ^ (5 * BP C + 53) :=
          mul_le_mul_of_nonneg_left hKc (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (8 * BP C + 77) := r_half_mul_two_eq (by omega)
      _ ≤ (1 / 2 : ℝ) ^ (4 * BP C + 26) := r_half_anti (by omega)
      _ = (1 / 2 : ℝ) ^ (4 * BP C + 25) / 2 := by
          rw [r_half_div_pow_eq (a := 4 * BP C + 25) (b := 1) (by omega), pow_one]
  · -- τj
    rw [hM, hρl]
    calc τ * pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5) (Sys.δL C (kP C) (αηP C) (PaP C))
        ≤ (1 / 2 : ℝ) ^ (8 * BP C + 63) := hτKcs
      _ ≤ (1 / 2 : ℝ) ^ (4 * BP C + 26) := r_half_anti (by omega)
      _ = (1 / 2 : ℝ) ^ (4 * BP C + 25) / 2 := by
          rw [r_half_div_pow_eq (a := 4 * BP C + 25) (b := 1) (by omega), pow_one]
  · -- τH
    rw [hM]
    calc τ * pt.KH (2 ^ 14 : ℝ)
        ≤ (1 / 2 : ℝ) ^ (13 * BP C + 130) * (2 : ℝ) ^ (3 * BP C + 27) :=
          mul_le_mul_of_nonneg_left hKH (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (10 * BP C + 103) := r_half_mul_two_eq (by omega)
      _ ≤ (1 / 2 : ℝ) ^ 4 := r_half_anti (by omega)
      _ = 1 / 16 := by norm_num
  · -- hEb
    rw [hM, hκ]
    have hpos := r_half_pos (5 * BP C + 35)
    have hc4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    calc pt.Eb (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) τ L.Vs
        ≤ 5 / 4 * (1 / 2 : ℝ) ^ (5 * BP C + 35) := hEb
      _ ≤ (2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ (5 * BP C + 35) := by rw [pow_one]; linarith only [hpos]
      _ = (1 / 2 : ℝ) ^ (5 * BP C + 34) := r_two_mul_half_eq (by omega)
      _ ≤ (1 / 2 : ℝ) ^ (5 * BP C + 26) := r_half_anti (by omega)
      _ = (1 / 2 : ℝ) ^ (5 * BP C + 24) / 4 := by
          rw [r_half_div_pow_eq (a := 5 * BP C + 24) (b := 2) (by omega), hc4]
  · -- hρ
    rw [hM]
    calc τ * pt.Kj (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C))
        ≤ (1 / 2 : ℝ) ^ (13 * BP C + 130) * (2 : ℝ) ^ (5 * BP C + 84) :=
          mul_le_mul_of_nonneg_left hKj (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (8 * BP C + 46) := r_half_mul_two_eq (by omega)
      _ ≤ (1 / 2 : ℝ) ^ 4 := r_half_anti (by omega)
      _ ≤ 1 / 10 := by norm_num
  · -- τM
    rw [hM]
    calc τ * (2 ^ 14 : ℝ) = (1 / 2 : ℝ) ^ (13 * BP C + 116) := r_half_mul_two_eq (by omega)
      _ ≤ (1 / 2 : ℝ) ^ 4 := r_half_anti (by omega)
      _ ≤ 1 / 10 := by norm_num
  · -- cl
    rw [hM]
    have h1 : 12 * pt.Eb (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) τ L.Vs ≤ 1 / 20 :=
      h12Eb.trans ((r_half_anti (by omega : 5 ≤ 5 * BP C + 31)).trans (by norm_num))
    have h2 : 4 * pt.N * τ ^ 2 ≤ 1 / 20 :=
      h4Nτ2.trans ((r_half_anti (by omega : 5 ≤ 25 * BP C + 258)).trans (by norm_num))
    linarith only [h1, h2]
  · -- τP
    rw [hM, hpl]
    calc τ * pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5) (Sys.δL C (kP C) (αηP C) (PaP C)) * (2 ^ 14 : ℝ)
        ≤ (1 / 2 : ℝ) ^ (8 * BP C + 63) * (2 : ℝ) ^ 14 :=
          mul_le_mul_of_nonneg_right hτKcs (r_two_pos 14).le
      _ = (1 / 2 : ℝ) ^ (8 * BP C + 49) := r_half_mul_two_eq (by omega)
      _ < (1 / 2 : ℝ) ^ (4 * BP C + 15) := r_half_lt (by omega)
  · -- rr
    rw [hM]
    have h1 : 4 * (τ * (2 ^ 14 : ℝ) * (pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
        (Sys.δL C (kP C) (αηP C) (PaP C)) + 1)) =
        (2 : ℝ) ^ 16 * (τ * (pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
          (Sys.δL C (kP C) (αηP C) (PaP C)) + 1)) := by ring
    rw [h1]
    calc (2 : ℝ) ^ 16 * _ ≤ (2 : ℝ) ^ 16 * (1 / 2 : ℝ) ^ (8 * BP C + 62) :=
          mul_le_mul_of_nonneg_left hτKcs1 (r_two_pos 16).le
      _ = (1 / 2 : ℝ) ^ (8 * BP C + 46) := r_two_mul_half_eq (by omega)
      _ < (1 / 2 : ℝ) ^ (4 * BP C + 20) := r_half_lt (by omega)
  · -- δf
    rw [hM]
    calc τ * pt.Kf (2 ^ 14 : ℝ)
        ≤ (1 / 2 : ℝ) ^ (13 * BP C + 130) * (2 : ℝ) ^ (4 * BP C + 32) :=
          mul_le_mul_of_nonneg_left hKf (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (9 * BP C + 98) := r_half_mul_two_eq (by omega)
      _ ≤ δt := r_half_anti (by omega)
  · -- δn
    rw [hM]
    have h1 : 12 * pt.Eb (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) τ L.Vs ≤
        (1 / 2 : ℝ) ^ (4 * BP C + 36) :=
      h12Eb.trans (r_half_anti (by omega))
    have h2 : τ * pt.Kn (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) ≤
        (1 / 2 : ℝ) ^ (4 * BP C + 36) := by
      calc τ * _ ≤ (1 / 2 : ℝ) ^ (13 * BP C + 130) * (2 : ℝ) ^ (5 * BP C + 54) :=
            mul_le_mul_of_nonneg_left hKn (r_half_pos _).le
        _ = (1 / 2 : ℝ) ^ (8 * BP C + 76) := r_half_mul_two_eq (by omega)
        _ ≤ (1 / 2 : ℝ) ^ (4 * BP C + 36) := r_half_anti (by omega)
    have e := r_half_add_self (a := 4 * BP C + 35) (b := 4 * BP C + 36) (by omega)
    change _ ≤ (1 / 2 : ℝ) ^ (4 * BP C + 35)
    linarith only [h1, h2, e]
  · -- δp
    rw [hM]
    have h1 : 12 * pt.Eb (2 ^ 14 : ℝ) (Sys.δL C (kP C) (αηP C) (PaP C)) τ L.Vs ≤
        (1 / 2 : ℝ) ^ (4 * BP C + 36) :=
      h12Eb.trans (r_half_anti (by omega))
    have h2 : 4 * pt.N * τ ^ 2 ≤ (1 / 2 : ℝ) ^ (4 * BP C + 38) :=
      h4Nτ2.trans (r_half_anti (by omega))
    have h3 : τ * (2 ^ 14 : ℝ) * (pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
        (Sys.δL C (kP C) (αηP C) (PaP C)) + 1) ≤ (1 / 2 : ℝ) ^ (4 * BP C + 38) := by
      have eq1 : τ * (2 ^ 14 : ℝ) * (pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
          (Sys.δL C (kP C) (αηP C) (PaP C)) + 1) =
          (2 : ℝ) ^ 14 * (τ * (pt.Kc ((2 ^ 14 : ℝ) ^ 2 + 12 * (2 ^ 14 : ℝ) + 5)
            (Sys.δL C (kP C) (αηP C) (PaP C)) + 1)) := by
        rw [mul_comm τ, mul_assoc]
      rw [eq1]
      calc (2 : ℝ) ^ 14 * _ ≤ (2 : ℝ) ^ 14 * (1 / 2 : ℝ) ^ (8 * BP C + 62) :=
            mul_le_mul_of_nonneg_left hτKcs1 (r_two_pos 14).le
        _ = (1 / 2 : ℝ) ^ (8 * BP C + 48) := r_two_mul_half_eq (by omega)
        _ ≤ (1 / 2 : ℝ) ^ (4 * BP C + 38) := r_half_anti (by omega)
    have h4 : s * pt.N ≤ (1 / 2 : ℝ) ^ (4 * BP C + 38) := by
      calc s * pt.N ≤ (1 / 2 : ℝ) ^ (26 * BP C + 260) * (2 : ℝ) ^ BP C :=
            mul_le_mul_of_nonneg_left hN (r_half_pos _).le
        _ = (1 / 2 : ℝ) ^ (25 * BP C + 260) := r_half_mul_two_eq (by omega)
        _ ≤ (1 / 2 : ℝ) ^ (4 * BP C + 38) := r_half_anti (by omega)
    have e1 := r_half_add_self (a := 4 * BP C + 35) (b := 4 * BP C + 36) (by omega)
    have e2 := r_half_add_self (a := 4 * BP C + 36) (b := 4 * BP C + 37) (by omega)
    have e3 := r_half_add_self (a := 4 * BP C + 37) (b := 4 * BP C + 38) (by omega)
    have hpos := r_half_pos (4 * BP C + 38)
    have hsum := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    have hbound : (1 / 2 : ℝ) ^ (4 * BP C + 36) + (1 / 2 : ℝ) ^ (4 * BP C + 38) +
        (1 / 2 : ℝ) ^ (4 * BP C + 38) + (1 / 2 : ℝ) ^ (4 * BP C + 38) ≤
        (1 / 2 : ℝ) ^ (4 * BP C + 35) := by
      linarith only [e1, e2, e3, hpos]
    exact hsum.trans hbound

private theorem ηl_bounds (hC : Core.WF C) (hq : 33 * BP C + 340 ≤ q) :
    (1 / 2 : ℝ) * ((PaP C).N : ℝ) * ((PaP C).p : ℝ) ^ 2 ≤
      (BqOf C (kP C) (σP q) (αηP C) (PaP C) : ℝ) -
        perK ((GP C q).wF (PaP C) : ℝ) ((PaP C).N : ℝ) - 2 * ((GP C q).wF (PaP C) : ℝ) ∧
    (BqOf C (kP C) (σP q) (αηP C) (PaP C) : ℝ) -
        perK ((GP C q).wF (PaP C) : ℝ) ((PaP C).N : ℝ) - 2 * ((GP C q).wF (PaP C) : ℝ) ≤
      201 * ((PaP C).N : ℝ) * ((PaP C).p : ℝ) ^ 2 := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hrp := roofParOf C q hC hq
  obtain ⟨hlow, hhi⟩ := P0q_sub_perK_bounds hrp
  have heq :
      (BqOf C (kP C) (σP q) (αηP C) (PaP C) : ℝ) -
        perK ((GP C q).wF (PaP C) : ℝ) ((PaP C).N : ℝ) - 2 * ((GP C q).wF (PaP C) : ℝ) =
      ((GP C q).P0q (PaP C) ((GP C q).wF (PaP C)) ((GP C q).xb (PaP C)) ((GP C q).hb (PaP C))
          ((GP C q).h₀ (PaP C) + (GP C q).J (PaP C)) : ℝ) -
        (perK ((GP C q).wF (PaP C) : ℝ) ((PaP C).N : ℝ) + 2 * ((GP C q).wF (PaP C) : ℝ)) +
      8 * ((PaP C).ε : ℝ) * ((1 / 2 : ℝ) ^ (kP C)) * (C.2.2 : ℝ) := by
    unfold BqOf; push_cast; ring
  rw [heq]
  have htail : |8 * ((PaP C).ε : ℝ) * ((1 / 2 : ℝ) ^ (kP C)) * (C.2.2 : ℝ)| ≤
      (1 / 2 : ℝ) * ((PaP C).N : ℝ) * ((PaP C).p : ℝ) ^ 2 := by
    have hG : |(C.2.2 : ℝ)| ≤ 2 := by exact_mod_cast hC.2.2
    have hρ1 : (1 / 2 : ℝ) ^ (kP C) ≤ 1 := (r_half_anti (Nat.zero_le _)).trans (by norm_num)
    have hε : ((PaP C).ε : ℝ) = (1 / 2 : ℝ) ^ (62 * BP C + 620) := by rw [PaP_ε, r_cast_half]
    have hp : ((PaP C).p : ℝ) = (1 / 2 : ℝ) ^ (31 * BP C + 300) := by rw [PaP_p, r_cast_half]
    have hp2 : ((PaP C).p : ℝ) ^ 2 = (1 / 2 : ℝ) ^ (62 * BP C + 600) := by
      rw [hp]; exact r_half_sq_eq (by omega)
    have hN18 : (18 : ℝ) ≤ (PaP C).N := by exact_mod_cast N_ge_18 C (kOf C)
    have habs : |8 * ((PaP C).ε : ℝ) * ((1 / 2 : ℝ) ^ (kP C)) * (C.2.2 : ℝ)| ≤
        (2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (62 * BP C + 620) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
        abs_of_pos (by rw [hε]; exact r_half_pos _), abs_of_pos (r_half_pos _), hε]
      have h1 : (1 / 2 : ℝ) ^ (kP C) * |(C.2.2 : ℝ)| ≤ 2 := by
        have := mul_le_mul hρ1 hG (abs_nonneg _) (by norm_num)
        linarith only [this]
      rw [mul_assoc (8 * (1 / 2 : ℝ) ^ (62 * BP C + 620))]
      have h3 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (r_half_pos (62 * BP C + 620)).le)
      have hc16 : (8 : ℝ) * 2 = (2 : ℝ) ^ 4 := by norm_num
      rw [mul_right_comm 8 _ 2, hc16] at h3
      exact h3
    rw [r_two_mul_half_eq (c := 62 * BP C + 616) (by omega)] at habs
    have hle : (1 / 2 : ℝ) ^ (62 * BP C + 616) ≤ (1 / 2 : ℝ) ^ (62 * BP C + 600) := r_half_anti (by omega)
    rw [hp2]
    have h9 : 1 ≤ (1 / 2 : ℝ) * ((PaP C).N : ℝ) := by linarith only [hN18]
    have hmul : (1 / 2 : ℝ) ^ (62 * BP C + 600) ≤
        ((1 / 2 : ℝ) * ((PaP C).N : ℝ)) * (1 / 2 : ℝ) ^ (62 * BP C + 600) :=
      le_mul_of_one_le_left (r_half_pos _).le h9
    exact habs.trans (hle.trans hmul)
  obtain ⟨ht1, ht2⟩ := abs_le.1 htail
  have hNp2 : 0 ≤ ((PaP C).N : ℝ) * ((PaP C).p : ℝ) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  constructor <;> linarith only [hlow, hhi, ht1, ht2, hNp2]

/-- **`LockPar`** for our explicit parameters. -/
private theorem lockParOf (hC : Core.WF C) (hq : 33 * BP C + 340 ≤ q) :
    LockPar ((GP C q).wF (PaP C) : ℝ) ((PaP C).N : ℝ)
      ((BqOf C (kP C) (σP q) (αηP C) (PaP C) : ℝ) -
        perK ((GP C q).wF (PaP C) : ℝ) ((PaP C).N : ℝ) - 2 * ((GP C q).wF (PaP C) : ℝ))
      (25 * ((GP C q).wF (PaP C) : ℝ))
      ((1 / 2 : ℝ) ^ (30 * BP C + 288)) ((1 / 2 : ℝ) ^ (30 * BP C + 288))
      (((1 / 2 : ℝ) ^ (26 * BP C + 260)) * ((1 / 2 : ℝ) ^ (4 * BP C + 20)) / 2)
      ((1 / 2 : ℝ) ^ (4 * BP C + 20)) ((1 / 2 : ℝ) ^ (26 * BP C + 260))
      ((((LP C q).p + (PaP C).ε * (1024 * ((PaP C).F + 2)) : ℚ) : ℝ)) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hrp := roofParOf C q hC hq
  set w : ℝ := ((GP C q).wF (PaP C) : ℝ)
  set N : ℝ := ((PaP C).N : ℝ)
  set ηl : ℝ := (BqOf C (kP C) (σP q) (αηP C) (PaP C) : ℝ) - perK w N - 2 * w
  set ξ : ℝ := (1 / 2 : ℝ) ^ (30 * BP C + 288)
  set r : ℝ := (1 / 2 : ℝ) ^ (4 * BP C + 20)
  set s : ℝ := (1 / 2 : ℝ) ^ (26 * BP C + 260)
  have hN18 : (18 : ℝ) ≤ N := by
    show (18 : ℝ) ≤ ((PaP C).N : ℝ); exact_mod_cast N_ge_18 C (kOf C)
  have hN0 : 0 < N := by linarith only [hN18]
  have hNlt : N ≤ (2 : ℝ) ^ BP C := (r_cast_nat_lt C (NP_lt C)).le
  have hw7 : 7 * N < w := by
    show 7 * ((PaP C).N : ℝ) < ((GP C q).wF (PaP C) : ℝ); exact_mod_cast hrp.wF_bounds.1
  have hw12 : w < 12 * N := by
    show ((GP C q).wF (PaP C) : ℝ) < 12 * ((PaP C).N : ℝ); exact_mod_cast hrp.wF_bounds.2
  obtain ⟨hη_lo, hη_hi⟩ := ηl_bounds C q hC hq
  have hη0 : 0 ≤ ηl := le_trans (mul_nonneg (mul_nonneg (by norm_num) hN0.le) (sq_nonneg _)) hη_lo
  have hη_pow : ηl ≤ (1 / 2 : ℝ) ^ (61 * BP C + 592) := by
    have hp : ((PaP C).p : ℝ) ^ 2 = (1 / 2 : ℝ) ^ (62 * BP C + 600) := by
      have : ((PaP C).p : ℝ) = (1 / 2 : ℝ) ^ (31 * BP C + 300) := by rw [PaP_p, r_cast_half]
      rw [this]; exact r_half_sq_eq (by omega)
    have h201 : 201 * N ≤ (2 : ℝ) ^ (BP C + 8) := by
      have hc256 : (2 : ℝ) ^ 8 = 256 := by norm_num
      have ha : 201 * N ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ BP C := by rw [hc256]; linarith only [hNlt, hN0]
      exact ha.trans_eq (r_two_mul_two_eq (by omega))
    calc ηl ≤ 201 * N * ((PaP C).p : ℝ) ^ 2 := hη_hi
      _ ≤ (2 : ℝ) ^ (BP C + 8) * (1 / 2 : ℝ) ^ (62 * BP C + 600) := by
          rw [hp]; exact mul_le_mul_of_nonneg_right h201 (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (61 * BP C + 592) := r_two_mul_half_eq (by omega)
  have hη_le_1 : ηl ≤ 1 := hη_pow.trans ((r_half_anti (Nat.zero_le _)).trans (by norm_num))
  have hD_le : 25 * w ≤ (2 : ℝ) ^ (BP C + 9) := by
    have hc512 : (2 : ℝ) ^ 9 = 512 := by norm_num
    have ha : 25 * w ≤ (2 : ℝ) ^ 9 * (2 : ℝ) ^ BP C := by rw [hc512]; linarith only [hw12, hNlt, hN0]
    exact ha.trans_eq (r_two_mul_two_eq (by omega))
  have hξ2 : 16 * (25 * w) * ηl ≤ ξ ^ 2 := by
    have hsq : ξ ^ 2 = (1 / 2 : ℝ) ^ (60 * BP C + 576) := r_half_sq_eq (by omega)
    rw [hsq]
    have h16D : 16 * (25 * w) ≤ (2 : ℝ) ^ (BP C + 13) := by
      have hc16 : (2 : ℝ) ^ 4 = 16 := by norm_num
      have ha : 16 * (25 * w) ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ (BP C + 9) := by
        rw [hc16]; linarith only [hD_le]
      exact ha.trans_eq (r_two_mul_two_eq (by omega))
    calc 16 * (25 * w) * ηl
        ≤ (2 : ℝ) ^ (BP C + 13) * (1 / 2 : ℝ) ^ (61 * BP C + 592) :=
          mul_le_mul h16D hη_pow hη0 (r_two_pos _).le
      _ = (1 / 2 : ℝ) ^ (60 * BP C + 579) := r_two_mul_half_eq (by omega)
      _ ≤ (1 / 2 : ℝ) ^ (60 * BP C + 576) := r_half_anti (by omega)
  have hsr : s * r = (1 / 2 : ℝ) ^ (30 * BP C + 280) := r_half_mul_eq (by omega)
  refine
    { N0 := hN0
      w7 := hw7.le
      η0 := hη0
      r0 := r_half_pos _
      s0 := (r_half_pos _).le
      s1 := (r_half_lt (by omega : 1 < 26 * BP C + 260)).trans_eq (by norm_num)
      hD := by linarith only [hη_le_1, hw7, hN18]
      hξ := hξ2
      ξ0 := (r_half_pos _).le
      hε := by
        have hηsq : ηl ^ 2 ≤ ηl := by nlinarith only [hη0, hη_le_1]
        have hw1 : 1 ≤ w := by linarith only [hw7, hN18]
        have hle : w * ηl + ηl ^ 2 / 4 ≤ 16 * (25 * w) * ηl := by
          nlinarith only [hηsq, hη0, hw1]
        exact hle.trans hξ2
      ε0 := (r_half_pos _).le
      εw := by
        have hξ1 : ξ ≤ 1 := (r_half_anti (Nat.zero_le _)).trans (by norm_num)
        have h5 : 5 * ξ ≤ 5 := by
          have := mul_le_mul_of_nonneg_left hξ1 (by norm_num : (0 : ℝ) ≤ 5)
          rwa [mul_one] at this
        have h5w : (5 : ℝ) ≤ 12 * w := by linarith only [hw7, hN18]
        exact h5.trans h5w
      hρ := ?_
      ρδ := ?_ }
  · -- hρ: 4 * (ηl / 2 + ξ + ξ) < s * r / 2
    have hηξ : ηl / 2 ≤ ξ := (half_le_self hη0).trans (hη_pow.trans (r_half_anti (by omega)))
    have h1 : 4 * (ηl / 2 + ξ + ξ) ≤ (2 : ℝ) ^ 4 * ξ :=
      four_mul_le_sixteen (r_half_pos _).le hηξ
    have h2 : (2 : ℝ) ^ 4 * ξ = (1 / 2 : ℝ) ^ (30 * BP C + 284) := r_two_mul_half_eq (by omega)
    have h3 : s * r / 2 = (1 / 2 : ℝ) ^ (30 * BP C + 281) := by
      rw [hsr]; exact r_half_div_two (by omega)
    rw [h3]
    exact lt_of_le_of_lt (h1.trans_eq h2) (r_half_lt (by omega))
  · -- ρδ: s * r / 2 + δc ≤ s * r
    have hδc : ((((LP C q).p + (PaP C).ε * (1024 * ((PaP C).F + 2)) : ℚ) : ℝ)) ≤ s * r / 2 := by
      have hp : (((LP C q).p : ℚ) : ℝ) = (1 / 2 : ℝ) ^ (31 * BP C + 300) := by
        change (((PaP C).p : ℚ) : ℝ) = _; rw [PaP_p, r_cast_half]
      have hε : (((PaP C).ε : ℚ) : ℝ) = (1 / 2 : ℝ) ^ (62 * BP C + 620) := by rw [PaP_ε, r_cast_half]
      have hF : (((PaP C).F : ℚ) : ℝ) = 26 := by rw [PaP_F]; norm_num
      push_cast
      rw [hp, hε, hF]
      have h1 : (1 / 2 : ℝ) ^ (62 * BP C + 620) * (1024 * (26 + 2)) ≤ (1 / 2 : ℝ) ^ (31 * BP C + 300) := by
        have hpos := r_half_pos (62 * BP C + 620)
        have hc : (1024 : ℝ) * (26 + 2) ≤ (2 : ℝ) ^ 15 := by norm_num
        have ha : (1 / 2 : ℝ) ^ (62 * BP C + 620) * (1024 * (26 + 2)) ≤
            (2 : ℝ) ^ 15 * (1 / 2 : ℝ) ^ (62 * BP C + 620) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hc hpos.le
        exact (ha.trans_eq (r_two_mul_half_eq (c := 62 * BP C + 605) (by omega))).trans
          (r_half_anti (by omega))
      have h2 := r_half_add_self (a := 31 * BP C + 299) (b := 31 * BP C + 300) (by omega)
      have h3 : s * r / 2 = (1 / 2 : ℝ) ^ (30 * BP C + 281) := by
        rw [hsr]; exact r_half_div_two (by omega)
      have h4 : (1 / 2 : ℝ) ^ (31 * BP C + 299) ≤ (1 / 2 : ℝ) ^ (30 * BP C + 281) := r_half_anti (by omega)
      rw [h3]
      exact (add_le_add le_rfl h1).trans (h2.le.trans h4)
    exact (add_le_add le_rfl hδc).trans_eq (add_halves (s * r))

/-- **`ExactPar`** for our explicit parameters. -/
private theorem exactParOf (hC : Core.WF C) (hq : 33 * BP C + 340 ≤ q) :
    ExactPar C ((1 / 2 : ℝ) ^ (kP C)) (4 * (σP q : ℝ)) (((PaP C).D : ℝ) / 4 / 16) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hσ : (σP q : ℝ) ≤ (1 / 2 : ℝ) ^ (33 * BP C + 340) := by
    rw [r_cast_half]; exact r_half_anti hq
  have hD : ((PaP C).D : ℝ) = (1 / 2 : ℝ) ^ (32 * BP C + 330) := by rw [PaP_D, r_cast_half]
  have hMB : ((MB C : ℕ) : ℝ) ≤ (2 : ℝ) ^ (10 ^ 4 * (sz C) ^ 3) := by
    have h := Nat.cast_le (α := ℝ) |>.2 (MB_le C)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hρMB : (1 / 2 : ℝ) ^ (kP C) * ((MB C : ℕ) : ℝ) ≤ ((PaP C).D : ℝ) / 1024 := by
    have hk : 10 ^ 4 * (sz C) ^ 3 + (32 * BP C + 340) ≤ kP C := kOf_ge_exp C
    have hk1 : 10 ^ 4 * (sz C) ^ 3 ≤ kP C := Nat.le_of_add_right_le hk
    have hk2 : 32 * BP C + 340 ≤ kP C - 10 ^ 4 * (sz C) ^ 3 := Nat.le_sub_of_add_le' hk
    have hc1024 : (2 : ℝ) ^ 10 = 1024 := by norm_num
    calc (1 / 2 : ℝ) ^ (kP C) * ((MB C : ℕ) : ℝ)
        ≤ (1 / 2 : ℝ) ^ (kP C) * (2 : ℝ) ^ (10 ^ 4 * (sz C) ^ 3) :=
          mul_le_mul_of_nonneg_left hMB (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (kP C - 10 ^ 4 * (sz C) ^ 3) :=
          r_half_mul_two_eq (Nat.add_sub_of_le hk1)
      _ ≤ (1 / 2 : ℝ) ^ (32 * BP C + 340) := r_half_anti hk2
      _ = ((PaP C).D : ℝ) / 1024 := by
          rw [hD, r_half_div_pow_eq (a := 32 * BP C + 330) (b := 10) (by omega), hc1024]
  have hρMB1 : (1 / 2 : ℝ) ^ (kP C) * ((MB C : ℕ) : ℝ) ≤ 1 := by
    have hD1 : ((PaP C).D : ℝ) ≤ 1 := by rw [hD]; exact (r_half_anti (Nat.zero_le _)).trans (by norm_num)
    linarith only [hρMB, hD1]
  have hρ1 : (1 / 2 : ℝ) ^ (kP C) ≤ 1 := (r_half_anti (Nat.zero_le _)).trans (by norm_num)
  have hO : (nO C : ℝ) ≤ (2 : ℝ) ^ BP C :=
    (r_cast_nat_lt C ((nO_lt_mP C).trans ((mP_lt_NP C).trans (NP_lt C)))).le
  have hθ2 : (4 * (σP q : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ (66 * BP C + 676) := by
    have h1 : 4 * (σP q : ℝ) ≤ (1 / 2 : ℝ) ^ (33 * BP C + 338) := by
      have ha : (2 : ℝ) ^ 2 * (σP q : ℝ) ≤ (2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (33 * BP C + 340) :=
        mul_le_mul_of_nonneg_left hσ (r_two_pos 2).le
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at ha
      have hb : (4 : ℝ) * (1 / 2 : ℝ) ^ (33 * BP C + 340) = (1 / 2 : ℝ) ^ (33 * BP C + 338) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
        exact r_two_mul_half_eq (by omega)
      exact ha.trans_eq hb
    have hσ0 : 0 ≤ (σP q : ℝ) := by rw [r_cast_half]; exact (r_half_pos _).le
    have h2 : (4 * (σP q : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) ^ (33 * BP C + 338)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) hσ0) h1 2
    exact h2.trans_eq (r_half_sq_eq (by omega))
  have hOθ2 : (nO C : ℝ) * (4 * (σP q : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ (65 * BP C + 676) := by
    calc (nO C : ℝ) * (4 * (σP q : ℝ)) ^ 2
        ≤ (2 : ℝ) ^ BP C * (1 / 2 : ℝ) ^ (66 * BP C + 676) :=
          mul_le_mul hO hθ2 (sq_nonneg _) (r_two_pos _).le
      _ = (1 / 2 : ℝ) ^ (65 * BP C + 676) := r_two_mul_half_eq (by omega)
  have htail : (nO C : ℝ) * (4 * (σP q : ℝ)) ^ 2 * 3 ≤ ((PaP C).D : ℝ) / 512 := by
    have hpos := r_half_pos (65 * BP C + 676)
    have hc512 : (2 : ℝ) ^ 9 = 512 := by norm_num
    have h1 : (nO C : ℝ) * (4 * (σP q : ℝ)) ^ 2 * 3 ≤ (1 / 2 : ℝ) ^ (65 * BP C + 674) := by
      have ha : (nO C : ℝ) * (4 * (σP q : ℝ)) ^ 2 * 3 ≤ (1 / 2 : ℝ) ^ (65 * BP C + 676) * 3 :=
        mul_le_mul_of_nonneg_right hOθ2 (by norm_num)
      have hb : (1 / 2 : ℝ) ^ (65 * BP C + 676) * 3 ≤ (2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (65 * BP C + 676) := by
        rw [mul_comm ((1 / 2 : ℝ) ^ (65 * BP C + 676))]
        exact mul_le_mul_of_nonneg_right (by norm_num) hpos.le
      exact (ha.trans hb).trans_eq (r_two_mul_half_eq (by omega))
    have h2 : (1 / 2 : ℝ) ^ (65 * BP C + 674) ≤ (1 / 2 : ℝ) ^ (32 * BP C + 339) := r_half_anti (by omega)
    have h3 : (1 / 2 : ℝ) ^ (32 * BP C + 339) = ((PaP C).D : ℝ) / 512 := by
      rw [hD, r_half_div_pow_eq (a := 32 * BP C + 330) (b := 9) (by omega), hc512]
    exact (h1.trans h2).trans_eq h3
  have hDpos : (0 : ℝ) < ((PaP C).D : ℝ) := by rw [hD]; exact r_half_pos _
  refine
    { ρ0 := r_half_pos _
      θ0 := by rw [r_cast_half]; exact mul_nonneg (by norm_num) (r_half_pos _).le
      θ1 := by
        have h1 : (1 / 2 : ℝ) ^ (33 * BP C + 340) ≤ 1 / 4 :=
          (r_half_anti (by omega : 2 ≤ 33 * BP C + 340)).trans (by norm_num)
        have h2 : (σP q : ℝ) ≤ 1 / 4 := hσ.trans h1
        linarith only [h2]
      K1 := ?_
      K2 := ?_ }
  · have hG : |(C.2.2 : ℝ)| ≤ 2 := by exact_mod_cast hC.2.2
    have h1 : (1 / 2 : ℝ) ^ (kP C) * |(C.2.2 : ℝ)| * ((MB C : ℕ) : ℝ) ≤ ((PaP C).D : ℝ) / 512 := by
      have e : (1 / 2 : ℝ) ^ (kP C) * |(C.2.2 : ℝ)| * ((MB C : ℕ) : ℝ) =
          |(C.2.2 : ℝ)| * ((1 / 2 : ℝ) ^ (kP C) * ((MB C : ℕ) : ℝ)) := by ring
      rw [e]
      have hmul := mul_le_mul hG hρMB (mul_nonneg (r_half_pos _).le (Nat.cast_nonneg _)) (by norm_num)
      linarith only [hmul]
    have h2 : (nO C : ℝ) * ((4 * (σP q : ℝ)) ^ 2 / 2) *
        ((1 / 2 : ℝ) ^ (kP C) * ((MB C : ℕ) : ℝ) + (1 / 2 : ℝ) ^ (kP C) + 1) ≤
        ((PaP C).D : ℝ) / 512 := by
      have hfac : (1 / 2 : ℝ) ^ (kP C) * ((MB C : ℕ) : ℝ) + (1 / 2 : ℝ) ^ (kP C) + 1 ≤ 3 := by
        linarith only [hρMB1, hρ1]
      have hnn : 0 ≤ (nO C : ℝ) * ((4 * (σP q : ℝ)) ^ 2 / 2) :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left hfac hnn
      have hhalf : (nO C : ℝ) * ((4 * (σP q : ℝ)) ^ 2 / 2) * 3 =
          ((nO C : ℝ) * (4 * (σP q : ℝ)) ^ 2 * 3) / 2 := by ring
      rw [hhalf] at hmul
      linarith only [hmul, htail, hDpos]
    linarith only [h1, h2, hDpos]
  · have hfac : 1 + (1 / 2 : ℝ) ^ (kP C) * ((MB C : ℕ) : ℝ) ≤ 3 := by linarith only [hρMB1]
    have hnn : 0 ≤ (nO C : ℝ) * (4 * (σP q : ℝ)) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hfac hnn
    linarith only [hmul, htail, hDpos]

/-- **Soundness** at our explicit parameters. -/
theorem soundOf (hC : Core.WF C) (hσ : ∀ o ∈ C.2.1, o.2.2 = (1 / 2 : ℚ) ^ q)
    (hq : 33 * BP C + 340 ≤ q)
    {n : ℕ} (e : Fin n ≃ LPc (LP C q).pt) (hn : 1 ≤ n)
    (hyes : Yes .translation .perimeter (outInOf C q hC hσ hq e hn)) :
    Core.yes C := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hsys := sysParOf C q hC hq
  have hrp := roofParOf C q hC hq
  have hop := outParOf C
  set r : ℝ := (1 / 2 : ℝ) ^ (4 * BP C + 20)
  set s : ℝ := (1 / 2 : ℝ) ^ (26 * BP C + 260)
  set δt : ℝ := (1 / 2 : ℝ) ^ (4 * BP C + 35)
  have hsr_vol : 3 * s * (289 * ((PaP C).N : ℝ) ^ 2 / 60) <
      (1 - s) ^ 2 * (4 * (Sys.r₀ (PaP C) : ℝ) ^ 2) := by
    have hNlt : ((PaP C).N : ℝ) ≤ (2 : ℝ) ^ BP C := (r_cast_nat_lt C (NP_lt C)).le
    have hN2 : ((PaP C).N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * BP C) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hNlt 2
      rwa [← pow_mul, mul_comm (BP C) 2] at this
    have hL : 3 * s * (289 * ((PaP C).N : ℝ) ^ 2 / 60) ≤ (1 / 2 : ℝ) ^ (24 * BP C + 256) := by
      have hc : 3 * (289 * ((PaP C).N : ℝ) ^ 2 / 60) ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ (2 * BP C) := by
        have hpos := r_two_pos (2 * BP C)
        have hc16 : (2 : ℝ) ^ 4 = 16 := by norm_num
        rw [hc16]; linarith only [hN2, hpos]
      rw [r_two_mul_two_eq (c := 2 * BP C + 4) (by omega)] at hc
      have he : 3 * s * (289 * ((PaP C).N : ℝ) ^ 2 / 60) =
          (3 * (289 * ((PaP C).N : ℝ) ^ 2 / 60)) * s := by
        rw [mul_right_comm, mul_assoc]
      rw [he]
      exact (mul_le_mul_of_nonneg_right hc (r_half_pos _).le).trans_eq (r_two_mul_half_eq (by omega))
    have hR : (1 / 2 : ℝ) ^ (8 * BP C + 40) ≤ (1 - s) ^ 2 * (4 * (Sys.r₀ (PaP C) : ℝ) ^ 2) := by
      have hs12 : s ≤ 1 / 2 := (r_half_anti (by omega : 1 ≤ 26 * BP C + 260)).trans (by norm_num)
      have h1s : 1 ≤ (1 - s) ^ 2 * 4 := one_le_four_mul_sq_one_sub hs12
      have hr2 : (1 / 2 : ℝ) ^ (8 * BP C + 40) ≤ (Sys.r₀ (PaP C) : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (r_half_pos _).le (r0_ge C) 2
        rwa [r_half_sq_eq (a := 4 * BP C + 20) (c := 8 * BP C + 40) (by omega)] at h1
      have he : (1 - s) ^ 2 * (4 * (Sys.r₀ (PaP C) : ℝ) ^ 2) =
          ((1 - s) ^ 2 * 4) * (Sys.r₀ (PaP C) : ℝ) ^ 2 := by rw [mul_assoc]
      rw [he]
      exact (le_mul_of_one_le_left (r_half_pos _).le h1s).trans
        (mul_le_mul_of_nonneg_left hr2 (zero_le_one.trans h1s))
    exact lt_of_le_of_lt hL (lt_of_lt_of_le (r_half_lt (by omega)) hR)
  obtain ⟨hnz, hm, hmB, hvol⟩ :=
    Sys.tmpl_facts hsys ((GP C q).wF (PaP C)) (r0_ge C) (r_half_pos _).le
      ((r_half_lt (by omega : 1 < 26 * BP C + 260)).trans (by norm_num)) hsr_vol
  have hBq_le : (BqOf C (kP C) (σP q) (αηP C) (PaP C) : ℝ) ≤
      ((GP C q).P0q (PaP C) ((GP C q).wF (PaP C)) ((GP C q).xb (PaP C)) ((GP C q).hb (PaP C))
        ((GP C q).h₀ (PaP C) + (GP C q).J (PaP C)) : ℝ) +
      8 * ((PaP C).ε : ℝ) * ((1 / 2 : ℝ) ^ (kP C) * (C.2.2 : ℝ)) := by
    apply le_of_eq; unfold BqOf; push_cast; ring
  have hδL : (1 / 2 : ℝ) ^ (2 * BP C + 30) ≤ (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) := by
    have := Rat.cast_le (K := ℝ) |>.2 (δL_ge C); rwa [r_cast_half] at this
  have hρl : ((PaP C).ρl : ℝ) = (1 / 2 : ℝ) ^ (4 * BP C + 25) := by rw [PaP_ρl, r_cast_half]
  have hpl : ((PaP C).pl : ℝ) = (1 / 2 : ℝ) ^ (4 * BP C + 15) := by rw [PaP_pl, r_cast_half]
  have hη_hi := (ηl_bounds C q hC hq).2
  have hη_pow : (BqOf C (kP C) (σP q) (αηP C) (PaP C) : ℝ) -
      perK ((GP C q).wF (PaP C) : ℝ) ((PaP C).N : ℝ) - 2 * ((GP C q).wF (PaP C) : ℝ) ≤
      (1 / 2 : ℝ) ^ (61 * BP C + 592) := by
    have hp2 : ((PaP C).p : ℝ) ^ 2 = (1 / 2 : ℝ) ^ (62 * BP C + 600) := by
      have : ((PaP C).p : ℝ) = (1 / 2 : ℝ) ^ (31 * BP C + 300) := by rw [PaP_p, r_cast_half]
      rw [this]; exact r_half_sq_eq (by omega)
    have hNlt : ((PaP C).N : ℝ) ≤ (2 : ℝ) ^ BP C := (r_cast_nat_lt C (NP_lt C)).le
    have h201 : 201 * ((PaP C).N : ℝ) ≤ (2 : ℝ) ^ (BP C + 8) := by
      have hpos := r_two_pos (BP C)
      have hc256 : (2 : ℝ) ^ 8 = 256 := by norm_num
      have ha : 201 * ((PaP C).N : ℝ) ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ BP C := by
        rw [hc256]; linarith only [hNlt, hpos]
      exact ha.trans_eq (r_two_mul_two_eq (by omega))
    calc _ ≤ 201 * ((PaP C).N : ℝ) * ((PaP C).p : ℝ) ^ 2 := hη_hi
      _ ≤ (2 : ℝ) ^ (BP C + 8) * (1 / 2 : ℝ) ^ (62 * BP C + 600) := by
          rw [hp2]; exact mul_le_mul_of_nonneg_right h201 (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (61 * BP C + 592) := r_two_mul_half_eq (by omega)
  refine Sys.sound hsys hrp hop hσ (by rw [PaP_ε, r_cast_half]; exact r_half_pos _)
    (pokOf C q hC hq) (tall0 _) (tall0_flip _)
    _ hrp.h₀_add_J_pos _ (hwOf C q hC hq) _ _ hrp.xb_pos (hx1Of C q hC hq) hrp.hb_pos
    (ocellGoodOf C q hC hq) e hn (BqOf C (kP C) (σP q) (αηP C) (PaP C)) rfl hBq_le
    rfl (lockParOf C q hC hq) hnz hm hmB le_rfl hvol (rigParOf C q)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (exactParOf C q hC hq) hyes
  · -- hsA: 2400 * δt < δL
    have hpos := r_half_pos (4 * BP C + 35)
    have hc : (2400 : ℝ) < (2 : ℝ) ^ 12 := by norm_num
    calc 2400 * δt < (2 : ℝ) ^ 12 * (1 / 2 : ℝ) ^ (4 * BP C + 35) :=
          mul_lt_mul_of_pos_right hc hpos
      _ = (1 / 2 : ℝ) ^ (4 * BP C + 23) := r_two_mul_half_eq (by omega)
      _ ≤ (1 / 2 : ℝ) ^ (2 * BP C + 30) := r_half_anti (by omega)
      _ ≤ (Sys.δL C (kP C) (αηP C) (PaP C) : ℝ) := hδL
  · -- hsJ: 120 * δt < Pa.ρl
    rw [hρl]
    have hpos := r_half_pos (4 * BP C + 35)
    have hc : (120 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
    calc 120 * δt < (2 : ℝ) ^ 7 * (1 / 2 : ℝ) ^ (4 * BP C + 35) :=
          mul_lt_mul_of_pos_right hc hpos
      _ = (1 / 2 : ℝ) ^ (4 * BP C + 28) := r_two_mul_half_eq (by omega)
      _ ≤ (1 / 2 : ℝ) ^ (4 * BP C + 25) := r_half_anti (by omega)
  · -- hsP: 8 * 2^14 * δt < Pa.pl
    rw [hpl]
    have hc : (8 : ℝ) * (2 ^ 14 : ℝ) = (2 : ℝ) ^ 17 := by norm_num
    calc 8 * (2 ^ 14 : ℝ) * δt = (2 : ℝ) ^ 17 * (1 / 2 : ℝ) ^ (4 * BP C + 35) := by rw [hc]
      _ = (1 / 2 : ℝ) ^ (4 * BP C + 18) := r_two_mul_half_eq (by omega)
      _ < (1 / 2 : ℝ) ^ (4 * BP C + 15) := r_half_lt (by omega)
  · -- hs1: 120 * δt < 1
    have hpos := r_half_pos (4 * BP C + 35)
    have hc : (120 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
    calc 120 * δt < (2 : ℝ) ^ 7 * (1 / 2 : ℝ) ^ (4 * BP C + 35) :=
          mul_lt_mul_of_pos_right hc hpos
      _ = (1 / 2 : ℝ) ^ (4 * BP C + 28) := r_two_mul_half_eq (by omega)
      _ < 1 := (r_half_lt (by omega : 0 < 4 * BP C + 28)).trans_eq (by norm_num)
  · -- hση: ηl / 2 ≤ δt
    have h1 : (BqOf C (kP C) (σP q) (αηP C) (PaP C) : ℝ) -
        perK ((GP C q).wF (PaP C) : ℝ) ((PaP C).N : ℝ) - 2 * ((GP C q).wF (PaP C) : ℝ) ≤ δt :=
      hη_pow.trans (r_half_anti (by omega))
    have hpos : 0 ≤ δt := (r_half_pos _).le
    linarith only [h1, hpos]
  · -- hqε: εl ≤ δt
    exact r_half_anti (by omega)
  · -- hsB: 7 * Pa.N * s ≤ δt
    have hNlt : ((PaP C).N : ℝ) ≤ (2 : ℝ) ^ BP C := (r_cast_nat_lt C (NP_lt C)).le
    have h7 : 7 * ((PaP C).N : ℝ) ≤ (2 : ℝ) ^ (BP C + 3) := by
      have hpos := r_two_pos (BP C)
      have hc8 : (2 : ℝ) ^ 3 = 8 := by norm_num
      have ha : 7 * ((PaP C).N : ℝ) ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ BP C := by
        rw [hc8]; linarith only [hNlt, hpos]
      exact ha.trans_eq (r_two_mul_two_eq (by omega))
    calc 7 * ((PaP C).N : ℝ) * s
        ≤ (2 : ℝ) ^ (BP C + 3) * (1 / 2 : ℝ) ^ (26 * BP C + 260) :=
          mul_le_mul_of_nonneg_right h7 (r_half_pos _).le
      _ = (1 / 2 : ℝ) ^ (25 * BP C + 257) := r_two_mul_half_eq (by omega)
      _ ≤ δt := r_half_anti (by omega)
  · -- hturn: m * (4 σ + D) * (Ce (δa * (1 + 2 nSig)) 4 + 1) ≤ p / 100
    have hda : ((PaP C).δa : ℝ) = (1 / 2 : ℝ) ^ (BP C + 20) := by rw [PaP_δa, r_cast_half]
    have hα : ((PaP C).δa : ℝ) * (1 + 2 * (Sys.nSig C (kP C) : ℝ)) ≤ 1 := by
      have h12 : (1 + 2 * (Sys.nSig C (kP C) : ℝ)) ≤ (2 : ℝ) ^ BP C := by
        exact_mod_cast (one_add_two_nSig_lt C).le
      rw [hda]
      calc (1 / 2 : ℝ) ^ (BP C + 20) * (1 + 2 * (Sys.nSig C (kP C) : ℝ))
          ≤ (1 / 2 : ℝ) ^ (BP C + 20) * (2 : ℝ) ^ BP C :=
            mul_le_mul_of_nonneg_left h12 (r_half_pos _).le
        _ = (1 / 2 : ℝ) ^ 20 := r_half_mul_two_eq (by omega)
        _ ≤ 1 := (r_half_anti (Nat.zero_le _)).trans (by norm_num)
    have hCe : Sys.Ce (((PaP C).δa : ℝ) * (1 + 2 * (Sys.nSig C (kP C) : ℝ))) 4 + 1 ≤ (2 : ℝ) ^ 19 := by
      unfold Sys.Ce
      have hc19 : (2 : ℝ) ^ 19 = 524288 := by norm_num
      have hc12 : (2 : ℝ) ^ 12 = 4096 := by norm_num
      rw [hc19, hc12]
      linarith only [hα]
    have hD' : ((PaP C).D : ℝ) = (1 / 2 : ℝ) ^ (32 * BP C + 330) := by rw [PaP_D, r_cast_half]
    have hσ' : (σP q : ℝ) ≤ (1 / 2 : ℝ) ^ (33 * BP C + 340) := by
      rw [r_cast_half]; exact r_half_anti hq
    have hσD : 4 * (σP q : ℝ) + ((PaP C).D : ℝ) ≤ (1 / 2 : ℝ) ^ (32 * BP C + 329) := by
      have h4σ : 4 * (σP q : ℝ) ≤ (1 / 2 : ℝ) ^ (32 * BP C + 330) := by
        have ha : (2 : ℝ) ^ 2 * (σP q : ℝ) ≤ (2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (33 * BP C + 340) :=
          mul_le_mul_of_nonneg_left hσ' (r_two_pos 2).le
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at ha
        have hb : (4 : ℝ) * (1 / 2 : ℝ) ^ (33 * BP C + 340) = (1 / 2 : ℝ) ^ (33 * BP C + 338) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
          exact r_two_mul_half_eq (by omega)
        exact (ha.trans_eq hb).trans (r_half_anti (by omega))
      have e := r_half_add_self (a := 32 * BP C + 329) (b := 32 * BP C + 330) (by omega)
      rw [hD']
      exact (add_le_add h4σ le_rfl).trans_eq e
    have hm' : ((PaP C).m : ℝ) ≤ (2 : ℝ) ^ BP C :=
      (r_cast_nat_lt C ((mP_lt_NP C).trans (NP_lt C))).le
    have hCe0 : 0 ≤ Sys.Ce (((PaP C).δa : ℝ) * (1 + 2 * (Sys.nSig C (kP C) : ℝ))) 4 + 1 := by
      unfold Sys.Ce
      have hnn : 0 ≤ ((PaP C).δa : ℝ) * (1 + 2 * (Sys.nSig C (kP C) : ℝ)) := by
        rw [hda]
        exact mul_nonneg (r_half_pos _).le
          (add_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      have hc12 : (2 : ℝ) ^ 12 = 4096 := by norm_num
      rw [hc12]; linarith only [hnn]
    have hσD0 : 0 ≤ 4 * (σP q : ℝ) + ((PaP C).D : ℝ) := by
      have h1 : (0 : ℝ) ≤ (σP q : ℝ) := by rw [r_cast_half]; exact (r_half_pos _).le
      have h2 : (0 : ℝ) ≤ ((PaP C).D : ℝ) := by rw [hD']; exact (r_half_pos _).le
      linarith only [h1, h2]
    have hprod : ((PaP C).m : ℝ) * (4 * (σP q : ℝ) + ((PaP C).D : ℝ)) *
        (Sys.Ce (((PaP C).δa : ℝ) * (1 + 2 * (Sys.nSig C (kP C) : ℝ))) 4 + 1) ≤
        (1 / 2 : ℝ) ^ (31 * BP C + 310) := by
      have h1 : ((PaP C).m : ℝ) * (4 * (σP q : ℝ) + ((PaP C).D : ℝ)) ≤
          (1 / 2 : ℝ) ^ (31 * BP C + 329) :=
        (mul_le_mul hm' hσD hσD0 (r_two_pos _).le).trans_eq (r_two_mul_half_eq (by omega))
      exact (mul_le_mul h1 hCe hCe0 (r_half_pos _).le).trans_eq (r_half_mul_two_eq (by omega))
    have hp : ((PaP C).p : ℝ) = (1 / 2 : ℝ) ^ (31 * BP C + 300) := by rw [PaP_p, r_cast_half]
    rw [hp]
    have h1 : (1 / 2 : ℝ) ^ (31 * BP C + 310) = (1 / 2 : ℝ) ^ (31 * BP C + 300) / (2 : ℝ) ^ 10 :=
      r_half_div_pow_eq (by omega)
    exact hprod.trans (h1.le.trans
      (div_le_div_of_nonneg_left (r_half_pos _).le (by norm_num) (by norm_num)))
  · -- hD: 32 * σ ≤ Pa.D
    have hσ' : (σP q : ℝ) ≤ (1 / 2 : ℝ) ^ (33 * BP C + 340) := by
      rw [r_cast_half]; exact r_half_anti hq
    have hD' : ((PaP C).D : ℝ) = (1 / 2 : ℝ) ^ (32 * BP C + 330) := by rw [PaP_D, r_cast_half]
    rw [hD']
    have ha : (2 : ℝ) ^ 5 * (σP q : ℝ) ≤ (2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ (33 * BP C + 340) :=
      mul_le_mul_of_nonneg_left hσ' (r_two_pos 5).le
    rw [show (2 : ℝ) ^ 5 = 32 by norm_num] at ha
    have hb : (32 : ℝ) * (1 / 2 : ℝ) ^ (33 * BP C + 340) = (1 / 2 : ℝ) ^ (33 * BP C + 335) := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]
      exact r_two_mul_half_eq (by omega)
    exact (ha.trans_eq hb).trans (r_half_anti (by omega))

/-- **Completeness** at our explicit parameters. -/
theorem completeOf (hC : Core.WF C) (hσ : ∀ o ∈ C.2.1, o.2.2 = (1 / 2 : ℚ) ^ q)
    (hq : 33 * BP C + 340 ≤ q)
    {n : ℕ} (e : Fin n ≃ LPc (LP C q).pt) (hn : 1 ≤ n)
    (hyes : Core.yes C) :
    Yes .translation .perimeter (outInOf C q hC hσ hq e hn) := by
  have hB : 5 ≤ BP C := BP_ge_5 C
  have hsys := sysParOf C q hC hq
  have hrp := roofParOf C q hC hq
  have hop := outParOf C
  have hεp : (PaP C).ε * (1024 * ((PaP C).F + 50)) + 2 ^ 14 * (PaP C).ε ≤ (PaP C).p := by
    rw [PaP_ε, PaP_F, PaP_p]
    have hpos := q_half_pos (62 * BP C + 620)
    have hc : (1024 : ℚ) * (26 + 50) + 2 ^ 14 ≤ (2 : ℚ) ^ 17 := by norm_num
    have h1 : (1 / 2 : ℚ) ^ (62 * BP C + 620) * (1024 * (26 + 50)) +
        2 ^ 14 * (1 / 2 : ℚ) ^ (62 * BP C + 620) ≤ (2 : ℚ) ^ 17 * (1 / 2 : ℚ) ^ (62 * BP C + 620) := by
      rw [mul_comm ((1 / 2 : ℚ) ^ (62 * BP C + 620)), ← add_mul]
      exact mul_le_mul_of_nonneg_right hc hpos.le
    exact (h1.trans_eq (q_two_mul_half_eq (c := 62 * BP C + 603) (by omega))).trans
      (q_half_anti (by omega))
  have hBq_ge :
      ((GP C q).P0q (PaP C) ((GP C q).wF (PaP C)) ((GP C q).xb (PaP C)) ((GP C q).hb (PaP C))
          ((GP C q).h₀ (PaP C) + (GP C q).J (PaP C)) : ℝ) +
        8 * ((PaP C).ε : ℝ) * ((1 / 2 : ℝ) ^ (kP C) * (C.2.2 : ℝ)) ≤
      (BqOf C (kP C) (σP q) (αηP C) (PaP C) : ℝ) := by
    apply le_of_eq; unfold BqOf; push_cast; ring
  exact Sys.complete hsys hrp hop hσ (by rw [PaP_ε]; exact q_half_pos _)
    (by rw [PaP_F]) hεp
    (pokOf C q hC hq) (tall0 _) (tall0_flip _)
    hrp.h₀_add_J_pos (hwOf C q hC hq) hrp.xb_pos (hx1Of C q hC hq) hrp.hb_pos
    (ocellGoodOf C q hC hq) e hn (BqOf C (kP C) (σP q) (αηP C) (PaP C)) rfl hBq_ge hyes

/-- **Equivalence of the perimeter reduction at the explicit parameters.** -/
theorem core_iff_outIn (hC : Core.WF C) (hσ : ∀ o ∈ C.2.1, o.2.2 = (1 / 2 : ℚ) ^ q)
    (hq : 33 * BOf (12 * mOf C (kOf C) + 6) + 340 ≤ q)
    {n : ℕ} (e : Fin n ≃ LPc ((Sys.sys C (kOf C) ((1 / 2 : ℚ) ^ q)
      (αηOf (BOf (12 * mOf C (kOf C) + 6)))).play (lparOf (mOf C (kOf C)))).pt)
    (hn : 1 ≤ n) :
    Core.yes C ↔ Yes .translation .perimeter (outInOf C q hC hσ hq e hn) :=
  ⟨completeOf C q hC hσ hq e hn, soundOf C q hC hσ hq e hn⟩

end Bounds

end Verify

end Hull.Per.Param
