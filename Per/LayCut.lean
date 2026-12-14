import Per.Lay

/-!
# Bounds on the slopes of the cut triangles

Elementary rational bounds on the roof parameters `cutT σ c` and on the slopes `cgL`, `cgR`,
`cfL`, `cfR` of the two triangles of a cut (`Per/Lay.lean`). They discharge the cut conditions
`gL gR fL fR gLi gRi fLi fRi` of `PLay.OK` (`Per/PLayOK.lean`).

* **Roof parameters.** For `0 ≤ σ` and `c σ ≤ 1/2`, `-2 c σ ≤ cutT σ c ≤ 0` (`cutT_bounds`):
  with `s = -cutT σ c` one step is `s ↦ (s + σ) / (1 - s σ)`, and `s ≤ 2 c σ` propagates since
  `4 c (c + 1) σ² ≤ 1`.
* **Roof coordinates.** `1 - edc t = 8 t² / (1 + t²)²` (`one_sub_edc`), so
  `1 - 8 t² ≤ edc t ≤ 1` and `|edc t - 1| ≤ 8 t²`, `1/2 ≤ edc t` for `|t| ≤ 1/8`; and
  `|eds t| ≤ 4 |t|` (`abs_eds_le`).
* **Slopes near their values at `t = 0`.** For `p < n` and `|t| ≤ 1/8` the slopes `cgL`, `cgR`,
  `cfL` are within `6 |t|` of `ccu/8`, `ccv/8`, `ck1/8`, and `cfR` within `7 |t|` of
  `(ck4 - ccv)/8` (`cgL_near` …).
* **Ranges** for `|t| ≤ 10⁻⁴`: `cgL, cgR ∈ [9/100, 1/10]`, `cfL, cfR ∈ [17/50, 7/20]`
  (`cgL_mem` …).
* **Separation.** The values at `t = 0` of distinct cuts `p ≠ p'` differ by `(p - p') dlt / 4`
  (`cgL`, `cgR`) or `± (p - p') dlt / 8` (`cfL`, `cfR`), so for `|t|, |t'| ≤ dlt n / 250` the
  slopes are `dlt n / 16` apart (`cgL_sep` …).
* **Packaged** (`CutSlopes`, `cutSlopes_of`): for `ta = cutT σ p`, `tb = cutT σ (p + 1)`, `p < n`,
  under `0 ≤ σ` and `(n + 1) σ ≤ dlt n / 1000`; and in terms of the layout `G.play P`
  (`GSys.play_cuts`).
-/

namespace Hull.Per

/-! ## The roof parameters of the cuts -/

/-- One step of tangent subtraction keeps the parameter in `[-2 (c + 1) σ, 0]`. -/
theorem cutT_step_bounds {σ x : ℚ} {c : ℕ} (hσ : 0 ≤ σ) (hc : ((c : ℚ) + 1) * σ ≤ 1 / 2)
    (hx0 : -(2 * c * σ) ≤ x) (hx1 : x ≤ 0) :
    -(2 * ((c : ℚ) + 1) * σ) ≤ (x - σ) / (1 + x * σ) ∧ (x - σ) / (1 + x * σ) ≤ 0 := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hcσ : (c : ℚ) * σ ≤ 1 / 2 := by nlinarith
  have hσ1 : σ ≤ 1 / 2 := by nlinarith
  have hxσ : -(1 / 2) ≤ x * σ := by nlinarith
  have hpos : 0 < 1 + x * σ := by linarith
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le⟩
  rw [le_div_iff₀ hpos]
  have h1 : 0 ≤ (x + 2 * c * σ) * (1 + 2 * ((c : ℚ) + 1) * σ ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have h2 : (2 * c * σ) * (2 * ((c : ℚ) + 1) * σ) ≤ 1 := by
    have a : 0 ≤ 2 * c * σ := by positivity
    have b : 2 * ((c : ℚ) + 1) * σ ≤ 1 := by linarith
    nlinarith
  nlinarith [mul_nonneg hσ (sub_nonneg.2 h2)]

/-- The roof parameter entering cut `c` lies in `[-2 c σ, 0]` when `c σ ≤ 1/2`. -/
theorem cutT_bounds {σ : ℚ} (hσ : 0 ≤ σ) :
    ∀ {c : ℕ}, (c : ℚ) * σ ≤ 1 / 2 → -(2 * c * σ) ≤ cutT σ c ∧ cutT σ c ≤ 0
  | 0, _ => by simp [cutT]
  | c + 1, h => by
    push_cast at h ⊢
    have h' : (c : ℚ) * σ ≤ 1 / 2 := by nlinarith
    obtain ⟨h0, h1⟩ := cutT_bounds hσ h'
    simp only [cutT]
    exact cutT_step_bounds hσ h h0 h1

/-- `|cutT σ c| ≤ 2 c σ` when `c σ ≤ 1/2`. -/
theorem abs_cutT_le {σ : ℚ} (hσ : 0 ≤ σ) {c : ℕ} (hc : (c : ℚ) * σ ≤ 1 / 2) :
    |cutT σ c| ≤ 2 * c * σ := by
  obtain ⟨h0, h1⟩ := cutT_bounds hσ hc
  rw [abs_of_nonpos h1]
  linarith

/-! ## The coordinates of the roof directions -/

/-- The defect of the first roof coordinate: `1 - edc t = 8 t² / (1 + t²)²`. -/
theorem one_sub_edc (t : ℚ) : 1 - edc t = 8 * t ^ 2 / (1 + t ^ 2) ^ 2 := by
  have h : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  unfold edc
  field_simp
  ring

/-- `edc t ≤ 1`. -/
theorem edc_le_one (t : ℚ) : edc t ≤ 1 := by
  have h := one_sub_edc t
  have : 0 ≤ 8 * t ^ 2 / (1 + t ^ 2) ^ 2 := by positivity
  linarith

/-- `1 - edc t ≤ 8 t²`. -/
theorem one_sub_edc_le (t : ℚ) : 1 - edc t ≤ 8 * t ^ 2 := by
  rw [one_sub_edc]
  exact div_le_self (by positivity) (one_le_pow₀ (by nlinarith [sq_nonneg t]))

/-- `1 - 8 t² ≤ edc t`. -/
theorem edc_ge (t : ℚ) : 1 - 8 * t ^ 2 ≤ edc t := by
  linarith [one_sub_edc_le t]

/-- `|edc t - 1| ≤ 8 t²`. -/
theorem abs_edc_sub_one_le (t : ℚ) : |edc t - 1| ≤ 8 * t ^ 2 := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [edc_le_one t])]
  exact one_sub_edc_le t

/-- `t² ≤ |t| / 8` for `|t| ≤ 1/8`. -/
theorem sq_le_of_abs_le {t : ℚ} (ht : |t| ≤ 1 / 8) : t ^ 2 ≤ |t| / 8 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg t]

/-- `1/2 ≤ edc t` for `|t| ≤ 1/8`. -/
theorem edc_ge_half {t : ℚ} (ht : |t| ≤ 1 / 8) : 1 / 2 ≤ edc t := by
  have := sq_le_of_abs_le ht
  linarith [edc_ge t]

/-- `|eds t| ≤ 4 |t|`, since `|1 - t²| ≤ (1 + t²)²`. -/
theorem abs_eds_le (t : ℚ) : |eds t| ≤ 4 * |t| := by
  have hq : |(1 - t ^ 2) / (1 + t ^ 2) ^ 2| ≤ 1 := by
    have hp : (0 : ℚ) < (1 + t ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hp, div_le_one hp, abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have he : eds t = 4 * t * ((1 - t ^ 2) / (1 + t ^ 2) ^ 2) := by unfold eds; ring
  rw [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 4)]
  calc 4 * |t| * |(1 - t ^ 2) / (1 + t ^ 2) ^ 2| ≤ 4 * |t| * 1 := by gcongr
    _ = 4 * |t| := mul_one _

/-! ## Perturbed ratios -/

/-- A ratio `(A + e) / c` with `|e| ≤ 4 |t|` and `1 - 8 t² ≤ c ≤ 1` is within `6 |t|` of `A`. -/
theorem ratio_near {A e c t : ℚ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 2) (he : |e| ≤ 4 * |t|)
    (hc1 : c ≤ 1) (hc0 : 1 - 8 * t ^ 2 ≤ c) (ht : |t| ≤ 1 / 8) :
    |(A + e) / c - A| ≤ 6 * |t| := by
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hsq := sq_le_of_abs_le ht
  have hc : 7 / 8 ≤ c := by nlinarith
  have hcpos : 0 < c := by linarith
  have heq : (A + e) / c - A = (A * (1 - c) + e) / c := by field_simp; ring
  rw [heq, abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos]
  have h1 : |A * (1 - c) + e| ≤ A * (1 - c) + |e| := by
    calc |A * (1 - c) + e| ≤ |A * (1 - c)| + |e| := abs_add_le _ _
      _ = A * (1 - c) + |e| := by rw [abs_of_nonneg (mul_nonneg hA0 (by linarith))]
  have h2 : A * (1 - c) ≤ 1 / 2 * (8 * t ^ 2) :=
    mul_le_mul hA (by linarith) (by linarith) (by norm_num)
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 hc)]

/-- A ratio `B / c` with `1 - 8 t² ≤ c ≤ 1` is within `|t|` of `B`. -/
theorem ratio_near₀ {B c t : ℚ} (hB0 : 0 ≤ B) (hB : B ≤ 1 / 2) (hc1 : c ≤ 1)
    (hc0 : 1 - 8 * t ^ 2 ≤ c) (ht : |t| ≤ 1 / 8) : |B / c - B| ≤ |t| := by
  have h := ratio_near (e := 0) hB0 hB (by simp) hc1 hc0 ht
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hsq := sq_le_of_abs_le ht
  have hc : 7 / 8 ≤ c := by nlinarith
  have hcpos : 0 < c := by linarith
  have heq : B / c - B = B * (1 - c) / c := by field_simp
  rw [heq, abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos,
    abs_of_nonneg (mul_nonneg hB0 (by linarith))]
  have h2 : B * (1 - c) ≤ 1 / 2 * (8 * t ^ 2) :=
    mul_le_mul hB (by linarith) (by linarith) (by norm_num)
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 hc)]

/-! ## The step factors of the cuts -/

/-- The grid spacing of the cut factors is positive. -/
theorem dlt_pos (n : ℕ) : 0 < dlt n := by
  unfold dlt; positivity

/-- `(p + 1) dlt n ≤ 1/100` for `p < n`. -/
theorem succ_mul_dlt_le {n p : ℕ} (hp : p < n) : ((p : ℚ) + 1) * dlt n ≤ 1 / 100 := by
  have h : (p : ℚ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hp
  unfold dlt
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-- `dlt n ≤ 1/100`. -/
theorem dlt_le (n : ℕ) : dlt n ≤ 1 / 100 := by
  unfold dlt
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  linarith

/-- `0 ≤ p dlt n`. -/
theorem mul_dlt_nonneg (n p : ℕ) : 0 ≤ (p : ℚ) * dlt n :=
  mul_nonneg (Nat.cast_nonneg p) (dlt_pos n).le

/-- `p dlt n ≤ 1/100` for `p < n`. -/
theorem mul_dlt_le {n p : ℕ} (hp : p < n) : (p : ℚ) * dlt n ≤ 1 / 100 := by
  have := succ_mul_dlt_le hp
  have := dlt_pos n
  nlinarith

/-- `k₁ = 11/4 + p dlt n`. -/
theorem ck1_eq (n p : ℕ) : ck1 n p = 11 / 4 + p * dlt n := rfl

/-- `k₄ = 7/2 + p dlt n`. -/
theorem ck4_eq (n p : ℕ) : ck4 n p = 7 / 2 + p * dlt n := rfl

/-! ## The slopes near their values at `t = 0` -/

/-- The inner slope of the left triangle is within `6 |t|` of `c_u / 8`. -/
theorem cgL_near {n p : ℕ} (hp : p < n) {t : ℚ} (ht : |t| ≤ 1 / 8) :
    |cgL n p t - ccu n p / 8| ≤ 6 * |t| := by
  have h0 := mul_dlt_nonneg n p
  have h1 := mul_dlt_le hp
  exact ratio_near (by unfold ccu; linarith) (by unfold ccu; linarith) (abs_eds_le t)
    (edc_le_one t) (edc_ge t) ht

/-- The inner slope of the right triangle is within `6 |t|` of `c_v / 8`. -/
theorem cgR_near {n p : ℕ} (hp : p < n) {t : ℚ} (ht : |t| ≤ 1 / 8) :
    |cgR n p t - ccv n p / 8| ≤ 6 * |t| := by
  have h0 := mul_dlt_nonneg n p
  have h1 := mul_dlt_le hp
  have h2 := dlt_pos n
  have h3 := dlt_le n
  unfold cgR
  rw [sub_eq_add_neg (ccv n p / 8)]
  exact ratio_near (by unfold ccv; nlinarith) (by unfold ccv; nlinarith)
    (by rw [abs_neg]; exact abs_eds_le t) (edc_le_one t) (edc_ge t) ht

/-- The outer slope of the left triangle is within `6 |t|` of `k₁ / 8`. -/
theorem cfL_near {n p : ℕ} (hp : p < n) {t : ℚ} (ht : |t| ≤ 1 / 8) :
    |cfL n p t - ck1 n p / 8| ≤ 6 * |t| := by
  have h0 := mul_dlt_nonneg n p
  have h1 := mul_dlt_le hp
  unfold cfL
  rw [sub_eq_add_neg (ck1 n p / 8)]
  exact ratio_near (by rw [ck1_eq]; linarith) (by rw [ck1_eq]; linarith)
    (by rw [abs_neg]; exact abs_eds_le t) (edc_le_one t) (edc_ge t) ht

/-- The outer slope of the right triangle is within `7 |t|` of `(k₄ - c_v) / 8`. -/
theorem cfR_near {n p : ℕ} (hp : p < n) {t : ℚ} (ht : |t| ≤ 1 / 8) :
    |cfR n p t - (ck4 n p - ccv n p) / 8| ≤ 7 * |t| := by
  have h0 := mul_dlt_nonneg n p
  have h1 := mul_dlt_le hp
  have hB : |ck4 n p / 8 / edc t - ck4 n p / 8| ≤ |t| :=
    ratio_near₀ (by rw [ck4_eq]; linarith) (by rw [ck4_eq]; linarith) (edc_le_one t)
      (edc_ge t) ht
  have hg := cgR_near hp ht
  have heq : cfR n p t - (ck4 n p - ccv n p) / 8 =
      (ck4 n p / 8 / edc t - ck4 n p / 8) - (cgR n p t - ccv n p / 8) := by
    unfold cfR; rw [div_div]; ring
  rw [heq]
  calc _ ≤ |ck4 n p / 8 / edc t - ck4 n p / 8| + |cgR n p t - ccv n p / 8| := abs_sub _ _
    _ ≤ 7 * |t| := by linarith

/-! ## Ranges -/

/-- `|t| ≤ 10⁻⁴` implies `|t| ≤ 1/8`. -/
theorem abs_le_eighth {t : ℚ} (ht : |t| ≤ 1 / 10 ^ 4) : |t| ≤ 1 / 8 :=
  ht.trans (by norm_num)

/-- The inner slope of the left triangle is in `[9/100, 1/10]` (it is near `3/32`). -/
theorem cgL_mem {n p : ℕ} (hp : p < n) {t : ℚ} (ht : |t| ≤ 1 / 10 ^ 4) :
    9 / 100 ≤ cgL n p t ∧ cgL n p t ≤ 1 / 10 := by
  have h := abs_le.1 (cgL_near hp (abs_le_eighth ht))
  have h0 := mul_dlt_nonneg n p
  have h1 := mul_dlt_le hp
  unfold ccu at h
  constructor <;> linarith

/-- The inner slope of the right triangle is in `[9/100, 1/10]` (it is near `3/32`). -/
theorem cgR_mem {n p : ℕ} (hp : p < n) {t : ℚ} (ht : |t| ≤ 1 / 10 ^ 4) :
    9 / 100 ≤ cgR n p t ∧ cgR n p t ≤ 1 / 10 := by
  have h := abs_le.1 (cgR_near hp (abs_le_eighth ht))
  have h0 := mul_dlt_nonneg n p
  have h1 := succ_mul_dlt_le hp
  have h2 := dlt_pos n
  unfold ccv at h
  constructor <;> nlinarith

/-- The outer slope of the left triangle is in `[17/50, 7/20]` (it is near `11/32`). -/
theorem cfL_mem {n p : ℕ} (hp : p < n) {t : ℚ} (ht : |t| ≤ 1 / 10 ^ 4) :
    17 / 50 ≤ cfL n p t ∧ cfL n p t ≤ 7 / 20 := by
  have h := abs_le.1 (cfL_near hp (abs_le_eighth ht))
  have h0 := mul_dlt_nonneg n p
  have h1 := mul_dlt_le hp
  rw [ck1_eq] at h
  constructor <;> linarith

/-- The outer slope of the right triangle is in `[17/50, 7/20]` (it is near `11/32`). -/
theorem cfR_mem {n p : ℕ} (hp : p < n) {t : ℚ} (ht : |t| ≤ 1 / 10 ^ 4) :
    17 / 50 ≤ cfR n p t ∧ cfR n p t ≤ 7 / 20 := by
  have h := abs_le.1 (cfR_near hp (abs_le_eighth ht))
  have h0 := mul_dlt_nonneg n p
  have h1 := succ_mul_dlt_le hp
  have h2 := dlt_pos n
  rw [ck4_eq] at h
  unfold ccv at h
  constructor <;> nlinarith

/-! ## Separation -/

/-- Points within `E` of `a` and `b` are `D - 2 E` apart if `a` and `b` are `D` apart. -/
theorem sep_of_near {x y a b E D : ℚ} (hx : |x - a| ≤ E) (hy : |y - b| ≤ E)
    (hab : D ≤ |a - b|) : D - 2 * E ≤ |x - y| := by
  have h1 : |a - b| ≤ |a - x| + |x - b| := abs_sub_le a x b
  have h2 : |x - b| ≤ |x - y| + |y - b| := abs_sub_le x y b
  rw [abs_sub_comm a x] at h1
  linarith

/-- Distinct naturals are at least `1` apart. -/
theorem one_le_abs_natCast_sub {p p' : ℕ} (h : p ≠ p') : 1 ≤ |(p : ℚ) - p'| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (p : ℚ) + 1 ≤ p' := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : (p' : ℚ) + 1 ≤ p := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- `k ≤ |(p - p') k|` for distinct naturals `p ≠ p'` and `0 ≤ k`. -/
theorem le_abs_natCast_sub_mul {p p' : ℕ} (h : p ≠ p') {k : ℚ} (hk : 0 ≤ k) :
    k ≤ |((p : ℚ) - p') * k| := by
  rw [abs_mul, abs_of_nonneg hk]
  nlinarith [one_le_abs_natCast_sub h]

/-- `|t| ≤ dlt n / 250` implies `|t| ≤ 1/8`. -/
theorem abs_le_eighth_of_dlt {n : ℕ} {t : ℚ} (ht : |t| ≤ dlt n / 250) : |t| ≤ 1 / 8 := by
  have := dlt_le n
  linarith

/-- The separation of two slopes within `7 |t|`, `7 |t'|` of their values at `t = 0`, from the
separation `dlt n / 8` of these values. -/
theorem sep_dlt {n : ℕ} {x y a b t t' : ℚ} (hx : |x - a| ≤ 7 * |t|) (hy : |y - b| ≤ 7 * |t'|)
    (ht : |t| ≤ dlt n / 250) (ht' : |t'| ≤ dlt n / 250) (hab : dlt n / 8 ≤ |a - b|) :
    dlt n / 16 ≤ |x - y| := by
  have := sep_of_near (hx.trans (mul_le_mul_of_nonneg_left ht (by norm_num)))
    (hy.trans (mul_le_mul_of_nonneg_left ht' (by norm_num))) hab
  linarith [dlt_pos n]

/-- The inner slopes of the left triangles of distinct cuts are `dlt n / 16` apart. -/
theorem cgL_sep {n p p' : ℕ} (hp : p < n) (hp' : p' < n) (hpp : p ≠ p') {t t' : ℚ}
    (ht : |t| ≤ dlt n / 250) (ht' : |t'| ≤ dlt n / 250) :
    dlt n / 16 ≤ |cgL n p t - cgL n p' t'| := by
  have hd := dlt_pos n
  refine sep_dlt ((cgL_near hp (abs_le_eighth_of_dlt ht)).trans (by linarith [abs_nonneg t]))
    ((cgL_near hp' (abs_le_eighth_of_dlt ht')).trans (by linarith [abs_nonneg t'])) ht ht' ?_
  have heq : ccu n p / 8 - ccu n p' / 8 = ((p : ℚ) - p') * (dlt n / 4) := by unfold ccu; ring
  rw [heq]
  exact (by linarith : dlt n / 8 ≤ dlt n / 4).trans (le_abs_natCast_sub_mul hpp (by linarith))

/-- The inner slopes of the right triangles of distinct cuts are `dlt n / 16` apart. -/
theorem cgR_sep {n p p' : ℕ} (hp : p < n) (hp' : p' < n) (hpp : p ≠ p') {t t' : ℚ}
    (ht : |t| ≤ dlt n / 250) (ht' : |t'| ≤ dlt n / 250) :
    dlt n / 16 ≤ |cgR n p t - cgR n p' t'| := by
  have hd := dlt_pos n
  refine sep_dlt ((cgR_near hp (abs_le_eighth_of_dlt ht)).trans (by linarith [abs_nonneg t]))
    ((cgR_near hp' (abs_le_eighth_of_dlt ht')).trans (by linarith [abs_nonneg t'])) ht ht' ?_
  have heq : ccv n p / 8 - ccv n p' / 8 = ((p : ℚ) - p') * (dlt n / 4) := by unfold ccv; ring
  rw [heq]
  exact (by linarith : dlt n / 8 ≤ dlt n / 4).trans (le_abs_natCast_sub_mul hpp (by linarith))

/-- The outer slopes of the left triangles of distinct cuts are `dlt n / 16` apart. -/
theorem cfL_sep {n p p' : ℕ} (hp : p < n) (hp' : p' < n) (hpp : p ≠ p') {t t' : ℚ}
    (ht : |t| ≤ dlt n / 250) (ht' : |t'| ≤ dlt n / 250) :
    dlt n / 16 ≤ |cfL n p t - cfL n p' t'| := by
  have hd := dlt_pos n
  refine sep_dlt ((cfL_near hp (abs_le_eighth_of_dlt ht)).trans (by linarith [abs_nonneg t]))
    ((cfL_near hp' (abs_le_eighth_of_dlt ht')).trans (by linarith [abs_nonneg t'])) ht ht' ?_
  have heq : ck1 n p / 8 - ck1 n p' / 8 = ((p : ℚ) - p') * (dlt n / 8) := by
    rw [ck1_eq, ck1_eq]; ring
  rw [heq]
  exact le_abs_natCast_sub_mul hpp (by linarith)

/-- The outer slopes of the right triangles of distinct cuts are `dlt n / 16` apart. -/
theorem cfR_sep {n p p' : ℕ} (hp : p < n) (hp' : p' < n) (hpp : p ≠ p') {t t' : ℚ}
    (ht : |t| ≤ dlt n / 250) (ht' : |t'| ≤ dlt n / 250) :
    dlt n / 16 ≤ |cfR n p t - cfR n p' t'| := by
  have hd := dlt_pos n
  refine sep_dlt (cfR_near hp (abs_le_eighth_of_dlt ht)) (cfR_near hp' (abs_le_eighth_of_dlt ht'))
    ht ht' ?_
  have heq : (ck4 n p - ccv n p) / 8 - (ck4 n p' - ccv n p') / 8 =
      ((p' : ℚ) - p) * (dlt n / 8) := by
    rw [ck4_eq, ck4_eq]; unfold ccv; ring
  rw [heq]
  exact le_abs_natCast_sub_mul (Ne.symm hpp) (by linarith)

/-! ## The cuts of the layout -/

/-- Under `(n + 1) σ ≤ dlt n / 1000`, the roof parameters `cutT σ c`, `c ≤ n`, are at most
`dlt n / 250` in absolute value. -/
theorem abs_cutT_le_dlt {n c : ℕ} {σ : ℚ} (hσ : 0 ≤ σ)
    (hσn : ((n : ℚ) + 1) * σ ≤ dlt n / 1000) (hc : c ≤ n) : |cutT σ c| ≤ dlt n / 250 := by
  have hcn : (c : ℚ) ≤ n := by exact_mod_cast hc
  have hd := dlt_le n
  have hd0 := dlt_pos n
  have h1 : (c : ℚ) * σ ≤ ((n : ℚ) + 1) * σ := mul_le_mul_of_nonneg_right (by linarith) hσ
  have h := abs_cutT_le hσ (c := c) (by linarith)
  linarith

/-- `|t| ≤ dlt n / 250` implies `|t| ≤ 10⁻⁴`. -/
theorem abs_le_small_of_dlt {n : ℕ} {t : ℚ} (ht : |t| ≤ dlt n / 250) : |t| ≤ 1 / 10 ^ 4 := by
  have := dlt_le n
  linarith

/-- The cut conditions of `PLay.OK` for the cuts `p < n`, with the roof parameter `cutT σ p`
entering cut `p` and `cutT σ (p + 1)` leaving it: inner slopes in `[9/100, 1/10]`, outer slopes in
`[17/50, 7/20]`, and the slopes of distinct cuts `dlt n / 16` apart. -/
structure CutSlopes (n : ℕ) (σ : ℚ) : Prop where
  gL : ∀ p, p < n → 9 / 100 ≤ cgL n p (cutT σ p) ∧ cgL n p (cutT σ p) ≤ 1 / 10
  gR : ∀ p, p < n → 9 / 100 ≤ cgR n p (cutT σ (p + 1)) ∧ cgR n p (cutT σ (p + 1)) ≤ 1 / 10
  fL : ∀ p, p < n → 17 / 50 ≤ cfL n p (cutT σ p) ∧ cfL n p (cutT σ p) ≤ 7 / 20
  fR : ∀ p, p < n → 17 / 50 ≤ cfR n p (cutT σ (p + 1)) ∧ cfR n p (cutT σ (p + 1)) ≤ 7 / 20
  gLi : ∀ p p', p < n → p' < n → p ≠ p' →
    dlt n / 16 ≤ |cgL n p (cutT σ p) - cgL n p' (cutT σ p')|
  gRi : ∀ p p', p < n → p' < n → p ≠ p' →
    dlt n / 16 ≤ |cgR n p (cutT σ (p + 1)) - cgR n p' (cutT σ (p' + 1))|
  fLi : ∀ p p', p < n → p' < n → p ≠ p' →
    dlt n / 16 ≤ |cfL n p (cutT σ p) - cfL n p' (cutT σ p')|
  fRi : ∀ p p', p < n → p' < n → p ≠ p' →
    dlt n / 16 ≤ |cfR n p (cutT σ (p + 1)) - cfR n p' (cutT σ (p' + 1))|

/-- The cut conditions hold for `0 ≤ σ` with `(n + 1) σ ≤ dlt n / 1000`. -/
theorem cutSlopes_of {n : ℕ} {σ : ℚ} (hσ : 0 ≤ σ) (hσn : ((n : ℚ) + 1) * σ ≤ dlt n / 1000) :
    CutSlopes n σ where
  gL _ hp := cgL_mem hp (abs_le_small_of_dlt (abs_cutT_le_dlt hσ hσn hp.le))
  gR _ hp := cgR_mem hp (abs_le_small_of_dlt (abs_cutT_le_dlt hσ hσn hp))
  fL _ hp := cfL_mem hp (abs_le_small_of_dlt (abs_cutT_le_dlt hσ hσn hp.le))
  fR _ hp := cfR_mem hp (abs_le_small_of_dlt (abs_cutT_le_dlt hσ hσn hp))
  gLi _ _ hp hp' hpp :=
    cgL_sep hp hp' hpp (abs_cutT_le_dlt hσ hσn hp.le) (abs_cutT_le_dlt hσ hσn hp'.le)
  gRi _ _ hp hp' hpp :=
    cgR_sep hp hp' hpp (abs_cutT_le_dlt hσ hσn hp) (abs_cutT_le_dlt hσ hσn hp')
  fLi _ _ hp hp' hpp :=
    cfL_sep hp hp' hpp (abs_cutT_le_dlt hσ hσn hp.le) (abs_cutT_le_dlt hσ hσn hp'.le)
  fRi _ _ hp hp' hpp :=
    cfR_sep hp hp' hpp (abs_cutT_le_dlt hσ hσn hp) (abs_cutT_le_dlt hσ hσn hp')

/-- The cut conditions `gL gR fL fR gLi gRi fLi fRi` of `PLay.OK` for the layout `G.play P`, with
least inner slope `gm = 9/100` and separation `δ = dlt G.n / 16`, when the cuts are numbered below
`G.n` and `0 ≤ σ`, `(G.n + 1) σ ≤ dlt G.n / 1000`. -/
theorem GSys.play_cuts (G : GSys) (P : LPar) (hn : G.cuts.length ≤ G.n) (hσ : 0 ≤ G.σ)
    (hσn : ((G.n : ℚ) + 1) * G.σ ≤ dlt G.n / 1000) :
    (∀ c, 9 / 100 ≤ (G.play P).gL c ∧ (G.play P).gL c ≤ 1 / 8) ∧
    (∀ c, 9 / 100 ≤ (G.play P).gR c ∧ (G.play P).gR c ≤ 1 / 8) ∧
    (∀ c, 1 / 4 ≤ (G.play P).fL c ∧ (G.play P).fL c ≤ 1 / 2) ∧
    (∀ c, 1 / 4 ≤ (G.play P).fR c ∧ (G.play P).fR c ≤ 1 / 2) ∧
    (∀ c c', c ≠ c' → dlt G.n / 16 ≤ |(G.play P).gL c - (G.play P).gL c'|) ∧
    (∀ c c', c ≠ c' → dlt G.n / 16 ≤ |(G.play P).gR c - (G.play P).gR c'|) ∧
    (∀ c c', c ≠ c' → dlt G.n / 16 ≤ |(G.play P).fL c - (G.play P).fL c'|) ∧
    (∀ c c', c ≠ c' → dlt G.n / 16 ≤ |(G.play P).fR c - (G.play P).fR c'|) := by
  have K := cutSlopes_of hσ hσn
  have hc : ∀ c : Fin (G.play P).nC, (c : ℕ) < G.n := fun c => c.isLt.trans_le hn
  have hne : ∀ c c' : Fin (G.play P).nC, c ≠ c' → (c : ℕ) ≠ c' := fun c c' h e => h (Fin.ext e)
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c c' h => K.gLi _ _ (hc c)
    (hc c') (hne c c' h), fun c c' h => K.gRi _ _ (hc c) (hc c') (hne c c' h), fun c c' h =>
    K.fLi _ _ (hc c) (hc c') (hne c c' h), fun c c' h => K.fRi _ _ (hc c) (hc c') (hne c c' h)⟩
  · obtain ⟨h0, h1⟩ := K.gL c (hc c)
    exact ⟨h0, h1.trans (by norm_num)⟩
  · obtain ⟨h0, h1⟩ := K.gR c (hc c)
    exact ⟨h0, h1.trans (by norm_num)⟩
  · obtain ⟨h0, h1⟩ := K.fL c (hc c)
    exact ⟨(by norm_num : (1 : ℚ) / 4 ≤ 17 / 50).trans h0, h1.trans (by norm_num)⟩
  · obtain ⟨h0, h1⟩ := K.fR c (hc c)
    exact ⟨(by norm_num : (1 : ℚ) / 4 ≤ 17 / 50).trans h0, h1.trans (by norm_num)⟩

end Hull.Per
