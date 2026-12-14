import Per.Cal
import CoreCone

/-!
# Roof directions and the calibration lower bound

Generic facts used by the perimeter reduction for the edges of the *roof* and for the lower bound
by the calibration (`cal`).

* **Rational roof directions.** `ed t` is the unit vector at angle `4 arctan t`
  (`ed_eq`); its coordinates are rational functions of `t` (`edc`, `eds`, `ed_cast`), equal to
  `(ec t, -es t)` of the core (`ed_cast_core`).
* **Weight form of the calibration.** Summation by parts on the cycle turns `cal` into a bound on
  `∑ (e (i - 1) - e i) · p i` (`cal_weight`), and the sum is affine in the points: moving the points
  from `p⁰` to `p` changes it by the weights against the displacements (`sum_dotp_shift`,
  `cal_shift`).
* **Small turns.** For angles `θ' ≤ θ` in `[-1/2, 1/2]` the weight `direction θ - direction θ'` has
  second coordinate between `(θ - θ') / 2` and `θ - θ'`, and first coordinate at most
  `|θ| + |θ'|` times the second one (`turn_one_ge`, `turn_one_le`, `abs_turn_zero_le`). The same
  for the roof directions `ed t`, `ed t'` (`roof_one_ge`, `roof_one_le`, `abs_roof_zero_le`), with
  the bounds on `4 arctan` (`four_arctan_sub_le`, `le_four_arctan_sub`, `abs_four_arctan_le`).
* **Tangent subtraction.** If `t' = (t - σ) / (1 + t σ)` then `arctan t - arctan t' = arctan σ`
  (`arctan_sub_tan`), so `ed t · ed t' = ec σ` (`dotp_ed_tan`).
* **The clip as a maximum of linear forms.** For unit vectors `a, b`,
  `‖U a + V b‖ - U - V = max_c ((c·a - 1) U + (c·b - 1) V)` over unit vectors `c`
  (`lin_le_norm_sub`, `lin_normalize_eq`, `exists_lin_eq_norm_sub`), and with `a·b = ec σ` this is
  the clip increment `clip σ U V` of the core (`norm_smul_add_clip`, `roof_clip`). For `c` on the
  arc between `a` and `b` the coefficients `1 - c·a`, `1 - c·b` are at most half the square of the
  arc length (`one_sub_dotp_arc_left`, `one_sub_dotp_arc_right`).
-/

open ConnLean Schoenflies Real
noncomputable section
namespace Hull.Per

/-! ## The inner product in coordinates -/

theorem dotp_eq_inner (u x : Plane) : dotp u x = inner ℝ u x := by
  rw [Plane.inner_eq]; rfl

theorem dotp_comm (u x : Plane) : dotp u x = dotp x u := by
  unfold dotp; ring

theorem dotp_sub_left (u v x : Plane) : dotp (u - v) x = dotp u x - dotp v x := by
  simp only [dotp, PiLp.sub_apply]; ring

theorem dotp_add (u x y : Plane) : dotp u (x + y) = dotp u x + dotp u y := by
  simp only [dotp, PiLp.add_apply]; ring

theorem dotp_smul_left (r : ℝ) (u x : Plane) : dotp (r • u) x = r * dotp u x := by
  simp only [dotp, PiLp.smul_apply, smul_eq_mul]; ring

theorem dotp_zero (u : Plane) : dotp u 0 = 0 := by
  simp [dotp]

theorem dotp_self (x : Plane) : dotp x x = ‖x‖ ^ 2 := by
  rw [dotp_eq_inner, real_inner_self_eq_norm_sq]

theorem dotp_le_norm {c : Plane} (hc : ‖c‖ = 1) (x : Plane) : dotp c x ≤ ‖x‖ := by
  have h := real_inner_le_norm c x
  rw [hc, one_mul, ← dotp_eq_inner] at h
  exact h

theorem dotp_dir_dir (a b : ℝ) : dotp (direction a) (direction b) = cos (a - b) := by
  rw [cos_sub, dotp_dir]; rfl

theorem norm_direction (φ : ℝ) : ‖direction φ‖ = 1 := by
  simp [EuclideanSpace.norm_eq, direction, Fin.sum_univ_two]

/-! ## Rational roof directions -/

/-- The roof direction of parameter `t`: the unit vector at angle `4 arctan t` (`ed_eq`), with
rational coordinates for a rational `t`. -/
def ed (t : ℝ) : Plane :=
  Plane.mk ((1 - 6 * t ^ 2 + t ^ 4) / (1 + t ^ 2) ^ 2) (4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2)

theorem cos_four_arctan (t : ℝ) :
    cos (4 * arctan t) = (1 - 6 * t ^ 2 + t ^ 4) / (1 + t ^ 2) ^ 2 := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [show 4 * arctan t = 2 * (2 * arctan t) by ring, cos_two_mul, Core.cos_two_arctan]
  field_simp
  ring

theorem sin_four_arctan (t : ℝ) :
    sin (4 * arctan t) = 4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2 := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [show 4 * arctan t = 2 * (2 * arctan t) by ring, sin_two_mul, Core.sin_two_arctan,
    Core.cos_two_arctan]
  field_simp
  ring

theorem ed_eq (t : ℝ) : ed t = direction (4 * arctan t) := by
  rw [direction, cos_four_arctan, sin_four_arctan]; rfl

theorem norm_ed (t : ℝ) : ‖ed t‖ = 1 := by
  rw [ed_eq, norm_direction]

/-- The first coordinate of `ed t` for a rational `t`. -/
def edc (t : ℚ) : ℚ := (1 - 6 * t ^ 2 + t ^ 4) / (1 + t ^ 2) ^ 2

/-- The second coordinate of `ed t` for a rational `t`. -/
def eds (t : ℚ) : ℚ := 4 * t * (1 - t ^ 2) / (1 + t ^ 2) ^ 2

theorem ed_cast (t : ℚ) : ed t = Plane.mk (edc t) (eds t) := by
  simp only [ed, edc, eds]
  push_cast
  rfl

theorem edc_eq (t : ℚ) : edc t = Core.ec t := by
  unfold edc Core.ec; ring

theorem eds_eq (t : ℚ) : eds t = -Core.es t := by
  unfold eds Core.es; ring

/-- The roof direction of a rational parameter has coordinates `(ec t, -es t)`: it is the
direction `e(t)` of the core reflected in the first axis. -/
theorem ed_cast_core (t : ℚ) : ed t = Plane.mk (Core.ec t) (-Core.es t) := by
  rw [ed_cast, edc_eq, eds_eq]; push_cast; rfl

/-! ## The weight form of the calibration -/

/-- Summation by parts on the cycle `Fin (k + 1)`. -/
theorem sum_dotp_succ_sub {k : ℕ} (e p : Fin (k + 1) → Plane) :
    ∑ i, dotp (e i) (p (i + 1) - p i) = ∑ i, dotp (e (i - 1) - e i) (p i) := by
  simp_rw [dotp_sub, dotp_sub_left, Finset.sum_sub_distrib]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => by simp)

/-- **Weight form of the calibration.** The point `p i` is weighted by the turn
`direction (α (i - 1)) - direction (α i)` of the directions at it. -/
theorem cal_weight {k : ℕ} (p : Fin (k + 1) → Plane) (α : Fin (k + 1) → ℝ) (hα : Antitone α)
    (hspan : α 0 ≤ α (Fin.last k) + 2 * π) :
    ∑ i, dotp (direction (α (i - 1)) - direction (α i)) (p i) ≤ W p :=
  calc _ = ∑ i, dotp (direction (α i)) (p (i + 1) - p i) :=
        (sum_dotp_succ_sub (fun i => direction (α i)) p).symm
    _ ≤ W p := cal p α hα hspan

/-- **Shift identity.** The calibration sum at `p` is the sum at a reference `p⁰` plus the weights
against the displacements `p i - p⁰ i`. -/
theorem sum_dotp_shift {k : ℕ} (e p p₀ : Fin (k + 1) → Plane) :
    ∑ i, dotp (e i) (p (i + 1) - p i) =
      ∑ i, dotp (e i) (p₀ (i + 1) - p₀ i) + ∑ i, dotp (e (i - 1) - e i) (p i - p₀ i) := by
  rw [sum_dotp_succ_sub, sum_dotp_succ_sub, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotp_sub]
  ring

/-- The calibration with a reference configuration `p⁰`. -/
theorem cal_shift {k : ℕ} (p p₀ : Fin (k + 1) → Plane) (α : Fin (k + 1) → ℝ) (hα : Antitone α)
    (hspan : α 0 ≤ α (Fin.last k) + 2 * π) :
    ∑ i, dotp (direction (α i)) (p₀ (i + 1) - p₀ i) +
      ∑ i, dotp (direction (α (i - 1)) - direction (α i)) (p i - p₀ i) ≤ W p := by
  rw [← sum_dotp_shift (fun i => direction (α i)) p p₀]
  exact cal p α hα hspan

/-! ## Small turns -/

theorem turn_one (θ θ' : ℝ) :
    (direction θ - direction θ') 1 = 2 * sin ((θ - θ') / 2) * cos ((θ + θ') / 2) := by
  rw [PiLp.sub_apply, ← sin_sub_sin]; rfl

theorem turn_zero (θ θ' : ℝ) :
    (direction θ - direction θ') 0 = -2 * sin ((θ + θ') / 2) * sin ((θ - θ') / 2) := by
  rw [PiLp.sub_apply, ← cos_sub_cos]; rfl

/-- The half sum of two angles in `[-1/2, 1/2]` has cosine at least `7/8`. -/
theorem cos_half_add_ge {θ θ' : ℝ} (hθ : |θ| ≤ 1 / 2) (hθ' : |θ'| ≤ 1 / 2) :
    7 / 8 ≤ cos ((θ + θ') / 2) := by
  have h := one_sub_sq_div_two_le_cos (x := (θ + θ') / 2)
  have hs : ((θ + θ') / 2) ^ 2 ≤ 1 / 4 := by
    rw [abs_le] at hθ hθ'
    nlinarith
  linarith

theorem turn_one_le {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : |θ| ≤ 1 / 2) (hθ' : |θ'| ≤ 1 / 2) :
    (direction θ - direction θ') 1 ≤ θ - θ' := by
  rw [turn_one]
  have hx : 0 ≤ (θ - θ') / 2 := by linarith
  have hs0 : 0 ≤ sin ((θ - θ') / 2) := sin_nonneg_of_nonneg_of_le_pi hx (by
    rw [abs_le] at hθ hθ'; linarith [pi_gt_three])
  have hs1 := sin_le hx
  have hc := cos_half_add_ge hθ hθ'
  have hc1 := cos_le_one ((θ + θ') / 2)
  nlinarith [mul_le_mul_of_nonneg_left hc1 hs0]

theorem turn_one_ge {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : |θ| ≤ 1 / 2) (hθ' : |θ'| ≤ 1 / 2) :
    (θ - θ') / 2 ≤ (direction θ - direction θ') 1 := by
  rw [turn_one]
  have hx : 0 ≤ (θ - θ') / 2 := by linarith
  have hxπ : (θ - θ') / 2 ≤ π / 2 := by
    rw [abs_le] at hθ hθ'; linarith [pi_gt_three]
  have hj := mul_le_sin hx hxπ
  have hπ : 3 / 5 ≤ 2 / π := by
    rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d2]
  have hj' : 3 / 5 * ((θ - θ') / 2) ≤ sin ((θ - θ') / 2) :=
    le_trans (mul_le_mul_of_nonneg_right hπ hx) hj
  have hc := cos_half_add_ge hθ hθ'
  nlinarith [mul_le_mul hj' hc (by norm_num) (by linarith)]

theorem abs_turn_zero_le {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : |θ| ≤ 1 / 2) (hθ' : |θ'| ≤ 1 / 2) :
    |(direction θ - direction θ') 0| ≤ (|θ| + |θ'|) * (direction θ - direction θ') 1 := by
  rw [turn_zero, turn_one]
  have hx : 0 ≤ (θ - θ') / 2 := by linarith
  have hs0 : 0 ≤ sin ((θ - θ') / 2) := sin_nonneg_of_nonneg_of_le_pi hx (by
    rw [abs_le] at hθ hθ'; linarith [pi_gt_three])
  have hc := cos_half_add_ge hθ hθ'
  have habs : |sin ((θ + θ') / 2)| ≤ (|θ| + |θ'|) / 2 := by
    refine abs_sin_le_abs.trans ?_
    rw [abs_div, abs_two]
    linarith [abs_add_le θ θ']
  rw [show -2 * sin ((θ + θ') / 2) * sin ((θ - θ') / 2) =
      -(2 * sin ((θ - θ') / 2)) * sin ((θ + θ') / 2) by ring, abs_mul, abs_neg,
    abs_of_nonneg (by linarith : 0 ≤ 2 * sin ((θ - θ') / 2))]
  have hT : 0 ≤ |θ| + |θ'| := by positivity
  nlinarith [mul_le_mul_of_nonneg_left habs (by linarith : 0 ≤ 2 * sin ((θ - θ') / 2)),
    mul_le_mul_of_nonneg_left hc (mul_nonneg hT hs0), mul_nonneg hT hs0]

/-! ## Bounds on `4 arctan` -/

theorem abs_arctan_le (t : ℝ) : |arctan t| ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)]
    exact Core.arctan_le_self h
  · have h1 := Core.arctan_le_self (neg_nonneg.2 h)
    have h2 : arctan t ≤ 0 := by
      have := arctan_strictMono.monotone h
      rwa [arctan_zero] at this
    rw [arctan_neg] at h1
    rw [abs_of_nonpos h, abs_of_nonpos h2]
    linarith

theorem abs_four_arctan_le (t : ℝ) : |4 * arctan t| ≤ 4 * |t| := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [abs_arctan_le t]

theorem abs_four_arctan_le_half {t : ℝ} (ht : |t| ≤ 1 / 8) : |4 * arctan t| ≤ 1 / 2 :=
  (abs_four_arctan_le t).trans (by linarith)

theorem four_arctan_mono {t t' : ℝ} (h : t' ≤ t) : 4 * arctan t' ≤ 4 * arctan t := by
  have := arctan_strictMono.monotone h
  linarith

/-- The mean value theorem for `arctan`. -/
theorem arctan_sub_bounds {t t' : ℝ} (h : t' ≤ t) :
    (t - t') / (1 + max (t ^ 2) (t' ^ 2)) ≤ arctan t - arctan t' ∧
      arctan t - arctan t' ≤ t - t' := by
  rcases h.eq_or_lt with e | hlt
  · subst e; simp
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope arctan (fun x => 1 / (1 + x ^ 2)) hlt
    continuous_arctan.continuousOn (fun x _ => hasDerivAt_arctan x)
  have hd : 0 < t - t' := sub_pos.2 hlt
  have hc' : arctan t - arctan t' = (t - t') / (1 + c ^ 2) := by
    rw [← (eq_div_iff hd.ne').1 hc]; ring
  have hcsq : c ^ 2 ≤ max (t ^ 2) (t' ^ 2) := by
    rcases le_total 0 c with h0 | h0
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)
  rw [hc']
  constructor
  · exact div_le_div_of_nonneg_left hd.le (by positivity) (by linarith)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg c]

theorem four_arctan_sub_le {t t' : ℝ} (h : t' ≤ t) :
    4 * arctan t - 4 * arctan t' ≤ 4 * (t - t') := by
  linarith [(arctan_sub_bounds h).2]

theorem le_four_arctan_sub {t t' : ℝ} (h : t' ≤ t) :
    4 * (t - t') / (1 + max (t ^ 2) (t' ^ 2)) ≤ 4 * arctan t - 4 * arctan t' := by
  rw [mul_div_assoc]
  linarith [(arctan_sub_bounds h).1]

/-! ## Small turns of the roof -/

theorem roof_one_ge {t t' : ℝ} (h : t' ≤ t) (ht : |t| ≤ 1 / 8) (ht' : |t'| ≤ 1 / 8) :
    t - t' ≤ (ed t - ed t') 1 := by
  rw [ed_eq, ed_eq]
  have h1 := turn_one_ge (four_arctan_mono h) (abs_four_arctan_le_half ht)
    (abs_four_arctan_le_half ht')
  have h2 := le_four_arctan_sub h
  have hm : max (t ^ 2) (t' ^ 2) ≤ 1 := by
    rw [abs_le] at ht ht'
    exact max_le (by nlinarith) (by nlinarith)
  have h3 : 4 * (t - t') / 2 ≤ 4 * (t - t') / (1 + max (t ^ 2) (t' ^ 2)) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  linarith

theorem roof_one_le {t t' : ℝ} (h : t' ≤ t) (ht : |t| ≤ 1 / 8) (ht' : |t'| ≤ 1 / 8) :
    (ed t - ed t') 1 ≤ 4 * (t - t') := by
  rw [ed_eq, ed_eq]
  have := turn_one_le (four_arctan_mono h) (abs_four_arctan_le_half ht)
    (abs_four_arctan_le_half ht')
  linarith [four_arctan_sub_le h]

theorem abs_roof_zero_le {t t' : ℝ} (h : t' ≤ t) (ht : |t| ≤ 1 / 8) (ht' : |t'| ≤ 1 / 8) :
    |(ed t - ed t') 0| ≤ 4 * (|t| + |t'|) * (ed t - ed t') 1 := by
  have hw : 0 ≤ (ed t - ed t') 1 := le_trans (by linarith) (roof_one_ge h ht ht')
  rw [ed_eq, ed_eq] at hw ⊢
  refine (abs_turn_zero_le (four_arctan_mono h) (abs_four_arctan_le_half ht)
    (abs_four_arctan_le_half ht')).trans ?_
  have := abs_four_arctan_le t
  have := abs_four_arctan_le t'
  nlinarith

/-! ## Tangent subtraction -/

theorem one_add_mul_pos {t σ : ℝ} (ht : |t| ≤ 1 / 2) (hσ : |σ| ≤ 1 / 2) : 0 < 1 + t * σ := by
  have h : |t * σ| ≤ 1 / 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg t, abs_nonneg σ]
  linarith [neg_abs_le (t * σ)]

/-- **Tangent subtraction.** -/
theorem arctan_sub_tan {t σ : ℝ} (h : 0 < 1 + t * σ) :
    arctan t - arctan ((t - σ) / (1 + t * σ)) = arctan σ := by
  have h1 : (t - σ) / (1 + t * σ) * σ < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one h]
    nlinarith [sq_nonneg σ]
  have hden : 1 - (t - σ) / (1 + t * σ) * σ = (1 + σ ^ 2) / (1 + t * σ) := by
    field_simp; ring
  have e2 : ((t - σ) / (1 + t * σ) + σ) / (1 - (t - σ) / (1 + t * σ) * σ) = t := by
    rw [hden, div_eq_iff (by positivity)]
    field_simp
    ring
  have e := arctan_add h1
  rw [e2] at e
  linarith

/-- The roof directions of the parameters `t` and `(t - σ) / (1 + t σ)` make the angle
`4 arctan σ`, whose cosine is `ec σ`. -/
theorem dotp_ed_tan (t : ℝ) (σ : ℚ) (h : 0 < 1 + t * σ) :
    dotp (ed t) (ed ((t - σ) / (1 + t * σ))) = Core.ec σ := by
  rw [ed_eq, ed_eq, dotp_dir_dir, ← mul_sub, arctan_sub_tan h, Core.ec_cast, cos_neg]

/-! ## The clip as a maximum of linear forms -/

theorem dotp_lin (c a b : Plane) (U V : ℝ) :
    dotp c a * U + dotp c b * V = dotp c (U • a + V • b) := by
  simp only [dotp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Every unit vector `c` gives a lower bound of `‖U a + V b‖ - U - V` linear in `U, V`. -/
theorem lin_le_norm_sub (a b : Plane) {c : Plane} (hc : ‖c‖ = 1) (U V : ℝ) :
    (dotp c a - 1) * U + (dotp c b - 1) * V ≤ ‖U • a + V • b‖ - U - V := by
  have h := dotp_le_norm hc (U • a + V • b)
  rw [← dotp_lin] at h
  linarith

theorem norm_normalize {x : Plane} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- The bound `lin_le_norm_sub` is attained at the unit vector along `U a + V b`. -/
theorem lin_normalize_eq (a b : Plane) (U V : ℝ) :
    (dotp (‖U • a + V • b‖⁻¹ • (U • a + V • b)) a - 1) * U +
      (dotp (‖U • a + V • b‖⁻¹ • (U • a + V • b)) b - 1) * V = ‖U • a + V • b‖ - U - V := by
  have h := dotp_lin (‖U • a + V • b‖⁻¹ • (U • a + V • b)) a b U V
  have e : dotp (‖U • a + V • b‖⁻¹ • (U • a + V • b)) (U • a + V • b) = ‖U • a + V • b‖ := by
    rw [dotp_smul_left, dotp_self]
    rcases eq_or_ne ‖U • a + V • b‖ 0 with h0 | h0
    · rw [h0]; ring
    · field_simp
  rw [e] at h
  linarith

/-- `‖U a + V b‖ - U - V` is the maximum over unit vectors `c` of `(c·a - 1) U + (c·b - 1) V`. -/
theorem exists_lin_eq_norm_sub (a b : Plane) (U V : ℝ) :
    ∃ c : Plane, ‖c‖ = 1 ∧
      (dotp c a - 1) * U + (dotp c b - 1) * V = ‖U • a + V • b‖ - U - V := by
  rcases eq_or_ne (U • a + V • b) 0 with h0 | h0
  · refine ⟨direction 0, norm_direction 0, ?_⟩
    have h := dotp_lin (direction 0) a b U V
    rw [h0, dotp_zero] at h
    rw [h0, norm_zero]
    linarith
  · exact ⟨_, norm_normalize h0, lin_normalize_eq a b U V⟩

theorem norm_smul_add_sq {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (U V : ℝ) :
    ‖U • a + V • b‖ ^ 2 = U ^ 2 + V ^ 2 + 2 * U * V * dotp a b := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    ← dotp_eq_inner, ha, hb, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs,
    sq_abs]
  ring

theorem norm_smul_add {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (U V : ℝ) :
    ‖U • a + V • b‖ = √(U ^ 2 + V ^ 2 + 2 * U * V * dotp a b) := by
  rw [← norm_smul_add_sq ha hb, Real.sqrt_sq (norm_nonneg _)]

/-- With `a·b = ec σ`, the excess `‖U a + V b‖ - U - V` is the clip increment of the core. -/
theorem norm_smul_add_clip {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {σ : ℚ}
    (hab : dotp a b = Core.ec σ) (U V : ℝ) :
    ‖U • a + V • b‖ = Core.clip σ U V + U + V := by
  have hu : ((Core.ec σ : ℚ) : ℝ) ^ 2 + ((Core.es σ : ℚ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast Core.ec_sq_add_es_sq σ
  have e : (U + V * (Core.ec σ : ℝ)) ^ 2 + (V * (Core.es σ : ℝ)) ^ 2 =
      U ^ 2 + V ^ 2 + 2 * U * V * (Core.ec σ : ℝ) := by
    linear_combination V ^ 2 * hu
  rw [norm_smul_add ha hb, hab, Core.clip, e]
  ring

/-- **The clip as a maximum of linear forms**, lower bound: every unit vector `c` gives
`(c·a - 1) U + (c·b - 1) V ≤ clip σ U V`. -/
theorem lin_le_clip {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {σ : ℚ}
    (hab : dotp a b = Core.ec σ) {c : Plane} (hc : ‖c‖ = 1) (U V : ℝ) :
    (dotp c a - 1) * U + (dotp c b - 1) * V ≤ Core.clip σ U V := by
  have := lin_le_norm_sub a b hc U V
  rw [norm_smul_add_clip ha hb hab] at this
  linarith

/-- **The clip as a maximum of linear forms**, attained. -/
theorem exists_lin_eq_clip {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {σ : ℚ}
    (hab : dotp a b = Core.ec σ) (U V : ℝ) :
    ∃ c : Plane, ‖c‖ = 1 ∧ (dotp c a - 1) * U + (dotp c b - 1) * V = Core.clip σ U V := by
  obtain ⟨c, hc, e⟩ := exists_lin_eq_norm_sub a b U V
  refine ⟨c, hc, ?_⟩
  rw [e, norm_smul_add_clip ha hb hab]
  ring

/-- The two roof edges of parameters `t` and `(t - σ) / (1 + t σ)`: the excess of the cut
`U ed t + V ed t'` is the clip increment `clip σ U V`. -/
theorem roof_clip (t : ℝ) (σ : ℚ) (h : 0 < 1 + t * σ) (U V : ℝ) :
    ‖U • ed t + V • ed ((t - σ) / (1 + t * σ))‖ = Core.clip σ U V + U + V :=
  norm_smul_add_clip (norm_ed _) (norm_ed _) (dotp_ed_tan t σ h) U V

/-! ## The coefficients on the arc -/

theorem one_sub_dotp_dir (φ α : ℝ) :
    0 ≤ 1 - dotp (direction φ) (direction α) ∧
      1 - dotp (direction φ) (direction α) ≤ (φ - α) ^ 2 / 2 := by
  rw [dotp_dir_dir]
  exact ⟨by linarith [cos_le_one (φ - α)], by linarith [one_sub_sq_div_two_le_cos (x := φ - α)]⟩

/-- For `c = direction φ` on the arc between `a = direction α` and `b = direction β` of length at
most `θ₀`, the coefficient `1 - c·a` lies in `[0, θ₀² / 2]`. -/
theorem one_sub_dotp_arc_left {φ α β θ₀ : ℝ} (hφ : φ ∈ Set.uIcc α β) (hθ : |α - β| ≤ θ₀) :
    0 ≤ 1 - dotp (direction φ) (direction α) ∧
      1 - dotp (direction φ) (direction α) ≤ θ₀ ^ 2 / 2 := by
  obtain ⟨h0, h1⟩ := one_sub_dotp_dir φ α
  refine ⟨h0, h1.trans ?_⟩
  have hd : |φ - α| ≤ θ₀ := by
    have := Set.abs_sub_left_of_mem_uIcc hφ
    rw [abs_sub_comm β α] at this
    linarith
  have : (φ - α) ^ 2 ≤ θ₀ ^ 2 := by
    rw [← sq_abs (φ - α)]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  linarith

/-- The same for `b`: the coefficient `1 - c·b` lies in `[0, θ₀² / 2]`. -/
theorem one_sub_dotp_arc_right {φ α β θ₀ : ℝ} (hφ : φ ∈ Set.uIcc α β) (hθ : |α - β| ≤ θ₀) :
    0 ≤ 1 - dotp (direction φ) (direction β) ∧
      1 - dotp (direction φ) (direction β) ≤ θ₀ ^ 2 / 2 := by
  rw [Set.uIcc_comm] at hφ
  rw [abs_sub_comm] at hθ
  exact one_sub_dotp_arc_left hφ hθ

end Hull.Per
