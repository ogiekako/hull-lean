import ProjectedBudget

/-!
# Lower bounds for the perimeter by support functions

The perimeter of the convex hull of a finite set is at least the integral over a full turn of the
support function of any finite family of its points (`per_ge`). Two consequences are used in the
perimeter reduction (`sec:alsplan`, item 2, and `lem:perlock`):

* the calibration `∑ eᵢ · (pᵢ₊₁ - pᵢ) ≤ W p` for unit directions turning clockwise once (`cal`),
  obtained by integrating the support inequality at `pᵢ` between successive normals;
* a point at distance `h` beyond a supporting line adds at least `h² / (4 D)` (`bump_ge`).
-/

open ConnLean Schoenflies Set MeasureTheory Real intervalIntegral
noncomputable section
namespace Hull.Per

/-- The left normal of `direction φ`. -/
def nrm (φ : ℝ) : Plane := Plane.mk (-sin φ) (cos φ)

/-- The Euclidean inner product in coordinates. -/
def dotp (u x : Plane) : ℝ := u 0 * x 0 + u 1 * x 1

theorem dotp_sub (u x y : Plane) : dotp u (x - y) = dotp u x - dotp u y := by
  simp only [dotp, PiLp.sub_apply]; ring

theorem dotp_nrm (φ : ℝ) (x : Plane) : dotp (nrm φ) x = -sin φ * x 0 + cos φ * x 1 := by
  simp [dotp, nrm]

theorem dotp_dir (φ : ℝ) (x : Plane) : dotp (direction φ) x = cos φ * x 0 + sin φ * x 1 := by
  simp [dotp, direction]

theorem nrm_add_pi (φ : ℝ) (x : Plane) : dotp (nrm (φ + π)) x = view φ x := by
  rw [dotp_nrm, view_eq, sin_add_pi, cos_add_pi]; ring

theorem nrm_eq_neg_view (φ : ℝ) (x : Plane) : dotp (nrm φ) x = -view φ x := by
  rw [dotp_nrm, view_eq]; ring

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The support function of finitely many points in the direction `nrm φ`. -/
def supp (q : ι → Plane) (φ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => dotp (nrm φ) (q i)

/-- The integral of the support function over a full turn. -/
def W (q : ι → Plane) : ℝ := ∫ φ in (0)..(2 * π), supp q φ

theorem le_supp (q : ι → Plane) (φ : ℝ) (i : ι) : dotp (nrm φ) (q i) ≤ supp q φ :=
  Finset.le_sup' (fun i => dotp (nrm φ) (q i)) (Finset.mem_univ i)

theorem supp_le {q : ι → Plane} {φ c : ℝ} (h : ∀ i, dotp (nrm φ) (q i) ≤ c) : supp q φ ≤ c :=
  Finset.sup'_le _ _ fun i _ => h i

theorem exists_supp (q : ι → Plane) (φ : ℝ) : ∃ i, supp q φ = dotp (nrm φ) (q i) := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => dotp (nrm φ) (q i)
  exact ⟨i, h⟩

theorem continuous_supp (q : ι → Plane) : Continuous (supp q) := by
  unfold supp
  apply Continuous.finset_sup'_apply
  intro i _
  simp_rw [dotp_nrm]
  fun_prop

theorem supp_periodic (q : ι → Plane) : Function.Periodic (supp q) (2 * π) := by
  intro φ
  unfold supp
  congr 1
  funext i
  rw [dotp_nrm, dotp_nrm, sin_add_two_pi, cos_add_two_pi]

theorem intInt_supp (q : ι → Plane) (a b : ℝ) : IntervalIntegrable (supp q) volume a b :=
  (continuous_supp q).intervalIntegrable a b

/-- Splitting the full turn into two half turns. -/
theorem W_eq (q : ι → Plane) : W q = ∫ φ in (0)..π, (supp q φ + supp q (φ + π)) := by
  unfold W
  rw [integral_add (intInt_supp q _ _), ← integral_add_adjacent_intervals (intInt_supp q 0 π)
    (intInt_supp q π (2 * π)), intervalIntegral.integral_comp_add_right (supp q)]
  · congr 1; ring_nf
  · exact ((continuous_supp q).comp (continuous_add_const π)).intervalIntegrable _ _

/-- The perimeter of a hull is at least `W` of any finite family of its points. -/
theorem per_ge {V : Set Plane} (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (q : ι → Plane) (hq : ∀ i, q i ∈ convexHull ℝ V) :
    ENNReal.ofReal (W q) ≤ Cost.perimeter.measure (convexHull ℝ V) := by
  obtain ⟨inst, w, eq, bd⟩ := perimeter_vectors hv hn
  rw [eq]
  apply ENNReal.ofReal_le_ofReal
  have key : ∀ φ, 2 * (supp q φ + supp q (φ + π)) ≤ ∑ j, |view φ (w j)| := by
    intro φ
    obtain ⟨a, ha⟩ := exists_supp q φ
    obtain ⟨b, hb⟩ := exists_supp q (φ + π)
    have := bd (view φ) (direction φ) (direction_ne φ)
      (by simp [view_eq, direction, mul_comm]) (q b) (hq b) (q a) (hq a)
    rw [ha, hb, nrm_add_pi, nrm_eq_neg_view]
    linarith
  have hint : IntervalIntegrable (fun φ => supp q φ + supp q (φ + π)) volume 0 π :=
    ((continuous_supp q).add ((continuous_supp q).comp (continuous_add_const π))).intervalIntegrable _ _
  have h2 : 2 * W q ≤ 2 * ∑ j, ‖w j‖ := by
    rw [← view_sum, W_eq, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on pi_pos.le (hint.const_mul 2)
    · apply Continuous.intervalIntegrable; simp_rw [view_eq]; fun_prop
    · exact fun φ _ => key φ
  linarith

/-- The support function grows with the family. -/
theorem W_mono {κ : Type} [Fintype κ] [Nonempty κ] (q : ι → Plane) (q' : κ → Plane)
    (h : ∀ i, ∃ j, q' j = q i) : W q ≤ W q' := by
  unfold W
  apply intervalIntegral.integral_mono_on (by positivity) (intInt_supp q _ _) (intInt_supp q' _ _)
  intro φ _
  apply supp_le
  intro i
  obtain ⟨j, hj⟩ := h i
  rw [← hj]
  exact le_supp q' φ j

/-! ## The calibration -/

/-- The derivative of `direction`. -/
theorem integral_nrm (x : Plane) (a b : ℝ) :
    ∫ φ in a..b, dotp (nrm φ) x = dotp (direction b) x - dotp (direction a) x := by
  simp_rw [dotp_dir]
  apply integral_eq_sub_of_hasDerivAt
  · intro φ _
    rw [dotp_nrm]
    exact ((hasDerivAt_cos φ).mul_const (x 0)).add ((hasDerivAt_sin φ).mul_const (x 1))
  · apply Continuous.intervalIntegrable
    simp_rw [dotp_nrm]
    fun_prop

/-- One step of the calibration: the support inequality integrated over `[a, b]`. -/
theorem step_le (q : ι → Plane) (i : ι) {a b : ℝ} (hab : a ≤ b) :
    dotp (direction b) (q i) - dotp (direction a) (q i) ≤ ∫ φ in a..b, supp q φ := by
  rw [← integral_nrm]
  apply intervalIntegral.integral_mono_on hab
  · apply Continuous.intervalIntegrable; simp_rw [dotp_nrm]; fun_prop
  · exact intInt_supp q _ _
  · exact fun φ _ => le_supp q φ i

theorem direction_add_two_pi (φ : ℝ) (x : Plane) :
    dotp (direction (φ + 2 * π)) x = dotp (direction φ) x := by
  rw [dotp_dir, dotp_dir, cos_add_two_pi, sin_add_two_pi]

theorem succ_sub_one' {k : ℕ} (j : Fin k) : (j.succ - 1 : Fin (k + 1)) = j.castSucc := by
  ext; rw [Fin.coe_sub_one, if_neg (Fin.succ_ne_zero j)]; simp

theorem zero_sub_one' (k : ℕ) : (0 : Fin (k + 1)) - 1 = Fin.last k := by
  ext; rw [Fin.coe_sub_one, if_pos rfl]; simp

/-- **Calibration** (`eq:cal`). Points `p i` and unit directions of angles `α i`, decreasing
(turning clockwise) within one full turn. -/
theorem cal {k : ℕ} (p : Fin (k + 1) → Plane) (α : Fin (k + 1) → ℝ) (hα : Antitone α)
    (hspan : α 0 ≤ α (Fin.last k) + 2 * π) :
    ∑ i, dotp (direction (α i)) (p (i + 1) - p i) ≤ W p := by
  -- rewrite as a sum over the points
  have hre : ∑ i, dotp (direction (α i)) (p (i + 1) - p i) =
      ∑ i, (dotp (direction (α (i - 1))) (p i) - dotp (direction (α i)) (p i)) := by
    simp_rw [dotp_sub, Finset.sum_sub_distrib]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => by simp)
  rw [hre, Fin.sum_univ_succ]
  -- the angles as a sequence on `ℕ`, increasing
  let a : ℕ → ℝ := fun n => α ⟨k - min n k, by omega⟩
  have ha0 : a 0 = α (Fin.last k) := by simp [a, Fin.last]
  have hak : a k = α 0 := by simp [a]
  -- the steps `i = j + 1`
  have hsucc : ∀ j : Fin k,
      dotp (direction (α (j.succ - 1))) (p j.succ) - dotp (direction (α j.succ)) (p j.succ) ≤
        ∫ φ in a (k - 1 - j)..a (k - 1 - j + 1), supp p φ := by
    intro j
    have e1 : a (k - 1 - j) = α j.succ := by
      simp only [a]; congr 1; ext; simp; omega
    have e2 : a (k - 1 - j + 1) = α j.castSucc := by
      simp only [a]; congr 1; ext; simp; omega
    rw [e1, e2, succ_sub_one']
    exact step_le p _ (hα (Fin.castSucc_lt_succ (i := j)).le)
  have hsum : ∑ j : Fin k, (dotp (direction (α (j.succ - 1))) (p j.succ) -
      dotp (direction (α j.succ)) (p j.succ)) ≤ ∫ φ in a 0..a k, supp p φ := by
    rw [← sum_integral_adjacent_intervals (fun n _ => intInt_supp p _ _), ← Fin.sum_univ_eq_sum_range]
    calc _ ≤ ∑ j : Fin k, ∫ φ in a (k - 1 - j)..a (k - 1 - j + 1), supp p φ :=
          Finset.sum_le_sum fun j _ => hsucc j
      _ = ∑ j : Fin k, ∫ φ in a j..a (j + 1), supp p φ := by
          apply Fintype.sum_equiv Fin.revPerm
          intro j
          simp [Fin.revPerm_apply, Fin.val_rev]
          congr 2 <;> omega
  -- the step `i = 0`
  have hzero : dotp (direction (α (0 - 1))) (p 0) - dotp (direction (α 0)) (p 0) ≤
      ∫ φ in a k..a 0 + 2 * π, supp p φ := by
    rw [zero_sub_one', ← direction_add_two_pi (α (Fin.last k)), hak, ha0]
    exact step_le p _ hspan
  have htot : (∫ φ in a 0..a k, supp p φ) + ∫ φ in a k..a 0 + 2 * π, supp p φ = W p := by
    rw [integral_add_adjacent_intervals (intInt_supp p _ _) (intInt_supp p _ _), W,
      (supp_periodic p).intervalIntegral_add_eq (a 0) 0, zero_add]
  linarith

/-! ## A point beyond a supporting line -/

theorem W_window {κ : Type} [Fintype κ] [Nonempty κ] (r : κ → Plane) (c : ℝ) :
    W r = ∫ φ in (c - π)..(c + π), supp r φ := by
  rw [W, show c + π = (c - π) + 2 * π by ring,
    (supp_periodic r).intervalIntegral_add_eq (c - π) 0, zero_add]

theorem dotp_nrm_sub_le (φ ψ : ℝ) (x : Plane) :
    |dotp (nrm φ) x - dotp (nrm ψ) x| ≤ |φ - ψ| * (|x 0| + |x 1|) := by
  rw [dotp_nrm, dotp_nrm]
  have hs := abs_sin_sub_sin_le φ ψ
  have hc := abs_cos_sub_cos_le φ ψ
  calc |(-sin φ * x 0 + cos φ * x 1) - (-sin ψ * x 0 + cos ψ * x 1)|
        = |-(sin φ - sin ψ) * x 0 + (cos φ - cos ψ) * x 1| := by ring_nf
    _ ≤ |sin φ - sin ψ| * |x 0| + |cos φ - cos ψ| * |x 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg]
    _ ≤ |φ - ψ| * |x 0| + |φ - ψ| * |x 1| := by gcongr
    _ = _ := by ring

/-- Adding a point `x` to the family: if `x` is `h` beyond the supporting line in the direction
`nrm φ₀`, and all points are within `D` of each other in each coordinate, the integral grows by
at least `h² / (16 D)`. -/
theorem bump_ge {κ : Type} [Fintype κ] [Nonempty κ] (q : ι → Plane) (q' : κ → Plane)
    (x : Plane) (j₀ : κ) (hx : q' j₀ = x) (hq : ∀ i, ∃ j, q' j = q i) (φ₀ h D : ℝ) (hh : 0 < h)
    (hD : 0 < D) (hhD : h ≤ D)
    (hsep : ∀ i, dotp (nrm φ₀) (q i) + h ≤ dotp (nrm φ₀) x)
    (hdiam : ∀ i, |x 0 - q i 0| + |x 1 - q i 1| ≤ D) :
    W q + h ^ 2 / (16 * D) ≤ W q' := by
  set δ := h / (4 * D) with hδ
  have hδpos : 0 < δ := by positivity
  have hδπ : δ ≤ π := by
    have : δ ≤ 1 / 4 := by rw [hδ, div_le_iff₀ (by positivity)]; linarith
    linarith [pi_gt_three]
  -- pointwise: supp q' ≥ supp q, and ≥ supp q + h / 2 near φ₀
  have hpt : ∀ φ, supp q φ ≤ supp q' φ := fun φ => supp_le fun i => by
    obtain ⟨j, hj⟩ := hq i; rw [← hj]; exact le_supp q' φ j
  have hnear : ∀ φ, |φ - φ₀| ≤ δ → supp q φ + h / 2 ≤ supp q' φ := by
    intro φ hφ
    have hx' : dotp (nrm φ) x ≤ supp q' φ := by rw [← hx]; exact le_supp q' φ j₀
    refine le_trans ?_ hx'
    obtain ⟨i, hi⟩ := exists_supp q φ
    rw [hi]
    have e := dotp_nrm_sub_le φ φ₀ (x - q i)
    rw [dotp_sub, dotp_sub] at e
    have hx0 : |(x - q i) 0| + |(x - q i) 1| ≤ D := by simpa using hdiam i
    have : |φ - φ₀| * (|(x - q i) 0| + |(x - q i) 1|) ≤ δ * D :=
      mul_le_mul hφ hx0 (by positivity) hδpos.le
    have hδD : δ * D = h / 4 := by rw [hδ]; field_simp
    have := (abs_le.1 e).1
    linarith [hsep i]
  -- integrate over a window of length `2π` around `φ₀`
  rw [W_window q φ₀, W_window q' φ₀]
  have hsplit : ∀ (f : ℝ → ℝ), Continuous f → ∫ φ in (φ₀ - π)..(φ₀ + π), f φ =
      (∫ φ in (φ₀ - π)..(φ₀ - δ), f φ) + (∫ φ in (φ₀ - δ)..(φ₀ + δ), f φ) +
        ∫ φ in (φ₀ + δ)..(φ₀ + π), f φ := fun f hf => by
    rw [integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [hsplit _ (continuous_supp q), hsplit _ (continuous_supp q')]
  have m1 : ∫ φ in (φ₀ - π)..(φ₀ - δ), supp q φ ≤ ∫ φ in (φ₀ - π)..(φ₀ - δ), supp q' φ :=
    intervalIntegral.integral_mono_on (by linarith) (intInt_supp q _ _) (intInt_supp q' _ _)
      fun φ _ => hpt φ
  have m3 : ∫ φ in (φ₀ + δ)..(φ₀ + π), supp q φ ≤ ∫ φ in (φ₀ + δ)..(φ₀ + π), supp q' φ :=
    intervalIntegral.integral_mono_on (by linarith) (intInt_supp q _ _) (intInt_supp q' _ _)
      fun φ _ => hpt φ
  have m2 : (∫ φ in (φ₀ - δ)..(φ₀ + δ), supp q φ) + 2 * δ * (h / 2) ≤
      ∫ φ in (φ₀ - δ)..(φ₀ + δ), supp q' φ := by
    have hc : ∫ φ in (φ₀ - δ)..(φ₀ + δ), (supp q φ + h / 2) =
        (∫ φ in (φ₀ - δ)..(φ₀ + δ), supp q φ) + 2 * δ * (h / 2) := by
      rw [integral_add (intInt_supp q _ _) intervalIntegrable_const, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    rw [← hc]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((intInt_supp q _ _).add intervalIntegrable_const) (intInt_supp q' _ _)
    intro φ hφ
    exact hnear φ (abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
  have : 2 * δ * (h / 2) = h ^ 2 / (4 * D) := by rw [hδ]; field_simp
  have h16 : h ^ 2 / (16 * D) ≤ h ^ 2 / (4 * D) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
  linarith

end Hull.Per

